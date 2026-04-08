#!/usr/bin/env python3
"""
Advanced static PHP dependency mapper.
mapper.py v1
Anthony McCartney

Crawls a directory of PHP files and produces:
1. A JSON report with:
   - file-to-file include edges
   - functions and class methods defined per file
   - function, static-method, and instance-method calls per file
   - likely database query calls per file
2. An optional Graphviz DOT file for include relationships.
3. A CSV export with one row per discovered symbol/call/include.
4. An optional entry-point traversal showing include/call chains from a single file like index.php.

This is heuristic static analysis, not a full PHP parser.
It is useful for legacy PHP code reconnaissance.

Usage:

python3 mapper.py /var/www/sitefiles --entry-file index.php --exclude-dir auth --exclude-dir vendor --exclude-dir cache --progress-every 50
python3 mapper.py /var/www/sitefiles --entry-file index.php --verbose
python3 mapper.py /var/www/sitefiles --entry-file index.php --json-out json_map.json --dot-out includes.txt --csv-out csvoutput.csv

"""

from __future__ import annotations

import argparse
import csv
import json
import re
from collections import defaultdict, deque
from dataclasses import dataclass, asdict, field
from pathlib import Path
from typing import DefaultDict, Dict, Iterable, List, Optional, Set, Tuple

PHP_EXTENSIONS = {".php", ".phtml", ".inc", ".module"}
DEFAULT_EXCLUDE_DIRS = {".git", "node_modules", "vendor", "cache", "tmp", "logs"}

IGNORE_CALL_NAMES = {
    "if", "else", "elseif", "while", "for", "foreach", "switch", "case", "echo", "print",
    "include", "include_once", "require", "require_once", "isset", "empty", "unset", "array",
    "list", "eval", "exit", "die", "return", "clone", "new", "catch", "function", "match",
}

COMMON_DB_CALLS = {
    "mysqli_query", "mysqli_prepare", "query", "prepare", "execute", "exec",
    "fetch", "fetch_all", "fetch_assoc", "fetch_array", "get_result", "bind_param",
    "bind_result", "real_query", "multi_query", "pdo", "begin_transaction", "commit", "rollback",
}

INCLUDE_RE = re.compile(
    r"\b(include|include_once|require|require_once)\s*(?:\(|)\s*([\"\'])(.+?)\2\s*\)?",
    re.IGNORECASE,
)

CLASS_DEF_RE = re.compile(
    r"\bclass\s+([A-Za-z_][A-Za-z0-9_]*)",
    re.IGNORECASE,
)

FUNCTION_DEF_RE = re.compile(
    r"\bfunction\s+&?\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(",
    re.IGNORECASE,
)

CLASS_METHOD_DEF_RE = re.compile(
    r"\bclass\s+([A-Za-z_][A-Za-z0-9_]*)[^{]*\{",
    re.IGNORECASE,
)

METHOD_DEF_RE = re.compile(
    r"\b(?:public|protected|private)?\s*(?:static\s+)?function\s+&?\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(",
    re.IGNORECASE,
)

CALL_RE = re.compile(
    r"(?<!->)(?<!::)(?<!function\s)(?<!new\s)\b([A-Za-z_][A-Za-z0-9_]*)\s*\(",
    re.IGNORECASE,
)

STATIC_CALL_RE = re.compile(
    r"\b([A-Za-z_][A-Za-z0-9_]*)::([A-Za-z_][A-Za-z0-9_]*)\s*\(",
    re.IGNORECASE,
)

INSTANCE_CALL_RE = re.compile(
    r"\$([A-Za-z_][A-Za-z0-9_]*)->([A-Za-z_][A-Za-z0-9_]*)\s*\(",
    re.IGNORECASE,
)

COMMENT_BLOCK_RE = re.compile(r"/\*.*?\*/", re.DOTALL)
LINE_COMMENT_RE = re.compile(r"(^|\s)//.*?$|#.*?$", re.MULTILINE)
STRING_RE = re.compile(r"(['\"])(?:\\.|(?!\1).)*\1", re.DOTALL)


@dataclass
class StaticCall:
    caller_file: str
    call_type: str
    symbol: str
    receiver: Optional[str] = None
    resolved_to: List[str] = field(default_factory=list)


@dataclass
class FileReport:
    path: str
    classes_defined: List[str]
    includes_raw: List[str]
    includes_resolved: List[str]
    functions_defined: List[str]
    methods_defined: List[str]
    methods_defined_qualified: List[str]
    function_calls_all: List[str]
    function_calls_user_defined: List[str]
    function_calls_builtin_or_unknown: List[str]
    static_method_calls: List[str]
    instance_method_calls: List[str]
    database_calls: List[str]


@dataclass
class ProjectReport:
    root: str
    files: List[FileReport]
    include_edges: List[Tuple[str, str]]
    call_edges: List[Tuple[str, str, str]]
    function_definition_index: Dict[str, List[str]]
    method_definition_index: Dict[str, List[str]]
    entry_chain: Optional[Dict[str, List[str]]] = None


def iter_php_files(root: Path, exclude_dirs: Optional[Set[str]] = None) -> Iterable[Path]:
    exclude_dirs = exclude_dirs or set()
    for path in root.rglob("*"):
        if any(part in exclude_dirs for part in path.parts):
            continue
        if path.is_file() and path.suffix.lower() in PHP_EXTENSIONS:
            yield path


def read_text(path: Path) -> str:
    try:
        return path.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        return path.read_text(encoding="latin-1", errors="replace")


def strip_comments(text: str) -> str:
    text = COMMENT_BLOCK_RE.sub(" ", text)
    text = LINE_COMMENT_RE.sub(" ", text)
    return text


def mask_strings(text: str) -> str:
    return STRING_RE.sub("''", text)


def cleaned_code(text: str) -> str:
    return mask_strings(strip_comments(text))


def normalize_rel(path: Path, root: Path) -> str:
    return str(path.resolve().relative_to(root.resolve())).replace("\\", "/")


def resolve_include(include_target: str, current_file: Path, root: Path) -> Optional[Path]:
    target = include_target.strip()
    if "$" in target:
        return None

    candidate_strings = [target]

    if target.startswith("__DIR__"):
        simplified = target.replace("__DIR__", str(current_file.parent))
        simplified = simplified.replace(".", "")
        candidate_strings = [simplified]

    for candidate in candidate_strings:
        candidate = candidate.strip().strip("()")
        candidate_path = Path(candidate)

        if candidate_path.is_absolute() and candidate_path.exists():
            return candidate_path.resolve()

        local = (current_file.parent / candidate).resolve()
        if local.exists():
            return local

        rooted = (root / candidate).resolve()
        if rooted.exists():
            return rooted

    return None


def extract_includes(text: str) -> List[str]:
    return [m.group(3).strip() for m in INCLUDE_RE.finditer(text)]


def extract_classes(text: str) -> Set[str]:
    return set(CLASS_DEF_RE.findall(text))


def extract_defs_with_classes(text: str) -> Tuple[Set[str], Set[str], Set[str], Set[str]]:
    classes = set()
    functions = set()
    methods = set()
    qualified_methods = set()

    code = cleaned_code(text)
    functions = set(FUNCTION_DEF_RE.findall(code))
    classes = set(CLASS_DEF_RE.findall(code))

    current_class: Optional[str] = None
    brace_depth = 0

    for line in code.splitlines():
        class_match = CLASS_METHOD_DEF_RE.search(line)
        if class_match:
            current_class = class_match.group(1)
            classes.add(current_class)
            brace_depth += line.count("{") - line.count("}")
            continue

        method_match = METHOD_DEF_RE.search(line)
        if method_match:
            method_name = method_match.group(1)
            methods.add(method_name)
            if current_class:
                qualified_methods.add(f"{current_class}::{method_name}")

        if current_class:
            brace_depth += line.count("{") - line.count("}")
            if brace_depth <= 0:
                current_class = None
                brace_depth = 0

    return classes, functions, methods, qualified_methods


def extract_function_calls(text: str) -> List[str]:
    code = cleaned_code(text)
    calls = []
    for name in CALL_RE.findall(code):
        lower = name.lower()
        if lower in IGNORE_CALL_NAMES:
            continue
        calls.append(name)
    return calls


def extract_static_calls(text: str) -> List[str]:
    code = cleaned_code(text)
    return [f"{cls}::{method}" for cls, method in STATIC_CALL_RE.findall(code)]


def extract_instance_calls(text: str) -> List[str]:
    code = cleaned_code(text)
    return [f"${var}->{method}" for var, method in INSTANCE_CALL_RE.findall(code)]


def extract_db_calls(function_calls: List[str], static_calls: List[str], instance_calls: List[str]) -> List[str]:
    db_calls: Set[str] = set()
    for call in function_calls:
        if call.lower() in COMMON_DB_CALLS:
            db_calls.add(call)
    for call in static_calls:
        symbol = call.split("::", 1)[1]
        if symbol.lower() in COMMON_DB_CALLS:
            db_calls.add(call)
    for call in instance_calls:
        symbol = call.split("->", 1)[1]
        if symbol.lower() in COMMON_DB_CALLS:
            db_calls.add(call)
    return sorted(db_calls, key=str.lower)


def build_entry_chain(
    entry_file: str,
    include_graph: Dict[str, List[str]],
    call_graph: Dict[str, List[str]],
) -> Dict[str, List[str]]:
    visited_files: Set[str] = set()
    visited_symbols: Set[str] = set()
    queue: deque[Tuple[str, str]] = deque()
    queue.append(("file", entry_file))

    ordered_files: List[str] = []
    ordered_symbols: List[str] = []

    while queue:
        kind, item = queue.popleft()
        if kind == "file":
            if item in visited_files:
                continue
            visited_files.add(item)
            ordered_files.append(item)
            for child in include_graph.get(item, []):
                queue.append(("file", child))
            for symbol in call_graph.get(item, []):
                queue.append(("symbol", symbol))
        else:
            if item in visited_symbols:
                continue
            visited_symbols.add(item)
            ordered_symbols.append(item)

    return {
        "entry_file": [entry_file],
        "reachable_files": ordered_files,
        "reachable_symbols": ordered_symbols,
    }


def analyze(
    root: Path,
    entry_file: Optional[str] = None,
    verbose: bool = False,
    exclude_dirs: Optional[Set[str]] = None,
    progress_every: int = 250,
) -> ProjectReport:
    php_files = sorted(iter_php_files(root, exclude_dirs=exclude_dirs))
    if verbose:
        print(f"[verbose] scanning root: {root.resolve()}")
        print(f"[verbose] discovered {len(php_files)} PHP-like files")
        if exclude_dirs:
            print(f"[verbose] excluding directories: {', '.join(sorted(exclude_dirs))}")
    file_text: Dict[Path, str] = {p: read_text(p) for p in php_files}

    function_definitions: DefaultDict[str, Set[str]] = defaultdict(set)
    method_definitions: DefaultDict[str, Set[str]] = defaultdict(set)
    bare_method_definitions: DefaultDict[str, Set[str]] = defaultdict(set)

    defs_by_file: Dict[Path, Tuple[Set[str], Set[str], Set[str], Set[str]]] = {}

    for index, (path, text) in enumerate(file_text.items(), start=1):
        classes, funcs, methods, qualified_methods = extract_defs_with_classes(text)
        if progress_every and index % progress_every == 0:
            rel_progress = normalize_rel(path, root)
            print(f"[progress] indexed {index}/{len(php_files)} files; current={rel_progress}")
        if verbose:
            rel_preview = normalize_rel(path, root)
            print(
                f"[verbose] indexed {rel_preview}: "
                f"classes={len(classes)} functions={len(funcs)} methods={len(qualified_methods)}"
            )
        defs_by_file[path] = (classes, funcs, methods, qualified_methods)
        rel = normalize_rel(path, root)
        for fn in funcs:
            function_definitions[fn].add(rel)
        for method in methods:
            bare_method_definitions[method].add(rel)
        for qmethod in qualified_methods:
            method_definitions[qmethod].add(rel)

    file_reports: List[FileReport] = []
    include_edges: List[Tuple[str, str]] = []
    call_edges: List[Tuple[str, str, str]] = []
    include_graph: DefaultDict[str, List[str]] = defaultdict(list)
    file_to_resolved_symbols: DefaultDict[str, List[str]] = defaultdict(list)

    for index, (path, text) in enumerate(file_text.items(), start=1):
        rel = normalize_rel(path, root)
        if progress_every and index % progress_every == 0:
            print(f"[progress] analyzed {index}/{len(php_files)} files for includes/calls; current={rel}")
        classes, funcs, methods, qualified_methods = defs_by_file[path]

        includes_raw = extract_includes(text)
        includes_resolved: List[str] = []
        for raw in includes_raw:
            resolved = resolve_include(raw, path, root)
            if verbose:
                print(f"[verbose] include candidate in {rel}: {raw}")
            if resolved and resolved.exists():
                try:
                    target_rel = normalize_rel(resolved, root)
                except ValueError:
                    target_rel = str(resolved)
                includes_resolved.append(target_rel)
                include_edges.append((rel, target_rel))
                include_graph[rel].append(target_rel)
                if verbose:
                    print(f"[verbose] resolved include: {rel} -> {target_rel}")
            else:
                includes_resolved.append(f"UNRESOLVED:{raw}")
                if verbose:
                    print(f"[verbose] unresolved include in {rel}: {raw}")

        function_calls = sorted(set(extract_function_calls(text)), key=str.lower)
        static_calls = sorted(set(extract_static_calls(text)), key=str.lower)
        instance_calls = sorted(set(extract_instance_calls(text)), key=str.lower)
        db_calls = extract_db_calls(function_calls, static_calls, instance_calls)
        if verbose:
            print(
                f"[verbose] calls in {rel}: functions={len(function_calls)} "
                f"static={len(static_calls)} instance={len(instance_calls)} db={len(db_calls)}"
            )

        user_defined_calls: List[str] = []
        builtin_or_unknown_calls: List[str] = []

        for call in function_calls:
            if call in function_definitions:
                user_defined_calls.append(call)
                for target_file in function_definitions[call]:
                    call_edges.append((rel, f"function:{call}", target_file))
                    if verbose:
                        print(f"[verbose] resolved function call: {rel} -> function:{call} -> {target_file}")
                file_to_resolved_symbols[rel].append(f"function:{call}")
            else:
                builtin_or_unknown_calls.append(call)

        for call in static_calls:
            if call in method_definitions:
                for target_file in method_definitions[call]:
                    call_edges.append((rel, f"method:{call}", target_file))
                    if verbose:
                        print(f"[verbose] resolved static method call: {rel} -> method:{call} -> {target_file}")
                file_to_resolved_symbols[rel].append(f"method:{call}")
            else:
                bare = call.split("::", 1)[1]
                if bare in bare_method_definitions:
                    for target_file in bare_method_definitions[bare]:
                        call_edges.append((rel, f"method:{call}", target_file))
                        if verbose:
                            print(f"[verbose] loosely resolved static method call: {rel} -> method:{call} -> {target_file}")
                    file_to_resolved_symbols[rel].append(f"method:{call}")

        for call in instance_calls:
            bare = call.split("->", 1)[1]
            if bare in bare_method_definitions:
                for target_file in bare_method_definitions[bare]:
                    call_edges.append((rel, f"instance-method:{call}", target_file))
                    if verbose:
                        print(f"[verbose] loosely resolved instance method call: {rel} -> instance-method:{call} -> {target_file}")
                file_to_resolved_symbols[rel].append(f"instance-method:{call}")

        file_reports.append(
            FileReport(
                path=rel,
                classes_defined=sorted(classes, key=str.lower),
                includes_raw=sorted(set(includes_raw)),
                includes_resolved=sorted(set(includes_resolved)),
                functions_defined=sorted(funcs, key=str.lower),
                methods_defined=sorted(methods, key=str.lower),
                methods_defined_qualified=sorted(qualified_methods, key=str.lower),
                function_calls_all=function_calls,
                function_calls_user_defined=sorted(user_defined_calls, key=str.lower),
                function_calls_builtin_or_unknown=sorted(builtin_or_unknown_calls, key=str.lower),
                static_method_calls=static_calls,
                instance_method_calls=instance_calls,
                database_calls=db_calls,
            )
        )

    entry_chain = None
    if entry_file:
        entry_chain = build_entry_chain(entry_file, include_graph, file_to_resolved_symbols)
        if verbose:
            print(f"[verbose] built entry traversal from {entry_file}")
            print(f"[verbose] reachable files: {len(entry_chain.get('reachable_files', []))}")
            print(f"[verbose] reachable symbols: {len(entry_chain.get('reachable_symbols', []))}")

    return ProjectReport(
        root=str(root.resolve()),
        files=file_reports,
        include_edges=sorted(set(include_edges)),
        call_edges=sorted(set(call_edges)),
        function_definition_index={
            fn: sorted(paths) for fn, paths in sorted(function_definitions.items(), key=lambda x: x[0].lower())
        },
        method_definition_index={
            method: sorted(paths) for method, paths in sorted(method_definitions.items(), key=lambda x: x[0].lower())
        },
        entry_chain=entry_chain,
    )


def write_json(report: ProjectReport, output_path: Path) -> None:
    output_path.write_text(json.dumps(asdict(report), indent=2), encoding="utf-8")


def write_dot(report: ProjectReport, output_path: Path) -> None:
    lines = ["digraph php_includes {", "  rankdir=LR;", '  node [shape=box, fontsize=10];']
    for src, dst in report.include_edges:
        lines.append(f'  "{src}" -> "{dst}";')
    lines.append("}")
    output_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def write_csv(report: ProjectReport, output_path: Path) -> None:
    with output_path.open("w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f)
        writer.writerow(["file", "row_type", "name", "target_or_value"])
        for file_report in report.files:
            file_path = file_report.path
            for cls in file_report.classes_defined:
                writer.writerow([file_path, "class_defined", cls, ""])
            for fn in file_report.functions_defined:
                writer.writerow([file_path, "function_defined", fn, ""])
            for method in file_report.methods_defined_qualified:
                writer.writerow([file_path, "method_defined", method, ""])
            for inc in file_report.includes_resolved:
                writer.writerow([file_path, "include", "", inc])
            for fn in file_report.function_calls_user_defined:
                writer.writerow([file_path, "function_call_user", fn, ""])
            for fn in file_report.function_calls_builtin_or_unknown:
                writer.writerow([file_path, "function_call_builtin_or_unknown", fn, ""])
            for method in file_report.static_method_calls:
                writer.writerow([file_path, "static_method_call", method, ""])
            for method in file_report.instance_method_calls:
                writer.writerow([file_path, "instance_method_call", method, ""])
            for db in file_report.database_calls:
                writer.writerow([file_path, "database_call", db, ""])


def print_summary(report: ProjectReport) -> None:
    print(f"Root: {report.root}")
    print(f"PHP-like files analyzed: {len(report.files)}")
    print(f"Include edges found: {len(report.include_edges)}")
    print(f"Call edges found: {len(report.call_edges)}")
    print(f"Functions indexed: {len(report.function_definition_index)}")
    print(f"Methods indexed: {len(report.method_definition_index)}")
    print()

    if report.entry_chain:
        print("Entry traversal:")
        entry_file = report.entry_chain.get("entry_file", [""])[0]
        print(f"  entry: {entry_file}")
        print("  reachable files:")
        for item in report.entry_chain.get("reachable_files", []):
            print(f"    - {item}")
        print("  reachable symbols:")
        for item in report.entry_chain.get("reachable_symbols", []):
            print(f"    - {item}")
        print()

    for file_report in report.files:
        print(file_report.path)
        if file_report.includes_resolved:
            print("  includes:")
            for item in file_report.includes_resolved:
                print(f"    - {item}")
        if file_report.classes_defined:
            print("  classes defined:")
            for item in file_report.classes_defined:
                print(f"    - {item}")
        if file_report.functions_defined:
            print("  functions defined:")
            for item in file_report.functions_defined:
                print(f"    - {item}")
        if file_report.methods_defined_qualified:
            print("  methods defined:")
            for item in file_report.methods_defined_qualified:
                print(f"    - {item}")
        if file_report.function_calls_user_defined:
            print("  user-defined function calls:")
            for item in file_report.function_calls_user_defined:
                print(f"    - {item}")
        if file_report.static_method_calls:
            print("  static method calls:")
            for item in file_report.static_method_calls:
                print(f"    - {item}")
        if file_report.instance_method_calls:
            print("  instance method calls:")
            for item in file_report.instance_method_calls:
                print(f"    - {item}")
        if file_report.database_calls:
            print("  database calls:")
            for item in file_report.database_calls:
                print(f"    - {item}")
        print()


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Map PHP includes, functions, methods, and DB calls.")
    parser.add_argument("root", help="Root directory to scan")
    parser.add_argument("--json-out", default="php_map.json", help="Path to JSON report")
    parser.add_argument("--dot-out", default=None, help="Optional Graphviz DOT output path")
    parser.add_argument("--csv-out", default="php_map.csv", help="Path to CSV report")
    parser.add_argument("--entry-file", default=None, help="Entry file relative to root, e.g. index.php")
    parser.add_argument("--summary-only", action="store_true", help="Print summary without writing files")
    parser.add_argument("--verbose", action="store_true", help="Print extra detail while scanning and resolving")
    parser.add_argument("--exclude-dir", action="append", default=[], help="Directory name to exclude. Can be passed multiple times")
    parser.add_argument("--progress-every", type=int, default=250, help="Print a progress line every N files; 0 disables progress")
    return parser.parse_args()


def main() -> int:
    args = parse_args()
    root = Path(args.root)
    if not root.exists() or not root.is_dir():
        raise SystemExit(f"Root directory does not exist or is not a directory: {root}")

    exclude_dirs = set(DEFAULT_EXCLUDE_DIRS)
    exclude_dirs.update(args.exclude_dir)

    report = analyze(
        root,
        entry_file=args.entry_file,
        verbose=args.verbose,
        exclude_dirs=exclude_dirs,
        progress_every=args.progress_every,
    )
    print_summary(report)

    if not args.summary_only:
        json_out = Path(args.json_out)
        write_json(report, json_out)
        print(f"Wrote JSON report to {json_out}")

        csv_out = Path(args.csv_out)
        write_csv(report, csv_out)
        print(f"Wrote CSV report to {csv_out}")

        if args.dot_out:
            dot_out = Path(args.dot_out)
            write_dot(report, dot_out)
            print(f"Wrote DOT graph to {dot_out}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
