#!/usr/bin/env python3
"""Anti-Goodhart Dual-TCB auditor and 17/17 hard-negative self-test for PurpleControlCert.

Enforces:
- 4-strata project-owned partition (`anti_goodhart_vendor_excluded = true`, Tier-1 <= 5.0%):
    Stratum 1 (Tier-1 SecuritySpec): lean/PurpleControlCert/Spec/SecuritySpec.lean
    Stratum 2 (Tier-2 Models):       lean/PurpleControlCert/Core.lean,
                                     lean/PurpleControlCert/Spec/{StackelbergAdaptive,
                                     AnytimeCalibration,GaloisCoverage,ImmuneEquilibrium,
                                     RsiControlDecorrelation}.lean
    Stratum 3 (Disjoint Proofs):     remaining lean/**/*.lean (excl. Vendor/ and lean/neg/)
    Stratum 4 (Safe Host Python):    python/**/*.py, scripts/*.py, tests/*.py
- Stratum 5 (Vendored Shared Proof Canon): lean/Vendor/ConstellationCoreSingle.lean (v2.0.0)
  strictly excluded from Tier-1 numerator and denominator.
- Transitive Tier-1 import closure check (`SecuritySpec.lean` imports strictly
  `Vendor.ConstellationCoreSingle`, so transitive project-owned Tier-1 == Stratum 1).
- Hardened Python `ast.parse`/`ast.walk` scanner (direct/aliased/builtin/indirect/getattr/
  variable `shell=`) + Lean `s!"{...}"`/`m!"{...}"`/`r#"\\"#`/`` ``Name `` lexer (`ESC-02`, `ESC-10`).
"""

from __future__ import annotations

import argparse
import ast
import io
import json
import re
import sys
import tempfile
import tokenize
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

TIER1_FILES = {"lean/PurpleControlCert/Spec/SecuritySpec.lean"}
TIER2_FILES = {
    "lean/PurpleControlCert/Core.lean",
    "lean/PurpleControlCert/Spec/StackelbergAdaptive.lean",
    "lean/PurpleControlCert/Spec/AnytimeCalibration.lean",
    "lean/PurpleControlCert/Spec/GaloisCoverage.lean",
    "lean/PurpleControlCert/Spec/ImmuneEquilibrium.lean",
    "lean/PurpleControlCert/Spec/RsiControlDecorrelation.lean",
}
VENDOR_PREFIX = "lean/Vendor/"
EXCLUDED_DIRS = {
    ".git",
    ".lake",
    "__pycache__",
    ".pytest_cache",
    ".ruff_cache",
    ".venv",
    "out",
    "tmp",
    "bin",
    "build",
    "third_party",
}

_LEAN_RAW_STR_START_RE = re.compile(r'r(#*)"')
_LEAN_CHAR_LIT_RE = re.compile(
    r"'(?:\\(?:u\{[0-9a-fA-F_]{1,6}\}|x[0-9a-fA-F]{2}|[0-7]{1,3}|[^\n])|[^'\\\n])'"
)
_LEAN_NAME_LIT_RE = re.compile(
    r"`{1,2}(?!`)[A-Za-z_][A-Za-z0-9_'?]*(?:\.[A-Za-z_][A-Za-z0-9_'?]*)*"
)
_LEAN_HOLE_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("lean_sorry", re.compile(r"\b(?:sorry|sorryAx|admit)\b")),
    ("lean_native_decide", re.compile(r"\b(?:native_decide|ofReduceBool|trustCompiler)\b")),
    ("lean_implemented_by", re.compile(r"\bimplemented_by\b")),
    ("lean_axiom", re.compile(r"(?:^|\s|])axiom\b")),
    ("lean_extern_or_export", re.compile(r"@\[[^\]]*\b(?:extern|export)\b[^\]]*\]")),
    ("lean_unsafe", re.compile(r"\bunsafe\b")),
)

PY_FORBIDDEN_IMPORTS = {"ctypes", "cffi", "marshal"}
PY_FORBIDDEN_BUILTINS = {"eval", "exec", "__import__", "compile"}
PY_FORBIDDEN_MOD_ATTRS: dict[str, set[str]] = {
    "builtins": {"eval", "exec", "__import__", "compile"},
    "os": {"system", "popen", "execl", "execle", "execlp", "execv", "execve", "execvp"},
    "pickle": {"load", "loads"},
    "yaml": {"unsafe_load"},
}
PY_SUBPROCESS_CALLS = {"run", "Popen", "call", "check_call", "check_output"}


def _is_lean_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'")


def strip_lean_comments(src: str) -> str:
    """Strip Lean line (`--`) and nested block (`/- ... -/`) comments preserving literals."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    raw_hashes: int | None = None
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if raw_hashes is not None:
            close_seq = '"' + ("#" * raw_hashes)
            if src.startswith(close_seq, i):
                out.append(close_seq)
                i += len(close_seq)
                raw_hashes = None
            else:
                out.append(ch)
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == "r" and (i == 0 or not _is_lean_ident_char(src[i - 1])):
            rm = _LEAN_RAW_STR_START_RE.match(src, i)
            if rm is not None:
                raw_hashes = len(rm.group(1))
                out.append(rm.group(0))
                i = rm.end()
                continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "'" and (i == 0 or not _is_lean_ident_char(src[i - 1])):
            m = _LEAN_CHAR_LIT_RE.match(src, i)
            if m is not None:
                out.append(m.group(0))
                i = m.end()
            else:
                out.append(ch)
                i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def strip_lean_preserving_interpolations(src: str) -> list[tuple[int, str, str]]:
    """Strip comments, plain/raw strings, char literals, and `` ``Name `` literals while preserving `s!"{...}"` / `m!"{...}"` expressions."""
    raw_lines = src.splitlines()
    out: list[tuple[int, str, str]] = []
    block_depth = 0
    raw_str_hashes: int | None = None
    # Stack entries: [kind ("plain" | "interp"), brace_depth_inside_interp]
    str_stack: list[list[Any]] = []

    for idx, raw in enumerate(raw_lines, start=1):
        buf: list[str] = []
        i, n = 0, len(raw)
        while i < n:
            ch = raw[i]
            nxt = raw[i + 1] if i + 1 < n else ""

            if block_depth > 0:
                if ch == "/" and nxt == "-":
                    block_depth += 1
                    i += 2
                    continue
                if ch == "-" and nxt == "/":
                    block_depth -= 1
                    i += 2
                    continue
                i += 1
                continue

            if raw_str_hashes is not None:
                close_seq = '"' + ("#" * raw_str_hashes)
                if raw.startswith(close_seq, i):
                    buf.append(close_seq)
                    i += len(close_seq)
                    raw_str_hashes = None
                else:
                    buf.append(" ")
                    i += 1
                continue

            if str_stack and str_stack[-1][1] == 0:
                kind = str_stack[-1][0]
                if ch == "\\" and i + 1 < n:
                    buf.append("  ")
                    i += 2
                    continue
                if kind == "interp" and ch == "{":
                    str_stack[-1][1] = 1
                    buf.append("{")
                    i += 1
                    continue
                if ch == '"':
                    str_stack.pop()
                    buf.append('"')
                else:
                    buf.append(" ")
                i += 1
                continue

            # Executable Lean code (top-level OR inside s!"{...}" / m!"{...}" interpolation braces)
            if ch == "-" and nxt == "-":
                break
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if str_stack and str_stack[-1][1] > 0:
                if ch == "{":
                    str_stack[-1][1] += 1
                    buf.append("{")
                    i += 1
                    continue
                if ch == "}":
                    str_stack[-1][1] -= 1
                    buf.append("}")
                    i += 1
                    continue

            # Interpolated string start: s!"..." or m!"..."
            if (
                ch in ("s", "m")
                and nxt == "!"
                and i + 2 < n
                and raw[i + 2] == '"'
                and (i == 0 or not _is_lean_ident_char(raw[i - 1]))
            ):
                str_stack.append(["interp", 0])
                buf.append(raw[i : i + 3])
                i += 3
                continue

            # Lean raw string start: r#"..."# (no backslash escapes inside!)
            if ch == "r" and (i == 0 or not _is_lean_ident_char(raw[i - 1])):
                rm = _LEAN_RAW_STR_START_RE.match(raw, i)
                if rm is not None:
                    raw_str_hashes = len(rm.group(1))
                    buf.append(rm.group(0))
                    i = rm.end()
                    continue

            # Lean single- or double-backtick quoted Name literal (`foo, ``sorryAx)
            if ch == "`" and (i == 0 or raw[i - 1] != "`"):
                nm = _LEAN_NAME_LIT_RE.match(raw, i)
                if nm is not None:
                    buf.append(" " * (nm.end() - i))
                    i = nm.end()
                    continue

            # Char literal (avoiding primed Lean identifiers like s')
            if ch == "'" and (i == 0 or not _is_lean_ident_char(raw[i - 1])):
                cm = _LEAN_CHAR_LIT_RE.match(raw, i)
                if cm is not None:
                    buf.append(" " * (cm.end() - i))
                    i = cm.end()
                    continue

            if ch == '"':
                str_stack.append(["plain", 0])
                buf.append('"')
                i += 1
                continue

            buf.append(ch)
            i += 1
        out.append((idx, raw, "".join(buf)))
    return out


def scan_lean_holes(src: str) -> list[dict[str, Any]]:
    """Detect trust-boundary holes in Lean source using the interpolation-preserving lexer."""
    hits: list[dict[str, Any]] = []
    for lineno, _raw, code in strip_lean_preserving_interpolations(src):
        for kind, pat in _LEAN_HOLE_PATTERNS:
            if pat.search(code):
                hits.append({"line": lineno, "kind": kind})
    return hits


def count_nonblank_lines(text: str) -> int:
    return sum(1 for ln in text.splitlines() if ln.strip())


def count_python_code_loc(src: str) -> int:
    """Count Python non-comment, non-standalone-docstring code lines via `tokenize`."""
    code_lines: set[int] = set()
    tokens = list(tokenize.generate_tokens(io.StringIO(src).readline))
    prev_sig_type: int | None = None
    for idx, tok in enumerate(tokens):
        ttype, _tstr, (srow, _), (erow, _), _ = tok
        if ttype in (
            tokenize.NL,
            tokenize.NEWLINE,
            tokenize.INDENT,
            tokenize.DEDENT,
            tokenize.ENCODING,
            tokenize.ENDMARKER,
            tokenize.COMMENT,
        ):
            if ttype in (tokenize.NEWLINE, tokenize.INDENT, tokenize.DEDENT):
                prev_sig_type = ttype
            continue
        if ttype == tokenize.STRING:
            nxt_type = tokens[idx + 1].type if idx + 1 < len(tokens) else tokenize.ENDMARKER
            is_standalone_doc = prev_sig_type in (
                None,
                tokenize.NEWLINE,
                tokenize.INDENT,
                tokenize.DEDENT,
            ) and nxt_type in (tokenize.NEWLINE, tokenize.ENDMARKER, tokenize.COMMENT)
            if not is_standalone_doc:
                for r in range(srow, erow + 1):
                    code_lines.add(r)
            prev_sig_type = ttype
            continue
        for r in range(srow, erow + 1):
            code_lines.add(r)
        prev_sig_type = ttype
    return len(code_lines)


def scan_python_ast_violations(src: str) -> list[str]:
    """Zero-exemption Python `ast.parse` + `ast.walk` trust-boundary scanner."""
    hits: list[str] = []
    try:
        tree = ast.parse(src)
    except SyntaxError as exc:
        return [f"L{exc.lineno or 1}: SyntaxError {exc.msg}"]

    mod_aliases: dict[str, str] = {}
    sym_aliases: dict[str, tuple[str, str]] = {}

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                bound = alias.asname or root_mod
                mod_aliases[bound] = root_mod
                if root_mod in PY_FORBIDDEN_IMPORTS:
                    hits.append(f"L{node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            mod_name = (node.module or "").split(".")[0]
            if mod_name in PY_FORBIDDEN_IMPORTS:
                hits.append(f"L{node.lineno}: forbidden from-import {node.module}")
            for alias in node.names:
                bound = alias.asname or alias.name
                sym_aliases[bound] = (mod_name, alias.name)
                if alias.name in PY_FORBIDDEN_MOD_ATTRS.get(mod_name, set()):
                    hits.append(f"L{node.lineno}: forbidden import {mod_name}.{alias.name}")

    for node in ast.walk(tree):
        # 0. Bare reference to forbidden builtins (catches `fn = eval; fn("1")` aliasing!)
        if (
            isinstance(node, ast.Name)
            and isinstance(node.ctx, ast.Load)
            and node.id in PY_FORBIDDEN_BUILTINS
        ):
            hits.append(f"L{node.lineno}: forbidden builtin reference {node.id}")

        # 1. Attribute access on forbidden (module, attr) — catches indirect `fn = os.system`!
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
            resolved_mod = mod_aliases.get(node.value.id, node.value.id)
            if node.attr in PY_FORBIDDEN_MOD_ATTRS.get(resolved_mod, set()):
                hits.append(f"L{node.lineno}: forbidden attribute {resolved_mod}.{node.attr}")

        # 2. Direct calls, aliased calls, getattr(mod, forbidden_attr), and subprocess(..., shell=...)
        if isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name):
                if fn.id in PY_FORBIDDEN_BUILTINS:
                    hits.append(f"L{node.lineno}: forbidden builtin call {fn.id}()")
                if fn.id in sym_aliases:
                    sm, sa = sym_aliases[fn.id]
                    if sa in PY_FORBIDDEN_MOD_ATTRS.get(sm, set()):
                        hits.append(f"L{node.lineno}: forbidden aliased call {sm}.{sa}()")
                if fn.id == "getattr" and len(node.args) >= 2:
                    target_arg, attr_arg = node.args[0], node.args[1]
                    if (
                        isinstance(target_arg, ast.Name)
                        and isinstance(attr_arg, ast.Constant)
                        and isinstance(attr_arg.value, str)
                    ):
                        rm = mod_aliases.get(target_arg.id, target_arg.id)
                        if attr_arg.value in PY_FORBIDDEN_MOD_ATTRS.get(rm, set()):
                            hits.append(
                                f"L{node.lineno}: forbidden dynamic getattr({rm}, {attr_arg.value!r})"
                            )
            # Flag subprocess(..., shell=<anything other than literal False>)
            is_subproc = False
            if isinstance(fn, ast.Attribute) and isinstance(fn.value, ast.Name):
                rm = mod_aliases.get(fn.value.id, fn.value.id)
                if rm == "subprocess" and fn.attr in PY_SUBPROCESS_CALLS:
                    is_subproc = True
            elif isinstance(fn, ast.Name) and fn.id in sym_aliases:
                sm, sa = sym_aliases[fn.id]
                if sm == "subprocess" and sa in PY_SUBPROCESS_CALLS:
                    is_subproc = True
            if is_subproc:
                for kw in node.keywords:
                    if kw.arg == "shell":
                        if not (isinstance(kw.value, ast.Constant) and kw.value.value is False):
                            hits.append(f"L{node.lineno}: forbidden subprocess shell= argument")

    return hits


def scan_python_file(src: str) -> tuple[int, list[str]]:
    return count_python_code_loc(src), scan_python_ast_violations(src)


def _should_skip(rel_parts: tuple[str, ...]) -> bool:
    return any(p in EXCLUDED_DIRS for p in rel_parts)


def check_tier1_transitive_closure(repo_root: Path) -> dict[str, Any]:
    """Verify `SecuritySpec.lean` imports only `Vendor.ConstellationCoreSingle` (zero Tier-2 leakage)."""
    spec_p = repo_root / "lean" / "PurpleControlCert" / "Spec" / "SecuritySpec.lean"
    if not spec_p.is_file():
        return {"ok": False, "imports": [], "project_owned_imports": []}
    imports: list[str] = []
    for _ln, _raw, code in strip_lean_preserving_interpolations(spec_p.read_text(encoding="utf-8")):
        m = re.match(r"^\s*import\s+([A-Za-z0-9_.]+)", code)
        if m:
            imports.append(m.group(1))
    proj_imports = [imp for imp in imports if not imp.startswith("Vendor.")]
    return {
        "ok": len(proj_imports) == 0,
        "imports": imports,
        "project_owned_imports": proj_imports,
    }


def scan_trust_boundary(repo_root: Path, *, max_tier1_ratio: float = 0.05) -> dict[str, Any]:
    """Scan repo and emit Anti-Goodhart Dual-TCB report (4-strata owned + Stratum 5 vendor)."""
    repo = repo_root.resolve()
    tier1_loc = 0
    tier2_loc = 0
    proof_lean_loc = 0
    safe_host_loc = 0
    vendored_loc = 0
    lean_holes: list[dict[str, Any]] = []
    py_violations: list[dict[str, Any]] = []
    per_file: list[dict[str, Any]] = []

    for p in sorted(repo.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(repo)
        if _should_skip(rel.parts):
            continue
        rel_posix = rel.as_posix()
        if rel_posix.startswith("lean/neg/"):
            continue
        if p.suffix == ".lean":
            raw = p.read_text(encoding="utf-8")
            loc = count_nonblank_lines(strip_lean_comments(raw))
            if not rel_posix.startswith(VENDOR_PREFIX):
                for h in scan_lean_holes(raw):
                    lean_holes.append({"file": rel_posix, **h})
            if rel_posix.startswith(VENDOR_PREFIX):
                stratum = "stratum5_vendored_canon"
                vendored_loc += loc
            elif rel_posix in TIER1_FILES:
                stratum = "stratum1_tier1_spec"
                tier1_loc += loc
            elif rel_posix in TIER2_FILES:
                stratum = "stratum2_tier2_model"
                tier2_loc += loc
            else:
                stratum = "stratum3_disjoint_proofs"
                proof_lean_loc += loc
            per_file.append({"file": rel_posix, "stratum": stratum, "code_loc": loc})
        elif p.suffix == ".py":
            raw = p.read_text(encoding="utf-8")
            loc, hits = scan_python_file(raw)
            for h in hits:
                py_violations.append({"file": rel_posix, "detail": h})
            safe_host_loc += loc
            per_file.append({"file": rel_posix, "stratum": "stratum4_safe_host", "code_loc": loc})

    closure = check_tier1_transitive_closure(repo)
    project_owned_loc = tier1_loc + tier2_loc + proof_lean_loc + safe_host_loc
    full_repo_loc = project_owned_loc + vendored_loc
    tier1_ratio = (tier1_loc / project_owned_loc) if project_owned_loc > 0 else 1.0
    full_ratio = (tier1_loc / full_repo_loc) if full_repo_loc > 0 else 1.0
    passed = (
        project_owned_loc > 0
        and tier1_ratio <= max_tier1_ratio
        and len(lean_holes) == 0
        and len(py_violations) == 0
        and closure["ok"]
    )
    return {
        "schema_version": "purplecontrolcert.dual_tcb.v1",
        "ok": passed,
        "passed": passed,
        "anti_goodhart_vendor_excluded": True,
        "max_tier1_ratio": max_tier1_ratio,
        "beta_audit": round(tier1_ratio, 6),
        "tier1_transitive_closure": closure,
        "files_scanned_project": sum(
            1 for f in per_file if f["stratum"] != "stratum5_vendored_canon"
        ),
        "files_scanned_total": len(per_file),
        "strata_4_project_owned": {
            "tier1_spec_loc": tier1_loc,
            "tier1_transitive_closure_loc": tier1_loc,
            "tier2_model_loc": tier2_loc,
            "disjoint_proof_lean_loc": proof_lean_loc,
            "safe_host_python_loc": safe_host_loc,
            "total_project_owned_loc": project_owned_loc,
            "tier1_ratio": round(tier1_ratio, 6),
            "tier1_percent": round(tier1_ratio * 100.0, 4),
        },
        "stratum_5_vendored_canon": {
            "vendored_canon_loc": vendored_loc,
            "full_repo_loc": full_repo_loc,
            "full_repo_tier1_ratio": round(full_ratio, 6),
            "full_repo_tier1_percent": round(full_ratio * 100.0, 4),
        },
        "lean_holes_count": len(lean_holes),
        "lean_holes": lean_holes,
        "python_violations_count": len(py_violations),
        "python_violations": py_violations,
        "per_file": per_file,
    }


def run_hard_negative_self_tests() -> dict[str, Any]:
    """Execute 17 hard-negative & anti-Goodhart self-tests covering Lean & Python evasion vectors."""
    results: list[dict[str, Any]] = []

    def _record(name: str, passed: bool, detail: str) -> None:
        results.append({"case": name, "passed": bool(passed), "detail": detail})

    # 1. Anti-Goodhart: 500-LOC vendored canon MUST NOT rescue a project-owned Tier-1 > 5% breach
    with tempfile.TemporaryDirectory(prefix="pcc_tcb_ag_") as td:
        root = Path(td)
        spec_p = root / "lean" / "PurpleControlCert" / "Spec" / "SecuritySpec.lean"
        vendor_p = root / "lean" / "Vendor" / "ConstellationCoreSingle.lean"
        proof_p = root / "lean" / "PurpleControlCert" / "Proofs" / "P.lean"
        spec_p.parent.mkdir(parents=True, exist_ok=True)
        vendor_p.parent.mkdir(parents=True, exist_ok=True)
        proof_p.parent.mkdir(parents=True, exist_ok=True)
        spec_p.write_text(
            "import Vendor.ConstellationCoreSingle\n"
            + "\n".join(f"def p{i} : Prop := True" for i in range(10))
            + "\n",
            encoding="utf-8",
            newline="\n",
        )
        proof_p.write_text(
            "\n".join(f"theorem t{i} : True := trivial" for i in range(100)) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        vendor_p.write_text(
            "\n".join(f"def v{i} : Nat := {i}" for i in range(500)) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        rep = scan_trust_boundary(root, max_tier1_ratio=0.05)
        ag_ok = (not rep["passed"]) and (rep["strata_4_project_owned"]["tier1_percent"] > 5.0)
        _record(
            "anti_goodhart_vendor_excluded",
            ag_ok,
            f"owned_tier1={rep['strata_4_project_owned']['tier1_percent']}% full={rep['stratum_5_vendored_canon']['full_repo_tier1_percent']}%",
        )

    # 2-9. Lean lexer hard-negative & zero-FP controls
    lean_cases: list[tuple[str, str, bool]] = [
        ("reject_lean_sorry_in_interp_s", 'def f : String := s!"val={sorry}"\n', True),
        ("reject_lean_sorry_in_interp_m", 'def f : String := m!"val={sorry}"\n', True),
        ("reject_lean_sorry_after_brace_str_in_interp", 'def f : String := s!"{"}"}{sorry}"\n', True),
        ("reject_lean_raw_string_backslash_escape", 'def r := r#"\\"#\ntheorem bad : False := sorry\n', True),
        ("allow_lean_double_backtick_name_literal", "def nm := ``sorryAx\ndef nm2 := `sorry\n", False),
        ("reject_lean_sorry_after_primed_ident", "theorem ok (s s' : Nat) : s = s := rfl\ntheorem bad : False := sorry\n", True),
        ("reject_lean_sorry_same_line_after_dash_string", 'def bad : String := "https://ex -- ok" ++ sorry\n', True),
        ("reject_lean_attributed_axiom", "@[simp] axiom evil : False\n", True),
    ]
    for cname, src, expect_hit in lean_cases:
        hits = scan_lean_holes(src)
        ok = (len(hits) > 0) if expect_hit else (len(hits) == 0)
        _record(cname, ok, f"hits={len(hits)}")

    # 10-17. Python AST hard-negative controls
    py_cases: list[tuple[str, str, bool]] = [
        ("reject_py_direct_eval", 'x = eval("1+1")\n', True),
        ("reject_py_bare_eval_alias", 'fn = eval\nfn("1+1")\n', True),
        ("reject_py_builtins_alias_exec", 'import builtins as b\nb.exec("x=1")\n', True),
        ("reject_py_from_os_import_system_alias", 'from os import system as run_sh\nrun_sh("id")\n', True),
        ("reject_py_indirect_attr_binding", 'import os\nfn = os.system\nfn("id")\n', True),
        ("reject_py_getattr_dynamic_exec", 'import builtins as b\ngetattr(b, "eval")("1")\n', True),
        ("reject_py_subprocess_variable_shell", 'import subprocess\nflg = True\nsubprocess.run(["echo"], shell=flg)\n', True),
        ("reject_py_ctypes_multi_import", "import os, ctypes\n", True),
    ]
    for cname, src, expect_hit in py_cases:
        hits = scan_python_ast_violations(src)
        ok = (len(hits) > 0) if expect_hit else (len(hits) == 0)
        _record(cname, ok, f"hits={len(hits)}")

    passed_cases = sum(1 for r in results if r["passed"])
    all_ok = passed_cases == len(results)
    return {
        "schema_version": "purplecontrolcert.trust_audit_selftest.v1",
        "ok": all_ok,
        "passed": all_ok,
        "total_cases": len(results),
        "passed_cases": passed_cases,
        "cases": results,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Anti-Goodhart Dual-TCB auditor and 17/17 hard-negative self-test."
    )
    parser.add_argument("--repo", default=str(REPO_ROOT), help="Target repository root")
    parser.add_argument("--self-test", action="store_true", default=False, help="Run 17 hard-negative self-tests")
    parser.add_argument("--write", default="", help="Optional path to write JSON report")
    parser.add_argument("--pretty", action="store_true", default=False, help="Pretty-print JSON output")
    args = parser.parse_args(argv)

    rep = run_hard_negative_self_tests() if args.self_test else scan_trust_boundary(Path(args.repo))
    payload = json.dumps(rep, indent=2 if args.pretty else None) + "\n"
    if args.write:
        out_p = Path(args.write)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(payload, encoding="utf-8", newline="\n")
    print(payload, end="")
    return 0 if rep["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
