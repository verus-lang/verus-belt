#!/usr/bin/env python3
"""Interface closure check: the definitions the interface report uses but does not print.

Lists the project definitions (Definition, Fixpoint, Inductive, Record, Class, Variant,
Notation of an identifier, Program Definition) of src/lambda_verus (not the examples) that
are referenced by a statement of design_docs/interface.md (a ```coq block) and do not have an
entry of their own in the report (an item heading, or a declaration or constructor inside a
printed block). Each of them should get a `print` (or `decl`) entry in
tools/interface/manifest.txt, so that the report states what is proved; then regenerate the
report and run the check again (the new entries can reference further definitions).

Usage (from the repository root): python3 tools/interface/closure_check.py [interface.md]
Exit status 1 if some definition is missing.
"""
import os
import re
import sys

REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
SRC = os.path.join(REPO, "src", "lambda_verus")
IDENT = r"[A-Za-z_À-￿][\w'À-￿]*"
DEF_RE = re.compile(
    r"^\s*(?:Local |Global |#\[[^\]]*\] )*(?:Program )?"
    r"(Definition|Fixpoint|CoFixpoint|Inductive|CoInductive|Record|Class|Variant|Structure)"
    rf"\s+({IDENT})")
WITH_RE = re.compile(rf"^\s*with\s+({IDENT})")
NOTATION_RE = re.compile(rf"^\s*(?:Local |Global )?Notation\s+({IDENT})\s")
# Binder names of printed statements that coincide with the name of a definition elsewhere
# (`alive` in `signed_deref`, `base` in `fill_fields`, `tg` in `val_wf`, `go` in
# `encode_value`, `vtl` in `vtable_op_eval`), and a section-local notation (`PPtrFromOwn`).
IGNORE = {"alive", "base", "tg", "go", "PPtrFromOwn", "vtl"}


def strip_comments(text):
    """The text without its comments (their newlines kept)."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("(*", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("*)", i):
            depth, i = depth - 1, i + 2
        else:
            if not depth or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)


def project_defs():
    """name -> 'file:line' of the definitions of the library (examples excluded)."""
    defs = {}
    for root, _, files in os.walk(SRC):
        if "/examples" in root.replace(os.sep, "/"):
            continue
        for fn in sorted(files):
            if not fn.endswith(".v"):
                continue
            path = os.path.join(root, fn)
            rel = os.path.relpath(path, SRC)
            with open(path, encoding="utf-8") as f:
                lines = strip_comments(f.read()).split("\n")
            for i, ln in enumerate(lines, 1):
                if re.match(r"\s*Local\s", ln):
                    continue
                m = DEF_RE.match(ln) or WITH_RE.match(ln) or NOTATION_RE.match(ln)
                if m:
                    defs.setdefault(m.group(m.lastindex), f"{rel}:{i}")
    return defs


def main():
    md = sys.argv[1] if len(sys.argv) > 1 else os.path.join(REPO, "design_docs", "interface.md")
    with open(md, encoding="utf-8") as f:
        text = f.read()
    covered = set(re.findall(r"^\*\*`([^`]+)`\*\*", text, re.M))
    blocks = re.findall(r"^```coq\n(.*?)^```", text, re.M | re.S)
    used = {}
    for b in blocks:
        for ln in b.split("\n"):
            for rx in (DEF_RE, WITH_RE, NOTATION_RE):
                m = rx.match(ln)
                if m:
                    covered.add(m.group(m.lastindex))
            m = re.match(rf"^\s*\|\s*({IDENT})", ln)     # a constructor of a printed inductive
            if m:
                covered.add(m.group(1))
        body = strip_comments(b)
        first = body.strip().split("\n")[0] if body.strip() else ""
        for tok in set(re.findall(rf"(?<![\w'.]){IDENT}(?![\w'])", body)):
            used.setdefault(tok, first[:80])
    defs = project_defs()
    missing = sorted((n, defs[n], used[n]) for n in used if n in defs and n not in covered and n not in IGNORE)
    for n, loc, where in missing:
        print(f"{n}\t{loc}\tused by: {where}")
    print(f"{len(missing)} referenced definitions without an entry", file=sys.stderr)
    return 1 if missing else 0


if __name__ == "__main__":
    sys.exit(main())
