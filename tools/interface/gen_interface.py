#!/usr/bin/env python3
"""Generate the VerusBelt "public interface" report (design_docs/interface.md and .html).

The report is a curated summary built from two files, read together:
tools/interface/setup.txt (the `!` directives: the Coq modules to load and the theorems whose
axioms are checked) and tools/interface/manifest.txt (the sections and the Coq names to show,
each with an optional one-line description). For every
name, Coq (one `coqtop` batch against the already built .vo files) gives its location and,
with --coq, its statement; by default statements are quoted from the sources (see Modes).

Usage (from the repository root, with the opam switch active):

    python3 tools/interface/gen_interface.py     # design_docs/interface.md (no links) and
                                                 # design_docs/interface.html (links)
    make interface                               # the same
    ... --md FILE   (or -o FILE)                 # the Markdown without links elsewhere
    ... --html FILE                              # the HTML elsewhere
    ... --no-md / --no-html                      # skip that output
    ... --md-links [FILE]                        # also the Markdown with links (default
                                                 # FILE design_docs/interface-links.md)
    ... --axioms                                 # also run the axiom checks (below)
    make interface-axioms                        # make interface with --axioms
    ... --coq                                    # Coq-printed statements

The .vo files must be up to date (`make -j8` first); the script does not build anything.

Syntax (Markdown-like). Comments are `<!-- ... -->` (they may span lines) in both files. The
`!` directives go in setup.txt (--setup FILE), everything else in manifest.txt (-m FILE); a
line in the wrong file is an error.

  setup.txt:
    !require LOGICAL_DIR mod1 mod2 ...   From LOGICAL_DIR Require Import mod1 mod2 ...
    !require-all LOGICAL_DIR SRC_DIR     ... all .v files of SRC_DIR (non-recursive,
                                         without *_tests.v)
    !require-only QUALIFIED_MOD ...      Require (no Import), e.g. for examples
    !coq COMMAND                         a raw Coq command issued after the imports
    !assumptions NAME [-- DESC]          with --axioms only: check the axioms NAME depends
                                         on (`Print Assumptions`): the script fails if one is
                                         outside ACCEPTED_AXIOMS; the Status section
                                         summarizes them. Ignored without --axioms
  manifest.txt (one heading, item, `@minirust` or `@libspecr` per line; any other line is
  prose):
    # TITLE                              section (## in the report, under its # title)
    ## TITLE                             subsection (###)
    ### TITLE                            sub-subsection (####)
    TEXT                                 prose (inline Markdown); consecutive lines form one
                                         paragraph, a blank line ends it
    @MODE NAME [-- DESC]                 an item; MODE is check, print, decl or sig (see
                                         "Item modes")
    @notation "STR" [-- DESC]            a notation item (mode `notation "STR"` below)
    @group NAME1 NAME2 ... -- TITLE      several `check` items in one code block
    @sigs NAME1 NAME2 ... -- TITLE       several `sig` items in one code block, each with its
                                         location
    @minirust PATH:LINE[-LINE] ...       after an item (not a group): the MiniRust definitions
                                         it corresponds to, PATH relative to MiniRust's
                                         `spec/` (e.g. `lang/types.md:21`); each is rendered
                                         after the entry's description as a link
                                         "(MiniRust link, FILE)" to the GitHub permalink at
                                         MINIRUST_COMMIT. With --minirust-src DIR (or
                                         MINIRUST_SRC), the files and lines are checked
                                         against a local clone
    @libspecr PATH:LINE[-LINE] ...       the same for the definitions of libspecr, MiniRust's
                                         support library (`Int`, `List`, `Align`, ...):
                                         PATH relative to `libspecr/src/` of
                                         https://github.com/minirust/specr (e.g.
                                         `int/func.rs:116`), links "(libspecr link, FILE)" to
                                         LIBSPECR_COMMIT, checked with --libspecr-src DIR
                                         (or LIBSPECR_SRC). An item's MiniRust links come
                                         before its libspecr links

Modes. By default (source mode) every item is quoted from its .v file, located with Coq's
`Locate`: lemmas and instances without their proof; definitions, fixpoints, inductives,
records, classes and notations in full; Program Definitions (the types) up to `:=`. The
statements of lemmas, theorems and instances are laid out by rule_format.format_rule: each
premise on its own line, and the trailing arguments of a typing judgment (`typed_instr`,
`typed_body`, `tctx_incl`, ...) each on its own line; a statement it cannot parse is quoted
as it is, with a note. With `--coq` (or INTERFACE_MODE=coq) statements are printed by Coq
instead, as below (without that layout).

Item modes:
    decl             source mode: only the header up to `:=`; coq mode: as `check`.
    sig              source mode: the signature only, without `:= …` (the header up to
                     `:=`, with the explicit section variables the definition uses inserted
                     after its name; notations in full); coq mode: as `check`. For names
                     the statements use, shown without their definitions.
    check            `Check NAME`; the statement is shown with section variables and
                     implicit arguments as free variables (Coq's `?x` evars printed as `x`).
    print            `Print NAME` without the `Arguments` lines (inductives, classes,
                     small definitions).
    notation "STR"   `Locate "STR"`, keeping the notation(s) whose string is exactly STR.

Outputs. One pass over the manifest builds one document (see "rendering" below); the three
formats only render it differently, so they have the same content: the title, the nested
table of contents, every section and, at the very bottom, the Status section (how the report
was generated, the git state, the source statistics and, with --axioms, the axioms).
    md        (default, design_docs/interface.md) Markdown without links: statements in
              fenced ```coq blocks, names as plain code spans; only the table of contents
              (and the prose's own links) link to the headings (GitHub's anchors).
    html      (default, design_docs/interface.html) standalone HTML (UTF-8, embedded CSS),
              generated directly (no Markdown renderer needed to view it): statements are
              <pre><code> blocks in which the names of the report's entries link to them
              (ids `def-NAME`, `notation-SYMBOL`), the code spans of prose and descriptions
              are linked too, and an "Ambiguous names" section lists the names with several
              meanings. The prose's Markdown (code spans, **strong**, *em*/_em_, [links],
              headings, lists, paragraphs) is converted by md_to_html_inline.
    md-links  (--md-links only) Markdown with the same links as the HTML: statements as
              HTML <pre><code> blocks with <a href> name links and <a id> anchors, and the
              "Ambiguous names" section.
Axiom checks (--axioms; off by default, so `make interface` runs no `Print Assumptions`
and the reports say nothing about axioms). All the `!assumptions NAME` entries of the
manifest are checked together: one `Print Assumptions` of a tuple of all of them, in its own
`coqtop` session (a few minutes: the dependencies they share are traversed once). If the
union contains an axiom outside ACCEPTED_AXIOMS (functional_extensionality_dep,
Eqdep.Eq_rect_eq.eq_rect_eq, Classical_Prop.classic), each theorem is then checked on its own
to name the ones that use it, and the script prints an ERROR per theorem and exits non-zero
without writing anything; otherwise the Status section of every output gets a one-sentence
summary of the axioms used. Run it (`make interface-axioms`) after adding examples or changing what proofs
depend on.
The linking heuristics are described at the "links" section below.
"""

import argparse
import datetime
import functools
import os
import re
import resource
import subprocess
import sys
import tempfile
import threading
import time
import unicodedata

sys.dont_write_bytecode = True          # no __pycache__ next to the helper module
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rule_format import format_rule     # noqa: E402

REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
MARK = "__IFACE_MARK_"
DECL_KW = (r"(?:Local |Global |#\[[^\]]*\] )*(?:Program )?"
           r"(?:Lemma|Theorem|Corollary|Definition|Fixpoint|Inductive|Record|Class|"
           r"Instance|Variant|Structure|Notation|CoInductive|Let)")


# --------------------------------------------------------------------------- manifest

class Item:
    def __init__(self, mode, name, desc, lineno):
        self.mode, self.name, self.desc, self.lineno = mode, name, desc, lineno
        self.out = None      # processed Coq output
        self.loc = None      # "path:line"
        self.error = None
        self.subs = []       # for "group" items: the member items
        self.qualid = None   # the qualified name (Locate)
        self.refs = []       # `@minirust`/`@libspecr` references (source, path, first line,
                             # last line or None); source a key of REF_SOURCES


def read_lines(path):
    """The (lineno, stripped line) pairs of a file, with its `<!-- ... -->` comments (which
    may span several lines, or end a line) removed; line numbers are kept."""
    with open(path, encoding="utf-8") as f:
        text = f.read()
    m = re.search(r"<!--(?:(?!-->).)*\Z", text, re.S)
    if m:
        sys.exit(f"{path}:{text.count(chr(10), 0, m.start()) + 1}: unterminated `<!--` comment")
    text = re.sub(r"<!--.*?-->", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
    return [(i, line.strip()) for i, line in enumerate(text.split("\n"), 1)]


def parse_setup(path):
    """setup.txt: the `!` directives (Coq prelude and axiom checks) only."""
    reqs, raw_coq, assumptions = [], [], []
    for lineno, s in read_lines(path):
        if not s:
            continue
        if not s.startswith("!"):
            sys.exit(f"{path}:{lineno}: only `!` directives belong in the setup file "
                     "(items, headings and prose go in the manifest)")
        cmd, _, rest = s.partition(" ")
        rest = rest.strip()
        if cmd == "!require":
            d, *mods = rest.split()
            reqs.append(f"From {d} Require Import {' '.join(mods)}.")
        elif cmd == "!require-all":
            d, src = rest.split()
            mods = sorted(fn[:-2] for fn in os.listdir(os.path.join(REPO, src))
                          if fn.endswith(".v") and not fn.endswith("_tests.v"))
            reqs.append(f"From {d} Require Import {' '.join(mods)}.")
        elif cmd == "!require-only":
            reqs.append(f"Require {rest}.")
        elif cmd == "!coq":
            raw_coq.append(rest)
        elif cmd == "!assumptions":
            name, _, desc = rest.partition("--")
            assumptions.append(Item("assumptions", name.strip(), desc.strip(), lineno))
        else:
            sys.exit(f"{path}:{lineno}: unknown directive {cmd}")
    return reqs, raw_coq, assumptions


ITEM_MODES = ("check", "print", "decl", "sig")


def parse_manifest(path):
    """manifest.txt: the report's sections, prose and items (no `!` directives)."""
    body, in_prose = [], False
    for lineno, s in read_lines(path):
        was_prose, in_prose = in_prose, False
        if not s:                        # a blank line ends a paragraph
            continue
        if s.startswith("!"):
            sys.exit(f"{path}:{lineno}: `!` directives belong in the setup file "
                     "(tools/interface/setup.txt), not in the manifest")
        elif s.startswith("@") and s.split()[0][1:] in REF_SOURCES:
            src = s.split()[0][1:]
            label, _, _, _, ext = REF_SOURCES[src]
            if not body or body[-1][0] != "item" or body[-1][1].mode in ("group", "sigs"):
                sys.exit(f"{path}:{lineno}: @{src} must follow a single item")
            for ref in s.split()[1:]:
                m = re.fullmatch(r"([\w./-]+\." + ext + r"):(\d+)(?:-(\d+))?", ref)
                if not m or (m.group(3) and int(m.group(3)) <= int(m.group(2))):
                    sys.exit(f"{path}:{lineno}: bad {label} reference {ref}")
                body[-1][1].refs.append(
                    (src, m.group(1), int(m.group(2)), int(m.group(3)) if m.group(3) else None))
        elif re.match(r"#{1,3} ", s):
            level, _, title = s.partition(" ")
            body.append((f"h{len(level) + 1}", title.strip()))
        elif s.startswith("#"):
            sys.exit(f"{path}:{lineno}: a heading is `# `, `## ` or `### ` "
                     "(comments are `<!-- ... -->`)")
        elif re.match(r"(=+|>)( |$)", s) or re.fullmatch(
                r"(?:(?:check|print|decl|sig|group|sigs|notation) )?[\w.'\"]+(?: -- .*)?", s):
            sys.exit(f"{path}:{lineno}: old manifest syntax? headings are `#`, prose has no "
                     f"`>`, items start with `@` (`@check NAME`, `@print NAME`, ...): {s}")
        elif not s.startswith("@"):     # prose; consecutive lines form one paragraph
            in_prose = True
            if was_prose:
                body[-1] = ("prose", body[-1][1] + " " + s)
            else:
                body.append(("prose", s))
        else:
            spec, _, desc = s.partition(" -- ")
            spec = spec.strip()[1:]
            m = re.match(r'notation\s+"(.*)"$', spec)
            if m:
                item = Item("notation", m.group(1), desc.strip(), lineno)
            else:
                parts = spec.split()
                if len(parts) >= 2 and parts[0] == "group":
                    item = Item("group", " ".join(parts[1:]), desc.strip(), lineno)
                    item.subs = [Item("check", n, "", lineno) for n in parts[1:]]
                elif len(parts) >= 2 and parts[0] == "sigs":
                    item = Item("sigs", " ".join(parts[1:]), desc.strip(), lineno)
                    item.subs = [Item("sig", n, "", lineno) for n in parts[1:]]
                elif len(parts) == 2 and parts[0] in ITEM_MODES:
                    item = Item(parts[0], parts[1], desc.strip(), lineno)
                else:
                    sys.exit(f"{path}:{lineno}: cannot parse item: {s} (an item is "
                             "`@check|@print|@decl|@sig NAME`, `@notation \"STR\"`, "
                             "`@group NAMES` or `@sigs NAMES`, then ` -- DESC`)")
            body.append(("item", item))
    return body


def parse_inputs(setup_path, manifest_path):
    """Combine the setup file and the manifest into one description of the report."""
    reqs, raw_coq, assumptions = parse_setup(setup_path)
    return reqs, raw_coq, assumptions, parse_manifest(manifest_path)


# --------------------------------------------------------------------------- Coq batch

def coq_args():
    args = []
    with open(os.path.join(REPO, "_CoqProject"), encoding="utf-8") as f:
        for line in f:
            p = line.split()
            if len(p) == 3 and p[0] in ("-Q", "-R"):
                args += p
    return args


PRINTER_FAILED = "Error: (gen_interface) Coq's printer did not finish (time/memory limit)"
STALL_SECS = 45          # max time for one query
ASSUMPTION_SECS = 600    # Print Assumptions loads opaque proofs: slow
PRELUDE_SECS = 600       # max time to load the prelude
MEM_LIMIT = 6 << 30      # address-space cap for coqtop
UNION_SECS = 1800        # the combined Print Assumptions of all checked theorems
UNION_MEM_LIMIT = 32 << 30  # it loads the opaque proofs of all of them


def _coq_batch(prelude, queries, first):
    """Run queries[first:] in one coqtop session.

    Returns (outs, stuck): outs maps the index of every query that completed to its output;
    stuck is the index of the query during which coqtop died or stalled (None if all ran).
    Some statements make Coq's pretty-printer explode (e.g. when `~~ 𝔄` gets unfolded), so
    the session is killed when a single query takes too long or too much memory.
    """
    lines = list(prelude)
    for i in range(first, len(queries)):
        lines.append(f"Locate Ltac {MARK}{i}.")
        lines.append(queries[i])
    lines.append(f"Locate Ltac {MARK}{len(queries)}.")
    with tempfile.NamedTemporaryFile("w", suffix=".v", delete=False, encoding="utf-8") as tf:
        tf.write("\n".join(lines) + "\n")
        tmp = tf.name

    def limit():
        try:  # best effort: macOS does not support RLIMIT_AS
            resource.setrlimit(resource.RLIMIT_AS, (MEM_LIMIT, MEM_LIMIT))
        except (ValueError, OSError):
            pass

    buf, last = [], {"mark": None, "time": time.time()}
    mark_re = re.compile(rf"No Ltac of basename {MARK}(\d+)")
    try:
        with open(tmp, encoding="utf-8") as stdin:
            proc = subprocess.Popen(["coqtop", "-q"] + coq_args(), stdin=stdin, cwd=REPO,
                                    preexec_fn=limit, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True, bufsize=1)

            def reader():
                for ln in proc.stdout:
                    buf.append(ln)
                    m = mark_re.search(ln)
                    if m:
                        last["mark"], last["time"] = int(m.group(1)), time.time()
            th = threading.Thread(target=reader, daemon=True)
            th.start()
            while proc.poll() is None:
                cur = last["mark"]
                budget = (PRELUDE_SECS if cur is None
                          else ASSUMPTION_SECS if cur < len(queries)
                          and queries[cur].startswith("Print Assumptions") else STALL_SECS)
                if time.time() - last["time"] > budget:
                    proc.kill()
                    break
                time.sleep(0.2)
            proc.wait()
            th.join(timeout=10)
    finally:
        os.unlink(tmp)
    text = "".join(buf).replace("Coq < ", "\n")
    text = "\n".join(l for l in text.split("\n")
                     if not l.startswith("Fetching opaque proofs")
                     and not l.startswith("[Loading ML file"))
    chunks = mark_re.split(text)
    head, raw = chunks[0], {}
    for k in range(1, len(chunks) - 1, 2):
        raw[int(chunks[k])] = chunks[k + 1].strip("\n")
    if last["mark"] is None:
        sys.exit("Coq failed while loading the prelude:\n" + head[-3000:])
    # query i is complete iff marker i+1 was printed
    outs = {i: raw[i] for i in raw if (i + 1) in raw}
    stuck = None if len(queries) in raw else last["mark"]
    return outs, stuck


def run_coq(prelude, queries):
    """Run all queries; return the output of each (one coqtop session, restarted after a
    query that makes Coq's printer explode; that query gets PRINTER_FAILED)."""
    outs, first, retried = {}, 0, set()
    while first < len(queries):
        got, stuck = _coq_batch(prelude, queries, first)
        outs.update(got)
        if stuck is None:
            break
        # The opaque proofs loaded by earlier [Print Assumptions] stay in memory, so a late
        # one can hit the memory cap: retry it once at the start of a fresh session.
        if (stuck > first and stuck not in retried
                and queries[stuck].startswith("Print Assumptions")):
            retried.add(stuck)
            first = stuck
            continue
        print(f"gen_interface: Coq could not print `{queries[stuck]}`; restarting after it",
              file=sys.stderr)
        outs[stuck] = PRINTER_FAILED
        first = stuck + 1
    return [outs.get(i, "") for i in range(len(queries))]


def union_assumptions(prelude, names):
    """The axioms used by the theorems `names` together: one `Print Assumptions` of a tuple
    of all of them, in its own coqtop session (with a larger memory cap)."""
    tup = "tt"
    for n in reversed(names):
        tup = f"(@{n}, {tup})"
    lines = list(prelude) + [f"Definition gen_interface_checked := {tup}.",
                             f"Locate Ltac {MARK}0.", "Print Assumptions gen_interface_checked.",
                             f"Locate Ltac {MARK}1."]
    with tempfile.NamedTemporaryFile("w", suffix=".v", delete=False, encoding="utf-8") as tf:
        tf.write("\n".join(lines) + "\n")
        tmp = tf.name

    def limit():
        try:  # best effort: macOS does not support RLIMIT_AS
            resource.setrlimit(resource.RLIMIT_AS, (UNION_MEM_LIMIT, UNION_MEM_LIMIT))
        except (ValueError, OSError):
            pass
    try:
        with open(tmp, encoding="utf-8") as stdin:
            p = subprocess.run(["coqtop", "-q"] + coq_args(), stdin=stdin, cwd=REPO,
                               preexec_fn=limit, capture_output=True, text=True,
                               timeout=PRELUDE_SECS + UNION_SECS)
    except subprocess.TimeoutExpired:
        sys.exit("gen_interface: the combined Print Assumptions did not finish in time")
    finally:
        os.unlink(tmp)
    text = (p.stdout + p.stderr).replace("Coq < ", "\n")
    m = re.search(rf"No Ltac of basename {MARK}0(.*)No Ltac of basename {MARK}1", text, re.S)
    if not m:
        sys.exit("gen_interface: the combined Print Assumptions failed:\n" + text[-3000:])
    out = m.group(1)
    err = coq_error(out) or coq_error(text[:m.start()].split(f"Definition")[-1])
    if err or ("Axioms:" not in out and "Closed under the global context" not in out):
        sys.exit("gen_interface: the combined Print Assumptions failed: " + (err or out[-2000:]))
    return parse_assumptions("\n".join(l for l in out.split("\n")
                                        if not l.startswith("Fetching opaque proofs")))


def coq_error(out):
    m = re.search(r"^Error:(.*(?:\n(?!\n).*)*)", out, re.M)
    return " ".join(m.group(1).split()) if m else None


# --------------------------------------------------------------------------- formatting

def clean_check(name, out):
    """`Check` output -> 'name : type', with ?x evars printed as x."""
    body, _, where = out.partition("\nwhere\n")
    evars = re.findall(r"^\?(\S+) :", where, re.M)
    lines = body.split("\n")
    if lines and not lines[0].startswith("     : "):
        lines = lines[1:]               # the (possibly shortened) name
    name = name.split(".")[-1]
    res = []
    for ln in lines:
        if ln.startswith("     : ") and not res:
            res.append(f"{name} : " + ln[7:])
        else:
            res.append("  " + ln[7:] if ln.startswith("       ") else ln)
    txt = "\n".join(res).rstrip()
    for ev in sorted(evars, key=len, reverse=True):
        txt = txt.replace("?" + ev, ev)
    return txt


def clean_print(out):
    keep = []
    for ln in out.split("\n"):
        if ln.startswith("Arguments ") or (keep and keep[-1] is None and ln.startswith("  ")):
            keep.append(None)          # drop Arguments lines and their continuations
            continue
        if ln.startswith("Expands to:") or ln.endswith(" is not universe polymorphic") \
                or ln.endswith(" is transparent") or ln.endswith(" is opaque"):
            continue
        keep.append(ln)
    return "\n".join(l for l in keep if l is not None).strip()


def clean_notation(name, out):
    sel = [l for l in out.split("\n") if l.startswith(f'Notation "{name}"')]
    return "\n".join(sel) if sel else None


@functools.lru_cache(maxsize=None)
def qualid_to_file(q):
    """lrust.typing.own.own_ty -> (src/lambda_verus/typing/own.v, own_ty)."""
    roots = {}
    with open(os.path.join(REPO, "_CoqProject"), encoding="utf-8") as f:
        for line in f:
            p = line.split()
            if len(p) == 3 and p[0] in ("-Q", "-R"):
                roots[p[2]] = p[1].rstrip("/")
    parts = q.split(".")
    for i in range(len(parts) - 1, 0, -1):
        root = ".".join(parts[:i])
        if root in roots:
            rest = parts[i:]
            for j in range(len(rest) - 1, 0, -1):
                fn = os.path.join(roots[root], *rest[:j]) + ".v"
                if os.path.exists(os.path.join(REPO, fn)):
                    return fn, rest[-1]
    return None, None


def file_module_path(q):
    """The logical name of the file that defines the qualified name q (None outside the
    project)."""
    fn, _ = qualid_to_file(q)
    if fn is None:
        return None
    parts = q.split(".")
    base = os.path.basename(fn)[:-2]
    for i in range(1, len(parts)):
        if parts[i - 1] == base and qualid_to_file(".".join(parts[:i]) + ".x")[0] == fn:
            return ".".join(parts[:i])
    return None


def find_line(fn, name, kinds):
    try:
        with open(os.path.join(REPO, fn), encoding="utf-8") as f:
            src = f.read().split("\n")
    except OSError:
        return None
    pats = []
    if "notation" in kinds:
        pats.append(re.compile(r'^\s*(?:Local |Global )?Notation\s+"' + re.escape(name) + '"'))
    else:
        n = re.escape(name)
        pats.append(re.compile(rf"^\s*{DECL_KW}\s+{n}(?![\w'])"))
        pats.append(re.compile(rf"^\s*with\s+{n}(?![\w'])"))         # mutual fixpoint
        pats.append(re.compile(rf"^\s*\|?\s*{n}\s*(?::|\||$)"))      # constructor
        pats.append(re.compile(rf"^\s*{n}\s*:"))                       # record field
        pats.append(re.compile(rf"(?<![\w']){n}(?![\w'])"))
    for p in pats:
        for i, ln in enumerate(src, 1):
            if p.search(ln):
                return i
    return None


def locate_qualid(loc_out):
    """The qualified name of the object `Locate` lists first (the one in scope)."""
    for ln in loc_out.split("\n"):
        m = re.match(r"(?:Constant|Inductive|Constructor|Notation|Projection|Class)?\s*(\S+)", ln)
        if m and "." in m.group(1):
            return m.group(1)
    return None


def locate(item, loc_out, all_files):
    if item.mode == "notation":
        for fn in all_files:
            ln = find_line(fn, item.name, ("notation",))
            if ln:
                return f"{fn}:{ln}"
        return None
    for ln in loc_out.split("\n"):
        m = re.match(r"(?:Constant|Inductive|Constructor|Notation|Projection|Class)?\s*(\S+)", ln)
        if not m or "." not in m.group(1):
            continue
        fn, base = qualid_to_file(m.group(1))
        if fn:
            line = find_line(fn, base, ())
            return f"{fn}:{line}" if line else fn
    return None


def source_statement(loc):
    """The statement of the declaration at loc ('file:line'), taken from the source."""
    fn, _, line = loc.rpartition(":")
    with open(os.path.join(REPO, fn), encoding="utf-8") as f:
        src = f.read().split("\n")
    out, i = [], int(line) - 1
    while i < len(src) and len(out) < 40:
        ln = src[i]
        if out and ln.strip().startswith("Proof"):
            break
        out.append(ln)
        if re.search(r"\.\s*(\(\*.*)?$", ln):
            break
        i += 1
    ind = min((len(l) - len(l.lstrip()) for l in out if l.strip()), default=0)
    return "\n".join(l[ind:] for l in out)


def _scan_sentence(text):
    """Scan Coq source from the start of a sentence; return (end, assign): the index just
    after the terminating '.', and the index of the first ':=' at bracket depth 0 (or None).
    Comments and strings are skipped."""
    i, n, depth, cdepth, assign = 0, len(text), 0, 0, None
    while i < n:
        c = text[i]
        if cdepth:
            if text.startswith("(*", i):
                cdepth, i = cdepth + 1, i + 2
            elif text.startswith("*)", i):
                cdepth, i = cdepth - 1, i + 2
            else:
                i += 1
            continue
        if text.startswith("(*", i):
            cdepth, i = 1, i + 2
            continue
        if c == '"':
            j = text.find('"', i + 1)
            i = n if j < 0 else j + 1
            continue
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif text.startswith(":=", i) and depth <= 0 and assign is None:
            assign = i
        elif c == "." and (i + 1 == n or text[i + 1].isspace()) and (i == 0 or text[i - 1] != "."):
            return i + 1, assign
        i += 1
    return n, assign


def _binder_groups(text):
    """The top-level binder groups of a `Context`/`Variable` sentence body."""
    groups, depth, cur = [], 0, ""
    for c in text:
        if depth == 0 and c in "([{`":
            if cur.strip():
                groups.append(cur.strip())
            cur = ""
        cur += c
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
            if depth == 0:
                groups.append(cur.strip())
                cur = ""
    return [g for g in groups if g]


def section_binders(lines, start, sentence):
    """The explicit section variables (`Context (x: T)`, `Variable`) in scope at line
    `start` that `sentence` uses, as binder groups. Instance binders (`` `{!C} ``, `[C]`)
    are left out, as in the rest of the report."""
    stack, i = [], 0
    while i < start:
        ln = lines[i]
        m = re.match(r"\s*Section\s+([\w']+)", ln)
        if m:
            stack.append([])
        elif re.match(r"\s*End\s+[\w']+\s*\.", ln) and stack:
            stack.pop()
        elif stack and re.match(r"\s*(?:Context|Variables?|Hypothes[ie]s)\b", ln):
            text = "\n".join(lines[i:i + 20])
            end, _ = _scan_sentence(text)
            body = re.sub(r"^\s*\w+", "", text[:end].rstrip().rstrip("."), count=1)
            if not body.lstrip().startswith(("(", "{", "`", "[")):
                body = "(" + body + ")"          # `Variable x : T.`
            stack[-1].extend(_binder_groups(body))
            i += text[:end].count("\n")
        i += 1
    used = set(re.findall(r"[\w']+", sentence))
    groups = [g for frame in stack for g in frame
              if g.startswith(("(", "{")) and not g.startswith("{!")]
    names = [re.split(r"[:]", g[1:-1], maxsplit=1)[0].split() for g in groups]
    keep = [False] * len(groups)
    changed = True
    while changed:              # also the variables the types of the kept ones use
        changed = False
        for k, g in enumerate(groups):
            if not keep[k] and any(n in used for n in names[k]):
                keep[k], changed = True, True
                used |= set(re.findall(r"[\w']+", g))
    return [g for k, g in enumerate(groups) if keep[k]]


def extract_sig(loc):
    """The signature of the declaration at loc ('file:line'): its header up to `:=`, with
    the explicit section variables it uses after its name, ended by '.'; a notation in
    full."""
    fn, _, line = loc.rpartition(":")
    with open(os.path.join(REPO, fn), encoding="utf-8") as f:
        lines = f.read().split("\n")
    start = int(line) - 1
    text = "\n".join(lines[start:start + 400])
    m = re.match(rf"\s*{DECL_KW}\s+([^\s(:{{]+)", text)
    if not m or m.group(0).split()[-2] == "Notation":
        return extract_source(loc)
    end, assign = _scan_sentence(text)
    sentence = text[:end]
    head = sentence[:assign] if assign is not None and assign < end else sentence.rstrip(".")
    if ":" not in head[m.end():] and "\n" not in sentence.strip():
        return extract_source(loc)       # an alias without a type (`Definition lft := …`)
    bs = section_binders(lines, start, sentence)
    if bs:
        head = head[:m.end()] + " " + " ".join(bs) + head[m.end():]
    out = head.rstrip().split("\n")
    ind = min((len(l) - len(l.lstrip()) for l in out if l.strip()), default=0)
    return "\n".join(l[ind:] for l in out).rstrip() + "."


def extract_source(loc, decl_only=False):
    """The source text of the declaration at loc ('file:line').

    Lemmas and instances: the statement, without the proof. Definitions, fixpoints,
    inductives, records, classes and notations: the whole sentence. Program Definitions (and
    any item with decl_only): the header up to ':='."""
    fn, _, line = loc.rpartition(":")
    with open(os.path.join(REPO, fn), encoding="utf-8") as f:
        lines = f.read().split("\n")
    start = int(line) - 1
    text = "\n".join(lines[start:start + 400])
    m = re.match(rf"\s*{DECL_KW}", text)
    kw = m.group(0).split()[-1] if m else ""
    if (m and kw == "Fixpoint") or re.match(r"\s*with\s", text):
        # A (mutual) fixpoint: its own body only, up to the next `with` of the block.
        end, assign = _scan_sentence(text)
        if decl_only and assign is not None and assign < end:
            out = text[:assign].rstrip().split("\n")
            out[-1] += " := …"
            ind = min((len(l) - len(l.lstrip()) for l in out if l.strip()), default=0)
            return "\n".join(l[ind:] for l in out)
        out = text[:end].split("\n")
        for k in range(1, len(out)):
            if re.match(r"\s*with\s", out[k]):
                out = out[:k]
                break
        ind = min((len(l) - len(l.lstrip()) for l in out if l.strip()), default=0)
        return "\n".join(l[ind:] for l in out).rstrip()
    if not m:
        # A record field (Locate points at the field, not at a declaration): the field
        # alone, up to its ';' (or the record's closing '}').
        stop = min((i for i in (text.find(";"), text.find("}")) if i >= 0), default=-1)
        field = text[:stop] if stop >= 0 else text.split("\n")[0]
        out = field.rstrip().split("\n")
        ind = min((len(l) - len(l.lstrip()) for l in out if l.strip()), default=0)
        return "\n".join(l[ind:] for l in out).rstrip() + ";"
    end, assign = _scan_sentence(text)
    if "Program" in (m.group(0) if m else "") or decl_only:
        if assign is not None and assign < end:
            end = assign
            text = text[:end].rstrip() + " := …"
            end = len(text)
    elif kw == "Instance" and assign is not None and assign < end:
        text = text[:assign].rstrip() + "."
        end = len(text)
    out = text[:end].split("\n")
    ind = min((len(l) - len(l.lstrip()) for l in out if l.strip()), default=0)
    return "\n".join(l[ind:] for l in out).rstrip()


def short_file(loc):
    return loc.replace("src/lambda_verus/", "") if loc else "?"


# --------------------------------------------------------------------------- stats

def git(*args):
    try:
        return subprocess.run(["git"] + list(args), cwd=REPO, capture_output=True,
                              text=True).stdout.strip()
    except OSError:
        return "?"


def project_files():
    out = []
    with open(os.path.join(REPO, "_CoqProject"), encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if s.endswith(".v") and not s.startswith("-"):
                out.append(s)
    return out


def stats(files):
    vb = [f for f in files if f.startswith("src/lambda_verus/")]
    n_lines = n_lem = n_adm = 0
    for fn in vb:
        with open(os.path.join(REPO, fn), encoding="utf-8") as f:
            txt = f.read()
        n_lines += txt.count("\n")
        n_lem += len(re.findall(r"^\s*(?:Lemma|Theorem|Corollary)\s", txt, re.M))
        n_adm += len(re.findall(r"\bAdmitted\.", txt))
    n_ex = len([f for f in vb if "/examples/" in f])
    return len(vb), n_ex, n_lines, n_lem, n_adm


def parse_assumptions(out):
    if "Closed under the global context" in out:
        return []
    axs = []
    for ln in out.split("\n"):
        m = re.match(r"^([^\s:][^:]*?) :", ln)
        if m and m.group(1) not in ("Axioms", "Section Variables"):
            axs.append(m.group(1))
    return axs


# --------------------------------------------------------------------------- links
#
# Every entry of the report (an item, a member of a `group`/`sigs` block, a notation) gets
# a stable anchor `def-NAME` (`notation-SYMBOL` for notations; `def-MODULE-NAME` when two
# entries share a short name). Statements are rendered as HTML `<pre><code>` blocks (fenced
# code does not render links), in which every identifier token naming an entry links to it;
# in prose and descriptions, the identifiers inside `code spans` do. Heuristics:
#  - tokens are maximal runs of identifier characters (Unicode letters, `_`, digits, `'`,
#    subscripts and other modifier letters), so no link is put inside a longer identifier;
#    `A.b` is one qualified token, resolved by the qualified names of the entries;
#  - string literals (notation strings) are not linked, nor are the occurrences of an entry
#    in its own statement or description;
#  - bound variables: the names bound in the statement (binder groups `(x y : T)`, the
#    binders after `forall`/`∀`/`fun`/`λ`/`exists`/`∃`/`fix`, `let x`/`let '(x, y)`, the
#    parameters of the declaration header) and the section variables in scope at the
#    declaration are never linked, anywhere in the statement (no scoping);
#  - short names with several global meanings (Coq's `Locate`): the meaning defined in the
#    statement's own file, else the only one the file can see (its `Require` closure;
#    library meanings are always visible, but shadowed by a visible VerusBelt one, as
#    VerusBelt's imports come after the libraries'; a meaning Coq shows as shadowed after all
#    the imports is dropped if it is outside VerusBelt (`src/lambda_verus`) or in an inner
#    module, like `W.expr`); a non-entry meaning is not linked; if
#    several entries remain, the name links to a disambiguation note. In prose (no file
#    context) a short name links to its entry if exactly one entry has it.
#  - notations link at their first symbol token (e.g. `◁ₗown{`), longest match first;
#  - the constructors of an inductive shown in full, and the constructor and fields of a
#    record shown in full, link to its entry (unless they have their own entry).

COQ_KEYWORDS = set("""forall fun match with end let in if then else return as fix cofix
Type Prop Set SProp exists Definition Lemma Theorem Fixpoint Inductive Record Class Instance
Notation Program Context Variable Section End Proof Qed Defined Local Global Let at
""".split())


def _id_start(c):
    return c == "_" or unicodedata.category(c).startswith("L")


def _id_part(c):
    return _id_start(c) or c == "'" or unicodedata.category(c)[0] in "NM"


def tokenize(text, symbols=()):
    """Split Coq text into (kind, string) tokens: 'id' (possibly qualified), 'str' (string
    literal), 'sym' (a notation symbol of `symbols`) and 'txt' (anything else)."""
    out, i, n = [], 0, len(text)
    while i < n:
        c = text[i]
        if c == '"':
            j = text.find('"', i + 1)
            j = n if j < 0 else j + 1
            out.append(("str", text[i:j]))
            i = j
            continue
        if _id_start(c):
            j = i + 1
            while True:
                while j < n and _id_part(text[j]):
                    j += 1
                if j + 1 < n and text[j] == "." and _id_start(text[j + 1]):
                    j += 1
                    continue
                break
            out.append(("id", text[i:j]))
            i = j
            continue
        if c.isdigit():                       # a number, with any suffix (`0x1F`, `16i`)
            j = i + 1
            while j < n and _id_part(text[j]):
                j += 1
            out.append(("txt", text[i:j]))
            i = j
            continue
        sym = next((s for s in symbols if text.startswith(s, i)
                    and not (_id_part(s[-1]) and i + len(s) < n and _id_part(text[i + len(s)]))),
                   None)
        if sym:
            out.append(("sym", sym))
            i += len(sym)
            continue
        out.append(("txt", c))
        i += 1
    return out


def _ids(s):
    return [t for k, t in tokenize(s) if k == "id" and "." not in t]


def _split_groups(text):
    """Top-level (depth 0) pieces of text: bracket groups `(...)`, `{...}`, `[...]` (with a
    leading backtick or `'`) and the text between them."""
    out, depth, cur = [], 0, ""
    for c in text:
        if depth == 0 and c in "([{":
            if cur:
                out.append(cur)
            cur = ""
        cur += c
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
            if depth == 0:
                out.append(cur)
                cur = ""
    if cur:
        out.append(cur)
    return out


def _group_binders(g):
    """The names bound by a binder group `(x y : T)`, `{x y}`, `{x : T}`, `'(x, y)` etc.;
    [] if g does not look like a binder group."""
    g = g.strip()
    if g.startswith("`"):                     # `{!C A}, `(C A): instance binders
        return []
    g = g.lstrip("'")
    if not g or g[0] not in "({" or g[1:].lstrip().startswith("!"):
        return []
    inner = g[1:-1]
    head, sep, _ = inner.partition(":")
    if sep and inner[len(head):].startswith(":="):
        return []
    if not sep and g[0] == "(":
        return []
    toks = head.replace(",", " ").split()
    if toks and all(re.fullmatch(r"!?[^\W\d][\w']*", t) for t in toks):
        return [t.lstrip("!") for t in toks]
    return []


def bound_names(stmt):
    """The names bound in a statement (see the heuristics above)."""
    stripped = re.sub(r'"[^"]*"', '""', stmt)
    bound = set()
    # binder groups anywhere: (x y : T), {x : T}
    for m in re.finditer(r"[({]\s*((?:!?[^\W\d][\w']*\s+)*!?[^\W\d][\w']*)\s*:(?!=)", stripped):
        bound |= set(_ids(m.group(1)))
    # binder lists after quantifiers
    for m in re.finditer(r"(?<![\w'])(?:forall|∀|fun|λ|exists|∃|fix)(?![\w'])", stripped):
        rest, depth, j = stripped[m.end():], 0, 0
        while j < len(rest):
            c = rest[j]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                if depth == 0:
                    break
                depth -= 1
            elif depth == 0 and (c == "," or rest.startswith("=>", j) or rest.startswith(":=", j)
                                 or c == ":"):
                break
            j += 1
        for g in _split_groups(rest[:j]):
            if g.lstrip("`'!")[:1] in "({[":
                bound |= set(_group_binders(g))
            else:
                bound |= set(_ids(g))
    # let x := / let '(x, y) := / let: x :=
    for m in re.finditer(r"(?<![\w'])let:?\s+('?\([^)]*\)|[^\W\d][\w']*)", stripped):
        bound |= set(_ids(m.group(1)))
    # parameters of the declaration header
    m = re.match(rf"\s*{DECL_KW}\s+[^\s(:{{]+", stripped)
    if m and not m.group(0).rstrip().endswith("Notation"):
        rest, depth, j = stripped[m.end():], 0, 0
        while j < len(rest):
            c = rest[j]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                depth -= 1
            elif depth == 0 and c in ":|." :
                break
            j += 1
        for g in _split_groups(rest[:j]):
            if g.lstrip("`'!")[:1] in "({[":
                bound |= set(_group_binders(g))
            else:
                bound |= set(_ids(g))
    return bound


def section_var_names(fn, line):
    """The names of the section variables in scope at line `line` of file fn."""
    try:
        with open(os.path.join(REPO, fn), encoding="utf-8") as f:
            lines = f.read().split("\n")
    except OSError:
        return set()
    stack, i = [], 0
    while i < line - 1:
        ln = lines[i]
        if re.match(r"\s*Section\s+([\w']+)", ln):
            stack.append(set())
        elif re.match(r"\s*End\s+[\w']+\s*\.", ln) and stack:
            stack.pop()
        elif stack and re.match(r"\s*(?:Context|Variables?|Hypothes[ie]s)\b", ln):
            text = "\n".join(lines[i:i + 20])
            end, _ = _scan_sentence(text)
            body = re.sub(r"^\s*\w+", "", text[:end].rstrip().rstrip("."), count=1)
            if not body.lstrip().startswith(("(", "{", "`", "[")):
                body = "(" + body + ")"
            for g in _binder_groups(body):
                stack[-1] |= set(_group_binders(g))
            i += text[:end].count("\n")
        i += 1
    return set().union(*stack) if stack else set()


def anchor_enc(s):
    """An ASCII anchor fragment for a Coq name or symbol."""
    return "".join(c if re.fullmatch(r"[A-Za-z0-9_]", c) else "-" if c == "." else
                   f"-u{ord(c):x}" for c in s)


def gh_slug(text, seen):
    """GitHub's heading anchor: lowercased, punctuation dropped, spaces to '-', with `-N`
    appended to repeated slugs."""
    s = re.sub(r"[^\w\- ]", "", text.replace("`", "").lower()).replace(" ", "-")
    base, k = s, 0
    while s in seen:
        k += 1
        s = f"{base}-{k}"
    seen.add(s)
    return s


def html_escape(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


MD_SPECIAL = set("\\`*_[]!<>&~|")


def md_inline_escape(s):
    """Escape text for raw inline HTML in Markdown: HTML and Markdown-special characters
    as numeric entities."""
    return "".join(f"&#{ord(c)};" if c in MD_SPECIAL else c for c in s)


class Entry:
    def __init__(self, name, qualid, file, item):
        self.name, self.qualid, self.file, self.item = name, qualid, file, item
        self.anchor = None


class Linker:
    def __init__(self, entries, notations, globals_, closure):
        """entries: the non-notation Entry list; notations: (symbol, Entry) pairs;
        globals_: short name -> [(qualid, file or None)] (Coq's `Locate`);
        closure: file -> the set of project files it (transitively) requires."""
        self.by_base = {}
        for e in entries:
            self.by_base.setdefault(e.name, []).append(e)
        self.by_qualid = {e.qualid: e for e in entries if e.qualid}
        self.notations = dict(notations)
        self.symbols = sorted(self.notations, key=len, reverse=True)
        self.globals, self.closure = globals_, closure
        self.ambiguous = {}          # short name -> the entries of its disambiguation note
        self.unresolved = {}         # short name -> files where it got a disambiguation note

    def _amb(self, name, ents):
        self.ambiguous[name] = ents
        return "amb-" + anchor_enc(name)

    def resolve(self, tok, ctx_file):
        """The anchor a token links to, or None."""
        if tok in COQ_KEYWORDS:
            return None
        if "." in tok:
            base = tok.split(".")[-1]
            ents = [e for e in self.by_base.get(base, [])
                    if e.qualid and ("." + e.qualid).endswith("." + tok)]
            if len(ents) == 1:
                return ents[0].anchor
            return self._amb(base, ents) if ents else None
        ents = self.by_base.get(tok)
        if not ents:
            return None
        cands = self.globals.get(tok) or [(e.qualid, e.file) for e in ents]
        if ctx_file is None:
            return ents[0].anchor if len(ents) == 1 else self._amb(tok, ents)
        if len(cands) > 1:
            same = [c for c in cands if c[1] == ctx_file]
            if same:
                cands = same
            else:
                seen = self.closure.get(ctx_file, set())
                vis = [c for c in cands if c[1] is None or c[1] in seen]
                # the project's modules are imported after the libraries: a project name
                # shadows the library ones
                vis = [c for c in vis if is_own(c[1])] or vis
                cands = vis or cands
        hit = [self.by_qualid[q] for q, _ in cands if q in self.by_qualid]
        if not hit:
            return None
        if len(cands) == 1:
            return hit[0].anchor
        self.unresolved.setdefault(tok, set()).add(ctx_file)
        return self._amb(tok, hit)

    def _links(self, text, ctx_file, self_anchors, bound):
        """(kind, string, anchor or None) for the tokens of text."""
        out = []
        for k, t in tokenize(text, self.symbols):
            a = None
            if k == "id" and t not in bound:
                a = self.resolve(t, ctx_file)
            elif k == "sym":
                a = self.notations[t].anchor
            if a in self_anchors:
                a = None
            out.append((k, t, a))
        return out

    def code_html(self, text, ctx_file, self_anchors=(), bound=frozenset()):
        """A statement as HTML (to go inside <pre><code>), with links."""
        return "".join(f'<a href="#{a}">{html_escape(t)}</a>' if a else html_escape(t)
                       for _, t, a in self._links(text, ctx_file, self_anchors, bound))

    def prose(self, text, ctx_file=None, self_anchors=()):
        """Markdown prose with the identifiers of its code spans linked."""
        def span(m):
            code = m.group(1)
            toks = self._links(code, ctx_file, self_anchors, bound_names(code))
            linked = [x for x in toks if x[2]]
            if not linked:
                return m.group(0)
            if len(toks) == 1:
                return f"[`{code}`](#{toks[0][2]})"
            return "<code>" + "".join(
                f'<a href="#{a}">{md_inline_escape(t)}</a>' if a else md_inline_escape(t)
                for _, t, a in toks) + "</code>"
        return re.sub(r"(?<!`)`([^`\n]+)`(?!`)", span, text)


def require_closure(files):
    """file -> the set of project files it requires, transitively (itself included)."""
    logical = {}
    with open(os.path.join(REPO, "_CoqProject"), encoding="utf-8") as f:
        roots = [(p[1].rstrip("/"), p[2]) for p in (l.split() for l in f)
                 if len(p) == 3 and p[0] in ("-Q", "-R")]
    for fn in files:
        for d, lg in roots:
            if fn.startswith(d + "/"):
                logical[lg + "." + fn[len(d) + 1:-2].replace("/", ".")] = fn
    deps = {}
    for fn in files:
        try:
            with open(os.path.join(REPO, fn), encoding="utf-8") as f:
                txt = re.sub(r"\(\*.*?\*\)", " ", f.read(), flags=re.S)
        except OSError:
            continue
        ds = set()
        for m in re.finditer(r"(?:From\s+(\S+)\s+)?Require\s+(?:(?:Import|Export)\s+)?"
                             r"(.*?)\.(?=\s|$)", txt, re.S):
            pre = m.group(1)
            for mod in m.group(2).split():
                full = f"{pre}.{mod}" if pre else mod
                if full in logical:
                    ds.add(logical[full])
                    continue
                for lg, f2 in logical.items():
                    if lg.endswith("." + mod) and (not pre or lg.startswith(pre + ".")):
                        ds.add(f2)
        deps[fn] = ds
    memo = {}

    def clo(fn):
        if fn in memo:
            return memo[fn]
        memo[fn] = res = {fn}
        stack = [fn]
        while stack:
            for d in deps.get(stack.pop(), ()):
                if d not in res:
                    res.add(d)
                    stack.append(d)
        return res
    return {fn: clo(fn) for fn in files}


def parse_locate_all(out):
    """The term-level objects listed by `Locate NAME`: [(qualid, shadowed)], shadowed if Coq
    says the short name does not refer to it after the imports of the report."""
    res = []
    for ln in out.split("\n"):
        m = re.match(r"\s*(?:Constant|Inductive|Constructor|Notation|Projection|Class|"
                     r"Variable|Abbreviation)\s+(\S+)", ln)
        if m:
            res.append([m.group(1), False])
        elif re.match(r"\s*(?:Ltac2?|Module|Ltac2 Notation)\b", ln):
            res.append(None)                     # not a term: its annotation is skipped
        if "shorter name to refer to it" in ln and res and res[-1]:
            res[-1][1] = True
    return [tuple(r) for r in res if r]


def short_visible(qualid, shadowed):
    """Whether a global (from `Locate`) can be meant by its short name in a project file: not
    when Coq shows it shadowed after all the imports and it is outside the project or inside
    a module of its file (`W.expr`, `N.discr`), which a file has to import explicitly."""
    if not shadowed:
        return True
    fn, _ = qualid_to_file(qualid)
    if not is_own(fn):
        return False
    return file_module_path(qualid) == qualid.rsplit(".", 1)[0]


def is_own(fn):
    """A file of VerusBelt itself (not of a library, vendored ones included)."""
    return bool(fn) and fn.startswith("src/lambda_verus/")


ACCEPTED_AXIOMS = ("functional_extensionality_dep", "Eqdep.Eq_rect_eq.eq_rect_eq",
                   "Classical_Prop.classic")


def accepted_axiom(x):
    """Whether an axiom printed by `Print Assumptions` is accepted. Coq prints the shortest
    name that is unambiguous after the imports, so `FunctionalExtensionality.f` and `f` are
    the same axiom: one name must be a suffix of the other, by whole components."""
    return any(x == a or x.endswith("." + a) or a.endswith("." + x) for a in ACCEPTED_AXIOMS)


# --------------------------------------------------------------------------- rendering
#
# main() builds one document, a list of blocks, from the manifest and Coq's output; the
# three output formats are renderers of that list, so they show the same content:
#   ("title", TEXT)                       the report title
#   ("status", SLUG, [Inline])            the Status section; rendered last, after the
#                                         "Ambiguous names" section (its first bullet gets
#                                         the format's note on links appended)
#   ("h", LEVEL, TEXT, SLUG)              heading (LEVEL 2-4), SLUG its (GitHub) anchor
#   ("ul", [Inline])                      bullet list
#   ("toc", [(LEVEL, TEXT, SLUG)])        table of contents
#   ("p", Inline)                         prose paragraph
#   ("item", dict)                        an entry: name, notation, anchor, desc, loc, error,
#                                         part (a statement: see stmt_part in main)
#   ("group", Inline, [part])             a `group`/`sigs` block
# Inline text is Markdown: code spans, `**strong**`, `*em*`/`_em_`, `[text](url)`. The
# linked formats (md-links, html) link the identifiers of code spans and statements (see
# "links" above) and end with the "Ambiguous names" section; md has no name links and no
# anchors (statements in fenced `coq` blocks), only the table of contents' heading links.

AMB_TITLE = "Ambiguous names"

# The sources that the `@minirust` and `@libspecr` references of the manifest point into:
# the MiniRust specification (https://github.com/minirust/minirust, paths relative to its
# `spec/` directory) and libspecr, its support library (https://github.com/minirust/specr,
# paths relative to `libspecr/src/`). LIBSPECR_COMMIT is the commit of the libspecr version
# that MiniRust's `tooling/Cargo.lock` pins at MINIRUST_COMMIT (0.1.41, tag v0.1.41).
MINIRUST_COMMIT = "063d784186d3252bee242217f218223205c0b568"
LIBSPECR_COMMIT = "15200eb5e676e2ee91f43bd79e674f8fc32e5348"
REF_SOURCES = {       # manifest keyword: (link label, repository, commit, directory, extension)
    "minirust": ("MiniRust", "https://github.com/minirust/minirust", MINIRUST_COMMIT,
                 "spec", "md"),
    "libspecr": ("libspecr", "https://github.com/minirust/specr", LIBSPECR_COMMIT,
                 "libspecr/src", "rs"),
}


def ref_links(refs):
    """The (text, url) pairs of an item's references, MiniRust ones first (see Item.refs)."""
    out = []
    for src, p, a, b in sorted(refs, key=lambda r: list(REF_SOURCES).index(r[0])):
        label, repo, commit, d, _ = REF_SOURCES[src]
        frag = f"#L{a}" + (f"-L{b}" if b else "")
        out.append((f"({label} link, {os.path.basename(p)})",
                    f"{repo}/blob/{commit}/{d}/{p}?plain=1{frag}"))
    return out


def check_refs(items, src, clone):
    """With a local clone at `clone` of the source `src` (at its commit), the problems of the
    references into it: missing files, lines beyond the end of the file."""
    label, _, _, d, _ = REF_SOURCES[src]
    problems = []
    for it in items:
        for s, p, a, b in it.refs:
            if s != src:
                continue
            fn = os.path.join(clone, d, p)
            if not os.path.isfile(fn):
                problems.append(f"{it.name}: {label} file {d}/{p} not found")
                continue
            with open(fn, encoding="utf-8") as f:
                n = sum(1 for _ in f)
            if max(a, b or a) > n:
                problems.append(f"{it.name}: {d}/{p}:{max(a, b or a)} is beyond its {n} lines")
    return problems


class Inline:
    def __init__(self, text, link=True, ctx=None, self_anchors=()):
        """text: Markdown; link: whether the linked formats link its code spans; ctx, self:
        the file context and the anchors not to link (see Linker.resolve)."""
        self.text, self.link, self.ctx, self.self_anchors = text, link, ctx, self_anchors


def attr_escape(s):
    return html_escape(s).replace('"', "&quot;")


INLINE_RE = re.compile(r"(?P<code>(?<!`)`(?P<c>[^`\n]+)`(?!`))"
                       r"|(?P<link>\[(?P<lt>[^\]\n]+)\]\((?P<lu>[^)\s]+)\))"
                       r"|(?P<strong>\*\*(?P<st>.+?)\*\*)"
                       r"|(?P<em>(?<![\w*])\*(?P<et>[^*\s`](?:[^*`]*[^*\s`])?)\*(?![\w*])"
                       r"|(?<![\w])_(?P<eu>[^_\s`](?:[^_`]*[^_\s`])?)_(?![\w]))")


def md_to_html_inline(text, code):
    """Markdown inline text -> HTML; code(s) renders the content of a code span."""
    out, pos = [], 0
    for m in INLINE_RE.finditer(text):
        out.append(html_escape(text[pos:m.start()]))
        if m.group("code"):
            out.append(code(m.group("c")))
        elif m.group("link"):
            out.append(f'<a href="{attr_escape(m.group("lu"))}">'
                       + md_to_html_inline(m.group("lt"), code) + "</a>")
        elif m.group("strong"):
            out.append("<strong>" + md_to_html_inline(m.group("st"), code) + "</strong>")
        else:
            out.append("<em>" + md_to_html_inline(m.group("et") or m.group("eu"), code)
                       + "</em>")
        pos = m.end()
    out.append(html_escape(text[pos:]))
    return "".join(out)


HTML_CSS = """
body { max-width: 72em; margin: 1em auto; padding: 0 1em; font-family: sans-serif;
       line-height: 1.45; color: #1f2328; }
code, pre { font-family: ui-monospace, "DejaVu Sans Mono", Menlo, Consolas, monospace;
            font-size: 0.9em; }
code { background: #f3f4f6; padding: 0 0.2em; border-radius: 3px; }
pre { background: #f6f8fa; padding: 0.6em 0.8em; overflow-x: auto; border-radius: 4px;
      margin: 0.3em 0 1em; }
pre code { background: none; padding: 0; font-size: 1em; }
a { color: #00008b; text-decoration: none; }
a:hover { text-decoration: none; }
pre a { color: #00008b; text-decoration: none; }
blockquote { margin: 0.5em 0; padding: 0 1em; border-left: 0.25em solid #d0d7de;
             color: #57606a; }
.item { margin: 0.8em 0 0; }
.loc { color: #6e7781; font-size: 0.8em; }
nav ul { margin: 0.1em 0; }
:target { background: #fff8c5; }
""".strip()


def _toc_md(toc, extra):
    return "\n".join("  " * (lv - 2) + f"- [{t}](#{slug})" for lv, t, slug in toc + extra)


def _toc_html(toc, conv):
    """Nested lists; a heading deeper than its parent's level + 1 is nested one level."""
    root = []
    stack = [(1, root)]                      # (level, children list)
    for lv, t, slug in toc:
        while len(stack) > 1 and stack[-1][0] >= lv:
            stack.pop()
        node = (t, slug, [])
        stack[-1][1].append(node)
        stack.append((lv, node[2]))

    def ul(nodes):
        return "<ul>\n" + "\n".join(
            f'<li><a href="#{attr_escape(slug)}">{conv(t)}</a>'
            + ("\n" + ul(kids) if kids else "") + "</li>" for t, slug, kids in nodes) + "\n</ul>"
    return "<nav>\n" + ul(root) + "\n</nav>"


def render(doc, fmt, lk, globals_, amb_slug):
    """Render the document `doc` (see above) as fmt: "md", "md-links" or "html"."""
    linked, html = fmt != "md", fmt == "html"
    lk.ambiguous, lk.unresolved = {}, {}

    def inline(x):
        if not html:
            return lk.prose(x.text, x.ctx, x.self_anchors) if linked and x.link else x.text
        if x.link:
            def code(c):
                return ("<code>" + lk.code_html(c, x.ctx, x.self_anchors, bound_names(c))
                        + "</code>")
        else:
            def code(c):
                return "<code>" + html_escape(c) + "</code>"
        return md_to_html_inline(x.text, code)

    def plain_inline(t):                  # headings, TOC: code spans not linked
        return md_to_html_inline(t, lambda c: "<code>" + html_escape(c) + "</code>")

    def code_block(parts):
        if not linked:
            body = "\n".join(t for _, t, _, _, _ in parts)
            fence = "```"
            while fence in body:
                fence += "`"
            return f"{fence}coq\n{body}\n{fence}\n"
        txt = "".join((f'<a id="{a}"></a>' if a else "") + lk.code_html(t, f, sa, bd) + "\n"
                      for a, t, f, sa, bd in parts)
        return "<pre><code>" + txt.rstrip("\n") + "</code></pre>" + ("" if html else "\n")

    intro_end = (" Names in statements and code spans link to their entries in this report."
                 if linked else
                 " This version has no links; `design_docs/interface.html` is the same report "
                 "with the names linked to their entries.")
    out, toc_at, toc, status = [], None, None, None
    for blk in doc:
        k = blk[0]
        if k == "title":
            out.append(f"<h1>{html_escape(blk[1])}</h1>" if html else f"# {blk[1]}\n")
        elif k == "status":
            status = blk
        elif k == "h":
            _, lv, t, slug = blk
            out.append(f'<h{lv} id="{attr_escape(slug)}">{plain_inline(t)}</h{lv}>' if html
                       else "#" * lv + f" {t}\n")
        elif k == "ul":
            if html:
                out.append("<ul>\n" + "\n".join(f"<li>{inline(x)}</li>" for x in blk[1])
                           + "\n</ul>")
            else:
                out.append("\n".join(f"- {inline(x)}" for x in blk[1]) + "\n")
        elif k == "toc":
            toc_at, toc = len(out), blk[1]
            out.append(None)
        elif k == "p":
            out.append(f"<p>{inline(blk[1])}</p>" if html else inline(blk[1]) + "\n")
        elif k == "group":
            d = inline(blk[1])
            out.append(f'<p class="item"><strong>{d}</strong></p>' if html else f"**{d}**")
            out.append(code_block(blk[2]))
        else:
            x = blk[1]
            nm = x["name"]
            if html:
                title = (f'notation <code>"{html_escape(nm)}"</code>' if x["notation"]
                         else f"<code>{html_escape(nm)}</code>")
                desc = f" — {inline(x['desc'])}" if x["desc"] else ""
                loc = f' <span class="loc">{html_escape(x["loc"])}</span>' if x["loc"] else ""
                ida = f' id="{attr_escape(x["anchor"])}"' if x["anchor"] else ""
                mr = "".join(f' <a href="{attr_escape(u)}">{html_escape(t)}</a>'
                             for t, u in x["refs"])
                out.append(f'<p class="item"{ida}><strong>{title}</strong>{desc}{loc}{mr}</p>')
                if x["error"]:
                    out.append(f"<blockquote><p><strong>missing:</strong> "
                               f"{html_escape(x['error'])}</p></blockquote>")
                else:
                    out.append(code_block([x["part"]]))
                continue
            title = f'notation `"{nm}"`' if x["notation"] else f"`{nm}`"
            desc = f" — {inline(x['desc'])}" if x["desc"] else ""
            if linked:
                loc = f" <sub>{x['loc']}</sub>" if x["loc"] else ""
                anchor = f'<a id="{x["anchor"]}"></a>' if x["anchor"] else ""
            else:
                loc = f" *({x['loc']})*" if x["loc"] else ""
                anchor = ""
            mr = "".join(f" [{t}]({u})" for t, u in x["refs"])
            out.append(f"{anchor}**{title}**{desc}{loc}{mr}")
            if x["error"]:
                out.append(f"\n> **missing:** {x['error']}\n")
            else:
                out.append(code_block([x["part"]]))

    extra = []
    if linked and lk.ambiguous:
        label = lambda e: ".".join(e.qualid.split(".")[-2:]) if e.qualid else e.name
        rows = []
        for name in sorted(lk.ambiguous):
            ents = lk.ambiguous[name]
            more = (" (or a name not in this report)" if len(globals_.get(name, ())) > len(ents)
                    else "")
            aid = "amb-" + anchor_enc(name)
            if html:
                rows.append(f'<li id="{aid}"><code>{html_escape(name)}</code>: '
                            + ", ".join(f'<a href="#{e.anchor}"><code>{html_escape(label(e))}'
                                        "</code></a>" for e in ents) + html_escape(more)
                            + "</li>")
            else:
                rows.append(f'- <a id="{aid}"></a>`{name}`: '
                            + ", ".join(f"[`{label(e)}`](#{e.anchor})" for e in ents) + more)
        note = ("Short names that have several meanings where they are used; each link goes to "
                "this list.")
        if html:
            out.append(f'<h2 id="{amb_slug}">{AMB_TITLE}</h2>\n<p>{note}</p>\n<ul>\n'
                       + "\n".join(rows) + "\n</ul>")
        else:
            out.append(f"## {AMB_TITLE}\n")
            out.append(note + "\n")
            out.append("\n".join(rows) + "\n")
        extra = [(2, AMB_TITLE, amb_slug)]
    if status is not None:
        _, slug, xs = status
        xs = [Inline(xs[0].text + intro_end, xs[0].link, xs[0].ctx, xs[0].self_anchors)] + xs[1:]
        if html:
            out.append(f'<h2 id="{attr_escape(slug)}">Status</h2>\n<ul>\n'
                       + "\n".join(f"<li>{inline(x)}</li>" for x in xs) + "\n</ul>")
        else:
            out.append("## Status\n")
            out.append("\n".join(f"- {inline(x)}" for x in xs) + "\n")
        extra = extra + [(2, "Status", slug)]
    if toc_at is not None:
        out[toc_at] = (_toc_html(toc + extra, plain_inline) if html
                       else _toc_md(toc, extra) + "\n")
    if not html:
        return "\n".join(out).rstrip() + "\n"
    return ('<!DOCTYPE html>\n<html lang="en">\n<head>\n<meta charset="utf-8">\n'
            '<meta name="viewport" content="width=device-width, initial-scale=1">\n'
            "<title>VerusBelt: public interface</title>\n<style>\n" + HTML_CSS
            + "\n</style>\n</head>\n<body>\n" + "\n".join(out) + "\n</body>\n</html>\n")


# --------------------------------------------------------------------------- main

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("-m", "--manifest", default=os.path.join(REPO, "tools/interface/manifest.txt"),
                    help="the report's sections and items (default: tools/interface/manifest.txt)")
    ap.add_argument("--setup", default=os.path.join(REPO, "tools/interface/setup.txt"),
                    help="the `!require*`, `!coq` and `!assumptions` directives (default: "
                         "tools/interface/setup.txt)")
    ap.add_argument("-o", "--md", metavar="FILE",
                    default=os.path.join(REPO, "design_docs/interface.md"),
                    help="Markdown without links (default: design_docs/interface.md)")
    ap.add_argument("--no-md", dest="md", action="store_const", const=None,
                    help="do not write the Markdown without links")
    ap.add_argument("--html", metavar="FILE",
                    default=os.path.join(REPO, "design_docs/interface.html"),
                    help="standalone HTML with links (default: design_docs/interface.html)")
    ap.add_argument("--no-html", dest="html", action="store_const", const=None,
                    help="do not write the HTML")
    ap.add_argument("--md-links", metavar="FILE", nargs="?", default=None,
                    const=os.path.join(REPO, "design_docs/interface-links.md"),
                    help="also write Markdown with links (default FILE: "
                         "design_docs/interface-links.md)")
    ap.add_argument("--axioms", action="store_true",
                    help="run the axiom checks (`!assumptions`; `Print Assumptions`, slow): fail "
                         "on an axiom outside ACCEPTED_AXIOMS, else add the axiom status")
    ap.add_argument("--minirust-src", metavar="DIR", default=os.environ.get("MINIRUST_SRC"),
                    help="a local clone of MiniRust (at MINIRUST_COMMIT): check that the "
                         "files and lines of the `@minirust` references exist (also "
                         "MINIRUST_SRC)")
    ap.add_argument("--libspecr-src", metavar="DIR", default=os.environ.get("LIBSPECR_SRC"),
                    help="a local clone of specr (at LIBSPECR_COMMIT): the same for the "
                         "`@libspecr` references (also LIBSPECR_SRC)")
    ap.add_argument("--debug", action="store_true", help="dump the raw Coq output per query")
    ap.add_argument("--coq", action="store_true",
                    help="print statements with Coq's printer (default: source text; "
                         "also INTERFACE_MODE=coq)")
    a = ap.parse_args()
    if not (a.md or a.html or a.md_links):
        ap.error("no output selected")

    reqs, raw_coq, assumptions, body = parse_inputs(a.setup, a.manifest)
    if not a.axioms:
        assumptions = []              # the axiom checks are off by default (--axioms)
    items = [x for k, x in body if k == "item"]
    prelude = reqs + ["Set Printing Width 100."] + raw_coq

    use_coq = a.coq or os.environ.get("INTERFACE_MODE", "source") == "coq"
    leaves = [s for it in items for s in (it.subs or [it])]
    queries = []
    for it in leaves:
        if it.mode == "notation":
            sym = next((t for t in it.name.split() if re.search(r"[^\w']", t)), it.name)
            queries += [f'Locate "{sym}".', "Check tt."]
        else:
            cmd = ("Check tt." if not use_coq
                   else f"{'Print' if it.mode == 'print' else 'Check'} {it.name}.")
            queries += [f"Locate {it.name}.", cmd]
    for it in assumptions:
        queries += [f"Locate {it.name}.", "Check tt."]
    bases = sorted({it.name.split(".")[-1] for it in leaves if it.mode != "notation"})
    nbase0 = len(queries)
    queries += [f"Locate {b}." for b in bases]
    print(f"gen_interface: querying Coq for {len(items)} items and "
          f"{len(assumptions)} assumption checks ...", file=sys.stderr)
    outs = run_coq(prelude, queries)
    if a.debug:
        for q, o in zip(queries, outs):
            print(f"=== {q}\n{o}", file=sys.stderr)

    files = project_files()
    problems, notes = [], []
    for src, clone in (("minirust", a.minirust_src), ("libspecr", a.libspecr_src)):
        if clone:
            problems += check_refs(items, src, clone)
    for k, it in enumerate(leaves + assumptions):
        loc_out, out = outs[2 * k], outs[2 * k + 1]
        it.qualid = locate_qualid(loc_out) if it.mode != "notation" else None
        if it.mode == "notation":
            out = loc_out
        if out == PRINTER_FAILED and it.mode == "check":
            it.loc = locate(it, loc_out, files)
            if it.loc and ":" in it.loc:
                it.out = ("(* source text: Coq's printer could not print this statement *)\n"
                          + source_statement(it.loc))
                notes.append(f"manifest line {it.lineno}: {it.name}: shown from source "
                                "(Coq's printer did not finish)")
                continue
        err = coq_error(out)
        if err or "No object of basename" in loc_out or "No object of suffix" in loc_out:
            it.error = err or "not found"
            problems.append(f"manifest line {it.lineno}: {it.name}: {it.error}")
            continue
        it.loc = locate(it, loc_out, files)
        if not use_coq and it.mode != "assumptions":
            if not it.loc or ":" not in it.loc:
                it.error = "source location not found"
                problems.append(f"manifest line {it.lineno}: {it.name}: {it.error}")
            else:
                it.out = (extract_sig(it.loc) if it.mode == "sig" else
                          extract_source(it.loc, decl_only=(it.mode == "decl")))
                if it.mode == "check":
                    it.out, why = format_rule(it.out)
                    if why:
                        notes.append(f"manifest line {it.lineno}: {it.name}: rule layout: {why}")
            continue
        if it.mode in ("check", "decl", "sig"):
            it.out = clean_check(it.name, out)
        elif it.mode == "print":
            it.out = clean_print(out)
        elif it.mode == "notation":
            it.out = clean_notation(it.name, out)
            if not it.out:
                it.error = "notation not found"
                problems.append(f"manifest line {it.lineno}: \"{it.name}\": notation not found")
        else:
            it.out = out

    # ---- axioms: the checked theorems together may only use the accepted axioms
    union_axioms = []
    checked = [it for it in assumptions if not it.error]
    if checked:
        union_axioms = union_assumptions(prelude, [it.name for it in checked])
        extra = [x for x in union_axioms if not accepted_axiom(x)]
        if extra:
            print("gen_interface: the checked theorems use " + ", ".join(extra)
                  + "; checking them one by one ...", file=sys.stderr)
            outs1 = run_coq(prelude, [f"Print Assumptions {it.name}." for it in checked])
            bad_axioms = []
            for it, out in zip(checked, outs1):
                ex1 = [x for x in parse_assumptions(out) if not accepted_axiom(x)]
                if ex1:
                    bad_axioms.append(f"setup.txt line {it.lineno}: {it.name} uses "
                                      + ", ".join(ex1))
            for p in bad_axioms or [", ".join(extra)]:
                print("gen_interface: ERROR axiom outside the accepted set "
                      f"({', '.join(ACCEPTED_AXIOMS)}): {p}", file=sys.stderr)
            sys.exit(f"gen_interface: {len(bad_axioms) or 1} checked theorem(s) use a "
                     "non-accepted axiom; the report was not written")

    # ---- entries and their anchors
    file_of = lambda it: it.loc.rpartition(":")[0] if it.loc and ":" in it.loc else it.loc
    entries, notations = [], []
    for it in leaves:
        if it.error:
            continue
        e = Entry(it.name.split(".")[-1], it.qualid, file_of(it), it)
        it.entry = e
        if it.mode == "notation":
            sym = next((t for t in it.name.split() if re.search(r"[^\w']", t)), it.name)
            e.anchor = ("notation-" + anchor_enc(sym)).replace("--", "-", 1)
            notations.append((sym, e))
        else:
            entries.append(e)
    count = {}
    for e in entries:
        count[e.name] = count.get(e.name, 0) + 1
    used = set()
    for e in entries:
        if count[e.name] > 1 and e.qualid:
            anc = "def-" + anchor_enc(".".join(e.qualid.split(".")[-2:]))
        else:
            anc = "def-" + anchor_enc(e.name)
        k, base = 1, anc
        while anc in used:
            k += 1
            anc = f"{base}-{k}"
        used.add(anc)
        e.anchor = anc
    # the constructors of the inductives shown in full, and the constructor and fields of
    # the records (`Record R := C { f1 : T1; f2 : T2 }`), link to their entry
    have = {e.name for e in entries}
    for e in list(entries):
        txt = e.item.out or ""
        kind = re.match(r"\s*(Inductive|Variant|Record|Structure)\s", txt)
        if e.item.mode == "sig" or not kind:
            continue
        cbody = re.sub(r"\(\*.*?\*\)", " ", txt, flags=re.S).partition(":=")[2]
        first = re.match(r"\s*([^\W\d][\w']*)", cbody)
        if kind.group(1) in ("Record", "Structure"):
            fields = [re.match(r"\s*([^\W\d][\w']*)", f)
                      for f in cbody.partition("{")[2].rpartition("}")[0].split(";")]
            cs = [m.group(1) for m in [first] + fields if m]
        else:
            cs = (([first.group(1)] if first else [])
                  + re.findall(r"\|\s*([^\W\d][\w']*)", cbody))
        for c in cs:
            if c not in have and e.qualid:
                have.add(c)
                ce = Entry(c, e.qualid.rsplit(".", 1)[0] + "." + c, e.file, e.item)
                ce.anchor = e.anchor
                entries.append(ce)
    globals_ = {}
    for b, out in zip(bases, outs[nbase0:]):
        globals_[b] = [(q, qualid_to_file(q)[0]) for q, sh in parse_locate_all(out)
                       if short_visible(q, sh)]
    lk = Linker(entries, notations, globals_, require_closure(files))

    def stmt_part(it, with_loc=False, member=False):
        """A statement of a code block: (anchor or None, text, ctx file, self anchors,
        bound names)."""
        e = getattr(it, "entry", None)
        f = e.file if e else None
        text = it.out if not it.error else f"(* {it.name}: {it.error} *)"
        bound = set()
        if not it.error:
            bound = bound_names(text)
            if it.loc and ":" in it.loc and it.mode != "notation":
                bound |= section_var_names(f, int(it.loc.rpartition(":")[2]))
        if with_loc and it.loc:
            text = f"(* {short_file(it.loc)} *)\n" + text
        return (e.anchor if e and member else None, text, f, {e.anchor} if e else set(),
                bound)

    # ---- the document (shared by all output formats; see "rendering" above)
    nfiles, nex, nlines, nlem, nadm = stats(files)
    head = git("log", "-1", "--format=%h %s (%cd)", "--date=short")
    branch = git("rev-parse", "--abbrev-ref", "HEAD")
    doc = [("title", "VerusBelt: public interface")]
    intro = (Inline(
               "Generated by `tools/interface/gen_interface.py` from "
               "`tools/interface/setup.txt` and `tools/interface/manifest.txt`; regenerate with `make interface` after a full "
               "build. Do not edit by hand. "
               + ("Statements are printed by Coq from the built `.vo` files (`--coq`); section "
                  "variables and implicit arguments (`Σ`, `typeG`, `𝔄`, …) appear as free "
                  "variables." if use_coq else
                  "Statements and definitions are quoted from the sources (lemmas without "
                  "their proofs; type definitions by their header only), so the `Context` of "
                  "the enclosing section (`Σ`, `typeG Σ`, …) is not shown; locations come from "
                  "Coq's `Locate`"
                  + (", the axioms from `Print Assumptions`." if assumptions else "."))
               + " Locations are relative to `src/lambda_verus/`."))
    status = [f"Generated: {datetime.date.today().isoformat()}; branch `{branch}`, "
              f"HEAD `{head}`.",
              f"VerusBelt sources (`src/lambda_verus`): {nfiles} files ({nex} examples), "
              f"{nlines} lines, {nlem} lemmas/theorems, {nadm} `Admitted`.",
              f"This report: {len(items)} items in "
              f"{sum(1 for k, _ in body if k == 'h2')} sections."]
    if assumptions:
        nchk = sum(1 for it in assumptions if not it.error)
        ax = [f"`{x}`" for x in union_axioms]
        status.append(f"Axioms (`Print Assumptions` of the {nchk} checked theorems together): "
                      + (", ".join(ax[:-1]) + " and " + ax[-1] if len(ax) > 1
                         else ax[0] if ax else "none (closed)") + ".")
    seen = {"verusbelt-public-interface", "status", "contents"}
    doc.append(("h", 2, "Contents", "contents"))
    toc = [(int(k[1]), x, gh_slug(x, seen)) for k, x in body if k in ("h2", "h3", "h4")]
    doc.append(("toc", toc))
    slugs = iter(t[2] for t in toc)
    for k, x in body:
        if k in ("h2", "h3", "h4"):
            doc.append(("h", int(k[1]), x, next(slugs)))
        elif k == "prose":
            doc.append(("p", Inline(x)))
        elif x.mode in ("group", "sigs"):
            doc.append(("group", Inline(x.desc),
                        [stmt_part(s, with_loc=(x.mode == "sigs"), member=True)
                         for s in x.subs]))
        else:
            it = x
            e = getattr(it, "entry", None)
            doc.append(("item", {
                "name": it.name.split(".")[-1], "notation": it.mode == "notation",
                "anchor": e.anchor if e else None,
                "desc": Inline(it.desc, ctx=e.file if e else None,
                               self_anchors={e.anchor} if e else ()) if it.desc else None,
                "loc": short_file(it.loc) if it.loc else None,
                "error": it.error,
                "refs": ref_links(it.refs),
                "part": None if it.error else stmt_part(it)}))
    doc.append(("status", "status", [intro] + [Inline(x, link=False) for x in status]))
    amb_slug = gh_slug(AMB_TITLE, seen)

    outputs = [(path, fmt) for path, fmt in ((a.md, "md"), (a.md_links, "md-links"),
                                             (a.html, "html")) if path]
    for path, fmt in outputs:
        text = render(doc, fmt, lk, globals_, amb_slug)
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)
        print(f"gen_interface: wrote {os.path.relpath(path, REPO)} ({fmt}, {len(items)} items)",
              file=sys.stderr)
    for name, fs in sorted(lk.unresolved.items()):
        notes.append(f"`{name}` links to its disambiguation note in "
                     + ", ".join(sorted(short_file(f) for f in fs if f)))
    for p in notes:
        print("gen_interface: note: " + p, file=sys.stderr)
    for p in problems:
        print("gen_interface: WARNING " + p, file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
