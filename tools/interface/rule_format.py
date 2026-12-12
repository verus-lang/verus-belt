"""Layout of the rule statements of the interface report (used by gen_interface.py).

format_rule(text) takes the source text of a `Lemma`/`Theorem`/... statement (without its
proof, ended by '.') and lays it out as

    Lemma NAME BINDERS                      the header, with the source's line breaks;
        BINDERS :                           continuation lines indented by 4
      PREMISE1 →                            each top-level premise of the `→`/`-∗`
      PREMISE2 -∗                           chain on its own line, indented by 2
      typed_instr E L I                     the conclusion; for the judgments of
        ARG                                 JUDGMENTS, the head with its leading
        ARG                                 arguments, then each remaining argument on
        ARG                                 its own line, indented by 4
        ARG.

A premise, conclusion or argument that does not fit in WIDTH characters keeps the source's
own line breaks if it has some (continuation lines at least 2 deeper); otherwise, and for
lines still too long, it is wrapped at a space of the shallowest bracket depth (preferably
after a comma or before `∧ ∨ → ∗ -∗ ↔ ∘`), with continuation lines 2 deeper. A leading
`∀ x,` or `let x := … in` of the body (or of what follows a premise) gets its own line, and
the premises after it are split too; a leading `⊢` is put before the next line, and the
lines after it are indented 2 deeper.

The text is scanned with balanced brackets (`( ) [ ] { } ⌜ ⌝ ⎡ ⎤ ⟦ ⟧ ⌊ ⌋`, `match … end`),
and nothing inside a bracket is ever split; string literals are atoms. At bracket depth 0,
a binder or prefix notation whose body extends to the end (`λ fun ∀ forall ∃ exists let
if`, `[∗ …]` big operators, `|==>`, `|={…}=>`) ends the premise chain: the rest is the
conclusion. So does `⊢` or `⊣⊢` after other text: `→` and `-∗` take their left operand at
level 98, so a level-99 operator cannot occur in a premise.

format_rule returns (text, None) for a statement it laid out (or that needs no layout: no
premise and no judgment conclusion); (the original text, reason) when it cannot parse the
statement confidently (comments, unbalanced brackets, no header colon); and (laid-out text,
reason) when the conclusion is a judgment with an unexpected number of arguments (it is then
not split into arguments).
"""

import re
import unicodedata

WIDTH = 100

# Judgment -> (arity, number of leading arguments kept on the head's line).
JUDGMENTS = {
    "typed_instr": (7, 3),        # E L I | T e T' tr
    "typed_body": (7, 4),         # E L I C | T e tr
    "typed_ctx_instr": (9, 3),    # E L I | T e L' I' T' tr
    "typed_inv_instr": (8, 3),    # E L I | T e I' T' tr  (a notation)
    "tctx_incl": (5, 2),          # E L | T T' tr
    "tctx_extract_elt": (6, 2),   # E L | t T T' tr
    "tctx_extract_ctx": (6, 2),   # E L | T T1 T2 tr
    "unblock_tctx": (6, 3),       # E L κ | T T' f
}

OPEN = "([{⌜⎡⟦⌊"
CLOSE = ")]}⌝⎤⟧⌋"
ARROWS = ("→", "->", "-∗")
STOP_IDS = ("fun", "forall", "exists", "let", "if")
STATEMENT_KW = re.compile(
    r"(?:(?:Local|Global|Program|#\[[^\]]*\])\s+)*"
    r"(?:Lemma|Theorem|Corollary|Proposition|Fact|Remark|Instance)\b")


def _id_start(c):
    return c == "_" or unicodedata.category(c).startswith("L")


def _id_part(c):
    return _id_start(c) or c == "'" or unicodedata.category(c)[0] in "NM"


def _sym_char(c):
    return not (c.isspace() or _id_part(c) or c in OPEN or c in CLOSE)


class ParseError(Exception):
    pass


def tokens(s, strict=True):
    """(kind, start, end, depth) for every token of s: 'open', 'close', 'ws', 'id', 'num',
    'str', 'sym' (a maximal run of symbol characters). The depth of a bracket is the depth
    outside it. Raises ParseError on comments and, if strict, on unbalanced brackets."""
    out, i, n, stack = [], 0, len(s), []
    while i < n:
        c = s[i]
        if s.startswith("(*", i):
            raise ParseError("comment in the statement")
        if c == '"':
            j = s.find('"', i + 1)
            if j < 0:
                raise ParseError("unterminated string")
            out.append(("str", i, j + 1, len(stack)))
            i = j + 1
            continue
        if c in OPEN:
            out.append(("open", i, i + 1, len(stack)))
            stack.append(c)
            i += 1
            continue
        if c in CLOSE:
            if not stack or stack[-1] not in OPEN or OPEN.index(stack[-1]) != CLOSE.index(c):
                if strict:
                    raise ParseError("unbalanced brackets")
            else:
                stack.pop()
            out.append(("close", i, i + 1, len(stack)))
            i += 1
            continue
        j = i + 1
        if c.isspace():
            kind = "ws"
            while j < n and s[j].isspace():
                j += 1
        elif _id_start(c):
            kind = "id"
            while j < n and (_id_part(s[j]) or (s[j] == "." and j + 1 < n
                                                 and _id_start(s[j + 1]))):
                j += 1
        elif _id_part(c):
            kind = "num"
            while j < n and _id_part(s[j]):
                j += 1
        else:
            kind = "sym"
            while j < n and _sym_char(s[j]) and not s.startswith("(*", j):
                j += 1
        if kind == "id" and s[i:j] == "match":          # match … end is a bracket
            out.append(("open", i, j, len(stack)))
            stack.append("match")
        elif kind == "id" and s[i:j] == "end":
            if stack and stack[-1] == "match":
                stack.pop()
            elif strict:
                raise ParseError("unbalanced match … end")
            out.append(("close", i, j, len(stack)))
        else:
            out.append((kind, i, j, len(stack)))
        i = j
    if stack and strict:
        raise ParseError("unbalanced brackets")
    return out


def normalize(s):
    """s on one line: every whitespace run is one space."""
    s = re.sub(r"\s*\n\s*(?=[)\]}])", "", s)
    return re.sub(r"\s+", " ", s).strip()


def wrap(s, indent, cont=None, width=WIDTH):
    """The one-line text s at `indent` spaces, broken into lines of at most `width`
    characters where possible: each break is at a space of the shallowest bracket depth
    that keeps the line within the width (the furthest such space); continuation lines are
    indented by `cont` (default: 2 deeper)."""
    cont = indent + 2 if cont is None else cont
    toks = tokens(s, strict=False)
    spaces = [(t[1], t[3]) for t in toks if t[0] == "ws"]
    lines, p, ind = [], 0, indent
    while True:
        avail = width - ind
        if len(s) - p <= avail:
            lines.append(" " * ind + s[p:])
            return "\n".join(lines)
        window = [(q, d) for q, d in spaces if p < q <= p + avail]
        if window:
            dmin = min(d for _, d in window)
            best = [q for q, d in window if d == dmin]
            nice = [q for q in best if _nice_break(s, q) and q - p >= avail // 2]
            q = max(nice or best)
        else:
            later = [q for q, _ in spaces if q > p]
            if not later:
                lines.append(" " * ind + s[p:])
                return "\n".join(lines)
            q = later[0]
        lines.append(" " * ind + s[p:q])
        p, ind = q + 1, cont


INFIX_BREAK = ("∧", "∨", "→", "->", "∗", "-∗", "↔", "∘")


def _nice_break(s, q):
    """Whether the space at q is a good place for a line break: after a comma, or before
    a logical or composition operator."""
    return s[q - 1] == "," or s[q + 1:].split(" ", 1)[0] in INFIX_BREAK


def layout(raw, indent):
    """The source text raw (a premise, a conclusion or an argument) at `indent`: on one
    line if it fits; otherwise with the source's own line breaks if it has some (each
    continuation line keeps its source indentation, at least indent + 2); otherwise
    wrapped. Lines still too long are wrapped."""
    one = normalize(raw)
    lines = [ln for ln in raw.strip().split("\n") if ln.strip()]
    if indent + len(one) <= WIDTH or len(lines) == 1:
        return wrap(one, indent)
    out = [wrap(normalize(lines[0]), indent)]
    for ln in lines[1:]:
        k = max(len(ln) - len(ln.lstrip()), indent + 2)
        out.append(wrap(normalize(ln), k))
    return "\n".join(out)


def _split_body(body):
    """The body (after the header colon, without the final '.') as a list of
    ('forall', text) for a leading `∀ x,` (a line of its own), ('turnstile', '⊢') for a
    leading `⊢` (a prefix of the next line; the lines after it are indented 2 deeper),
    ('premise', text, arrow), and finally ('concl', text)."""
    out = []
    while True:
        body = body.strip()
        toks = tokens(body)
        top = [t for t in toks if t[3] == 0 and t[0] not in ("ws", "close")]
        first = body[top[0][1]:top[0][2]] if top else ""
        if first.startswith("∀") or first == "forall":
            comma = next((t for t in top[1:] if t[0] == "sym"
                          and body[t[1]:t[2]] == ","), None)
            if comma is None:
                raise ParseError("∀ without a comma")
            out.append(("forall", body[:comma[2]]))
            body = body[comma[2]:]
            continue
        if first == "let":
            nest, stop = 0, None
            for t in top:
                txt = body[t[1]:t[2]]
                nest += (txt == "let") - (txt == "in")
                if t[0] == "id" and txt == "in" and nest == 0:
                    stop = t
                    break
            if stop is None:
                raise ParseError("let without in")
            out.append(("forall", body[:stop[2]]))
            body = body[stop[2]:]
            continue
        if first == "⊢":
            out.append(("turnstile", "⊢"))
            body = body[top[0][2]:]
            continue
        cut = None
        for t in top:
            txt = body[t[1]:t[2]]
            if (txt.startswith(("λ", "∀", "∃")) or txt in STOP_IDS
                    or txt.startswith("|=") or txt in ("⊢", "⊣⊢")):
                break
            if t[0] == "open" and txt == "[" and body[t[2]:t[2] + 1] in ("∗", "^"):
                break
            if t[0] == "sym" and txt in ARROWS:
                cut = t
                break
        if cut is None:
            out.append(("concl", body))
            return out
        out.append(("premise", body[:cut[1]].rstrip(), body[cut[1]:cut[2]]))
        body = body[cut[2]:]


def _conclusion(concl):
    """The conclusion as (head, args): for a judgment of JUDGMENTS, the head with its
    leading arguments and the list of the other arguments; otherwise (concl, None). Also
    returns a note when a judgment has an unexpected number of arguments."""
    toks = tokens(concl)
    cuts = [t[1] for t in toks if t[0] == "ws" and t[3] == 0]
    bounds = [0] + cuts + [len(concl)]
    chunks = [concl[a:b].strip() for a, b in zip(bounds, bounds[1:])]
    if chunks[0] in JUDGMENTS:
        arity, lead = JUDGMENTS[chunks[0]]
        if len(chunks) == arity + 1:
            return normalize(" ".join(chunks[:lead + 1])), chunks[lead + 1:], None
        return concl, None, (f"conclusion `{chunks[0]}` with {len(chunks) - 1} arguments "
                             f"(expected {arity}): not split")
    return concl, None, None


def _header_colon(text):
    """The index of the colon that ends the header (bracket depth 0)."""
    for t in tokens(text):
        if t[0] == "sym" and t[3] == 0 and text[t[1]:t[2]] == ":":
            return t[1]
        if t[0] == "sym" and t[3] == 0 and text[t[1]:t[2]] == ":=":
            break
    return None


def format_rule(text):
    """(laid-out text, None); or (text, reason) if text is left as it is; or (laid-out
    text, reason) if only the conclusion could not be split."""
    if not STATEMENT_KW.match(text):
        return text, None
    try:
        stmt = text.rstrip()
        if not stmt.endswith("."):
            raise ParseError("no final '.'")
        stmt = stmt[:-1]
        colon = _header_colon(stmt)
        if colon is None:
            raise ParseError("no header colon")
        parts = _split_body(stmt[colon + 1:])
        head, args, note = _conclusion(parts[-1][1])
        if not any(p[0] == "premise" for p in parts) and args is None:
            return text, note           # nothing to lay out
        hdr = [normalize(ln) for ln in stmt[:colon].rstrip().split("\n")]
        hdr = [ln for ln in hdr if ln]
        hdr[-1] += " :"
        out = [wrap(ln, 0 if k == 0 else 4, cont=4) for k, ln in enumerate(hdr)]
        ind, prefix = 2, ""

        def emit(line):
            nonlocal ind, prefix
            out.append(layout(prefix + line, ind))
            if prefix:
                ind, prefix = ind + 2, ""

        for p in parts[:-1]:
            if p[0] == "forall":
                emit(p[1])
            elif p[0] == "turnstile":
                prefix += "⊢ "
            else:
                emit(p[1] + " " + p[2])
        if args is None:
            emit(head + ".")
        else:
            emit(head)
            args[-1] += "."
            out += [layout(a, ind + 2) for a in args]
        return "\n".join(out), note
    except ParseError as e:
        return text, str(e)
