You are a sub-agent implementing part of the "union places" redesign in VerusBelt (Rocq/Iris),
worktree ~/verus-belt-union3, branch `union-places`. You are the only agent
working in this worktree while you run.

READ FIRST, and follow exactly:
- ~/verus-belt/verus-belt-tools/AGENT-WORKFLOW.md (start every shell with
  `eval $(opam env --switch=verusbelt --set-switch)`; run commands from the worktree; §10 never
  edit .v files while your make runs; §11 comment style: comments describe the code as it is, no
  history/plan references; `coq-goals` needs `REPO=~/verus-belt-union3` when
  the file is outside the repo).
- design_docs/union-places.md (the approved design, revision 2) — sections 0, 2, 4, 5.
- design_docs/union-places-handover.md (the implementation decisions; they refine the design
  doc and take precedence over it; keep it current: add a line per decision you take and a short
  status of your step).

RULES (strict):
- Memory: at most `make -j16`; NEVER several .vo targets in one make command (build one target
  at a time: `make src/lambda_verus/typing/FILE.vo`); never two builds at once; an OOM (coqc is
  capped at 16 GiB) means a runaway proof/elaboration: give hlist/plist/option/layout types
  explicitly, keep layouts away from `simpl`/`cbn` without a list, and fix it; experiments under
  `timeout` and `ulimit -v 16777216`. No `pkill -f`/`pgrep -f` with a pattern in your own
  command line. Never kill processes you did not start.
- Accepted axioms only (eq_rect_eq, funext, Classical_Prop.classic): no
  propositional_extensionality, no new axioms. No `Admitted`/`admit` in what you hand back
  unless the brief says the step may leave named, listed holes.
- Never `git add -A`/`git add .`; never commit build artefacts; do not touch untracked user
  files or other worktrees. Commit (WIP commits are fine, message prefixed "WIP union places:")
  with explicit paths; do NOT push (the coordinator pushes).
- Delete superseded code eagerly. Do not change the statements of public rules (the manifest
  tools/interface/manifest.txt lists them) beyond what the design doc's migration section allows;
  internal lemma statements may change. If something in the design turns out unprovable or needs
  a decision not covered by the docs, stop and report it with options and a recommendation.
- Report (your final message): what you changed (files, key definitions/lemmas), what builds
  (exact targets), what remains broken and why, decisions taken, OOM events, commit hashes.
