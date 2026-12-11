#!/usr/bin/env bash
# compile a test file against the exactbytes worktree's built .vo files
eval "$(opam env --switch=verusbelt --set-switch)"
cd ~/verus-belt-exactbytes
args=$(grep -E '^-[QR] ' _CoqProject | tr '\n' ' ')
timeout --kill-after=10 ${T:-900} coqc $args -q "$@" 2>&1
