#!/usr/bin/env bash
# one.sh FILE : compile one worktree .v file directly with coqc (deps must be built)
eval "$(opam env --switch=verusbelt --set-switch)"
cd ~/verus-belt-exactbytes
args=$(grep -E '^-[QR] ' _CoqProject | tr '\n' ' ')
timeout --kill-after=10 ${T:-2700} coqc $args -q "$1" 2>&1 | grep -v "^Warning\|^File .*:$\|cannot-remove\|unused-intro\|^\[" | tail -n ${N:-40}
