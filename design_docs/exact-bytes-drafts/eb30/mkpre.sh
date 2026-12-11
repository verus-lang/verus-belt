#!/usr/bin/env bash
# mkpre.sh FILE N NAME : compile lines 1..N of FILE (worktree) as /tmp/eb30/pre/NAME.vo (logical Pre.NAME)
eval "$(opam env --switch=verusbelt --set-switch)"
cd ~/verus-belt-exactbytes
head -n "$2" "$1" > /tmp/eb30/pre/$3.v
args=$(grep -E '^-[QR] ' _CoqProject | tr '\n' ' ')
timeout --kill-after=10 1800 coqc $args -Q /tmp/eb30/pre Pre -q /tmp/eb30/pre/$3.v 2>&1
