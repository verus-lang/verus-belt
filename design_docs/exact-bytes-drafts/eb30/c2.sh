#!/usr/bin/env bash
# c2.sh FILE : compile a scratch file with the Pre modules available
eval "$(opam env --switch=verusbelt --set-switch)"
cd ~/verus-belt-exactbytes
args=$(grep -E '^-[QR] ' _CoqProject | tr '\n' ' ')
timeout --kill-after=10 ${T:-900} coqc $args -Q /tmp/eb30/pre Pre -q "$1" 2>&1 | tail -n ${N:-60}
