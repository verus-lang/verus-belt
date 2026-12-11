#!/usr/bin/env bash
eval "$(opam env --switch=verusbelt --set-switch)"
cd ~/verus-belt-exactbytes
args=$(grep -E '^-[QR] ' _CoqProject | tr '\n' ' ')
timeout --kill-after=10 ${T:-900} coqc $args -Q /tmp/eb/t T -q "$@" 2>&1
