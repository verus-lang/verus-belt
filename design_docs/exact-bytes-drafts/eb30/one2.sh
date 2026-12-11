#!/usr/bin/env bash
eval "$(opam env --switch=verusbelt --set-switch)"
cd ~/verus-belt-exactbytes
args=$(grep -E '^-[QR] ' _CoqProject | tr '\n' ' ')
timeout --kill-after=10 ${T:-2700} coqc $args -q "$1" > /tmp/eb30/one.log 2>&1
echo "exit $?"
grep -B3 -A ${A:-12} "^Error" /tmp/eb30/one.log | head -40
