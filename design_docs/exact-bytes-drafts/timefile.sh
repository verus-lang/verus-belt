#!/usr/bin/env bash
eval "$(opam env --switch=verusbelt --set-switch)"
cd ~/verus-belt-exactbytes
args=$(grep -E '^-[QR] ' _CoqProject | tr '\n' ' ')
timeout 2400 coqc $args -q -time "$1" > "$2" 2>&1
