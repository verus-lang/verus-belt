#!/usr/bin/env bash
# chk1.sh NAME FILE A B [noshow]: Require Pre.NAME, open a section with typeG, lines A..B of FILE, Show.
eval "$(opam env --switch=verusbelt --set-switch)"
cd ~/verus-belt-exactbytes
t=$(mktemp -d /tmp/eb/chk.XXXX)
{ echo "From Pre Require Import $1."; sed -n "1,/^Implicit Type/p" "$2" | grep -E '^(From|Require|Import|Set|Unset|Open|Local Open|Implicit)'; echo 'Section chk. Context `{!typeG Σ}.'; [ -n "$PRE" ] && cat "$PRE"; sed -n "$3,$4p" "$2"; [ -z "$5" ] && printf '\nShow.\n'; } > $t/C.v
args=$(grep -E '^-[QR] ' _CoqProject | tr '\n' ' ')
timeout --kill-after=10 ${T:-600} coqc $args -Q /tmp/eb30/pre Pre -q $t/C.v 2>&1 | sed "s#$t/C.v#chk#"
rm -rf $t
