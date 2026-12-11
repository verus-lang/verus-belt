#!/usr/bin/env bash
# chk.sh NAME FILE A B [noshow]: Require Pre.NAME, then lines A..B of FILE, then Show.
eval "$(opam env --switch=verusbelt --set-switch)"
cd ~/verus-belt-exactbytes
t=$(mktemp -d /tmp/eb/chk.XXXX)
{ echo "From Pre Require Import $1."; sed -n "1,/^Implicit Type/p" "$2" | grep -E '^(From|Require|Import|Set|Unset|Open|Local Open|Implicit)'; sed -n "$3,$4p" "$2"; [ -z "$5" ] && printf '\nShow.\n'; } > $t/C.v
args=$(grep -E '^-[QR] ' _CoqProject | tr '\n' ' ')
timeout --kill-after=10 ${T:-600} coqc $args -Q /tmp/eb30/pre Pre -q $t/C.v 2>&1 | sed "s#$t/C.v#chk#"
rm -rf $t
