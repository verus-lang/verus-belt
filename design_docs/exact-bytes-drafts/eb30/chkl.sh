#!/usr/bin/env bash
# chkl.sh FILE A B [noshow]: imports of FILE + the built module of FILE itself, Section with typeG, lines A..B, Show.
eval "$(opam env --switch=verusbelt --set-switch)"
cd ~/verus-belt-exactbytes
f=$1; mod=$(basename $f .v)
t=$(mktemp -d /tmp/eb/a6/chk.XXXX)
{ sed -n "1,/^Section/p" "$f" | awk '/^(From|Require|Import|Set|Unset|Open|Local Open|Implicit|Export)/{c=1} c{print} c && /\.[[:space:]]*$/{c=0}'; echo "From lrust.typing Require Import $mod $EXTRA."; echo 'Section chk. Context `{!typeG Σ}.'; [ -n "$PRE" ] && cat "$PRE"; sed -n "$2,$3p" "$f"; [ -z "$4" ] && printf '\nShow.\n'; } > $t/C.v
args=$(grep -E '^-[QR] ' _CoqProject | tr '\n' ' ')
timeout --kill-after=10 ${T:-600} coqc $args -q $t/C.v 2>&1 | sed "s#$t/C.v#chk#"
rm -rf $t
