#!/usr/bin/env bash
# chk.sh BODY [noshow]: Pre.PA + imports of pctx_acc.v, Section with typeG, BODY file, Show.
eval "$(opam env --switch=verusbelt --set-switch)"
cd ~/verus-belt-exactbytes
t=$(mktemp -d /tmp/eb/w/c.XXXX)
{ echo "From Pre Require Import $PRE_BASE."; sed -n 39,47p src/lambda_verus/typing/pctx_acc.v; echo 'Set Default Proof Using "Type". Open Scope nat_scope.'; echo 'Section chk. Context `{!typeG Σ}.'; cat "$1"; [ -z "$2" ] && printf "\nShow.\n"; [ -n "$2" ] && printf "\nEnd chk.\n"; } > $t/C.v
args=$(grep -E '^-[QR] ' _CoqProject | tr '\n' ' ')
timeout --kill-after=10 ${T:-900} coqc $args -Q /tmp/eb/pre Pre -q -time $t/C.v 2>&1 | sed "s#$t/C.v#chk#"
rm -rf $t
