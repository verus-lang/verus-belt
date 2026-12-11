#!/usr/bin/env bash
# mkpre.sh BODY NAME BASE: compile BODY in a section on top of Pre.BASE as Pre.NAME
eval "$(opam env --switch=verusbelt --set-switch)"
cd ~/verus-belt-exactbytes
{ echo "From Pre Require Export $3."; sed -n 39,47p src/lambda_verus/typing/pctx_acc.v; echo 'Set Default Proof Using "Type". Open Scope nat_scope.'; echo 'Section chk. Context `{!typeG Σ}.'; cat "$1"; printf "\nEnd chk.\n"; } > /tmp/eb/pre/$2.v
args=$(grep -E '^-[QR] ' _CoqProject | tr '\n' ' ')
timeout 1800 coqc $args -Q /tmp/eb/pre Pre -q /tmp/eb/pre/$2.v 2>&1
