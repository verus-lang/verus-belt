#!/usr/bin/env bash
# exbuild.sh LOG : build the example targets
eval "$(opam env --switch=verusbelt --set-switch)"
cd ~/verus-belt-exactbytes
LOG=${1:-/tmp/eb30/ex.log}
T=$(grep "typing/examples" _CoqProject | grep "\.v$" | sed 's/\.v$/.vo/')
COQC_TIMEOUT=${COQC_TIMEOUT:-2700} make -f Makefile.coq -k -j8 $T > "$LOG" 2>&1
echo "exit $?"
grep -c "^Error" "$LOG"
grep -B3 "^Error" "$LOG" | grep '"\./src' | sort -u
