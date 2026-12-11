#!/usr/bin/env bash
# build.sh LOG [targets...] : build the non-example typing targets (or the given ones)
eval "$(opam env --switch=verusbelt --set-switch)"
cd ~/verus-belt-exactbytes
LOG=${1:-/tmp/eb30/build.log}; shift
if [ $# -eq 0 ]; then
  T=$(grep "typing/" _CoqProject | grep -v examples | grep "\.v$" | sed 's/\.v$/.vo/')
else
  T="$@"
fi
make -f Makefile.coq -k -j8 $T > "$LOG" 2>&1
echo "exit $?"
grep -c "^Error" "$LOG"
