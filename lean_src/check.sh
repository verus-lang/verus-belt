#!/bin/sh
# Type-check a single VerusBelt .lean file without taking the Lake build lock.
#
#   ./check.sh VerusBelt/Guarding/OwnAnd.lean
#
# Safe to run concurrently from many processes: it only *reads* .lake build
# artifacts. Modules this file imports from VerusBelt itself must already have
# been built with `lake build` (ask the coordinator to run it).
set -e
ROOT=/local/home/trhance/verus-belt/lean_src
TC="$HOME/.elan/toolchains/leanprover--lean4---v4.37.1"
export LEAN_PATH="$ROOT/.lake/packages/Qq/.lake/build/lib/lean:$ROOT/.lake/packages/batteries/.lake/build/lib/lean:$ROOT/.lake/packages/iris/Iris/.lake/build/lib/lean:$ROOT/.lake/build/lib/lean:$TC/lib/lean"
export LD_LIBRARY_PATH="$TC/lib/lean:$TC/lib:$ROOT/.lake/build/lib:$ROOT/.lake/packages/iris/Iris/.lake/build/lib:$ROOT/.lake/packages/batteries/.lake/build/lib:$ROOT/.lake/packages/Qq/.lake/build/lib"
cd "$ROOT"
# NOTE: these -D flags must stay in sync with `[leanOptions]` in lakefile.toml,
# otherwise a file can pass check.sh and still fail the real `lake build`.
exec "$TC/bin/lean" \
  --load-dynlib="$ROOT/.lake/packages/iris/Iris/.lake/build/lib/libiris_Iris.so" \
  -D autoImplicit=false -D relaxedAutoImplicit=false \
  "$@"
