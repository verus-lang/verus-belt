#!/usr/bin/env bash
# goals FILE LINE : show goals after LINE of FILE (test files importing T.*)
f=$1; n=$2; d=$(mktemp -d /tmp/eb/g.XXXX)
{ head -n "$n" "$f"; printf '\nShow.\n'; } > $d/G.v
/tmp/eb/coqt2.sh $d/G.v | grep -v "incomplete proof\|pending proof" | head -${3:-60}
rm -rf $d
