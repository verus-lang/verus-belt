#!/usr/bin/env bash
# mkpre2.sh FILE N NAME : lines 1..N of FILE, with open sections closed, as Pre.NAME
eval "$(opam env --switch=verusbelt --set-switch)"
cd ~/verus-belt-exactbytes
head -n "$2" "$1" > /tmp/eb30/pre/$3.v
# close any sections left open
python3 - "$2" "$1" >> /tmp/eb30/pre/$3.v <<'PY'
import sys,re
n=int(sys.argv[1]); f=sys.argv[2]
open_secs=[]
for line in open(f).read().split("\n")[:n]:
    m=re.match(r'\s*Section (\S+)\.',line)
    if m: open_secs.append(m.group(1))
    m=re.match(r'\s*End (\S+)\.',line)
    if m and open_secs and open_secs[-1]==m.group(1): open_secs.pop()
for s in reversed(open_secs): print("End %s."%s)
PY
args=$(grep -E '^-[QR] ' _CoqProject | tr '\n' ' ')
timeout --kill-after=10 1800 coqc $args -Q /tmp/eb30/pre Pre -q /tmp/eb30/pre/$3.v 2>&1
