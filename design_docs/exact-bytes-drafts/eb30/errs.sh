#!/usr/bin/env bash
# errs.sh LOG : show the files that failed and the first lines of each error
grep -n "^File\|^Error" ${1:-/tmp/eb30/build.log} | head -60
