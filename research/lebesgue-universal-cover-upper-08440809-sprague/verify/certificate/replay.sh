#!/bin/sh
set -eu
export TMPDIR=/var/tmp
cd "$(dirname "$0")"
ulimit -v 1600000
exec python3 -I -B -W error verify.py
