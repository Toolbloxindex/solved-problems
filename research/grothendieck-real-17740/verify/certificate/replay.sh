#!/bin/sh
set -eu
export TMPDIR=/var/tmp
ulimit -v 1600000
cd "$(dirname "$0")"
exec python3 -E -s -B main.py
