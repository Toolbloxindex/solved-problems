#!/bin/sh
set -eu
export TMPDIR=/var/tmp
cd "$(dirname "$0")"
exec python3 -E -s -B main.py
