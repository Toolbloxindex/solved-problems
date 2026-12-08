#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/check_stage3.py
nice -n 10 python3 -I -B code/redteam_stage3.py
