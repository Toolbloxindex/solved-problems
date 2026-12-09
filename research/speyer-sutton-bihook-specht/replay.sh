#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/verify_stage2.py --through 18
nice -n 10 python3 -I -B code/redteam_stage2.py
