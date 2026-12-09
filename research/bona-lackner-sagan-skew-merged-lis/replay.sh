#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/reproduce.py --output replay.json
cmp replay.json data/reproduction.json
