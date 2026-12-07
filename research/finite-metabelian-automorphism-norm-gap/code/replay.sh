#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
gap_command=${GAP_BIN:-gap}
mkdir -p .scratch/replay
nice -n 10 python3 -I code/cases.py --extended > .scratch/fixtures.g
nice -n 10 "$gap_command" -q -b -A -r --quitonbreak code/count.g > .scratch/replay/gap-counts.csv
nice -n 10 "$gap_command" -q -b -A -r --quitonbreak code/verify.g > .scratch/replay/gap-identity-checks.csv
nice -n 10 python3 -I code/permutation_reference.py > .scratch/replay/python-counts.csv
nice -n 10 python3 -I code/check_counts.py .scratch/replay
