#!/usr/bin/env bash
# Reproduce the stage-2 branch-0 spot check, not all of Song's theorem.
set -euo pipefail
cd "$(dirname "$0")/.."
CADICAL=${CADICAL:-/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical}
DRAT_TRIM=${DRAT_TRIM:-$PWD/.scratch/replay/drat-trim}
mkdir -p .scratch/song-light
if [[ ! -f .scratch/song-light.zip ]]; then
    curl -fsSL --max-time 45 'https://zenodo.org/api/records/24785780/files/thrackle_delivery_light.zip/content' -o .scratch/song-light.zip
fi
nice -n 10 python3 -m zipfile -e .scratch/song-light.zip .scratch/song-light
cd .scratch/song-light/work
name=theta_2_8_8_rot1_sb_b0
printf '%s\n' \
  "3b275092df74c1d655893cb9c73793217879aa57ee273f4f56420f00f7ed437e  $name.cnf" \
  "8c3780558e4a0e7d7f3e3949afc6454845d95c82345ec44c48272d0df76a4223  $name.lrat" | nice -n 10 sha256sum -c
nice -n 10 python3 -I lrat_check_py.py "$name.cnf" "$name.lrat"
nice -n 10 python3 -I propagate_check.py "$name.cnf"
nice -n 10 python3 -I lrat_check_py.py theta_2_4_5_rot1.cnf theta_2_4_5_rot1.lrat
st=0
nice -n 10 python3 -I lrat_check_py.py theta_2_4_5_rot0.cnf theta_2_4_5_rot1.lrat || st=$?
[[ "$st" == 1 ]]
"$CADICAL" --version
st=0
nice -n 10 "$CADICAL" --plain -q "$name.cnf" fresh-b0.drat || st=$?
[[ "$st" == 20 ]]
nice -n 10 "$DRAT_TRIM" "$name.cnf" fresh-b0.drat -L fresh-b0.lrat
nice -n 10 sha256sum fresh-b0.lrat
