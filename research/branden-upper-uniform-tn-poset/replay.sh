#!/bin/sh
set -eu
scratch=$(mktemp -d ./.replay.XXXXXX)
trap 'rm -rf "$scratch"' EXIT
nice -n 10 /usr/bin/python3 -I -B code/probe.py affine-spread "$scratch/affine-spread.json"
cmp "$scratch/affine-spread.json" data/affine-spread.json
nice -n 10 /usr/bin/python3 -I -B code/verify_matrices.py > "$scratch/resolutions.json"
cmp "$scratch/resolutions.json" data/resolutions.json
printf '%s\n' 'Affine construction, minor counts and saved matrix checks passed.'
