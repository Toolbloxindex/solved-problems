#!/bin/sh
set -eu
sha256sum -c SHA256SUMS
nice -n 10 /usr/bin/python3 -I -B code/exact_probe.py > exact-probe-replayed.json
nice -n 10 /usr/bin/python3 -I -B code/check_figure_eight_normalization.py > normalization-replayed.json
cmp data/exact-probe.json exact-probe-replayed.json
cmp data/stage3-normalization-check.json normalization-replayed.json
nice -n 10 /usr/bin/python3 -I -B code/redteam_3_spot.py
