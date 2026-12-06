#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c data/STAGE-6-SHA256SUMS
scratch=$(mktemp -d data/stage6-replay.XXXXXX)
trap 'rm -rf "$scratch"' EXIT
nice -n 10 g++ -std=c++20 -O3 code/jones77.cpp -o "$scratch/jones77"
for t in 3 27; do
    nice -n 10 "$scratch/jones77" 77 "$t" 100 fast > "$scratch/jones-$t"
done
nice -n 10 python3 -B code/triangular77.py --jones-path "$scratch"
nice -n 10 python3 -B code/telescope77.py --minimum 0 --maximum 15
nice -n 10 python3 -B code/telescope77.py --minimum 0 --maximum 15 --base 6561 --meridian 101
nice -n 10 python3 -B code/certify_telescope77.py
nice -n 10 python3 -B - <<'PYEND'
import sys
sys.path.insert(0, 'code')
from classical import boundary_norm, riley_longitude
from compare import monic, reverse
one = monic(boundary_norm(*riley_longitude(21, 13)))
other = monic(boundary_norm(*riley_longitude(21, -13)))
assert other == monic(reverse(one))
print('The two odd Schubert signs give precisely inverse longitude polynomials.')
PYEND
