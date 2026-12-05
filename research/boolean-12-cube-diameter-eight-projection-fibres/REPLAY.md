# Replay the projection-fibre covering theorem

Download and extract the source and certificate archive from the DOI record. Run these commands from a disposable extraction with Python 3.14 and GCC. The first checker regenerates the DIMACS membership formulas.

```sh
set -eu
nice -n 10 sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B stage-8/verify.py --fibres 1 --free-center
nice -n 10 sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B redteam-8/independent.py --lrat
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
nice -n 10 gcc -O2 redteam-1/drat-trim.c -o "$build/drat-trim"
for stem in freecenter-0-7 freecenter-0-15 fibre1-3-4 fibre1-3-12 fibre1-3-13; do
    nice -n 10 "$build/drat-trim" "stage-8/$stem.cnf" "stage-8/$stem.drat" -U
done
```

The checkers rebuild the eight trims, check the full and partial colorings and reconstruct all five cover formulas. Each clause excludes an input that fits a transported palette. The independent checker verifies the LRAT cores by ordered unit propagation. DRAT-trim also checks the five original traces in RUP-only mode. The independent checker uses earlier pilot data for its comparison and auxiliary checks. The five refutations above certify the result.

Original checker code is Apache-2.0. Bundled [DRAT-trim](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985) retains its MIT notice.
