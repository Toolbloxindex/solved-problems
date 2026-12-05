# Replay the triangle-free diameter-eight bound

Extract the source and certificate archive from Zenodo, then run these commands from the extracted directory using Python 3.14 and GCC. The trace checks use no SAT solver.

```sh
set -eu
nice -n 10 sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B stage-9/verify_triangle_free.py
nice -n 10 python3 -I -B redteam-9/independent.py
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
nice -n 10 gcc -O2 redteam-1/drat-trim.c -o "$build/drat-trim"
nice -n 10 "$build/drat-trim" stage-9/third.cnf stage-9/third.drat -U
```

The Python checkers reconstruct the 574- and 715-word trims, verify the full and partial colorings and rebuild the 9,675-clause formula. The independent checker replays the LRAT refutation and tests the neighborhood reduction on boundary cases. DRAT-trim checks the original trace in RUP-only mode. The mathematical reduction is given in [the proof](PROOF.md).

Original Python checkers use Apache-2.0. Bundled [DRAT-trim](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985) retains its MIT notice.
