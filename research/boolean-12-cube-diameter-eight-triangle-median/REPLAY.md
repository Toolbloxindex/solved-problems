# Replay the triangle-median diameter-eight bound

Extract the source and certificate archive from Zenodo. Run from the extracted directory with Python 3.14 and GCC. Replay requires no SAT solver.

```sh
set -eu
nice -n 10 sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B stage-10/verify.py stage-10/shell4-peeled.jsonl --colors 10
nice -n 10 python3 -I -B stage-10/witness.py stage-10/boundary-example.json --colors stage-10/boundary-colors.json
nice -n 10 python3 -I -B redteam-10/independent.py
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
nice -n 10 gcc -O2 redteam-1/drat-trim.c -o "$build/drat-trim"
nice -n 10 "$build/drat-trim" stage-10/shell4-peeled.cnf stage-10/shell4-peeled.drat -U
```

The Python checkers reconstruct the 775-word domain and check four partial 10-colorings, 4,072 isometries, and the resulting 8,716 clauses. The independent Python checker replays 21,864 LRAT additions through the empty clause and checks the boundary witness and pilot controls. DRAT-trim checks the original trace in RUP-only mode. The [written proof](PROOF.md) reduces the theorem to this finite check. The [pinned review](REDTEAM-10.md) records the independent assessment of the reduction and scope.

The original Python checkers use Apache-2.0. Bundled [DRAT-trim](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985) retains its MIT notice.
