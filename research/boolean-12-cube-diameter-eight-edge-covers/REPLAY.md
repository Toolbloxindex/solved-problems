# Replay the two diameter-eight edge covers

Download and extract the sources-and-certificates archive from the DOI record. In the extracted directory, run the following with Python 3.14 and GCC. Use a disposable extraction because the supplied stage checkers regenerate certificate files.

```sh
set -eu
nice -n 10 sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B stage-7/verify_family.py stage-7/family-1.jsonl 1
nice -n 10 python3 -I -B stage-7/verify.py
nice -n 10 sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B redteam-7/independent.py
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
nice -n 10 gcc -O2 redteam-1/drat-trim.c -o "$build/drat-trim"
for stem in family-1 projection coverage; do
    nice -n 10 "$build/drat-trim" "stage-7/$stem.cnf" "stage-7/$stem.rup" -U
done
```

The checkers reconstruct the normalized trims from cube coordinates, verify the colorings and check the coverage clauses. The `family-1` and `projection` traces correspond to the theorem's two conditions. The `coverage` trace checks the auxiliary all-20 case. The bounded pilot transcripts and two witnesses are also replayed. DRAT-trim [commit 2e3b2dc](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985) checks the three traces in reverse unit propagation mode and retains its MIT notice.
