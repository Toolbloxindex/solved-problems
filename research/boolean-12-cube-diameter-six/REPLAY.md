# Replay the diameter-six certificates

Download the sources and certificates archive from the edition's DOI, extract it, and run these commands from its root. Use Python 3.14 without optimization and a C compiler. The original and independently written Python checkers use the standard library.

```sh
set -eu
nice -n 10 sha256sum -c SHA256SUMS
mkdir -p replay-work/archived
nice -n 10 python3 -I -B stage-4/verify.py --emit replay-work/rebuilt
nice -n 10 tar -xzf stage-4/sat-proof-pairs.tar.gz -C replay-work/archived
nice -n 10 diff -qr replay-work/archived replay-work/rebuilt
nice -n 10 python3 -I -B redteam-4/independent.py
nice -n 10 gcc -O2 redteam-1/drat-trim.c -o replay-work/drat-trim
nice -n 10 bash stage-4/replay-sat.sh replay-work/rebuilt replay-work/drat-trim
```

The checkers reconstruct all nine root cases, validate 5,393 explicit colorings and reconstruct 214,551 contextual cuts and 210,703 reverse unit propagation additions. Both reproduce nine archived DIMACS/RUP pairs. DRAT-trim must report `s VERIFIED` for every pair in RUP-only mode. See [Proof](PROOF.md) for the geometric reduction and meaning of the certificates.

The original and independent Python checkers and the replay script are Apache-2.0. Marijn Heule and Nathan Wetzler's [DRAT-trim](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/drat-trim.c) retains the MIT notice in its source header. The compiler builds it from the pinned source. Text and PDF are CC BY 4.0.
