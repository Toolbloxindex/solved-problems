# Replay the side-four anchor triangle certificates

Extract the source archive and run from its root. Replay uses Python 3.14.4 and DRAT-trim compiled with GCC 15.2.0. The Python checkers use the standard library. The shell commands make a fresh copy of the two reconstructed formulas and compare their exact bytes with the deposited versions.

```sh
set -eu
nice -n 10 sha256sum -c SHA256SUMS
mkdir -p replay-work
nice -n 10 python3 -I -B stage-11/verify.py --proof-dir replay-work
nice -n 10 python3 -I -B redteam-11/independent.py
nice -n 10 gcc -O2 redteam-1/drat-trim.c -o replay-work/drat-trim
for pair in 204-332 204-368; do
  for ext in cnf rup; do
    cmp "replay-work/$pair.$ext" "stage-11/nonadjacent-rup/$pair.$ext"
  done
  nice -n 10 replay-work/drat-trim "replay-work/$pair.cnf" "replay-work/$pair.rup" -U
done
```

Words are decimal integers with coordinate zero at the least significant bit. The base colors follow increasing word order. Each exceptional palette follows increasing word order on its trim, including its exceptional words. A split certificate gives the unique monochromatic edge and a full coloring of the further compatibility trim when both endpoints are selected. The two DIMACS instances formalize an input missed by those subcovers. Each trace derives the empty clause by reverse unit propagation.

Replay confirms four singleton orbits, all 81 nonadjacent pair orbits covering 122,850 pairs, and the 310-point example. The independent checker uses median-coordinate orbit profiles, reconstructs the clause multisets, and checks an odd-parity 307-point version with all anchors external. The certificate files also retain some distance-eight pair palettes from the exploratory work. The theorem checkers use the required distance-at-most-six pairs.

Text is licensed CC BY 4.0. Original replay code is licensed Apache-2.0. The bundled DRAT-trim source carries its original MIT notice.
