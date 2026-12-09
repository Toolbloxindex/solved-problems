# Replay the computational cross-checks

From the extracted archive, check `sha256sum -c SHA256SUMS`. Use GAP 4.15.1 with SmallGrp 1.5.4 and TransGrp 3.6.5. See `data/README.md` for the package setup and the exploratory runs.

```sh
nice -n 10 python3 -I -B code/benchmarks.py
nice -n 10 gap -q -b -A --quitonbreak code/scan.g code/examples.g
nice -n 10 gap -q -b -A --quitonbreak code/scan.g code/rank-two.g
```

Compare the exact orders and class numbers with `data/benchmarks.log`, `data/examples.log` and `data/rank-two.log`. Timing and whitespace may vary. Each benchmark obtains the class number by enumerating commuting pairs in a finite permutation group and dividing by the group order. GAP explicitly constructs the two semilinear factorizations. The resulting class-number triples for the group and its two factors are (11, 11, 8) and (23, 17, 13). The written proof uses classification and class counts. The computations are cross-checks.
