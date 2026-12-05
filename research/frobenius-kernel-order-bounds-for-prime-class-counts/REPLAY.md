# Replay the supporting computations

Extract the companion archive and run from its root using Python 3.14.4.

```sh
sha256sum -c SHA256SUMS
nice -n 10 /usr/bin/python3 -I -B stage-3/check.py > construction.tmp
sed '/^elapsed=/d' stage-3/check.log | diff -u - construction.tmp
nice -n 10 /usr/bin/python3 -I -B redteam-3/independent.py > independent.tmp
diff -u redteam-3/independent.log independent.tmp
```

The Python scripts use the standard library. The first checks concrete conjugacy counts, the local order formula, prime-square masks, and an explicit prime target using exact arithmetic. The independent replay uses commuting-pair counts, linear congruences, rational systems for sieve weights, and the polynomial tests on all 162 residue pairs. The retained text logs are the expected outputs. The asymptotic statements follow from the written proof.
