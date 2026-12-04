# Replay the fold-18 certificate

Extract `negami-fold18-certificates.tar.gz` and run the following in the extracted directory
with Python 3.14 and assertions enabled.

```sh
sha256sum -c p1s7/COMPUTATION.SHA256SUMS
nice -n 10 python3 -I -B p1s7/run.py generate replay
nice -n 10 python3 -I -B p1s7/run.py verify replay
diff -rq p1s7/cert replay
```

See the [independent review](redteam-v3/REDTEAM.md) for the spot test
and the replay of the published fold-14 and fold-16 computations.
