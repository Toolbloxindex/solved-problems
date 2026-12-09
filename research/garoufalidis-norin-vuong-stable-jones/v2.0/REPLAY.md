# Exact verification

Use Python 3.14.4 and its standard library. From the extracted archive:

```bash
set -o pipefail
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/check_locality.py | cmp data/locality-stage3.jsonl -
nice -n 10 python3 -IB checks/check_independent.py | diff -u <(sed '/^elapsed=/d' data/independent-census.txt) -
nice -n 10 python3 -B code/probe.py triangle-sums
nice -n 10 python3 -B code/probe.py bipartite
nice -n 10 python3 -IB checks/check_bipartite.py | cmp data/independent-bipartite.txt -
nice -n 10 python3 -IB checks/spot_check.py | cmp data/independent-theta.txt -
```

Compare the triangle and bipartite outputs with the corresponding JSON Lines files in `data`, omitting CPU timing fields. The finite replay checks 54 exponent comparisons on 27 graphs, separate edge and vertex deletions, triangle sums and bipartite examples. The PDF supplies the infinite-scope proofs.
