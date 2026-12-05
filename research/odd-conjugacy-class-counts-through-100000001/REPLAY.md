# Replay the finite result

Extract the companion archive and run from its root. The programs use C++17 with GCC's 128-bit integer type, and the group controls use the Python standard library. The documented runs used GCC 15.2.0 and Python 3.14.4.

```sh
set -euo pipefail
sha256sum -c SHA256SUMS
bash code/replay.sh
work=$(mktemp -d "$PWD/data/redteam-replay.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
nice -n 10 g++ -O3 -std=c++17 redteam-1/check.cpp -o "$work/check"
nice -n 10 "$work/check" | nice -n 10 sha256sum > "$work/independent.sha256"
diff -u data/sieve-primes-100000001-cap1061.sha256 "$work/independent.sha256"
nice -n 10 python3 -I redteam-1/group_spot.py
```

All three methods recover the least-prime-complement stream in increasing order of prime target. Each witness is encoded in two little-endian bytes. The expected count is 5,761,453, with zero misses and maximum least complement 1,049. The stream SHA-256 is `6bf47b098a871a5e87b2d9e2b76adc0a6f930049bf921fb60753209298121d3e`. Coverage and primality come from the exhaustive replays. The mathematical proof transfers the prime certificates to groups and supplies all composite cases.
