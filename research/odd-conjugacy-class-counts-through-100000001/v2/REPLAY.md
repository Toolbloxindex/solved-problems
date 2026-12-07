# Replay the computations

Extract the companion archive and run from its root. The full finite scan uses C++17 with GCC's 128-bit integer type. The documented runs used GCC 15.2.0 and Python 3.14.4 on an Intel Core i5-10400 x86-64 host. All scripts run sequentially.

```sh
set -euo pipefail
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B stage-5/check.py | cmp stage-5/check.log
nice -n 10 python3 -I -B redteam-5/independent.py | cmp redteam-5/independent.log
nice -n 10 python3 -E -s -B stage-2/growing-cap-check.py | cmp stage-2/growing-cap-check.log
nice -n 10 python3 -I -B stage-2/sanity.py | diff -u <(sed '/^wall=/d' stage-2/sanity.log) -
nice -n 10 python3 -I -B stage-3/check.py | diff -u <(sed '/^elapsed=/d' stage-3/check.log) -
nice -n 10 python3 -I -B redteam-2/independent.py | cmp redteam-2/independent.log
nice -n 10 python3 -I -B redteam-3/independent.py | cmp redteam-3/independent.log
nice -n 10 bash code/replay.sh
work=$(mktemp -d "$PWD/data/redteam-replay.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
nice -n 10 g++ -O3 -std=c++17 redteam-1/check.cpp -o "$work/check"
nice -n 10 "$work/check" | nice -n 10 sha256sum > "$work/independent.sha256"
diff -u data/sieve-primes-100000001-cap1061.sha256 "$work/independent.sha256"
nice -n 10 python3 -I -B redteam-1/group_spot.py
```

The three exact range checks recover 5,761,453 least-prime-complement witnesses. The stream stores one unsigned little-endian 16-bit value per prime target in increasing order and has SHA-256 `6bf47b098a871a5e87b2d9e2b76adc0a6f930049bf921fb60753209298121d3e`. The density and norm-prime controls check finite identities and examples. The asymptotic conclusions follow from the written arguments.
