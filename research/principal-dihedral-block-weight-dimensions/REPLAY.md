# Supporting calculations

Extract the supporting archive and run from its root with Bash, C++17 (GCC 15.2.0 in the original run), GNU time and Python 3 (3.14.4 in the original run). These sample calculations accompany the written proof. The global sample rows are transcribed from the published Modular Atlas tables. Their URLs and fingerprints are recorded in `LITERATURE.md` and `data/sources.tsv`.

```sh
sha256sum -c data/SHA256SUMS
nice -n 10 python3 -I code/check_v4.py | diff - data/check-v4.txt
nice -n 10 python3 -I code/check_matching.py | diff - data/matching.txt
nice -n 10 python3 -I redteam-1/independent_check.py | diff - <(sed '/^independent: real=/d' redteam-1/independent-check.txt)
[ "$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)" -ge 6291456 ] || exit 1
nice -n 10 g++ -std=c++17 -O3 -Wall -Wextra -pedantic code/psl2_local.cpp -o local-replay
for q in 5 7 9 17 23 31 41 49 81 97 127 193 241; do
    nice -n 10 ./local-replay "$q" || exit 1
done > local-replay.txt
diff data/local.txt local-replay.txt
```

Run the commands sequentially in a disposable extraction. The frozen matrix output lists subgroup elements, normalizer and centralizer orders, and the resulting dimensions. The archived `code/run_local.sh` is the original campaign benchmark and reads the campaign plan. The commands above replay the same calculation with the archive alone. The independent Python check selects a principal idempotent and projects it to the actual normalizer quotient using exact group-algebra arithmetic.
