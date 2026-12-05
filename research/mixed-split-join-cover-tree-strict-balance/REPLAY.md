# Replay the finite checks

Run these commands from the extracted archive with Bash, Python 3 and a C++17 compiler.

```sh
set -euo pipefail
sha256sum -c SHA256SUMS
binary=$(mktemp ./stage6-counter.XXXXXX)
trap 'rm -f "$binary"' EXIT
nice -n 10 c++ -std=c++17 -Wall -Wextra -O2 code/run_exact.cpp -o "$binary"
nice -n 10 python3 -B code/stage6_audit.py --binary "$binary" | diff -u data/stage6-audit.txt -
nice -n 10 python3 -IB code/redteam6_check.py | diff -u <(sed '/^wall=/d' data/redteam6-check.txt) -
```

The two counters certify the 14 finite residuals. The wider census and arithmetic checks test the unbounded written proof, which received independent AI mathematical review. Both runs were reproduced with Python 3.14.4 and GCC 15.2.0 on x86-64.
