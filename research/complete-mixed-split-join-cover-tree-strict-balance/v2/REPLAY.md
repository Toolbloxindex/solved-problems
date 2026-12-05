# Replay the exact checks

Extract the source archive and run from its root using Python 3 and a C++17 compiler. The original runs used Python 3.14.4 and GCC 15.2.0. The independent AI review identifies the inherited finite residuals. The main serial argument applies at unbounded order.

```sh
set -euo pipefail
sha256sum -c SHA256SUMS
sha256sum -c data/stage8-SHA256SUMS
nice -n 10 c++ -std=c++17 -Wall -Wextra -O2 code/run_exact.cpp -o stage8-counter
nice -n 10 python3 -Bu code/stage8_audit.py --binary "$PWD/stage8-counter" | diff -u data/stage8-audit.txt -
nice -n 10 python3 -IB code/redteam8_check.py | diff -u data/redteam8-check.txt -
```
