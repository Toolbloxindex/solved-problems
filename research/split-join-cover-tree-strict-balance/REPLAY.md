# Replay the finite checks

From the extracted archive, run the following with Bash, Python 3 and a C++17 compiler.

```sh
set -euo pipefail
sha256sum -c SHA256SUMS
binary=$(mktemp)
trap 'rm -f "$binary"' EXIT
nice -n 10 c++ -std=c++17 -Wall -Wextra -O2 code/run_exact.cpp -o "$binary"
nice -n 10 python3 -B code/stage5_audit.py --binary "$binary" | diff -u data/stage5-audit.txt -
nice -n 10 python3 -IB code/redteam5_check.py | diff -u data/redteam5-check.txt -
```

The archive includes the exact reviewed result and independent review. The census and moment computations test the unbounded written proof. The independent replay also checks the eleven finite cases used by the cited one-pair proof. The compiled run was previously reproduced with GCC 15.2.0 and Python 3.14.4 on x86-64.
