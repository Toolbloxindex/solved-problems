# Exact replay

Run from the extracted archive with Bash, Python 3.14 and a C++20 compiler with Boost headers. The published counts were reproduced with Python 3.14.4 and GCC 15.2.0 on x86-64.

```sh
set -euo pipefail
sha256sum -c SHA256SUMS
sha256sum -c data/stage7-SHA256SUMS
nice -n 10 python3 -IB code/stage7_audit.py | diff -u data/stage7-audit.txt -
nice -n 10 g++ -std=c++20 -O2 -Wall -Wextra -pedantic code/redteam7_check.cpp -o redteam7_check
nice -n 10 ./redteam7_check | diff -u data/redteam7-check.txt -
nice -n 10 ./redteam7_check rows | sha256sum
```

The row digest is `3f108b70f05ceb1a4b96d4208165d82e993852d740be4b7e1922a5642e7e4bca`. These checks certify the finite residual. The written proof supplies the size-uniform bounds, and the independently reviewed Stage 6 result supplies the inherited exclusions.
