# Finite checks for the cover-forest balance result

The written proof uses Max Aires’s range theorem. Independent AI mathematical review and the checks below support the edition. Human expert and Lean verification are pending. The finite computations exercise the claimed reductions and finite instances. The proof gives a nonexplicit cutoff.

From the extracted source directory, with Python 3.14 and a C++17 compiler, run the archived checks. The review used Python 3.14.4 and GCC 15.2.0.

```sh
sha256sum -c SHA256SUMS
nice -n 10 c++ -std=c++17 -Wall -Wextra -O2 -o code/run_exact code/run_exact.cpp
nice -n 10 python3 -B code/stage2_audit.py --max-order 10 | diff -u data/stage2-audit.txt -
nice -n 10 python3 -B code/redteam2_check.py | diff -u data/redteam2-check.txt -
```

The order-10 audit covers 48,959 forest isomorphism types, including 298 independent all-pair counts. The separate order-6 checker covers 65,989 labeled inputs. Code is licensed Apache-2.0. Text and PDF are licensed CC BY 4.0.
