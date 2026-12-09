# Finite verification of the Brauer degree bounds

The main proof specifies each arithmetic comparison and its range. This archive contains the GAP and Python programs, their recorded outputs, and a checksum manifest. It uses GAP 4.15.1, CTblLib 1.3.11, SpinSym 1.6.0 and CPython 3.14.4. The GAP packages supply published ordinary and Brauer tables, including the spin tables for double covers. See the [Character Table Library manual](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/doc/chap0.html) and the [SpinSym manual and packages](https://gap-packages.github.io/spinsym/).

From the extracted archive, run these commands with GAP and its packages installed.

```sh
sha256sum -c SHA256SUMS
nice -n 10 gap -b -q --quitonbreak code/alternating_gap.g > altern.txt
cmp altern.txt data/alternating-gap.txt
nice -n 10 python3 -I code/check_alternating.py --summary-only
nice -n 10 python3 -I code/characteristic_three.py > bridge.json
nice -n 10 python3 -I redteam/independent.py altern.txt > independent.json
cmp independent.json independent-replay.json
nice -n 10 gap -b -q --quitonbreak redteam/check_boundary.g > bounds.txt
cmp bounds.txt boundary.txt
```

Compare the exact fields of `bridge.json` with `data/characteristic-three.json`, ignoring elapsed CPU timing keys. The boundary table reports the group, prime, centre order, faithful exponent, method, lower bound and required threshold. Its defect-zero rows are lower bounds from ordinary characters with degree divisible by the full prime part of the order. The arithmetic comparison therefore does not depend on completeness of the decomposition matrices in those rows.

The supplementary rank-one replay is `nice -n 10 python3 -I code/reproduce.py`. To replay the supplementary type D4 check, save [Lübeck's D4 characteristic-three dimensions table](https://www.math.rwth-aachen.de/~Frank.Luebeck/chev/WMSmall/D4-mod3.html) as `d4.html` and run `nice -n 10 python3 -I code/check_lie.py d4.html`. The expected exact results are `data/reproduction.json` and `data/d4-3.json` respectively. The former contains CPU timing fields.

The article explains where the computations enter its proofs. Codex developed the initial arithmetic check, and a separate Codex session produced and ran the independent implementation. Human specialist review and Lean kernel verification are pending.
