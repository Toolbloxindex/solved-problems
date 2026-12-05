# Replaying the exponent-45 witness

Run from the root of the extracted certificate archive.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 code/verify.py
nice -n 10 python3 redteam/independent.py
```

The first checker uses the certificate in `data/witnesses.json` (decimal
integers and explicit digit words). The second reads the word directly from
`RESULT.md`. Both use exact arithmetic. The first replays the seed and folds
to exponents 90 and 180 with controls. The second checks through exponent 2880
and tests the fold on all 7,029 admissible words of lengths two through six.
The article proves the induction for every doubling.

To reproduce discovery using a C++20 compiler supporting `__uint128_t`:

```sh
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra code/twisted.cpp -o twisted
nice -n 10 ./twisted 45 18 0 1 fixed 341124212927233
```

This should find `t=27885311` at trial 18,331,376. The 41-ray checks are
controls from Tyler B. Hughes, Math Discoveries Edition 3 (29 November 2026),
Table 1, Lemma 3(1) and Proposition 4(1).

Text and PDF are CC BY 4.0. Code is Apache-2.0. The contribution is
machine-reviewed only and has no Lean or human expert verification.
