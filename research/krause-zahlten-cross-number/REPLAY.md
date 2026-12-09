# Finite checks for the cross-number proofs

The structural upper bounds are proved in the paper. The replay consists of exact checks on small previously known groups and selected proof boundaries. It runs with Python 3.14.4 and uses its standard library.

```sh
sha256sum -c SHA256SUMS
python3 -I -B code/check_results.py
python3 -I -B redteam-1/check_boundaries.py
```

The first command verifies the archived bytes. The second reproduces the little and large cross numbers of five groups by two search implementations and validates 13 witnesses by direct subset enumeration. The JSON Lines files give cyclic-factor moduli, bounds, witnesses and completion flags. Bounded runs that stopped at a node limit certify only their saved lower-bound witnesses. The third command executes independent finite boundary checks. It checks all 31 nontrivial characters of the rank-five binary factor, 72 maximal pure multisets in the elementary group of order nine, 3,288 rational cutoff inequalities and sample atom deletions and lower-bound witnesses. Expected output is in `verification.txt`. These checks were run on an Intel Core i5-10400.

OpenAI Codex (GPT-6, December 2026) developed the proof and replay code. Separate Codex sessions reviewed the written argument, ran independent finite checks and prepared the publication. Human specialist review and Lean formalization are pending. The author takes responsibility for the content as published.

Text is CC BY 4.0 and code is Apache-2.0.
