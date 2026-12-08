# Verification replay

The proof is analytic. These exact rational calculations check the scalar identities and the linear-algebra step of localization. The scripts use the Python 3.14.4 standard library. The recorded replays ran on Linux x86-64 as one computation process.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/replay.py --out replay
nice -n 10 python3 -I -B redteam-1/check_boundary.py
cmp replay/counterexample-certificates.json data/counterexample-certificates.json
cmp replay/genus-two-search.json data/genus-two-search.json
cmp replay/control-counts.json data/control-counts.json
cmp replay/coefficients.csv data/coefficients.csv
```

The independent check constructs divisor rows by a filtration of the dual direct image, followed by exact rational row reduction. It tests 7,716 pole-order multisets, with 16 balanced and 7,700 unbalanced signatures, plus 25 additional assertions. The replay's 2,871-signature rectangle has 10 zeros. A separate family certificate includes the case of order 12 with 275 simple poles, outside that rectangle. Add `--benchmark` for the optional timing and modular-search output. Benchmark timings and memory readings depend on the machine.

The mathematical text is licensed under CC BY 4.0 and the code under Apache-2.0.
