# Reproduce the two-ray result

Extract this archive and work from its root. Verify the archive hash against the article
or the public metadata. The archive is split-licensed, with CC BY 4.0 for text and
Apache-2.0 for code, including Lean.

```sh
sha256sum -c data/stage2/SHA256SUMS
nice -n 10 python3 code/verify-stage2.py
nice -n 10 python3 redteam/stage2/independent.py
(cd lean && nice -n 10 lean SevenRays.lean)
```

The Python checks need no dependencies. The Lean command assumes an Elan shim on PATH
and uses the pinned v4.37.0-rc1 toolchain in `lean/lean-toolchain`. The two
kernel-checked existence theorems are `SevenRays.ray43` and `SevenRays.ray45`.
They quantify over every natural doubling index and certify the canonical Euclidean digits.
The written signed-numerator recurrence also has exact finite tests.

To rediscover the two seeds with the fixed-prefix search (optional):

```sh
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra code/twisted.cpp -o twisted
nice -n 10 ./twisted 43 17 0 1 fixed 73173037382640
nice -n 10 ./twisted 45 18 0 1 fixed 341124212927233
```

Use one process at a time. See RESULT-2.md for the claims, REDTEAM-2.md for the
independent AI review and STAGE-2.md for measured runs and source evidence.

## Replaying the independent checker from the sealed Zenodo archive

The independent checker compares the carried-forward exponent-45 seed with the version-1 note `RESULT.md`. Place the note from the version-1 archive next to `RESULT-2.md` before running the independent checker. The primary Python replay and the Lean proof can run as distributed. The original Zenodo file manifest and PDF remain available at the same DOI.

```sh
curl -fL 'https://raw.githubusercontent.com/Toolbloxindex/solved-problems/ec9c69c26a6cb176f655142acbd49ee99c1a2ae8/research/zaremba-seven-exponent-45/RESULT.md' -o RESULT.md
printf '%s  RESULT.md\n' '713fe55015c1d876aac8719188d12614163544aac859b91c5065709cdb6e16cb' | sha256sum -c -
nice -n 10 python3 redteam/stage2/independent.py
```
