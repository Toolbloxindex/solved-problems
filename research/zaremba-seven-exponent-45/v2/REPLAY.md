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
