# Deterministic Replay Record: `mms4-22-27-additive`

## Standalone Verification Commands

```bash
prlimit --as=235000000:235000000 python3 verify_mms4_22_27.py
prlimit --as=235000000:235000000 python3 -O verify_mms4_22_27.py
```

## Recorded Outputs and Digests

- **Script:** `verify_mms4_22_27.py` (484 lines, stdlib `itertools` only; 0 floats, 0 true-divisions, 0 `assert` statements)
- **Script SHA-256:** `c4bb182072c44138718fffd3bf407d6d5cbf5f8806b9625fcc68d04334f8c499`
- **Normal mode (`python3`):** exit `0`, elapsed `15.82s`, peak RSS `12,668 KiB` (`12.4 MiB`)
- **Optimized mode (`python3 -O`):** exit `0`, elapsed `15.73s`, peak RSS `12,700 KiB` (`12.4 MiB`)
- **Byte-identical stdout SHA-256:** `2fb068e26a61adc269d13d18878344ab0167a92f30876513bbab0cf336c2d817`

```text
Three agents | 48 splits, 518 certificates, 6 patterns, 36 covers
Step 2 | 154 certificates
Step 3A | 62 cases, 446 certificates
Step 3B | 10434 count tuples, 2235 survive, 3480 certificates
Verified 22 of 27 with 4080 four-agent certificates.
```

## Supplementary Validation

- All `4,080` four-agent LP leaf systems match the independently reconstructed leaf multiset bytewise (canonical sorted fingerprint SHA-256 `d0636bc7cb2b32c9066a84342453c01bfdfd5ac973f7b8585d4549f10ff6ddc3`).
- An external end-to-end Python harness additionally passed `10,144` four-agent adversarial instances (spanning zero-share branches, all Step 1-4 cases, all 15 pair categories, all 80 triple categories, and threshold perturbations around `4/5` and `22/27`) plus `1,200` isolated three-agent grid tests in exact cross-multiplied integer arithmetic with `0` failures.
