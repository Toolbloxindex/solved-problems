# Verification Replay Record

## Environment & Entry Point

- Entry point: `bash verify/replay.sh`
- Requirements: Python 3.10+ standard library only (100% integer arithmetic, zero floats, zero `Fraction`, zero true `/`, zero external solvers, `ulimit -v 1600000`)
- Bundle size: `18.7 MB` compressed (`tree.xz`: `18,700,788` bytes; decompressed: `82,606,324` bytes)

## Stages Executed by `bash verify/replay.sh`

1. **Primary exact integer certificate suite (`verify/certificate/verify.py`):**
   - Observed replay: exit `0`, `93.9 s`, peak RSS `207.3 MiB`.
   - Verified counts:
     - Polygon leaves by block (`0..9`): `97059 58230 40954 26536 62202 30525 17225 15774 3753 7467`
     - Total polygon leaves: `359,725`; fans: `1,208,424`; link leaves: `4,430` (destinations `4..9`: `55 1407 41 1838 955 134`); splits: `364,145`; max depth: `71`
     - Verified strict lower bound: `838200 / 1000000` (`4191/5000 = 0.8382`)
   - Section 8 exact area enclosures (`/ 10^10`):
     - `()` (6 regular): `8379289032 .. 8379289334`
     - `(13, 15, 17)` (9 regular): `8380850444 .. 8380850747` (`< 0.838086`)
     - `(770,)`: `8379868517 .. 8379868820` (`< 0.8380`)
     - `(850,)`: `8379289061 .. 8379289363` (`< 0.8380`)
     - `(770, 850)`: `8391810885 .. 8391811188` (`> 0.8382`)

2. **Independent clean-room blind verifier (`verify/verify_lebesgue_blind.py`):**
   - Zero shared code with `verify/certificate/verify.py`, zero floats, zero `/` operators.
   - Observed replay: exit `0`, `96.7 s`, full exact replay of `tree.xz` matching all block counts, links, `P_770`/`P_850` all-pairs `dist^2 <= S^2`, asymmetric `Q_770`/`Q_850` convexity and edge lengths, all `2,049` `R_3` cutoff directions, and all `8` Section 8 decimal enclosures to the last digit.

## SHA-256 Digests

| File | SHA-256 |
| :-- | :-- |
| `paper.pdf` | `7c22c6543a70a46753b385c8c578fc912cc6a5f6289e498f9203b6a4405b636f` |
| `verify/verify_lebesgue_blind.py` | `31bb939b0f82d39f670212b1cb0aec398e472b09ce0e7dd826b6956b5e745a9c` |
| `verify/certificate/verify.py` | `9cd3d5fd97e4ffb56d0d3aae96fd5d72ee4dc85237889fafd203e07a955a3f78` |
| `verify/certificate/tree.xz` | `162fcdc7504748b41a5f5bdee657f2e18960f3c5d9dc459d0005f127dbbd78ef` |
| `verify/certificate/replay.sh` | `e3a7c05c23a4c0585635e6a1016a545c6b02c9fc7a21ce0b91c83a5fc97ed289` |
