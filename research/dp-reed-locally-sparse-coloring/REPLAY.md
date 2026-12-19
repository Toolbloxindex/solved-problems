# Exact Rational Verification Replay

This directory contains the standalone, zero-floating-point verification bundle for **Reed's Inequality and Locally Sparse Bounds for Correspondence Coloring** (`dp-reed-locally-sparse-coloring`).

## Requirements

* Python 3.10 or newer (standard library only: `fractions.Fraction`, `math.isqrt`, `math.factorial`, `ast`, `pathlib`)
* POSIX shell (`bash`)
* Under 40 MiB RAM and roughly 35 seconds of single-core CPU time

## Replay Command

Run from the root of this release directory:

```bash
bash verify/replay.sh
```

## What `verify/replay.sh` Checks

1. **Static AST zero-float and hygiene gate:** Parses `verify/certificate/check.py` and `verify/verify_dp_reed_blind.py` with Python's `ast` module and asserts zero `float` literals, zero `float` references, zero em dashes, zero triple hyphens, and zero scratch paths.
2. **Primary exact rational certificate (`verify/certificate/check.py`):** Builds a directed integer table of `exp(-x)` on `[0, 5]` at mesh step `10^-5` from scratch, computes the weighted defect-potential lower bound `P(1)/alpha` across all 850 mesh intervals (`0.15 <= alpha <= 1`, with analytic `1/2` below `0.15`), verifies all four correspondence-Reed priority inequalities across `200 x 1000` bands, and verifies the locally sparse correspondence-coloring inequality across all `1000` sparsity bands (`0.42s - 0.125s^2`).
3. **Independent clean-room Taylor verifier (`verify/verify_dp_reed_blind.py`):** Re-implements every scalar check, potential mesh, and interval inequality with zero shared code, replacing the iterative exponential mesh with independent alternating Taylor-series enclosures on `321` anchors at step `1/64` (scale `10^16`, max bracket width `10^-10`).

## Certified Minimum Margins (units of `10^-10`, threshold `5,000,000`)

| Test | Primary margin | Band | Clean-room Taylor margin | Band |
| :-- | --: | --: | --: | --: |
| Reed (6.3) first, weighted | `8,590,498` | `140` | `8,629,555` | `140` |
| Reed (6.3) second, weighted | `10,554,811` | `141` | `10,649,044` | `141` |
| Reed (6.3) first, unweighted | `17,914,729` | `0` | `17,917,753` | `0` |
| Reed (6.3) second, unweighted | `66,830,094` | `199` | `66,838,628` | `199` |
| Locally sparse (6.4) second | `18,906,824` | `616` | `18,947,992` | `617` |

## File Integrity (SHA-256)

* `paper.pdf`: `b1fea386ce1f7591e5ba3f6a8c11722c3d79a7d72757149e6ce2f6d7e7f5e9d4`
* `verify/replay.sh`: `ef384e47270684dbfeed11bf3c59bb5fdc3a67e2771a90562a09c15d7bf26426`
* `verify/certificate/check.py`: `3cab940c8b3c54cfd86c12f1a8fa24283293e82f822e72047a91f33c93f6c341`
* `verify/verify_dp_reed_blind.py`: `6ec1def62c99b417fe18aa0a583189f66a4c7d23860f107de8e22c6abd0f9959`
