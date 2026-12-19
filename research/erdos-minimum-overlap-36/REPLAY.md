# Reproducibility Guide: `erdos-minimum-overlap-36` (Edition v1.0)

## 1. Exact Zero-Float Verification (Primary + Clean-Room Blind Referee)

Requires POSIX shell and Python 3.10+ (optional system `libgmp.so.10` `__gmpn_mul` solely for fast exact 64-bit integer limb multiplication, with pure-Python fallback).

```bash
ulimit -v 1600000
bash verify/replay.sh
```

What this runs:
1. **Patched primary exact verifier (`verify/certificate/replay.sh`):** Contains the Striker R3 one-token soundness fix at `verify.py:143` (`ceil(18*error)` -> `ceil(18*BASE*error)`, `BASE = 2^80`). Checks all `6` preliminary rows, `112` guards (`4,948` cubic-Bernstein pair cuts), `1,383` leaves (minimum margin `10,558,217e-18 > 0`), and all `7,012,351` overlap knots of `upper.xz` (`N = 3,506,176`, `Q = 2^53`). Exits `0` in `~43.14 s` (`656,240 KiB` peak RSS).
2. **Independent clean-room blind referee (`verify/verify_overlap_blind.py`):** Zero shared code or imports; re-verifies the lower-bound cover (confirming `10,558,217.11e-18`) and all `7,012,351` overlap knots via autocorrelation and prefix sums with exact Parseval checksums. Exits `0` in `~107.95 s` (`707,440 KiB` peak RSS).

## 2. SHA-256 Checksums

- `verify/certificate/lower.xz`: `e427566e3fef222ef9c1fb4f58de7ed0d97f150384094aa86614e1edb02f6327`
- `verify/certificate/upper.xz`: `cb10314eea5567fdf4b6804443f0d89cc65ba27f968e9dc1038bd5a0b2aec2c2`
- `verify/certificate/verify.py`: `2d828b1c435761735d53e9383d6798088d0e7b1fd234a1fb6a297d933d465344`
- `verify/certificate/replay.sh`: `32ae7e993339620ded2af4201c72a587b27f12c3002a3e9a3868f58bfbc2d417`
- `verify/verify_overlap_blind.py`: `f0a4c5772689a4976c25aae2adee9e7e0bace0612a83daf9025e98f81670ae7d`

## 3. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
