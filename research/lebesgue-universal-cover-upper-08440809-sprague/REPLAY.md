# Reproducibility Guide: `lebesgue-universal-cover-upper-08440809-sprague`

## 1. Exact Zero-Float Verification (Primary + Clean-Room 80-Digit Blind Referee)

Requires POSIX shell and Python 3.10+ (standard library only; zero external dependencies).

```bash
ulimit -v 1600000
bash verify/replay.sh
```

What this runs:
1. **Primary exact integer verifier (`verify/certificate/verify.py`):** Exits `0` in `~6.84 s` (`12,964 KiB` peak RSS); `0` floats; `12/12` adversarial controls rejected.
2. **Independent clean-room blind referee (`verify/verify_leb_upper_blind.py`):** Zero shared code or imports; 80-digit outward-rounded `decimal.Decimal` intervals + exact `Fraction` cross-checks; explicit `det = +1` orthogonality check on every `SE(2)` motion; exits `0` in `~19.33 s` (`26,128 KiB` peak RSS); `9/9` negative controls rejected.

Expected bounds certified:
```text
CERTIFIED a_E < 8440809854371/10000000000000 = 0.8440809854371
CERTIFIED a_S < 84413770843518655/100000000000000000 = 0.84413770843518655
```

## 2. Checksums (SHA-256)

- `verify/certificate/verify.py`: `362770df8fafcb659af8964e8cfe7d19406de8a11215e369ccb7e4326bd9d6de`
- `verify/certificate/replay.sh`: `189fe8b649296b7eef7dd854e4c9a1791f0f92670c2a66d60f2999fc4817bf53`
- `verify/verify_leb_upper_blind.py`: `c02576ccd98244180e99352f2c93cd26245f48d91887e5de11e30b31ffbafe9b`
- `verify/replay.sh`: `86cfa9e91eaabb61738435115935ecbdec807871f86bfd5fc480e7f9d15705e1`

## 3. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
