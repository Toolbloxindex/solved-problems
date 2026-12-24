# Reproducibility Guide: `lebesgue-universal-cover-upper-08440809-sprague` (Edition v2.0)

## 1. Exact Zero-Float Verification (Primary + Clean-Room Blind Referee)

Requires POSIX shell and Python 3.10+ (standard library only; zero external dependencies).

```bash
ulimit -v 1600000
bash verify/replay.sh
```

What this runs:
1. **Primary exact verifier (`verify/certificate/replay.sh`, `SCALE = 10^48`):** Verifies all `242` Sprague corner cuts (`121` per corner in `proper.xz`), `484` cut LP duals, `1,152` `SE(2)` angular cells (`det = +1`), `256` order-9 `E(2)` curve cells, `512` full-circle rotation cells, and both strict area bounds in `~4.56 s` (`14,768 KiB` RSS).
2. **Independent clean-room blind referee (`verify/verify_leb_step3_blind.py`, `S = 2^320`):** Zero shared code, zero `math`/`numpy`/`scipy`/`decimal`/`fractions`, zero floats, zero `/` AST nodes. Checks `13,148` strict inequalities (`14.42 s`) plus `13/13` negative controls (`23.20 s`, `48,904 KiB` overall peak RSS).

## 2. SHA-256 Checksums

- `verify/certificate/verify.py`: `07c2fafbf8938dfb33fcedcae060d9721fcb32bd124f24ad02aa4c2fcd989d37`
- `verify/certificate/proper.xz`: `4bdeb1ab79515d768547586c2d1651781c9a6151dc0782218faff5808bda332e`
- `verify/certificate/replay.sh`: `189fe8b649296b7eef7dd854e4c9a1791f0f92670c2a66d60f2999fc4817bf53`
- `verify/verify_leb_step3_blind.py`: `c09e804594ce0f8437afb10aed38a5b48ae6ee0fda42b81b7e8552b07184e4be`
- `verify/replay.sh`: `48870956931cafac8122a211b44b2e1424d030927f11b836bb34ffb1f06238a0`

## 3. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
