# Reproducibility Guide: `grothendieck-real-17740` (Edition v3.0: `K_G^R >= 1000000000000/563515105477 > 1.774575322437057`)

## 1. Exact Zero-Float Verification (Primary + 100% Exhaustive Clean-Room Blind Referee)

Requires POSIX shell and Python 3.10+ (standard library only; zero external dependencies).

```bash
ulimit -v 1600000
bash verify/replay.sh
```

What this runs:
1. **Primary exact dyadic-interval verifier (`verify/certificate/replay.sh`):** 10 workers, `H = 2^288` integer intervals, verifies `37` fibre forms (`17` cubic, `2,442` intervals), `5,955` unique Gaussian panels, `1,039` gap-free continuum rectangles covering `[0, 1] x [0, 2]`, and **`860,636` strictly positive rational pivots**. Exited `0` in `132.85 s` (`436,460 KiB` peak RSS).
2. **Independent clean-room blind referee (`verify/verify_kg177457_blind.py`):** Zero shared code or imports, `S = 2^352`, Störmer `pi` Gaussian-integer proof, positive-term Kummer Gaussian series, 100% exhaustive across all `5,955` panels (`23.61 s`), `37` forms (`37/37` exact cap matches, `843.80 s`, max `171,500 KiB` VmHWM), and `1,039` rectangles / `858,214` cover pivots (`47.30 s`, `33,400 KiB` VmHWM).

Expected output:
```text
PASS  K_G(real) >= 1000000000000/563515105477 > 1.774575322437057
```

## 2. SHA-256 Checksums

- `verify/certificate/main.py`: `fd7a4c8346b14a4f03957fc6725e65b7869e1ef79ee1602ec68381fa188f500b`
- `verify/certificate/exact.py`: `4a6b83b11ab79356cd4178cb028d7415868db1335ef1ddec3a3d5f4d699bcd3e`
- `verify/certificate/fibres.py`: `13adb7f5b5e92ef67f70201a7db5cabd8d5709d97b9ef30cabdbe78985145fd3`
- `verify/certificate/game.py`: `7586b9c90cb99e6982aef862d300eaef1c0726232bd6fbeb729d6162e345f05e`
- `verify/certificate/grid.py`: `e1de82043c959bba1cf5dadc868e3d99efe5becea966008c78d2cd2ffcbc65dd`
- `verify/certificate/cover.txt`: `56593bf3546e4cbcf2a0b81b315b634cf43056a519c6a8e8ac6c933009069219`
- `verify/certificate/replay.sh`: `6559577174ed00cb7c560172388f3144d86ae30955b613ba8f110cde020ea34b`
- `verify/replay.sh`: `39365fdc1f8fe67528a89981ccf649e511c621dce0491561a2107097b0ee7ee8`
- `verify/verify_kg177457_blind.py`: `e00bb3ccd59a3d2d2e7d62671a68aadf5195d4785e2fc8e682f7590bc802c187`

## 3. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
