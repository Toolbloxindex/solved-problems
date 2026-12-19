# Reproducibility Guide: `grothendieck-real-17740` (Edition v2.0: `K_G^R >= 1000000/563539 > 1.774500078965253`)

## 1. Exact Zero-Float Verification (Primary + 100% Exhaustive Clean-Room Blind Referee)

Requires POSIX shell and Python 3.10+ (standard library only; zero external dependencies).

```bash
ulimit -v 1600000
bash verify/replay.sh
```

What this runs:
1. **Primary exact dyadic-interval verifier (`verify/certificate/replay.sh`):** 7 workers, `H = 2^288` integer intervals, verifies `1,960` unique Gaussian panels, `44` fibre forms (`2,590` intervals: `2,391` `mirror`, `199` `slopes`), `625` gap-free continuum rectangles tiling `[0, 1] x [0, 2]`, and **`440,933` strictly positive rational pivots** (min lower endpoint `~2.00e-10 > 0`). Exits `0` in `~139.46 s` (`478,560 KiB` peak RSS).
2. **Independent clean-room blind referee (`verify/verify_kg17745_blind.py`):** Zero shared code or imports, `S = 2^320`, Störmer `pi`, 10 workers, 100% exhaustive across all `1,960` panels, `44` forms, `2,590` intervals, `625` rectangles, and `440,933` pivots plus `8/8` negative controls. Exits `0` in `~292.29 s` (`57,760 KiB` peak RSS).

Expected output:
```text
PASS  K_G(real) >= 1000000/563539 > 1.774500078965253
```

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
