# Reproducibility Guide: `chromatic-zeros-below-367-cubic-594`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_chromatic_zeros_new.py
# Expected: e46476cb97a0f3680181ba22169cbe3c814284cd9e252ad339031da240356f83

prlimit --as=235000000:235000000 -- python3 -I -B verify_chromatic_zeros_new.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_chromatic_zeros_new.py
```

Expected result:
- Exit code `0`, `8,138` exact integer/rational checks across `216` contiguous phase bins, `0` failures (`~16.3s`, peak RSS `14,624 KiB`).
- Certifies all six bounds simultaneously: $\Delta \le 3$ (`5.94`), $\Delta \le 4$ (`9.63`), $\Delta \le 5$ (`13.32`), $\Delta \le 6$ (`16.99`), general weighted (`3.67`), and triangle-free weighted (`3.65`).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
