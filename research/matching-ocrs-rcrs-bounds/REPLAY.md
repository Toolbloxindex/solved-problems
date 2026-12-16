# Reproducibility Guide: `matching-ocrs-rcrs-bounds`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_matching_ocrs.py
# Expected: 92b82856bc74484ddebd3a509b014252402f03a8a8268bab832fc8b1912b92cc

prlimit --as=235000000:235000000 -- python3 -I -B verify_matching_ocrs.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_matching_ocrs.py
```

Expected result:
- Exit code `0`, `150,717` exact integer/rational checks (literature Taylor enclosures for `C_G`, `C_B`, `beta`, `gamma`; two-stage triangle-free Gibbs bootstrap at `379/1000`; exact discrete and continuous-time DP agreement and Gibbs coordinate-update invariance across all 8 small graphs `P_3, P_4, K_3, C_4, K_4, K_{2,2}, K_{2,3}, K_2`; 31-box exact de Casteljau Bernstein potential certificate and finite prime `K = 1000003` adversarial upper bound `< 193/500 = 0.386`; and exact multivariate tensor Bernstein certificates at degrees `(30, 40, 85)` for general RCRS `243/500 = 0.486` and `(0, 120, 110)` for triangle-free RCRS `123/250 = 0.492`), `0` failures (`~4.9s`, peak RSS `17.5 MiB`).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
