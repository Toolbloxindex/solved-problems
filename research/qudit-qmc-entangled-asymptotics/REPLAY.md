# Reproducibility Guide: `qudit-qmc-entangled-asymptotics`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_qudit_qmc.py
# Expected: dd1e8a6c72edb68815dbc478a8222d77b0331cfa4d906459d5191ff78459702e

prlimit --as=235000000:235000000 -- python3 -I -B verify_qudit_qmc.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_qudit_qmc.py
```

Expected result:
- Exit code `0`, `289,898` exact integer/rational checks (exact completeness and qutrit word-space spectra, Cartan and transverse rotation statevector checks, 64-subset local checks, stationary walk and octopus operator inequalities, alternating-ensemble filter gain checks, fraction-free Schur elimination on all `325` height-3 qutrit blossom forms across `124` reduced graphs, all short-cycle integer arrays and long-cycle residue bounds, Machin $\pi$ and Hermite enclosures, all `3,225` qutrit interval boxes plus the `0.677` affine obstruction, exact metric certificates, and integer power checks for the $\Omega(\log\log d/\log d)$ walk ratio), `0` failures (`~6.0s`, peak RSS `21.3 MiB`).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
