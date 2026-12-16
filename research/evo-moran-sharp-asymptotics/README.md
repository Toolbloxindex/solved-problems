# Sharp Asymptotics of Minimum Fixation Probability and Optimal Amplification Speed in Evolutionary Graph Theory

**Author:** Tomás Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `thomas.correia.dc@gmail.com`)
**Edition:** Version 2.0 (16 December 2026; DOI [10.5281/zenodo.25260294](https://doi.org/10.5281/zenodo.25260294); concept DOI [10.5281/zenodo.25120527](https://doi.org/10.5281/zenodo.25120527))

## Overview

This package contains the complete self-contained 34-page AMS journal (`amsart`) LaTeX manuscript, compiled PDF, embedded and standalone vector figures, standalone zero-float Python 3 verification script, and exact rational CSV certificate tables for the undirected birth-first Moran process (Bd) with uniform initialization at fixed mutant fitness $r > 1$.

### Main Results

1. **Exact asymptotic order of minimum fixation probability (Sections 2 to 7):** Over all simple connected undirected unweighted graphs of order $n$, the minimum fixation probability $p_n(r)$ satisfies
   $$p_n(r) = \Theta_r\!\left(\frac{\sqrt{\log n}}{n}\exp\!\big(2\sqrt{I_r\log n}\big)\right),$$
   where $A_r(x) = u + \sqrt{u^2 - 1}$ with $u = r - (r - 1/r)x/2$ and $I_r = \log A_r(0) + \tfrac{1}{2}\int_0^1 \log A_r(x)\,dx$. This closes the previous gap between the $n^{-1}\exp(c_r(\log n)^{1/3})$ universal lower bound and the $O_r(n^{-1/2})$ upper bound of Goldberg, Lapinskas, and Richerby (2018/2020), identifies both the exact constant $I_r$ and the $\sqrt{\log n}$ prefactor, shows that every power $n^{-\alpha}$ ($0 < \alpha < 1$) is attained up to constants with optimal edge count $\Theta(n^{1+\alpha})$, gives an explicit fitness-independent sequence achieving $n^{-1+o(1)}$ for every fixed $r > 1$, and proves sharp two-fitness rigidity with optimal constant $I_{r,R} > I_r$ (attaining the optimal constant at $r$ forces $n\rho_G(R)$ to grow at least polynomially for every fixed $R > r$).
2. **Matching optimal speed and sparsity trade-off for strong amplifiers (Section 9):** For extinction probability $\varepsilon = 1 - \rho_G(r)$ bounded away from $1$, mean absorption time $A_G$ and conditional fixation time $F_G$ (in individual Bd steps) satisfy $A_G, F_G = \Omega_r(n \log n / \varepsilon^2)$. An explicit fitness-independent family of simple connected undirected unweighted graphs achieves $\varepsilon = \Theta_r(1/b)$, $A_G, F_G = \Theta_r(n b^2 \log n)$, and optimal edge count $|E| = \Theta(n b)$ across the full attainable range $b^2(b + 3) \le n$, reaching $\Theta_r(n^{5/3}\log n)$ steps at the optimal extinction scale $\varepsilon = \Theta_r(n^{-1/3})$.
3. **All-order depth-two law and weak-selection limit (Sections 8 and 10):** Certifies exact rational fixation enclosures, polynomial interval sign certificates on $1 < r \le 1001/1000$, and exact amplifier time brackets at all orders $20 \le n \le 500$, extends the depth-two family to all $n \ge 20$, and proves its joint weak-selection limit $n\rho_{D_n}(1+s) - 1 = [\mathcal{F}((3307/63)sB) - 1](1 + O(s + 1/B))$.

## Contents

- `paper.tex` / `paper.pdf`: Complete self-contained 34-page AMS journal (`amsart`) LaTeX manuscript (with all three TikZ figures embedded directly) and compiled PDF.
- `figures/`: Standalone SVG copies of the three manuscript figures (`suppressor.svg`, `clique-comparison.svg`, `amplifier.svg`).
- `verify/verify_evo_moran.py`: Standalone zero-float Python 3 verification script (2,780 lines, Python 3.10+, standard library only: exact arbitrary-precision integers, `fractions.Fraction`, exact Markov kernel checks, exact linear systems, capped ancestral residuals, and polynomial interval certificates).
- `verify/certificates.csv`: Exact rational suppressor and weak-selection certificate table across orders $n = 20$ through $500$.
- `verify/amplifier_certificates.csv`: Exact rational amplifier kernel, gate-expansion, extinction, and step-time certificate table across orders $n = 20$ through $500$.
- `verify/lean4/`: Complete end-to-end Lean 4.33.1 formalization (`EvoMoranAsymptotics`, 99 `module`-compliant files, 10,312 LOC, zero `sorry`, zero `native_decide`, 109/109 audited declarations strictly `[propext, Classical.choice, Quot.sound]`), with [`STATEMENT_CHECK.md`](verify/lean4/STATEMENT_CHECK.md) and [`VERIFICATION.md`](verify/lean4/VERIFICATION.md).

## Reproducing Verification and PDF Build

### 1. Run the zero-float exact verifier

Requires Python 3.10 or later (standard library only). Run **without `-O`** so that all assertion checks execute (the script enforces `if not __debug__: raise RuntimeError(...)`):

```bash
python3 -I -B verify/verify_evo_moran.py --csv verify/certificates.csv --amp-csv verify/amplifier_certificates.csv
```

The script exits with status `0`, prints `PASS` after all exact checks (~92 seconds), and reproduces `certificates.csv` and `amplifier_certificates.csv` identically. Omitting `--csv` and `--amp-csv` runs the same verification suite without writing CSV output.

### 2. Replay the Lean 4 formalization

Requires Lean 4.33.1 (`elan` / `lake`):

```bash
cd verify/lean4
lake exe cache get
lake build
```

All 99 project modules build with zero warnings (`-DwarningAsError=true`) and `AxiomsCheck.lean` prints strictly `[propext, Classical.choice, Quot.sound]` for all 109 audited declarations.

### 3. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`, `amsart`, `amsaddr`, `lmodern`, `tikz`, `booktabs`, `longtable`, `hyperref`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Transparency Note

AI mathematical reasoning tools assisted with construction discovery, proof development, independent adversarial auditing, exposition, and exact verification scripting. Every finite algebraic identity, exact Markov kernel check, pair-system bound, capped ancestral residual, polynomial interval sign certificate, and rational enclosure is verified independently without floating-point arithmetic by `verify_evo_moran.py`. The main asymptotic suppression, two-fitness rigidity, universal suppression, and optimal strong-amplifier speed theorems are independently machine-checked end-to-end in Lean 4.33.1 (`verify/lean4/`, 99 files, 10,312 LOC, 109/109 standard axioms). Independent human specialist peer review remains pending, and the author takes full responsibility for the mathematical content.
