# Disproof of the PPT^3 Conjecture and Unbounded Entanglement-Breaking Indices for Finite-Dimensional IPT Quantum Channels

**Author:** Tomás Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `thomas.correia.dc@gmail.com`)
**Edition:** Version 1.0 (12 December 2026; DOI [10.5281/zenodo.25118710](https://doi.org/10.5281/zenodo.25118710); concept DOI [10.5281/zenodo.25118709](https://doi.org/10.5281/zenodo.25118709))

## Contents

- `paper.tex` / `paper.pdf`: Complete self-contained 24-page LaTeX manuscript and compiled PDF establishing four main theorems:
  1. **Theorem 1 (Disproof of complex and real $\mathrm{PPT}^3$ and $\mathrm{IPT}^3$, exact index $4$):** Constructs an explicit trace-preserving finite-dimensional IPT (hence PPT) quantum channel $\Phi \colon M_d(\mathbb{C}) \to M_d(\mathbb{C})$ with exact parameters $t = 2$, $L = 100$, $h = 176$, $m = 2^{176}$, $G = 2m + 1$, $N = 2^{178} + 2$, $n = 2 + GmL$, $d = 2 \cdot 10^N + 6^N + n + 1$, satisfying $J(\Phi) \succeq 0$, $J(\Phi)^{\Gamma_1} = J(\Phi)^{\Gamma_2} = J(\Phi)$, and $\operatorname{Tr}_2 J(\Phi) = I_d$, together with an explicit real symmetric complex-block-positive witness $W$ evaluating to $\operatorname{Tr}(W J(\Phi^3)) = -1$, while $\Phi^4$ collapses to a single pure state. A $1280$-bit dyadic substitution yields a purely rational channel $\Phi'$ in the exact same dimension $d$ with pairing error at most $2^{-200}$ and exact entanglement-breaking index $4$ over both $\mathbb{C}$ and $\mathbb{R}$.
  2. **Theorem 2 (Unbounded entanglement-breaking indices over $\mathbb{C}$ and $\mathbb{R}$):** Via a self-contained purely rational induction initialized at the qubit identity channel ($D = 2$, $\alpha = 1/32$) and combining diagonal filtering, color hitting sets ($C = 2D - 1$), color-masked inverse Gram decompositions, orthogonal active/inactive branches, Walsh-rotated control rows, and simultaneous partner selection, constructs for every integer $k \ge 3$ a single rational trace-preserving IPT (hence PPT) channel $\Phi_k$ whose $k$-th power is provably entangled over both $\mathbb{C}$ and $\mathbb{R}$ (with explicit rational witness pairing $-1$) and whose $(k+1)$-th power collapses to a scalar sink (exact index $k + 1$). This disproves $\mathrm{PPT}^k$ and $\mathrm{IPT}^k$ for every $k \ge 3$ and proves that no dimension-independent upper bound exists on the entanglement-breaking index of finite-dimensional PPT or IPT channels.
  3. **Theorem 3 (Unital strictly positive definite rational IPT variants):** Lifts the rational cubic channel ($k = 3$) and every rational depth-$k$ channel ($k \ge 3$) to a rational unital trace-preserving IPT channel $\Theta_r$ with strictly positive definite Choi matrix $J(\Theta_r) \succ 0$ and the exact same entanglement-breaking index $k + 1$ over both $\mathbb{C}$ and $\mathbb{R}$.
  4. **Theorem 4 (Fixed-dimension upper bound and local compression obstructions):** Proves that every real IPT channel in dimension $d \ge 2$ has entanglement-breaking index at most $d - 1$ (and any entangled $k$-step real IPT composition requires every intermediate and endpoint dimension $d_i' \ge k + 2$), proves that every nonzero proper local compression of the dimension-ten exterior-square composite $H$ contains a nonzero complex product vector in its range (and a nonzero real product vector in dimension $9 \times 9$), and shows that any real IPT four-variable pencil whose exterior lift admits a common null vector splits so that entanglement can occur only in a $(6, 6, 6)$ block.
- `verify/lean4/`: Complete end-to-end pure-kernel Lean 4.33.1 / Mathlib formalization (`PPTkUnbounded`, `3,290` library LOC across `32` Lean files, zero `sorry`, zero `native_decide`, `-DwarningAsError=true`, `autoImplicit = false`, `14/14` audited declarations strictly standard axioms: 14/14 on `[propext, Classical.choice, Quot.sound]`). See [verify/lean4](https://github.com/Toolbloxindex/solved-problems/tree/main/research/pptk-unbounded-eb-index/verify/lean4), [STATEMENT_CHECK.md](https://github.com/Toolbloxindex/solved-problems/blob/main/research/pptk-unbounded-eb-index/verify/lean4/STATEMENT_CHECK.md), and [VERIFICATION.md](https://github.com/Toolbloxindex/solved-problems/blob/main/research/pptk-unbounded-eb-index/verify/lean4/VERIFICATION.md).
- `verify/verify_ppt3_deep.py`: Standalone zero-float Python 3 verification script (1,771 lines, Python 3.10+, standard library only: exact arbitrary-precision integers, `fractions.Fraction`, exact multivariate rational polynomials, formal noncommuting operator words, and explicit `require()` checks active under `-O`).

## Reproducing Verification and PDF Build

### 0. Re-verify the Lean 4.33.1 formalization

From inside `verify/lean4/` (with Lean 4.33.1 / elan installed):

```bash
lake exe cache get && lake build
```

### 1. Run the zero-float exact verifier

Requires Python 3.10 or later (standard library only):

```bash
# Default mode (~3.6 s): all algebraic, rational, inductive, unital, and obstruction checks
python3 -I -B -O verify/verify_ppt3_deep.py

# Full dense tensor-factor verification (~23.5 s): adds all 100,000,000 two-slot entries,
# 337 x 337 encoded local transfer through power 4, 35-point kernel grid, concrete
# 1280-bit rational question (g, 0), and all 216 first-stage color blocks
python3 -I -B -O verify/verify_ppt3_deep.py --dense

# Independent qubit-initialized rational proof of Theorems 2 and 3 (~0.7 s)
python3 -I -B -O verify/verify_ppt3_deep.py --rational-only --dense
```

Every mode exits with status `0` and prints `COMPLEX_PPT3_DISPROVED` after passing all checks.

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`, `amsart`, `tikz`, `booktabs`, `hyperref`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Transparency Note

AI mathematical reasoning tools assisted with proof development, independent cross-family adversarial auditing, exposition, Lean 4 formalization, and verification scripting. Theorems 1, 2, and 3 (`ppt3_disproved_real/complex`, `pptk_unbounded_index_real/complex`, `unital_posdef_unbounded_index`, `no_uniform_eb_bound`) are formally verified end-to-end symbolically in pure-kernel Lean 4.33.1 against Mathlib (`0df444a360eaa60ab8c11dca51a86af692955474`), with zero `sorry`, zero `native_decide`, zero warnings, and `14/14` audited declarations depending strictly on standard axioms (14/14 on `[propext, Classical.choice, Quot.sound]`), alongside the independent zero-float verifier `verify/verify_ppt3_deep.py`. Independent human specialist peer review remains pending, and the author takes full responsibility for the mathematical content.
