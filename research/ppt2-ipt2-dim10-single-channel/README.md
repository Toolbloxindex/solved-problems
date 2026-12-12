# A Rational IPT Quantum Channel in Dimension 10 with Entanglement-Breaking Index Three over Both Real and Complex Scalars

**Author:** Tomás Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `thomas.correia.dc@gmail.com`)
**Edition:** Version 1.0 (12 December 2026; DOI [10.5281/zenodo.25113569](https://doi.org/10.5281/zenodo.25113569); concept DOI [10.5281/zenodo.25113568](https://doi.org/10.5281/zenodo.25113568))

## Contents

- `paper.tex` / `paper.pdf`: Complete self-contained LaTeX manuscript and compiled 16-page PDF proving **Theorem 1**: there exists an explicit trace-preserving quantum channel $\Phi \colon M_{10}(\mathbb{R}) \to M_{10}(\mathbb{R})$ with a strictly positive definite rational Choi matrix (whose complexification acts on $M_{10}(\mathbb{C})$ with the same Choi matrix) such that:
  1. $J(\Phi) \succ 0$, $J(\Phi)^{\Gamma_1} = J(\Phi)^{\Gamma_2} = J(\Phi)$, and $\operatorname{Tr}_2 J(\Phi) = I_{10}$ (exact full-Choi-rank real IPT and complex PPT quantum channel).
  2. An explicit rational real symmetric entanglement witness $W \in M_{100}(\mathbb{Q})$ is block-positive on all complex product vectors and evaluates to $\operatorname{Tr}(W J(\Phi^2)) = -1$, proving unconditionally that $\Phi^2$ is neither $\mathbb{C}$-entanglement breaking nor $\mathbb{R}$-entanglement breaking.
  3. An explicit finite real separable decomposition of $J(\Phi^3)$ proves that $\Phi^3$ is entanglement breaking over both $\mathbb{R}$ and $\mathbb{C}$, so the entanglement-breaking index of $\Phi$ is exactly $3$.
  4. By direct-sum extension (Corollary 1.1), both Christandl's complex $\mathrm{PPT}^2$ conjecture and the real and complex $\mathrm{IPT}^2$ conjecture of Chiribella, Davidson, Paulsen, and Rahaman (Conjecture 9.7, arXiv:2207.02510) fail in every local dimension $d \ge 10$, lowering the smallest known single-channel dimension from $14$ (following earlier constructions in dimensions $21, 17, 16, 15$) down to $d = 10$.
- `verify/lean4/`: Complete end-to-end pure-kernel Lean 4.33.1 / Mathlib formalization (`PPT2Dim10`, `12,325` library LOC across `69` Lean files, zero `sorry`, zero `native_decide`, `-DwarningAsError=true`, `autoImplicit = false`, `60/60` audited declarations strictly standard axioms: 60/60 on `[propext, Classical.choice, Quot.sound]`). See [verify/lean4](https://github.com/Toolbloxindex/solved-problems/tree/main/research/ppt2-ipt2-dim10-single-channel/verify/lean4), [STATEMENT_CHECK.md](https://github.com/Toolbloxindex/solved-problems/blob/main/research/ppt2-ipt2-dim10-single-channel/verify/lean4/STATEMENT_CHECK.md), and [VERIFICATION.md](https://github.com/Toolbloxindex/solved-problems/blob/main/research/ppt2-ipt2-dim10-single-channel/verify/lean4/VERIFICATION.md).
- `verify/verify_quantum_ppt.py`: Standalone zero-float Python 3 verification script (standard library only: exact integer and `fractions.Fraction` arithmetic, zero external packages, zero floating-point operations, explicit `require()` checks that remain active under `-O`) verifying:
  - the 15 exterior-lift pairs $(F_k, G_k)$, simultaneous $3 \times 3$ block symmetrization via $X, Y, J_m$, exact $t^0$ strip identities, exact IPT of the seed matrix $C$, and all $100$ strict Gershgorin row-dominance inequalities;
  - deterministic integer construction of $V$ ($V_{ii} > 0$), exact rational $LDL^T$ factorization of $R_0$, exact IPT of $L$, and $\Lambda_{L^j}^*(B^T B) = \kappa^j B^T B$ for $j = 1, 2, 3$;
  - prefix-shared fraction-free Bareiss positivity on all $\binom{16}{10} = 8{,}008$ full $10 \times 10$ subsets and all $\binom{16}{7} = 11{,}440$ trailing $7 \times 7$ subsets, exact complex pigeonhole inequalities, and exact rational pairing $-28{,}942 < \rho < -28{,}942 + 2^{-16}$ giving $\operatorname{Tr}(W J(\Phi^2)) = -1$;
  - exact weight verification and rank-one restored product completions over all $15^3 = 3{,}375$ masked triples, exact $LDL^T$ and $7 \times 7$ Kronecker checks for all four disjoint diagonal reserves, and all $10{,}000$ exact integer cross-multiplied inequalities $100|(E_0)_{uv}| < r_u r_v$ certifying separability of $J(\Phi^3)$.

## Reproducing Verification and PDF Build

### 0. Re-verify the Lean 4.33.1 formalization

From inside `verify/lean4/` (with Lean 4.33.1 / elan installed):

```bash
lake exe cache get && lake build
```

### 1. Run the zero-float exact verifier

Requires Python 3.10 or later (standard library only, ~16 seconds):

```bash
python3 -I -B -O verify/verify_quantum_ppt.py
```

Expected output:

```text
PASS  Uniform spectral bounds on [8008, 11440] subsets. Product gap >= 2^-120.
PASS  Matched all 15 pairs. Both PTs fixed. Gram plus positive correction.
PASS  d = 10. Exact CP by Gram, Gershgorin and LDL. Both PTs fixed.
PASS  Tr_out J(Phi) = I by congruence with the invertible factor B.
PASS  -28942 < raw pairing < -28942 + 2^-16.
PASS  Tr(W J(Phi^2)) = -1 over both fields.
PASS  Cube. Exact product completions, four diagonal reserves and 10000 bounds.
PASS  Entanglement-breaking index exactly 3 over R and C.
```

Optional flags:

- `python3 -I -B -O verify/verify_quantum_ppt.py --raw`: additionally prints the exact unnormalized rational pairing $\rho$.
- `python3 -I -B -O verify/verify_quantum_ppt.py --dense`: additionally expands the full $100 \times 100$ physical matrices $J(\Phi)$, $J(\Phi^2)$, and $W$, checks $\operatorname{Tr}_2 J(\Phi) = I_{10}$ directly, squares the full $100 \times 100$ superoperator without symmetric-pair reduction, and recomputes $\operatorname{Tr}(W J(\Phi^2)) = -1$ (uses `python-flint` if installed, or pure Python integers otherwise).

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`, `amsart`, `tikz`, `booktabs`, `hyperref`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Transparency Note

AI mathematical reasoning tools assisted with proof development, independent cross-family adversarial auditing, exposition, Lean 4 formalization, and verification scripting. Theorem 1 (`dimension_ten`, `pairing_rational`, `cube_rank_one`, `eb_index_real/complex`, and `operational_index_real/complex`) is formally verified end-to-end in pure-kernel Lean 4.33.1 against Mathlib (`0df444a360eaa60ab8c11dca51a86af692955474`), with zero `sorry`, zero `native_decide`, zero warnings, and `60/60` audited declarations depending strictly on standard axioms (60/60 on `[propext, Classical.choice, Quot.sound]`), alongside the independent zero-float verifier `verify/verify_quantum_ppt.py`. Independent human specialist peer review remains pending, and the author takes full responsibility for the mathematical content.
