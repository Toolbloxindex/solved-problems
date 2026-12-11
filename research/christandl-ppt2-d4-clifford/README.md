# Open-Neighborhood Clifford-Symplectic Theorems for Christandl's Complex PPT^2 Conjecture in Dimension Four

**Author:** Tomás Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 3.0 (11 December 2026; DOI [10.5281/zenodo.25098858](https://doi.org/10.5281/zenodo.25098858); revising Version 2.0, [10.5281/zenodo.25091385](https://doi.org/10.5281/zenodo.25091385), and Version 1.0, [10.5281/zenodo.25076157](https://doi.org/10.5281/zenodo.25076157); concept DOI [10.5281/zenodo.25076156](https://doi.org/10.5281/zenodo.25076156))

## Contents

- `paper.tex` / `paper.pdf`: Complete self-contained 22-page LaTeX manuscript and compiled PDF developing the canonical `6 + 10` Clifford-symplectic splitting of `M_4(C)` and proving Lemmas 1.4-1.5 (singular-marginal Clifford matrix-ball inequality and master operator-ball separability criterion sharp on the Werner boundary in every `d >= 2`), Propositions 2.1 and 3.1, Corollaries 1.6 and 1.7, and eight unconditional theorems (Theorems A through H):
  - **Theorems A, B, Corollary 1.6, and Theorem C:** One-sided spin-factor x arbitrary PPT entanglement breaking, full 15-generator spectral-margin open neighborhoods strictly exceeding both the Gurvits-Barnum separable ball and Hildebrand's exact `4 x 4` absolute-PPT LMI, `GL_15(R)` mixing, rank-1-output obstruction, and low-birank / local-rank-3 compositions.
  - **Theorem D and Corollary 1.7:** Universal `m`-dimensional reduction-map PPT matrix-ball inequality, yielding a 5-line proof of Henry's qubit-wire theorem in arbitrary outer dimensions and the universal `d = 4` bound `S_F + S_E <= 3 F_0`.
  - **Theorem E:** One-sided open-neighborhood x arbitrary PPT partner theorem (`Theorem A+`, defeating the rank-1-output blind spot on one side) plus the pure-`sp(2)` dual (`Theorem A'`).
  - **Theorem F:** Cartan-deflated operator-ball criterion closing the squared Horodecki Hadamard private-bit channel `Horodecki_Pbit_R8^2` in exact closed form at operator-ball ratio `1`.
  - **Theorem G:** Six-line Universal Breuer-Hall complete-positivity and `O(5)`-rotated locally filtered witness no-go theorem for arbitrary PPT compositions `M_{d_1} -> M_m -> M_4`.
  - **Theorem H:** Sharp nonlinear `sp(2)` matrix-ball separability bound `S_E <= 2 F_0` and strict-interior `16 x 16` Gaussian-integer PPT witness `C_int` (`Tr = 80,034`) certified entangled while escaping CCNR (`< 1`), CMC (`< 0`), and Breuer-Hall (`> 0`).
- `verify/lean4/`: Complete end-to-end pure-kernel Lean 4.33.1 / Mathlib formalization (`ChristandlPPT2`, toolchain `leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), totaling `11,760` library LOC across 9 Lean files (`ChristandlPPT2.lean`, `Basic.lean`, `CliffordSp2.lean`, `Lemma1_CliffordBall.lean`, `Lemma2_OperatorBall.lean`, `TheoremsABC.lean`, `TheoremsDEFG.lean`, `TheoremH_WitnessData.lean`, `TheoremH.lean`) plus `171` audit LOC in `scripts/audit_axioms.lean` (`11,931` total Lean 4 LOC), alongside `STATEMENT_CHECK.md` (55 lines) and `VERIFICATION.md` (58 lines). Clean offline rebuild completes in `117.10s` (`2,657` jobs) under `-DwarningAsError=true` and `autoImplicit = false` with `0` `sorry`, `0` `native_decide`, `0` custom axioms, and `53/53` audited main declarations depending strictly on `[propext, Classical.choice, Quot.sound]`.
  - Public Lean 4 archive: [verify/lean4 on GitHub](https://github.com/Toolbloxindex/solved-problems/tree/main/research/christandl-ppt2-d4-clifford/verify/lean4)
  - Statement fidelity card: [STATEMENT_CHECK.md on GitHub](https://github.com/Toolbloxindex/solved-problems/blob/main/research/christandl-ppt2-d4-clifford/verify/lean4/STATEMENT_CHECK.md)
- `verify/verify_d4_ppt2_v2.py`: Standalone isolated Python 3 clean-room verification suite (`14` modules, `402` strict assertions, zero failures, deterministic seed `20261211`, zero external data files required), independently checking every algebraic identity, adversarial operator-ball instance, canonical benchmark, exact closed-form private-bit ratio, Breuer-Hall no-go instance, falsification example, and zero-float exact rational `fractions.Fraction` `LDL^T` certification of `C_int`.

## Reproducing Verification and PDF Build

### 1. Re-verify the Lean 4.33.1 formalization

From inside `verify/lean4/` (with Lean 4.33.1 and Mathlib cache installed):

```bash
rm -rf .lake/build
lake build ChristandlPPT2 --offline
lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

Expected output: `Build completed successfully (2657 jobs)` with `0` errors, `0` warnings, and `53/53` audited declarations depending strictly on `[propext, Classical.choice, Quot.sound]`.

### 2. Run the independent Python verification suite

```bash
python3 -I verify/verify_d4_ppt2_v2.py
```

Expected output: `14/14` modules, `402/402` strict assertions passing, `0` failures.

### 3. Compile the manuscript from source

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Expected output: 22-page `paper.pdf` with zero errors, zero warnings, and zero Overfull or Underfull `\hbox` or `\vbox` diagnostics.

## Transparency Note

AI mathematical reasoning tools assisted with proof development, literature verification, exposition, Lean 4 formalization, and independent verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the mathematical content.
