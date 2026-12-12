# Breaking the 0.39 Barrier for Frankl's Union-Closed Sets Conjecture via Resampled Decompositions and Exact Rational Certificates

**Author:** Tomás Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 1.0 (12 December 2026; DOI [10.5281/zenodo.25110575](https://doi.org/10.5281/zenodo.25110575); concept DOI [10.5281/zenodo.25110574](https://doi.org/10.5281/zenodo.25110574))

**Status Note:** Superseded by [`union-closed-labelled-040111`](../union-closed-labelled-040111/) ([`10.5281/zenodo.25113498`](https://doi.org/10.5281/zenodo.25113498)), which breaks `2/5` at `40111/100000 = 0.40111` and is formally verified end-to-end in Lean 4.33.1.

## Contents

- `paper.tex` / `paper.pdf`: Complete self-contained LaTeX manuscript (100% pure ASCII TeX) and compiled 14-page PDF proving:
  1. **Theorem 1 (Breaking the 0.39 Barrier for Union-Closed Families):** Every finite union-closed family of distinct finite sets with nonempty union contains an element belonging to strictly more than `781/2000 = 0.3905` of its members, improving prior lower bounds (`3888/10000 = 0.3888`, `0.3850905`, `0.38288525`, `0.38271`, `0.38234`, and `(3 - sqrt(5))/2 ~ 0.38197`).
  2. **Theorem 2 (Resampled-Decomposition Entropy Inequality):** For any random binary word `X` on finitely many coordinates with independent copy `Y`, coordinatewise union `Z = X u Y`, two conditionally independent ordered decompositions `(X^1, Y^1)` and `(X^2, Y^2)` given the entire union `Z`, and resampled union `U = X^1 u X^2`, if `Pr(X_i = 0) >= 1219/2000` for every coordinate `i`, then `(1 - w) H(Z) + w H(U) >= (1 + eta) H(X)` with `w = 8/25` and `eta = 1/20000` (in natural logarithms).
  3. **Corollary 2.1 (Divergence Form):** Under the same marginal hypothesis on any law supported on a union-closed family `F` of size `N`, `(1 - w) D(L(Z) || Unif(F)) + w D(L(U) || Unif(F)) <= ln N - (1 + eta) H(X)`, yielding Theorem 1 directly without requiring a lower bound on minimal members.
- `verify/verify_union_closed.py`: Standalone zero-float Python 3 verification script (standard library only: exact integer and `fractions.Fraction` arithmetic, zero external packages, zero floating-point operations) certifying:
  - the `121`-node grid entropy defect (`< 11/100000`) and all low-entropy product checks at `q = 199/200`;
  - all `29,524` unordered grid rows across the `4` entropy bins (`4` degenerate `t = 1` rows via `P_*(1, 1) <= 0` and `29,520 x 25 = 738,000` outward-rounded exponential inequalities);
  - independent finite-law stress tests covering exhaustive labeled union-closed families through ground size `4` (`2, 12, 120, 4958`), `186` additional structured and pseudorandom families through size `7`, `34` Knill graph-generated and chain-product families, `5,279` direct exact-entropy audits (`2,167` eligible positive-entropy coordinate checks), and `40` direct whole-law boundary checks at presence probability `781/2000`.

## Reproducing Verification and PDF Build

### 1. Run the zero-float exact verifier

Requires Python 3.10+ (standard library only; do not pass `-O`, which the script explicitly rejects):

```bash
python3 -I -B verify/verify_union_closed.py
```

Expected output:

```text
Certificate OK. 29524 unordered rows including all bins.
Nontrivial, full support, maximum exactly half by ground size: [(2, 2, 1), (12, 8, 4), (120, 90, 14), (4958, 4542, 51)]
Additional family tests: 186
Direct entropy audits: 5279 eligible coordinate checks: 2167
Graph and product families: 34 direct whole-law checks: 40
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`, `amsart`, `tikz`, `pgfplots`, `booktabs`, `hyperref`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Transparency Note

AI mathematical reasoning tools (GPT-6.3 Astra, an independent cross-family adversarial audit, and an independent 80-digit `decimal` cross-check) assisted with proof development, stress-testing, exposition, and verification scripting. Every finite inequality in the certificate is verified using exact integer and `fractions.Fraction` arithmetic only by `verify_union_closed.py`. Independent human specialist peer review and Lean 4 formalization remain pending, and the author takes full responsibility for the mathematical content.
