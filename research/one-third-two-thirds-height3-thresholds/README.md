# Sharp Height-3, Bounded-Height, and Extremal-Layer Thresholds for the 1/3-2/3 Conjecture

**Author:** Tomas Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Date:** 11 December 2026

## Contents

- `paper.tex` / `paper.pdf`: Complete self-contained pure-ASCII LaTeX manuscript and compiled 14-page PDF establishing explicit, unconditional thresholds for the 1/3-2/3 Conjecture via a unified geometric $L^1$ order- and chain-polytope method certified with zero floating-point arithmetic:
  1. **Theorem 1 & Corollary 1.1 (Sharp Height-3 and Height-2 Thresholds):** Every isolated-free height-3 poset on `n >= 53` elements and every poset of height at most `3` on `n >= 54` elements satisfies `delta(P) > 1/3` (a 34x improvement over the `n >= 1804` threshold implicit in Proposition 6.2 of Aires, Chan, Pak, and Panova, `arXiv:2609.30888v2`). Combined with Gupta's order-14 exhaustive census (`arXiv:2607.23926v2`), this narrows minimal height-3 counterexamples to `15 <= n <= 52` with `2 <= n_0, n_2 <= 10`, `3 <= n_1 <= 32`, and exactly `640` surviving layer-size triples up to duality (`1,114` ordered triples), peaking uniquely at `(10, 32, 10)` for `n = 52`. Also includes a self-contained proof that every isolated-free height-2 poset with `max(|min(P)|, |max(P)|) >= 5` (in particular `n >= 9`) satisfies `delta(P) > 1/3`.
  2. **Theorem 2 (Sharp Chain-Polytope Antichain Window Sum and Quadratic Bounded-Height Threshold):** For every antichain `B` of size `b` in any finite poset `P`, the scaled order-polytope half-windows satisfy `sum_{x in B} a_x >= b(b + 1)/2`, with exact equality on every ordinal sum `D + B + U` (strictly strengthening `b^2/2` of Aires-Chan-Pak-Panova Lemma 5.3 and `((n+1)/(2n)) b^2` of Aires-Kahn Theorem 2.9). Combined with conditional `L^1`-dispersion, this implies `delta(P) > 1/3` whenever `w(P)(w(P) + 1) >= 23 n`, and in particular whenever `n >= 23 h^2` for height `h` (8.7x tighter than `201 h^2`, with `23` best possible among one-dimensional log-concave `L^1` bounds).
  3. **Theorem 3 (Sharp Mode-at-0 `L^1` Log-Concave Tail Constant and First Explicit Logarithmic Extremal-Layer Cutoff):** Proves the general bound `c_1(1/3) > 667/5000 = 0.1334` (within 0.47% of the shifted left-exponential constant `(e/2)(ln 3 - 1)`) and the exact sharp mode-at-0 constant `c_1^(0)(1/3) = 9/25 = 0.36` (attained by `g(t) = exp(3t) 1_{t <= 0} + 1_{0 < t <= 2/3}`), yielding the first explicit logarithmic extremal-layer cutoff: any isolated-free poset on `n` elements with `m = max(|min(P)|, |max(P)|) >= 2` satisfying `(60/47)^(m - 1) >= n/2` (i.e., `m >= 1 + log_{60/47}(n/2) ~ 1 + 4.0951 ln(n/2)`) or `sum_{i=0}^{m-1} 1/(n/(60/47)^i - 1) > 1` satisfies `delta(P) > 1/3`.
- `verify_height3_posets.py`: Standalone isolated Python 3 verification suite using the Python standard library only (`fractions`, `math`, `random`, `time`). Suite A executes `92,648` zero-float exact `int`/`fractions.Fraction` assertions reproducing all rational enclosures, all `631,849` triples in `53 <= n <= 200`, the `n >= 201` inductive closure, the exact `640`-triple census in `15 <= n <= 52`, `600` radial integration-by-parts instances, exact small-poset controls including `T = C_2 + C_1` (`delta(T) = 1/3` exact) and all `104` order-5 irreducible height-3 posets (`min delta = 4/11`), and `3,079` exact antichain tests of Theorem 2(1). Suite B executes `4,351` independent Beta-mixture, piecewise log-linear, and Section 6 barrier calibration checks (`96,999` assertions total, 0 failures).

## Reproducing Verification and PDF Build

### 1. Run the standalone verification suite

Requires Python 3 (standard library only; no external packages):

```bash
python3 -I verify_height3_posets.py
```

Expected output (in ~2.6 seconds on a single CPU core):

```text
ALL 96,999 VERIFICATION ASSERTIONS PASSED (92,648 zero-float exact + 4,351 independent)
```

### 2. Compile the manuscript from source

Requires a standard TeX Live installation (`pdflatex`, `amsart`, `tikz`, `booktabs`, `hyperref`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Expected output: 14-page `paper.pdf` with zero errors, zero warnings, and zero Overfull or Underfull `\hbox` diagnostics.

## Transparency Note

AI mathematical reasoning tools assisted with proof development, literature verification, exposition, and verification scripting. Formal verification in Lean 4 has not yet been carried out and is planned as separate follow-up work. Independent human specialist peer review remains pending, and the author takes full responsibility for the mathematical content.
