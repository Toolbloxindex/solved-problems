# Exact Quantum Bounds for Complex Root-of-Unity CHSH for All N >= 2

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `thomas.correia.dc@gmail.com`)
**Edition:** Version 1.0 (12 December 2026; DOI [10.5281/zenodo.25123831](https://doi.org/10.5281/zenodo.25123831); concept DOI [10.5281/zenodo.25123830](https://doi.org/10.5281/zenodo.25123830))

## Overview

This package contains the complete self-contained 16-page LaTeX manuscript, compiled PDF, and standalone zero-float Python 3 verification script establishing the exact quantum maximum for the complex root-of-unity CHSH functional
$$S = E_{00} + E_{01} + E_{10} - E_{11}, \qquad E_{xy} = \sum_{a,b \in \mathbb{Z}/N} \omega_N^{a+b} p(a, b \mid x, y), \qquad \omega_N = \exp(2\pi i / N)$$
across every integer $N \ge 2$ and all three quantum correlation models (finite-dimensional tensor product $C_q$, spatial $C_{qs}$, and commuting-operator $C_{qc}$).

### Main Results

1. **Complete Exact Classification for All $N \ge 2$ (Theorem 1):** For every integer $N \ge 2$, the finite-dimensional tensor-product, spatial, and commuting-operator maxima of $|S|$ coincide, with exact common value
   $$\beta_N = \beta_{C_{qc}}(|S|) = \begin{cases} \sqrt{7}, & N = 3, \\ (2 + \sqrt{5} + 5\sqrt{2})/4, & N = 5, \\ 2\sqrt{2}, & \text{otherwise (every even } N \ge 2 \text{ and every odd } N \ge 7\text{)}. \end{cases}$$
   Every bound is attained on a maximally entangled state $\Phi_d$ with local dimension $d = 2$ (even $N$), $d = 3$ ($N = 3$), $d = 2$ ($N = 5$), and $d = 2N$ (odd $N \ge 7$, via an explicit seven-factor quaternion polynomial factorization and inverse-pair extension). This resolves all four open problems (i) to (iv) posed by Gert Van den Berg (Zenodo `10.5281/zenodo.24624933` and `10.5281/zenodo.24983330`, November/December 2026): it proves Conjecture 10 ($\beta_3 = \sqrt{7}$), determines the closed form for every odd $N \ge 5$, and refutes both two-qubit optimality and a strict gap below $2\sqrt{2}$ for every odd $N \ge 7$.
2. **Exact Boundary Characterizations and Nonlocality (Theorem 2):** On the optimal circle $|S| = \beta_N$, the complex commuting-operator image touches at exactly 12 points for $N = 3$ (6 local points $\omega_3^j(2 \pm i\sqrt{3})$ and 6 strictly nonlocal two-qutrit points $\omega_3^j\lambda, \omega_3^j\overline{\lambda}$ with $\lambda = \sqrt{7}e^{i\theta_*}$, $\theta_* = \frac{1}{3}\arctan(\sqrt{3}/2)$, strictly beating the local linear support bound $L(B_{\theta_*}) = \sqrt{7}\cos(2\theta_*) \in (2.35185893, 2.35185894)$) and at exactly 5 points for $N = 5$ ($-\omega_5^j F_5$, all strictly nonlocal and attained on two qubits).
3. **Degree-One Rational SOS Obstruction at $N = 3$ (Theorem 3):** Within the rational ellipse ansatz over the 25-element product basis $b = b_A \otimes b_B$ with localizer $g(m)$, an explicit integer-valued linear functional $\mathcal{L}$ on $(C_3 * C_3) \times (C_3 * C_3)$ evaluates to $-131472 < 0$ on the target while inducing strictly positive definite bilinear forms of orders 27 and 6 on the Galois-forced rational kernels $\mathcal{K}_1$ and $g\mathcal{K}_0$, proving that degree 2 in $m$ is minimal.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `complex-chsh-all-n.pdf`): Complete self-contained 16-page LaTeX manuscript (with embedded TikZ Figure 1) and compiled PDF.
- `verify/verify_complex_chsh.py`: Standalone zero-float Python 3 verification script (2,016 lines, Python 3.10+, standard library only: exact arbitrary-precision integers, `fractions.Fraction`, exact algebraic extensions, fraction-free Bareiss Sylvester minor checks, 4-corner root-box remainder bounds, exact Galois kernels, dual separator, and full finite-dimensional strategy verifications).
- `README.md`: This overview and reproduction guide.

## Reproducing Verification and PDF Build

### 1. Run the zero-float exact verifier

Requires Python 3.10 or later (standard library only, no third-party packages, no floating-point literals, no numerical solvers or tolerances). Run without `-O`:

```bash
python3 -I -B verify/verify_complex_chsh.py
```

The script exits with status `0` in under 10 seconds and prints `All exact checks passed.` after checking:
- the free-unitary SOS identity, even-$N$ qubit realizations, and all 256 local assignments at $N = 4$;
- all 15 homogeneous quaternion norm coefficients, exact left-division extraction of the 7 pure unit quaternion factors, and cyclic order $N$ at every offset for $N = 7$ and $N = 9$;
- all 13 reduced rational Gram blocks and 92 strictly positive leading principal minors across the 5 ternary SOS sectors A to E (plus the negative-control perturbation check on `CertB[5]`), exact angular coverage, cubic eliminant, all 81 local assignments, exact two-qutrit strategy in the cubic field $\mathbb{Q}(\tau, \lambda)$, exact Galois kernels $\mathcal{K}_0, \mathcal{K}_1, \mathcal{K}_2$ (dimensions 6, 27, 48), and the degree-one separating functional ($\mathcal{L} = -131472$);
- all 5 exact group-algebra word tables over $\mathbb{Q}(\sqrt{2}, \sqrt{5})$ across 337 ordered words for $N = 5$, all 9 integer-core Sylvester checks and 4-corner rational remainder bounds ($D = 10^{40}, B = 10^{12}$), two-arc strict margins, exact two-qubit realization, and all 625 local assignments.

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`, `amsart`, `amsaddr`, `lmodern`, `booktabs`, `tikz`, `hyperref`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Transparency Note

AI mathematical reasoning tools assisted with construction discovery, proof development, independent adversarial auditing, exposition, and verification scripting. Every finite algebraic identity, quaternion factorization, Sylvester minor certificate, rational corner remainder bound, exact Galois kernel computation, dual separator, and finite-dimensional realization is verified independently without floating-point arithmetic by `verify_complex_chsh.py`. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the mathematical content.
