# Gog and Magog pentagon counts agree for every parameter triple in Gangl's Conjecture 6.6

Gog and Magog pentagons are two families of triangular arrays with corner cutoffs arising from alternating sign matrices and totally symmetric self-complementary plane partitions. This Lean 4 development proves that their counts agree across the entire admissible domain of Gangl's Conjecture 6.6 (the unweighted formulation of Behrend's conjecture).

The proof converts the Gog pentagon count into a multivariate constant term using anti-diagonal ASM reflection and the Behrend-Fischer-Konvalinka operator formula, expresses the Magog pentagon count as a constant term via prefix-1 filling, Lindstrom-Gessel-Viennot lattice paths, and Littlewood antisymmetrization, averages both sides over the hyperoctahedral group $W(B_k)$, and establishes the resulting polynomial identity $\Phi_k H_f = D_f \mathcal{A}(V)$ from Theorem 1.2 ($\Delta H_f = D_f H_0$) and Zeilberger's Sublemma 1.5 ($\Delta \mathcal{A}(V) = (-1)^k H_0^2$).

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25048649](https://doi.org/10.5281/zenodo.25048649) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/behrend-fischer-gangl-gog-magog-pentagons/verify/lean4) · [MIT license](LICENSE)

## Statements

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `behrend_fischer_gangl_orig_domain` | For every $(n, l, r)$ in Gangl's original domain `OrigDomain n l r` and $k = r + 2 - n$, both pentagon families are finite and $\lvert \mathrm{MagogPentagon}(n, k, r - l) \rvert = \lvert \mathrm{GogPentagon}(n, k, l + 1) \rvert$ (Theorem 1.1, eq. (1.1), Gangl Conjecture 6.6). |
| `behrend_fischer_gangl_width_domain` | For every $(n, k, l)$ with $1 \le l \le k$ and $k + l + 1 \le n$, both pentagon families are finite and $\lvert \mathrm{GogPentagon}(n, k, l + 1) \rvert = \lvert \mathrm{MagogPentagon}(n, k, n + k - 2 - l) \rvert$ (Theorem 1.1, eq. (1.2)). |
| `behrend_fischer_gangl_determinant_identity` | For every $k \ge 1$ and $l \le k$, $\Delta_k H_f = D_f H_0$ in $\mathbb{Z}[x_1, \dots, x_k]$ for the cutoff vector $f = \mathrm{cutoffVec}(k, l)$ (Theorem 1.2, eq. (1.3)). |
| `behrend_fischer_gangl_zeilberger_bridge` | For every $k \ge 1$ and $l \le k$, Zeilberger's Sublemma 1.5 ($\Delta_k \mathcal{A}(V_k) = (-1)^k H_0^2$) and the polynomial bridge $\Phi_k H_f = D_f \mathcal{A}(V_k)$ hold in $\mathbb{Z}[x_1, \dots, x_k]$. |
| `behrend_fischer_gangl_control_3_1_1` | Constructive non-vacuity control at $(n, k, l) = (3, 1, 1)$ (corresponding to $(n, l, r) = (3, 1, 2)$): both domains hold and both pentagon counts equal $3$. |

The library [BehrendGogMagog](BehrendGogMagog.lean) spans 11 submodules covering the combinatorial definitions and ASM/Magog bijections ([Basic.lean](BehrendGogMagog/Basic.lean)), hyperoctahedral polynomials and Lemma 3.3 ([PolynomialCore.lean](BehrendGogMagog/PolynomialCore.lean)), Zeilberger's Sublemma 1.5 and Lemma 4.1 ([ZeilbergerActV.lean](BehrendGogMagog/ZeilbergerActV.lean), [ZeilbergerActVPart2.lean](BehrendGogMagog/ZeilbergerActVPart2.lean)), Theorem 1.2 ([Theorem12.lean](BehrendGogMagog/Theorem12.lean)), formal Laurent-series residues and $W(B_k)$-averaging ([AlgebraicResidue.lean](BehrendGogMagog/AlgebraicResidue.lean), [WeightedAveraging.lean](BehrendGogMagog/WeightedAveraging.lean)), Gog and Magog constant-term formulas ([GogConstantTerm.lean](BehrendGogMagog/GogConstantTerm.lean), [MagogPaths.lean](BehrendGogMagog/MagogPaths.lean), [MagogConstantTerm.lean](BehrendGogMagog/MagogConstantTerm.lean)), and the final assembly ([MainTheorem.lean](BehrendGogMagog/MainTheorem.lean)).

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-behrend-fischer-gangl-gog-magog.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five theorem proofs open for comparison. [Solution.lean](Solution.lean) imports [BehrendGogMagog](BehrendGogMagog.lean) and prints the axiom dependencies of every theorem, strictly within `propext`, `Classical.choice`, and `Quot.sound`.
