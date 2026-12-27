# Exact rational spectrum of adjacent maximal-spin AKLT projectors and resolution of Chen-Li-Zhu Conjecture 1

For any three positive half-integer spins $S_1 = a/2$, $S_2 = b/2$, $S_3 = c/2$ ($a, b, c \in \mathbb{Z}_{>0}$), let $P_{12}$ and $P_{23}$ be the adjacent maximal-spin AKLT projectors on $\mathcal{H}_{S_1} \otimes \mathcal{H}_{S_2} \otimes \mathcal{H}_{S_3}$, defined via Casimir Lagrange interpolation. This formalization determines the complete exact rational spectrum, multiplicities, rank, kernel dimension, and trace of $P_{12} P_{23} P_{12}$, settles Conjecture 1 of Chen, Li, and Zhu (*Phys. Rev. A* **107**, 022616, 2023) together with the full-octant $1/4$-threshold characterization, establishes the exact Halmos two-bond AKLT spectrum and spectral gap of $H_{123} = P_{12} + P_{23}$, and proves the associated combinatorial trace identity.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25056978](https://doi.org/10.5281/zenodo.25056978) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/chen-li-zhu-aklt-projector-spectral-bound/verify/lean4) · [MIT license](LICENSE)

## Statements

In [Challenge.lean](Challenge.lean), the spin spaces `SpinSpace`, `TwoSpinSpace`, and `ThreeSpinSpace` are defined over `EuclideanSpace ℂ`, with `su(2)` generators `spinSz`, `spinSp`, `spinSm`, `spinSx`, `spinSy`, total Casimir `twoSpinCasimir`, Lagrange-interpolation projector `maxSpinProj`, three-site lifts `P12` and `P23`, two-bond Hamiltonian `twoBondHamiltonian := P12 + P23`, and rational eigenvalues

$$
\lambda_k(a, b, c) = \frac{\binom{a}{k}\binom{c}{k}}{\binom{a+b}{k}\binom{b+c}{k}} \qquad (0 \le k \le \min(a, c)).
$$

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `aklt_theorem1_spectrum` | Exact nonzero eigenvalues $\lambda_k(a,b,c)$ ($0 \le k \le \min(a,c)$) of $P_{12} P_{23} P_{12}$ with multiplicity $a+b+c-2k+1$, exact rank, kernel dimension, and trace $(a+b+1)(b+c+1)/(b+1)$. |
| `aklt_theorem1_strict_mono_and_s2` | Strict decrease $1 = \lambda_0 > \lambda_1 > \dots > \lambda_{\min(a,c)} > 0$ and $\max(\sigma(P_{12} P_{23} P_{12}) \cap (-\infty, 1)) = \lambda_1 = ac/((a+b)(b+c))$. |
| `aklt_chen_li_zhu_conjecture_1` | For positive half-integer spins $S_1, S_2, S_3$, $s^2 = S_1 S_3 / ((S_1+S_2)(S_2+S_3))$ satisfies $s^2 \le 1/4 \iff (3S_1 - S_2)(3S_3 - S_2) \le 4 S_2^2$, and if $S_1, S_3 \le S_2$ then $s^2 \le 1/4$ with equality iff $S_1 = S_2 = S_3$. |
| `aklt_halmos_two_bond_gap` | Exact kernel dimension $ac(b-1)$, frustration-free threshold $b \ge 2$, paired eigenvalues $1 \pm \sqrt{\lambda_k}$, and spectral gap $1 - \sqrt{\lambda_1}$ of $P_{12} + P_{23}$. |
| `aklt_combinatorial_trace_identity` | $\sum_{k=0}^{\min(a,c)} (a+b+c-2k+1)\lambda_k(a,b,c) = (a+b+1)(b+c+1)/(b+1)$. |

[Combinatorics.lean](AKLT/Combinatorics.lean) proves all Chu-Vandermonde identities via Pascal's rule. [SpinSpace.lean](AKLT/SpinSpace.lean) and [TwoSpin.lean](AKLT/TwoSpin.lean) build the `su(2)` algebra and Clebsch-Gordan basis. [MaximalProjector.lean](AKLT/MaximalProjector.lean) bridges `maxSpinProj` to the symmetric Dicke projector. [ThreeSpin.lean](AKLT/ThreeSpin.lean), [RecouplingOverlap.lean](AKLT/RecouplingOverlap.lean), [SpectrumTheorem.lean](AKLT/SpectrumTheorem.lean), and [HalmosGap.lean](AKLT/HalmosGap.lean) prove the recoupling overlaps, full spectrum, Conjecture 1, and Halmos gap.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-chen-li-zhu-aklt-spectral-bound.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [AKLT](AKLT.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-chen-li-zhu-aklt-spectral-bound.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
