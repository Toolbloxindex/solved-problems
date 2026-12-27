# Commutativity classification and irrational eigenvalues for families of symmetrized shuffling operators

For an integer partition $\lambda \vdash n$, the symmetrized shuffling operator $\nu_\lambda = \sum_{w \in S_n} \mathrm{noninv}_\lambda(w)\, w \in \mathbb{C}[S_n]$ counts set partitions of block-size type $\lambda$ on whose blocks $w$ is increasing. This Lean 4 formalization resolves the commutativity conjecture of Reiner, Saliola, and Welker (2014, Conjecture 1.7; Lafreniere Conjecture 140) and establishes irrational eigenvalues across the size-three and size-four mixed families.

Excluding the trivial partitions $(n)$ and $(1^n)$, two distinct operators $\nu_\lambda$ and $\nu_\gamma$ commute if and only if both $\lambda, \gamma$ are hooks or both have all parts at most $2$; whenever commutativity fails, it already fails on the ordered-pair representation $V^+ \oplus V^-$. Moreover, every $(3, 2^k, 1^m)$ ($k \ge 1, m \ge 0$) has an irrational eigenvalue, and in the size-four family $(4, 2^k, 1^m)$, irrationality holds for $m \in \{0, 1\}$, for every fixed $m$ above an explicit effective threshold, along the affine ray $(3t, 8t)$, and with asymptotic density $1$ (with $O(N(1+\log N)^{15})$ possible integral-spectrum exceptions up to deck size $N$).

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25021058](https://doi.org/10.5281/zenodo.25021058) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/reiner-saliola-welker-symmetrized-shuffling-commutativity/verify/lean4) · [MIT license](LICENSE)

## Statements

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `rsw_theorem_1_commutativity_classification` | For all $n \ge 1$ and distinct nontrivial $\lambda, \gamma \vdash n$, $\nu_\lambda \nu_\gamma = \nu_\gamma \nu_\lambda$ in $\mathbb{C}[S_n]$ iff both are hooks or both have parts $\le 2$; otherwise they already fail to commute on `rhoOrd n` (Theorem 1). |
| `rsw_theorem_2_triple_irrational` | Every $(3, 2^k, 1^m)$ ($k \ge 1, m \ge 0$) has an irrational eigenvalue; for $k = 1$, two distinct irrational eigenvalues occur on $\Lambda^3 V_0$ ($n \notin \{5, 6, 13\}$) or $\Lambda^2 V_0$ ($n \in \{5, 6, 13\}$) (Theorem 2). |
| `rsw_theorem_3_four_irrational` | $(4, 2^k, 1^m)$ has an irrational eigenvalue for all $k \ge 1$ with $m \in \{0, 1\}$, for all $k \ge 1$ with $4 + 2k + m \ge \mathrm{fixedMThreshold}(m)$, and for $(3t, 8t)$ with all $t \ge 1$ (Theorem 3). |
| `rsw_theorem_4_four_density_one` | Integral spectrum on $(4, 2^k, 1^m)$ forces $F_{\mathrm{fourSym}}(n, k)$ to be a square (equivalent to an explicit divisor-pair criterion for $C(n) = 5400(n-4)^2(n+3)(n-2)$), bounding integral-spectrum pairs up to $N$ by $48(N+3)(1+\log(N+3))^{15}$ and yielding density-one irrational spectrum (Theorem 4). |
| `rsw_nonvacuity_controls` | Concrete small-deck non-vacuity witnesses at $n = 5, 7, 18$ (including $(4, 2^3, 1^8)$ where $F(18, 3) = 852^2$ is a square yet irrationality still holds). |

The library [RSWShuffling](RSWShuffling.lean) spans 19 submodules covering core definitions ([Basic.lean](RSWShuffling/Basic.lean)), forward commutativity ([ForwardCommute.lean](RSWShuffling/ForwardCommute.lean)), pair representations and hook spectra ([PairSpaces.lean](RSWShuffling/PairSpaces.lean), [HookSpectrum.lean](RSWShuffling/HookSpectrum.lean), [PolyLegendre.lean](RSWShuffling/PolyLegendre.lean), [HookNoncomm.lean](RSWShuffling/HookNoncomm.lean)), contrast grids and same-top noncommutativity ([ContrastGrid.lean](RSWShuffling/ContrastGrid.lean), [MixedContrast.lean](RSWShuffling/MixedContrast.lean), [MixedNoncomm.lean](RSWShuffling/MixedNoncomm.lean), [BernsteinOverlap.lean](RSWShuffling/BernsteinOverlap.lean), [SameTopNoncomm.lean](RSWShuffling/SameTopNoncomm.lean)), exterior powers and size-three irrationality ([ExteriorGap.lean](RSWShuffling/ExteriorGap.lean), [SharedPlacement.lean](RSWShuffling/SharedPlacement.lean), [TriplePairSector.lean](RSWShuffling/TriplePairSector.lean), [TripleGram.lean](RSWShuffling/TripleGram.lean), [TripleIrrational.lean](RSWShuffling/TripleIrrational.lean)), size-four irrationality and density ([FourAltDisc.lean](RSWShuffling/FourAltDisc.lean), [FourIrrational.lean](RSWShuffling/FourIrrational.lean)), and non-vacuity controls ([NonVacuity.lean](RSWShuffling/NonVacuity.lean)).

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-reiner-saliola-welker-shuffling.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five theorem proofs open for comparison. [Solution.lean](Solution.lean) imports [RSWShuffling](RSWShuffling.lean) and prints the axiom dependencies of every theorem, strictly within `propext`, `Classical.choice`, and `Quot.sound`.
