# Ultra-log-concavity of independent sets of delta-matroids and multimatroids via sign-averaged Lorentzian polynomials

This formalization unconditionally resolves all three parts of Matt Larson's log-concavity conjecture (`arXiv:2305.01008v3`, Conjecture 1.5) for independent sets of arbitrary delta-matroids and extends the theorem to arbitrary multimatroids, without any hypothesis on enveloping matroids, sheltering matroids, parity, or representability.

For every delta-matroid on $n$ signed pairs with $a_k$ independent partial transversals of size $k$, the proof establishes the strongest Mason-type ultra-log-concavity inequality $k(n - k) a_k^2 \ge (k + 1)(n - k + 1) a_{k-1} a_{k+1}$ for all $1 \le k \le n - 1$, derived from a weighted $q$-Lorentzian theorem for omitted-pair polynomials at every $q \in [0, 1]$ and arbitrary nonnegative sign weights. It also proves the necessity of omitted-pair variable placement and resolves the enveloping status of Morales's polytope and Duchamp's four-element delta-matroid.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper v2.0, DOI 10.5281/zenodo.25388541](https://doi.org/10.5281/zenodo.25388541) · [Source Lean 4.37.0-rc1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/delta-matroid-ultra-log-concavity/verify/lean4) · [MIT license](LICENSE)

## Statements

Definitions of finite matroids (`FinMatroid`), delta-matroids (`DeltaMatroid`), Bouchet multimatroids (`Multimatroid`), exact Branden-Huh homogeneous Lorentzian polynomials (`IsLorentzian`), omitted-pair polynomials (`omittedPoly`, `multimatroidPoly`), alternative forms (`signedPoly`, `selectedPoly`), and enveloping/sheltering matroids (`IsEnvelopingMatroid`, `IsShelteringMatroid`) are given in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `multimatroid_weighted_lorentzian_thm` | Theorem 1 for arbitrary multimatroids: for all $q \in [0, 1]$ and nonnegative weights $w \ge 0$, `multimatroidPoly M q w` is Lorentzian, and for $n \ge 2$ its Hessian at every strictly positive point has exactly one positive eigenvalue. |
| `delta_matroid_weighted_lorentzian_thm` | Theorem 1 for arbitrary delta-matroids plus exact $q = 0, w = 1$ specializations to the trace-count omitted-pair polynomial and the bivariate independent-set generating polynomial $\sum_{k=0}^n a_k z^k u^{n-k}$. |
| `larson_conjecture_delta_and_multimatroid` | Corollary 1.1: weighted ultra-log-concavity for all $q \in [0, 1]$ and $w \ge 0$, all three parts of Larson's Conjecture 1.5 for arbitrary multimatroids and delta-matroids (including the cleared-denominator natural-number form), and exact equality for $|\mathcal{F}| = 1$ and $\mathcal{F} = 2^E$. |
| `variable_placement_obstructions` | Theorem 2(a) and 2(b): for $n \ge 2$, the fully signed form $F_D$ is Lorentzian iff $\mathcal{F}$ is a Boolean cube face; and there exists an enveloped 10-element delta-matroid with $(a_0,\dots,a_{10}) = (1, 20, 178, 922, 3044, 6602, 9470, 8878, 5227, 1754, 256)$ whose selected-pair form $P_D$ fails Lorentzianity and has an undifferentiated Hessian with at least two positive eigenvalues at a strictly positive point. |
| `morales_enveloped_and_duchamp_nonsheltered` | Section 5 benchmark examples: Morales's 4-element delta-matroid has $(a_0,\dots,a_4) = (1, 8, 24, 32, 9)$ and admits a 63-basis enveloping matroid; Duchamp's 4-element delta-matroid has $(a_0,\dots,a_4) = (1, 8, 24, 29, 9)$ and neither it nor any of its twists admits a sheltering or enveloping matroid. |

The self-contained proof stack lives in [DeltaMatroidULC](DeltaMatroidULC.lean): [Defs.lean](DeltaMatroidULC/Defs.lean) builds finite matroids, delta-matroids, multimatroids, and the transversal matroid lemma; [Spectral.lean](DeltaMatroidULC/Spectral.lean) proves the common isotropic row lemma and symmetric Perron-Frobenius; [Lorentzian.lean](DeltaMatroidULC/Lorentzian.lean) formalizes Branden-Huh Lorentzian polynomials, coordinate averaging, and directional-derivative preservation; [TheoremMain.lean](DeltaMatroidULC/TheoremMain.lean) proves the dual-matroid Potts base case, Theorem 1, and Corollary 1.1; [Examples.lean](DeltaMatroidULC/Examples.lean) and [Obstructions.lean](DeltaMatroidULC/Obstructions.lean) prove the benchmark examples and Theorem 2.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=3 lake build Challenge Solution
lake comparator --config=comparator-delta-matroid-ulc.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five theorem proofs open for comparison. [Solution.lean](Solution.lean) imports [DeltaMatroidULC](DeltaMatroidULC.lean) and prints the axiom dependencies of each proved theorem. The [Comparator configuration](comparator-delta-matroid-ulc.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
