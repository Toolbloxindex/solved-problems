# Integral roots of extended primitive narrow-sense binary BCH weight enumerators

For every integer $m \ge 1$, every $1 \le t \le 2^{m-1}$, and every finite field $F$ of cardinality $2^m$, the Hamming weight enumerator $W_C(X)$ of the overall parity-check extension $C$ of the primitive narrow-sense binary BCH code of length $2^m - 1$ and designed distance $2t - 1$ satisfies
$$
W_C(X) \equiv (1 + X^{d'})^{2^m / d'} \pmod{2^{m - k + 1}}
$$
and admits an integral $(2^m / d')$-th formal power-series root in $1 + X\mathbb{Z}[[X]]$, where $d' = 2^k$ is the least power of two with $2t \le d'$. This settles Conjecture 2 of Nadia Heninger, Eric M. Rains, and Neil J. A. Sloane (2006).

The proof proceeds via a translation-orbit comparison theorem (Theorem 2) for arbitrary linear or nonlinear translation-invariant sets of Boolean functions containing a Reed-Muller code $\operatorname{RM}(r, m)$, combined with the primal Reed-Muller inclusion $\operatorname{RM}(m - k, m) \subseteq C$ and Catalan-series quadratic lifting in $\mathbb{Z}[[X]]$.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25023464](https://doi.org/10.5281/zenodo.25023464) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/heninger-rains-sloane-bch-weight-enumerator-roots/verify/lean4) · [MIT license](LICENSE)

## Statements

Let `weightSeries S` be the formal integer Hamming weight enumerator of a set `S` of binary words, and let `IsIntegralPowerSeriesRoot N f` assert that `f` has constant term `1` and equals `g ^ N` for some `g` in `1 + X Z[[X]]`, as defined in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `heninger_rains_sloane_conjecture_2` | For every $m \ge 1$, $1 \le t \le 2^{m-1}$, and finite field $F$ with $|F| = 2^m$, letting $k = \lceil \log_2(2t) \rceil$ and $d' = 2^k$, the moment-model extended BCH code `EBCHSet F t` satisfies $W_C(X) \equiv (1 + X^{d'})^{2^m/d'} \pmod{2^{m-k+1}}$ and $W_C(X) \in \mathcal{P}_{2^m / d'}$. |
| `heninger_rains_sloane_cyclic_parity_extension` | For any primitive element $\alpha \in F^\times$ of order $2^m - 1$, `extendedCyclicBCHSet α (2^m - 1) t` has minimum distance $\ge 2t$ and satisfies the same congruence and integral root conclusion. |
| `heninger_rains_sloane_exists_field_and_primitive` | Unconditionally constructs a finite field $F$ of cardinality $2^m$ and a primitive element $\alpha \in F^\times$ of order $2^m - 1$ satisfying the extended cyclic BCH theorem for all admissible $(m, t)$. |
| `heninger_rains_sloane_translation_invariant_sets` | For $0 \le r \le m$, any translation-invariant set $A \subseteq (\mathbb{F}_2^m \to \mathbb{F}_2)$ containing `RM r m` satisfies $W_A(X) \equiv W_{\mathrm{RM}(r,m)}(X) \equiv (1 + X^{2^{m-r}})^{2^r} \pmod{2^{r+1}}$ and $W_A(X) \in \mathcal{P}_{2^r}$. |
| `heninger_rains_sloane_translation_invariant_vectorSpace` | Coordinate-free form of Theorem 2 on any $m$-dimensional $\mathbb{F}_2$-vector space $V$ containing `reedMuller V r`. |

[PowerSeriesRoot.lean](HeningerRainsSloane/PowerSeriesRoot.lean) proves the Catalan-series power-of-two lifting criterion. [ReedMuller.lean](HeningerRainsSloane/ReedMuller.lean) establishes Reed-Muller orthogonality and weight-enumerator congruence. [OrbitTheorem.lean](HeningerRainsSloane/OrbitTheorem.lean) proves the translation-stabilizer orbit comparison, and [BCHCode.lean](HeningerRainsSloane/BCHCode.lean) proves the BCH-to-Reed-Muller inclusion and cyclic parity-extension equivalence.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [HeningerRainsSloane](HeningerRainsSloane.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-heninger-rains-sloane-bch-roots.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
