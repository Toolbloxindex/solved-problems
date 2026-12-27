# Coding-Theoretic Zero-Sum Incidence Identities and Exact Thresholds for Elementary Abelian 2-Groups

This Lean 4 formalization proves Theorems 1 through 5, Lemma 4.1, and Corollary 4.1 of *Coding-Theoretic Zero-Sum Incidence Identities, Characteristic-$p$ Exactness, and Exact Thresholds for Elementary Abelian $2$-Groups* (Edition v2.0). Building on the zero-sum incidence identity framework of Pop, Rad, and Turcas, it establishes iterated characteristic-$p$ transfer, exact $p$-group thresholds $\kappa_t(H; K) = D(H) + t$, cyclotomic-Fourier sphere-packing and binary covering-radius criteria, an exact $4t \times 4t$ simplex interpolation determinant yielding exact $\kappa_1(C_2^r; K)$ for all $r \ge 1$, the complete rank-four hierarchy for $C_2^4$ with $D(C_2^4 \oplus H) \le 2D(H) + 4$, and a general rank-$r$ integral hierarchy of length $2t + c_r$ with $c_r \le \lceil \sqrt{(2 \ln 2) r}\, 2^{r/2} \rceil$.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25393943](https://doi.org/10.5281/zenodo.25393943) · [Original Lean 4.37.0-rc1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/davenport-incidence-identities/verify/lean4) · [MIT license](LICENSE)

## Statements

For a finite abelian group $G$, `davenportNum G` is its Davenport constant $D(G)$. Given an indexed sequence $U : \mathrm{Fin}\,N \to G$, `zeroSets U` is the family $Z(U)$ of nonempty zero-sum index subsets, `IncidenceIdentity R U t` is a degree-$t$ incidence identity $(c_E)_{E \in Z(U)}$ over $R$ satisfying $\sum c_E = 1$ and $\sum_{E \supseteq J} c_E = 0$ for $1 \le |J| \le t$, and `kappaNum G K t` is the incidence threshold $\kappa_t(G; K)$.

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `davenport_charp_exactness_and_transfer` | Theorem 1: $\kappa_s(Q \oplus H; \mathbb{F}_p) \le \kappa_{s + D(H) - 1}(Q; \mathbb{F}_p)$, exact $\kappa_t(H; K) = D(H) + t$ when $\operatorname{char}(K) = p$, universal lower bound $\kappa_t(G; K) \ge D(G) + t$, and non-homocyclic lower bound $\kappa_t(Q; K) \ge m_r t + D^*(Q)$ when $\operatorname{char}(K) \nmid m_r$. |
| `davenport_fourier_coding_criteria` | Theorem 2: sphere-packing volume bound for integral $I_t$-identities, binary covering-radius criterion with $\{\pm 1\}$ weights, and hyperplane-Fourier criterion $c_E = (-1)^{|E|+1}$ for $N \ge 2^{r-1} + t + 1$ distinct elements of $C_2^r$. |
| `davenport_hamming_simplex_and_kappa1` | Lemma 4.1 & Theorem 3: exact $4t \times 4t$ determinant $|\det(M_{m, t})| = 2^{2t^2 + (m-3)t + 1}$, Hamming-simplex lower bound $\kappa_t(C_2^r; K) \ge 2t + r + m - 1$ ($\operatorname{char}(K) \neq 2$), and exact $\kappa_1(C_2^r; K) = \min\{N \ge 1 : 2^r(N+1) < 2^N\} = r + m(r) + 1$ with $\{\pm 1\}$ integral weights. |
| `davenport_rank_four_hierarchy` | Theorem 4 & Corollary 4.1: integral $I_t$-identity hierarchy at $L_4(0) = 5$, $L_4(t) = 2t + 6$ ($t \ge 1$), exact $\kappa_t(C_2^4; K)$ for all fields $K$, $D(C_2^4 \oplus H) \le 2D(H) + 4$ for nontrivial odd $p$-groups $H$, sharp rank-4 bracket $D^*(G) \le D(G) \le D^*(G) + 1$, and $21 \le D(C_6^4) \le 22$, $37 \le D(C_{10}^4) \le 38$. |
| `davenport_general_rank_hierarchy` | Theorem 5: general rank-$r$ integral $I_t$-identity hierarchy at length $2t + c_r$ ($r \ge 2, t \ge 1$), analytical bound $c_r \le \lceil \sqrt{(2\ln 2)r}\,2^{r/2} \rceil$, transferred bound $D(C_2^r \oplus H) \le 2(D(H) - 1) + c_r$, and exact values $c_2 = 3, c_3 = 4, c_4 = 6, c_5 = 10$. |

Inside the [`DavenportIncidence`](DavenportIncidence.lean) library, [`Defs.lean`](DavenportIncidence/Defs.lean) and [`Prelim.lean`](DavenportIncidence/Prelim.lean) prove invariant-factor uniqueness, Olson's theorem, separator duality, and Pop-Rad-Turcas transfer; [`CharP.lean`](DavenportIncidence/CharP.lean) proves Theorem 1; [`Fourier.lean`](DavenportIncidence/Fourier.lean) proves Theorem 2; [`SimplexDet.lean`](DavenportIncidence/SimplexDet.lean) and [`Hamming.lean`](DavenportIncidence/Hamming.lean) prove Lemma 4.1 and Theorem 3; [`RankFour.lean`](DavenportIncidence/RankFour.lean) proves Theorem 4 and Corollary 4.1; and [`GeneralRank.lean`](DavenportIncidence/GeneralRank.lean) proves Lemma 6.1 and Theorem 5.

## Local verification

The project pins Lean `v4.37.0-rc1` and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build Challenge Solution
```

[`Challenge.lean`](Challenge.lean) imports only Mathlib and states the five theorems with `by sorry` placeholders for comparison. [`Solution.lean`](Solution.lean) imports [`DavenportIncidence`](DavenportIncidence.lean), proves all five statements without `sorry`, and prints the axiom dependencies of each theorem. The [Comparator configuration](comparator-davenport-incidence.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
