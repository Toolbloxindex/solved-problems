# Singular-Locus Hyperplanes of Directed-Cycle Linear Compartmental Models: Disproof and Complete Dichotomy

For every generically locally identifiable single-input, single-output $n$-compartment directed-cycle linear compartmental model ($n \ge 3$, $\mathrm{In} = \{1\}$, $\mathrm{Out} = \{p\}$, $1 \le p \le n$), Conjecture 4.6 of Ahmed et al. (*SIAM J. Appl. Dyn. Syst.* 25(1), 2026) predicted that the singular locus $\mathcal{S}_{\mathcal{M}}$ contains every hyperplane $H_{a,\ell} = \{k_{\ell+1,\ell} + k_{0\ell} = k_{a+1,a}\}$ for $a \in [p - 1] \setminus \mathrm{Leak}$ and $\ell \in \mathrm{Leak} \cap [p]$. This formalization proves a sharp necessary-and-sufficient dichotomy: Conjecture 4.6 holds if and only if $\mathrm{Leak} \cap [p - 1] \ne \varnothing$.

When $\mathrm{Leak} = \{p\}$ ($2 \le p \le n$), a division-free signed Vandermonde-Lagrange factorization of an $(n + 1) \times (n + 1)$ Jacobian minor over $\mathbb{Z}[\theta]$ refutes $H_{a,p} \subseteq \mathcal{S}_{\mathcal{M}}$ via an explicit strictly positive integer witness and a nonempty principal Zariski-open subset. Whenever $\mathrm{Leak} \cap [p - 1] \ne \varnothing$, explicit polynomial Jacobian nullvectors certify $H_{a,\ell} \subseteq \mathcal{S}_{\mathcal{M}}$ for every admissible pair.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25068397](https://doi.org/10.5281/zenodo.25068397) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/ahmed-shiu-directed-cycle-singular-locus/verify/lean4) · [MIT license](LICENSE)

## Statements

Compartments $1, \dots, n$ are indexed by `Fin n` with input `0` and output `p - 1`. Let `SingularLocus n p Leak`, `GenericallyLocallyIdentifiable n p Leak`, `Hyperplane n Leak a l`, `minorPolyP`, and `minorSubmatrixPoly` be defined as in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `ahmed_shiu_disproof_sole_output_leak` | Theorem 1.1(a): For $n \ge 3$, $2 \le p \le n$, $\mathrm{Leak} = \{p\}$, and $a \in [p - 1]$, $H_{a,p} \not\subseteq \mathcal{S}_{\mathcal{M}}$, witnessed by a strictly positive integer point and a nonempty principal Zariski-open subset of $H_{a,p}$ disjoint from $\mathcal{S}_{\mathcal{M}}$. |
| `ahmed_shiu_affirmative_upstream_leak` | Theorem 1.1(b): Whenever $\mathrm{Leak} \cap [p - 1] \ne \varnothing$, every predicted hyperplane $H_{a,\ell}$ ($a \in [p - 1] \setminus \mathrm{Leak}$, $\ell \in \mathrm{Leak} \cap [p]$) satisfies $H_{a,\ell} \subseteq \mathcal{S}_{\mathcal{M}}$. |
| `ahmed_shiu_complete_dichotomy` | Theorem 1.1(c): For every generically locally identifiable model with at least one admissible $(a, \ell)$ pair, $H_{a,\ell} \subseteq \mathcal{S}_{\mathcal{M}}$ for all admissible $(a, \ell)$ if and only if $\mathrm{Leak} \cap [p - 1] \ne \varnothing$. |
| `ahmed_shiu_global_minor_factorization` | Theorem 1.2(a): Exact signed determinant identity $\det M = -\kappa^{n-p+1}(\prod z_j)\Delta(z)\Delta(x)P_{p-1}(x; y)$ in $\mathbb{Z}[\theta]$ for $\mathrm{Leak} = \{p\}$. |
| `ahmed_shiu_irreducible_and_singular_locus_p_eq_n` | Theorem 1.2(c): $P_m(x_1, \dots, x_m; y)$ is irreducible in $\mathbb{C}[x_1, \dots, x_m, y]$ for every $m \ge 2$, and for $p = n$, $\mathrm{Leak} = \{n\}$, $\theta \in \mathcal{S}_{\mathcal{M}} \iff (\prod x_i)\Delta(x)P_{n-1}(x; y) = 0$. |

[SymmetricPoly.lean](AhmedShiuCycle/SymmetricPoly.lean) establishes elementary symmetric polynomial and Vandermonde-derivative identities. [Model.lean](AhmedShiuCycle/Model.lean) constructs the compartmental matrix, symbolic Jacobian, and analytic/rank bridges. [Nullvectors.lean](AhmedShiuCycle/Nullvectors.lean) proves `GLI -> IsLeakInterlacing` and the explicit Jacobian nullvectors. [MinorFactorization.lean](AhmedShiuCycle/MinorFactorization.lean) proves Theorem 1.2 via four unimodular block-triangular reductions and variable peeling. [Dichotomy.lean](AhmedShiuCycle/Dichotomy.lean) and [NonVacuity.lean](AhmedShiuCycle/NonVacuity.lean) complete Theorem 1.1 and concrete non-vacuity checks.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [AhmedShiuCycle](AhmedShiuCycle.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-ahmed-shiu-directed-cycle-locus.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
