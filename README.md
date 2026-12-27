# Core-point finiteness modulo all-ones translations characterizes 2-homogeneity for transitive permutation groups

An integral vector $u \in \mathbb{Z}^n$ is a $G$-core point for a permutation group $G \le S_n$ if $\operatorname{conv}(G \cdot u) \cap \mathbb{Z}^n = G \cdot u$. This formalization unconditionally resolves Conjecture 21 of Herr, Rehn, and Schurmann (*Discrete Comput. Geom.* 53, 2015) for every transitive permutation group $G \le S_n$ of degree $n \ge 2$: $G$ has finitely many core points modulo integer translations by the all-ones vector $\mathbf{1}$ if and only if $G$ is 2-homogeneous (transitive on unordered pairs of distinct coordinates), and every non-2-homogeneous transitive group has infinitely many core points of coordinate sum one.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.24990407](https://doi.org/10.5281/zenodo.24990407) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/herr-rehn-schurmann-core-points/verify/lean4) · [MIT license](LICENSE)

## Statements

For $G \le S_n$ acting on $\mathbb{Z}^n$ by permuting coordinates, let `IsCorePoint G u` assert that every integer point in $\operatorname{conv}(G \cdot u)$ lies in $G \cdot u$, let `FiniteCorePointsModOnes G` assert finiteness of core points modulo $\mathbb{Z}\cdot\mathbf{1}$, and let `layerOne n` denote the coordinate-sum-one hyperplane $\{u \in \mathbb{Z}^n : \sum_i u_i = 1\}$.

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `herr_rehn_conjecture21` | For every transitive $G \le S_n$ ($n \ge 2$), `FiniteCorePointsModOnes G ↔ IsTwoHomogeneous G`. |
| `herr_rehn_not_twoHomogeneous_infinite_layerOne` | Every transitive non-2-homogeneous $G \le S_n$ ($n \ge 2$) has infinitely many core points in `layerOne n`. |
| `herr_rehn_theorem2_primitive_rational_ray` | If $G \le S_n$ is primitive and $1^\perp$ has a nonzero proper rational $G$-invariant subspace, there exist $z \in L_1$ and $w \ne 0$ with $\sum_i w_i = 0$ such that $z + m w$ is a $G$-core point for every $m \in \mathbb{N}$. |
| `herr_rehn_imprimitive_core_ray` | Every transitive imprimitive $G \le S_n$ ($n \ge 2$) admits an integral ray $z + m w$ ($z \in L_1$, $\sum_i w_i = 0$, $w \ne 0$) of $G$-core points. |
| `herr_rehn_twoHomogeneous_iff_irreducible_on_sumZero` | For every transitive $G \le S_n$ ($n \ge 2$), $G$ is 2-homogeneous if and only if $1^\perp$ is $\mathbb{R}$-irreducible under $G$. |

The proof splits into four complete branches in [HerrRehn](HerrRehn.lean): [FiniteAndImprimitive.lean](HerrRehn/FiniteAndImprimitive.lean) handles the 2-homogeneous finiteness bound and imprimitive rays; [RationalProjector.lean](HerrRehn/RationalProjector.lean), [IncidenceCriterion.lean](HerrRehn/IncidenceCriterion.lean), and [Theorem2.lean](HerrRehn/Theorem2.lean) construct the shortest-projection and binary-incidence rays for primitive groups with a rational splitting of $1^\perp$; and [IrrationalBranch.lean](HerrRehn/IrrationalBranch.lean) handles primitive groups without proper rational invariant subspaces via Kronecker density.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-herr-rehn-schurmann-core-points.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five theorems open for comparison. [Solution.lean](Solution.lean) imports [HerrRehn](HerrRehn.lean) and verifies that all five theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
