# Dyadic integrality of every entry of the half-plane percolation kernel

For all integers $1 \le b < a$, this development proves Conjecture 6.1 of Akyazi-Zavadski, Berestycki and Chhita (`arXiv:2611.26570v1`): the scaled half-plane inverse-Kasteleyn kernel satisfies

$$
2^{2a + 2b - 2} H_\infty(a, b) \in \mathbb{Z},
$$

and the exponent $2a + 2b - 2$ is sharp, attained at $(a, b) = (20, 12)$ where $2^{62} H_\infty(20, 12) = 146600678376026875$ is odd. Applying this entrywise bound to the $2k \times 2k$ skew-symmetric nested-arch matrix $M_k$ proves Romik's 2013 dyadic rationality conjecture for $k$ nested arches:

$$
\mathbb{P}_{\mathbb{H}}(F_k) = \operatorname{Pf}(M_k) \in 2^{-4k^2 - 2k} \mathbb{Z}
$$

for every $k \ge 0$, certified against Mathlib's `Matrix.det` via $\operatorname{Pf}(M_k)^2 = \det(M_k)$ and verified on the exact Table 1 controls $\mathbb{P}_{\mathbb{H}}(F_1) = 3/8$ and $\mathbb{P}_{\mathbb{H}}(F_2) = 59/1024$.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.24988005](https://doi.org/10.5281/zenodo.24988005) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/berestycki-romik-percolation-dyadic/verify/lean4) · [MIT license](LICENSE)

## Statements

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `berestycki_romik_conjecture_6_1` | For all integers $1 \le c_2 < c_1$, $2^{2c_1 + 2c_2 - 2} H_\infty(c_1, c_2) \in \mathbb{Z}$. |
| `berestycki_romik_conjecture_6_1_sharp` | Exact value $2^{62} H_\infty(20, 12) = 146600678376026875$, non-integrality of $2^{61} H_\infty(20, 12)$, and optimality of the exponent $2c_1 + 2c_2 - 2$. |
| `berestycki_romik_nested_arch_dyadic` | For every $k \in \mathbb{N}$, $2^{4k^2 + 2k} \mathbb{P}_{\mathbb{H}}(F_k) \in \mathbb{Z}$. |
| `berestycki_romik_pfaffian_cert_and_controls` | For every $k \in \mathbb{N}$, $M_k^T = -M_k$ and $\mathbb{P}_{\mathbb{H}}(F_k)^2 = \det(M_k)$, with exact controls $\mathbb{P}_{\mathbb{H}}(F_1) = 3/8$ and $\mathbb{P}_{\mathbb{H}}(F_2) = 59/1024$. |

The proof in [BerestyckiRomik](BerestyckiRomik.lean) combines the literal kernel and Catalan bridge ([Defs.lean](BerestyckiRomik/Defs.lean)), formal power-series residue and Lagrange-Burmann change-of-variable identities ([FormalResidues.lean](BerestyckiRomik/FormalResidues.lean)), the three Lemma 3 residue evaluations ([Lemma3.lean](BerestyckiRomik/Lemma3.lean)), pole vanishing and integral normalized residues ([PoleEvaluations.lean](BerestyckiRomik/PoleEvaluations.lean)), unit-triangular Catalan-shift inversion and sharpness at $(20, 12)$ ([CatalanExpansion.lean](BerestyckiRomik/CatalanExpansion.lean)), and Cayley's Pfaffian-determinant theorem and nested-arch dyadic bound ([Pfaffian.lean](BerestyckiRomik/Pfaffian.lean)).

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-berestycki-romik-percolation-dyadic.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and defines the literal kernel and nested-arch Pfaffian matrix. [Solution.lean](Solution.lean) proves all four theorems via `BerestyckiRomik` and prints their axiom dependencies, strictly within `propext`, `Classical.choice`, and `Quot.sound`.
