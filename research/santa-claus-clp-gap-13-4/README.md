# A Configuration LP Integrality Gap of 13/4 for the Santa Claus Problem

- **Author:** Tomás Correia ([www.tomdco.com](https://www.tomdco.com), ORCID `0009-0002-4052-0142`)
- **Date:** 18 December 2026 (Edition v2.0, Lean 4 Machine-Checked)
- **Zenodo DOI:** [`10.5281/zenodo.25384559`](https://doi.org/10.5281/zenodo.25384559) (Concept DOI: `10.5281/zenodo.25297810`, superseding v1.0 `10.5281/zenodo.25297811`)
- **Canonical Research Page:** [tomdco.com/research/santa-claus-clp-gap-13-4](https://www.tomdco.com/research/santa-claus-clp-gap-13-4)
- **Domain:** Computer Science (`68 Computer Science`, `cs.DS` / `math.CO`)
- **Formal Verification:** Complete end-to-end Lean 4 formalization in [`verify/lean4/`](verify/lean4/) (`8,191` lines across `9` files, `leanprover/lean4:v4.37.0-rc1` + Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` custom axioms, `0` `native_decide`; all `23/23` audited declarations depend solely on `[propext, Classical.choice, Quot.sound]`).

## Summary

We prove that the Configuration Linear Program (CLP) for restricted max-min fair allocation (the Santa Claus problem) has integrality gap at most $13/4 = 3.25$: whenever a target threshold $T > 0$ is CLP-feasible, there exist pairwise disjoint desired subsets $A_p \subseteq R_p$ with $v(A_p) \ge 4T/13$ for every player $p$. This improves Boehmer and Huang's (`arXiv:2611.15392v1`, November 2026) $17/5 = 3.4$ upper bound by $3/20 = 0.15$.

1. **Discounted three-phase pricing and stopping lemmas:** Two initial pricing phases assign elevated caps $A = 9/8$ (with a sub-threshold discount $A(x) = \max(1, \frac{5}{4}x - \frac{1}{16})$ for $x \le 7/8$) and $B = 17/16$, allowing short two-explosion sequences to cover interfering large items and ruling out residual combinations with $a + b > 37/20$ (Phase A) or $b > 19/20$ (Phase B).
2. **Cartesian Product Lemma for residual bundles:** At the final Phase C stopping graph $G_*$, minimal bundles inside any player's remaining item set $Y \subseteq Y_p$ of value in $[1, 2]$ form a Cartesian product $H_1 \times \dots \times H_k$ of pairwise disjoint groups with $v(Y \setminus H_i) < 1$, and every player satisfies $v(Y_p) \le 2$. Combined with a self-contained weighted Hodge-Laplacian proof of the Aharoni-Berger-Meshulam incidence bound, a fractional incidence cover pays for all but a free subset of value strictly below $1$ without exploding down to cardinality $2$. Edition v2.0 explicitly seals the $e' = f$ branch in Lemma 5.1 discovered during Lean 4 formalization.
3. **Unified pricing, Farkas template optimality, and Lean 4 formalization:** Every configuration pays at least $M = 5/2$ across all six cap-pair cases, giving $\eta(G[Q]) \ge |Q|$ and completing the topological transversal proof. An explicit Farkas dual $(3/8, 3/8, 1/4, 1/2, 1/2, 1)$ certifies that $13/4$ is exactly optimal within the six-row factor-revealing pricing LP. The entire proof (from scratch real augmented simplicial homology through Theorem 1, Proposition 7.1, and the gap-2 witness) is formally machine-checked in Lean 4 in `verify/lean4/`. The result is existential; polynomial-time constructivity and lower bounds above $2$ remain open.

## Contents

- `paper.pdf`: Typeset standalone preprint (8 pages, `amsart`, SHA-256 `45551ea55bbf36a5c85671646ee8d3cbe9a00144b66e1af1b088faf7403883b6`).
- `paper.tex`: Complete LaTeX source.
- `verify/lean4/`: Complete end-to-end zero-sorry Lean 4 formalization (`8,191` lines across `9` source files: `SantaClaus134.lean`, `Defs.lean`, `Topology.lean`, `Phases.lean`, `ProductLemma.lean`, `TheoremMain.lean`, `FarkasLP.lean`, `Main.lean`, `Audit.lean`).
- `verify_santa_claus_gap.py`: Standalone exact integer/rational Python verifier (401 lines, stdlib `fractions`/`itertools`/`functools` only; 0 floats, 0 true-divisions, 0 asserts; SHA-256 `f52a2b2672af2277086ec90d10bc6fabc9e557f4a81c5c9d9bbe05bfec21bcc5`).
- `REPLAY.md`: Exact reproduction commands and SHA-256 verification receipts for both Lean 4 and Python.
