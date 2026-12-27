# Hypercube edge-slide graphs are connected exactly for irreducible or quasi-irreducible signatures

This Lean 4.37.0-rc1 formalization gives a complete, computer-search-free proof of Conjecture 8.1 of H. A. Al Fran, D. J. W. Simpson, and C. P. Tuffley (*Australas. J. Combin.* 75(3), 2019, 259-295; `arXiv:1807.11183v2`): for every dimension $n \ge 1$ and every directional spanning-tree signature $S$ of the hypercube $Q_n$, the edge-slide graph $\mathcal{E}(S)$ is connected if and only if $S$ is irreducible or quasi-irreducible.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25061832](https://doi.org/10.5281/zenodo.25061832) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/alfran-simpson-tuffley-hypercube-edge-slide-connectivity/verify/lean4) · [MIT license](LICENSE)

## Statements

Vertices of $Q_n$ are encoded as `Vertex n := Finset (Fin n)`, edges flip a single coordinate (`flip v d := symmDiff v {d}`), and [Challenge.lean](Challenge.lean) defines `hypercube`, `SpanningTree`, `signature`, `EdgeSlide`, `SlideReachable`, `EdgeSlideGraphConnected`, `IsSignature`, `IsReducible`, `IsIrreducible`, `IsUnsatIrreducible`, and `IsQuasiIrreducible`.

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `conjecture_8_1` | For every $n \ge 1$ and every spanning-tree signature $S : \mathrm{Fin}\ n \to \mathbb{N}$ of $Q_n$, `EdgeSlideGraphConnected S ↔ IsIrreducible S ∨ IsQuasiIrreducible S`. |
| `conjecture_8_1_iff_unsatIrreducible` | Equivalent characterization `EdgeSlideGraphConnected S ↔ IsUnsatIrreducible S` via iterated deletion of saturated coordinates of count $2^{k-1}$. |
| `edgeSlideGraphConnected_of_irreducible` | Uniform inductive sufficiency theorem: for every $n \ge 1$ and every irreducible signature $S$, the edge-slide graph $\mathcal{E}(S)$ is connected. |
| `conjecture_8_1_concrete_witnesses` | Seven concrete verified non-vacuity witnesses across $n = 2, 3, 4, 5$ covering irreducible, quasi-irreducible, and disconnected strictly reducible signatures. |

## Scope

All four theorems are proved unconditionally from first principles using only `[propext, Classical.choice, Quot.sound]`, including Tuffley's (2012) signature inequalities, Theorems 7.1, 8.2, and 8.3 of Al Fran-Simpson-Tuffley (2019), leftmost water-filling splitting signatures, uniform upper-face tile reconfiguration for all $n \ge 5$, and constructive base cases $n = 1, 2, 3, 4$.

## Verification

```bash
lake build Challenge Solution
lake comparator --config=comparator-alfran-simpson-tuffley-edge-slide.json
```
