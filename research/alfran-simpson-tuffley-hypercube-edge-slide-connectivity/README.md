# Hypercube edge-slide graphs are connected exactly for irreducible or quasi-irreducible signatures

An edge slide replaces a spanning-tree edge of a hypercube by the opposite edge of a square when the result is still a spanning tree. A signature counts the tree edges in each coordinate direction. It is irreducible if its restriction to no proper nonempty set of directions is a signature of the corresponding smaller cube. We prove that in every positive dimension $n \ge 1$ the edge-slide graph of trees with a given signature is connected exactly when the signature is irreducible or becomes irreducible by repeatedly deleting a direction containing every possible edge in the remaining cube. This proves Conjecture 8.1 of H. A. Al Fran, D. J. W. Simpson, and C. P. Tuffley (*Australas. J. Combin.* 75(3), 2019, 259-295; `arXiv:1807.11183v2`).

Version 3.0 integrates a complete, computer-search-free end-to-end Lean 4.33.1 formalization against Mathlib (`20,233` library LOC across 13 modules plus `61` audit LOC = `20,294` total LOC, `0` `sorry`, `0` warnings under `-DwarningAsError=true`, `40/40` exported theorems and examples strictly on `[propext, Classical.choice, Quot.sound]`, `152.19s` clean rebuild), proving Conjecture 8.1 for all $n \ge 1$ via a uniform inductive step for all $n \ge 5$ and constructive base cases $n = 1, 2, 3, 4$. Independent 3-implementation $Q_5$ census checks (176 signatures, 46 quota classes, 629,604 admissible states) also cross-check dimension five. Human specialist peer review remains pending.

AI mathematical reasoning tools assisted with proof discovery, independent dimension-five census checks, exposition, and the complete end-to-end Lean 4.33.1 formalization. The author takes responsibility for the content as published.

[Paper and data (v3.0)](https://doi.org/10.5281/zenodo.25061832) · [Canonical research page](https://www.tomdco.com/research/alfran-simpson-tuffley-hypercube-edge-slide-connectivity) · [Lean 4 verification (`20,233` LOC)](verify/lean4/) · [Statement check](verify/lean4/STATEMENT_CHECK.md) · [Verification audit](verify/lean4/VERIFICATION.md) · [Proof](PROOF.md) · [Finite verification replay](REPLAY.md) · [Build the paper](REBUILD.md).

Polished v3.0 PDF SHA-256 `6630b2da24da851b5a71d84c134cf35493e4e704368ef1ef6331d1ddab00179e`. Replay archive SHA-256 `f97b64f9153659b2550d0999ad280ec3d1c329e803b9ec08c93ae6323314f7b3`.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).
