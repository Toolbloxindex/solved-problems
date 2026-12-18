# Woodall's Conjecture at Dicut Size Three: Binary Rigidity, All-Rank Paving Packing, and Finite-Field Prescriptions

- **Author:** Tomás Correia (ORCID [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Edition:** v1.0 (18 December 2026)
- **Zenodo DOI:** [10.5281/zenodo.25398625](https://doi.org/10.5281/zenodo.25398625) (Concept DOI: [10.5281/zenodo.25398624](https://doi.org/10.5281/zenodo.25398624))
- **Verification Tier:** Cross-Family Checked (multi-family proof synthesis + hostile independent line-by-line audits + standalone zero-float exact replay suite `verify/replay.sh`)

## Main Results

Addresses Woodall's 1976 conjecture ($\nu(D) = \tau(D)$) at the first open case $\tau(D) = 3$ in the standard reduced setting of $3$-edge-connected $(3, 4)$-bipartite digraphs governed by their active matroid $M = M_1(D)$ on the degree-four sources:

1. **Theorem 1 (All-Rank Binary Woodall and Wheel Rigidity, Computer-Free):** Every reduced $(3, 4)$-bipartite digraph with binary active matroid $M_1(D)$ of arbitrary rank $R \ge 0$ (graphic, cographic, regular, $F_7$-free, $F_7^*$-free, or unrestricted binary) satisfies Condition (1.1) and packs three arc-disjoint dijoins ($\nu(D) = 3$). Every $3$-connected binary terminal piece of size at least $4$ in the strict-factor $2$-sum decomposition is forced to be the wheel $M(W_r)$ with weight $2$ on spokes and weight $1$ on rim edges. Proved completely analytically via a field-free local cut-witness inequality and binary bridge enlargement (zero Seymour $3$-sums, zero cycle-cover conjectures, zero computers).
2. **Theorem 2 (All-Rank Paving Woodall, Zero SAT/DRAT):** Every reduced $(3, 4)$-bipartite digraph with paving active matroid $M_1(D)$ of arbitrary rank $R \ge 1$ satisfies Condition (1.1) and $\nu(D) = 3$, proved via parity-basis exchange, $12$ exact integer Farkas duals ($r = 4..14$, $103{,}872$ lists), $48$ joint duals ($r = 15..62$), exact integer bounds ($r = 63..1999$), and an analytic entropy tail ($r \ge 2000$).
3. **Theorem 3 (All-Rank Mixed-Class and Finite-Field Prescriptions):** Condition (1.1) and $\nu(D) = 3$ hold for arbitrary all-rank $2$-sum and chain-face mixtures of binary, strongly base orderable (gammoid, transversal, bicircular), rank-or-corank $\le 3$, point-share $\phi(e) \ge 2$ (wheel alone without a field), tight-fundamental-hyperplane basis, arbitrary-leg spike, quantitative weighted paving and sparse paving, and exhaustive zero-float finite-field pieces over $\mathbb{F}_3$ (rank or corank $\le 6$, closing all ternary paving and all $\{U_{2,5}, U_{3,5}, M(K_4)\}$-free matroids in every rank), $\mathbb{F}_4$ ($\le 5$), and $\mathbb{F}_5$ ($\le 4$) ($373{,}339$ weight masks tested, $0$ unresolved).
4. **Theorem 4 (Sharpness, Digraph Realizations, and Matroidal Separation):** Explicit infinite reduced $(3, 4)$-bipartite digraph families realizing doubled-spoke wheels $W_k$ ($k \ge 3$), simple zero-inactive-source whirls $D(\mathcal{W}^k)$ ($k \ge 3$), and non-binary, non-SBO, non-paving ternary active matroids $D(T_k)$ ($k \ge 4$) plus quaternary $U_{2,5}$-minor $D_{34a}$, proving binary wheel rigidity is strictly sharp at $\mathbb{F}_2$; alongside an exact $\Theta(\log r)$ phase transition separating abstract from digraph-realizable weighted sparse paving prescriptions (zero-float unit-weight separation already at $r = 26, m = 78$).

## Files

- `paper.pdf`: 22-page AMS journal (`amsart`) preprint PDF (SHA-256 `93b0cf930fbb6f60625731f210b10e1966cb51cf160c3925b8eff017790c6363`).
- `paper.tex`: Complete LaTeX source (SHA-256 `f52bc00bc66d2d12c1b87488918f7ec520bbb9cf91940dc13a54150168880949`).
- `verify/`: Standalone zero-float verification suite (`replay.sh`, `verify_paving.py`, `paving_certs/`, `small.py`, `diagnostics.py`, `named.json`, `census.cpp`, `census.py`, `run34.log`..`run54.log`, `verify_realizations_and_sharpness.py`).
- `REPLAY.md`: Full verification summary and cryptographic receipts.

## Disclosure

AI mathematical reasoning tools across multiple model families assisted with proof development, symbolic derivations, independent adversarial auditing, exposition, and verification scripting. Independent human specialist peer review and proof-assistant formalization remain pending.
