# Ryser's Conjecture for Five-Partite Hypergraphs with Matching Number Two

- **Author:** Tomás Correia (ORCID [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Edition:** v1.0 (18 December 2026)
- **Zenodo DOI:** [10.5281/zenodo.25399625](https://doi.org/10.5281/zenodo.25399625) (Concept DOI: [10.5281/zenodo.25399624](https://doi.org/10.5281/zenodo.25399624))
- **Verification Tier:** Cross-Family Checked (multi-family proof synthesis + dual independent hostile audits including two zero-shared-code clean-room C++17 re-verifiers, explicit Kuhn maximum bipartite matching checks, ASan/UBSan checks, and standalone zero-float replay suite `verify/replay.sh`)

## Main Result

**Theorem 1 (Ryser's Conjecture at $(r, \nu) = (5, 2)$).** Every five-partite, five-uniform hypergraph $H$ with matching number $\nu(H) \le 2$ satisfies
$$\tau(H) \le 8.$$
Moreover, the bound $8$ is sharp: two vertex-disjoint copies of the dual affine plane $\mathrm{AG}(2, 4)$ form a five-partite, five-uniform hypergraph with $32$ edges, $40$ vertices ($8$ per part), $\nu(H) = 2$, and $\tau(H) = 8$.

Building on Kőnig's theorem, Tuza's intersecting rank-five bound $\tau \le 4$ (re-verified directly inside the bundle), and the projected-matching and disjoint-pair forcing paradigm of Patrick White (`arXiv:2609.14281`) and Ali Uyar (`(4, 3)` and `(6, 1)`), the proof establishes a strictly non-circular elimination of every projected nine-matching in a hypothetical counterexample ($\tau(H) \ge 9$, $\nu(H) \le 2$):

1. **Local six-row exclusion (`Proposition 3.2`):** Every disjointness neighborhood satisfies $4 \le p_I(D(e)) \le 5$ on every pair of parts $I$ ($4{,}096$ local six-row leaves mapped to $512$ representatives, closed in $1{,}000{,}854$ queries).
2. **Exhaustive census and ten-row closure (`Proposition 3.3`):** Exhaustive enumeration of $34{,}658{,}543$ canonical nine-row labelings yields $14{,}584$ non-isomorphic roots; pre-ten-row elimination (`proof1..3.cert`) reduces to $542$, and ten-row closure (`a10.cert`, $54$ extensions across $10$ orbits, $5{,}077$ queries) proves $p_I(H) = 9$ for every pair $I$.
3. **Reduction to $310$ bipartite patterns (`Proposition 3.4`):** Post-ten-row rounds (`proof5..11.cert`) and closure of one exceptional eight-symbol triple projection (`bridge.cpp`, $765$ queries) isolate $310$ bipartite nine-row patterns (`remaining.list`), each using at most $7$ symbols per label column.
4. **Final nine-round elimination (`Proposition 4.1`):** Nine self-bootstrapping universal-list rounds (`round1.cert` through `round9.cert`) eliminate all $310$ patterns:
   $$310 \to 120 \to 84 \to 54 \to 38 \to 20 \to 5 \to 3 \to 1 \to 0$$
   using $297{,}295$ exact queries ($277{,}436$ single, $19{,}859$ pair, $451$ nonempty pair queries generating $240{,}353$ pair replies, maximum height $14$), contradicting $p_I(H) \ge 9$.

## Files

- `paper.pdf`: 9-page AMS journal (`amsart`) preprint PDF (SHA-256 `af7eb7198c45715351b59b6a27383a47398eef6f82d64dd711ca87b267c79911`).
- `paper.tex`: Complete LaTeX source (SHA-256 `695c514538541664f74a0f3bf109744f91b776176b0155c02ec8e7fdf07e1a94`).
- `verify/`: Self-contained zero-float verification bundle (`replay.sh`, `codex_step2/`, `codex_step3/`, `independent/indep_verify_step3.cpp`, `verify_ag24_sharpness.py`).
- `REPLAY.md`: Complete replay instructions and cryptographic receipts.

## Disclosure

AI mathematical reasoning tools across multiple model families assisted with proof development, certificate search, independent adversarial auditing, exposition, and verification scripting. Every finite check is replayed from scratch without floats or external solvers by `bash verify/replay.sh`. Independent human specialist peer review and proof-assistant formalization remain pending.
