# A Strict Quarter Bound for Packing Dijoins and Tree-Peeling Strengthenings

- **Author:** Tomás Correia (ORCID [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Edition:** v2.0 (19 December 2026, Lean 4 Machine-Checked)
- **Zenodo DOI:** [10.5281/zenodo.25404975](https://doi.org/10.5281/zenodo.25404975) (Concept DOI: [10.5281/zenodo.25402609](https://doi.org/10.5281/zenodo.25402609), superseding v1.0 [10.5281/zenodo.25402610](https://doi.org/10.5281/zenodo.25402610))
- **Verification Tier:** Lean 4 Machine-Checked (`verify/lean4/`, `18,488` lines across `13` files under `leanprover/lean4:v4.37.0-rc1` + Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, `6,673` Lake jobs, `-DwarningAsError=true`, `0` `sorry`, `0` `native_decide`, `62/62` audited declarations on `[propext, Classical.choice, Quot.sound]` only) + Cross-Family Audited + Standalone 3-Stage Zero-Float Python Suite (`verify/replay.sh`)

## Main Results

1. **Theorem 1 (Universal Strict Quarter Bound):** Every finite unweighted digraph $D$ having a dicut with minimum directed cut size $\tau(D) \ge 4$ satisfies
   $$\nu(D) \ge \lfloor \tau(D)/4 \rfloor + 1.$$
   In particular, $\tau(D) \ge 8 \implies \nu(D) \ge 3$, $\tau(D) \ge 12 \implies \nu(D) \ge 4$, and $\tau(D) \ge 16 \implies \nu(D) \ge 5$, strictly improving Peng and Wu's universal bound $\lceil \tau(D)/4 \rceil$ (`hexagon:2612.01911v1`, Zenodo `25174328`) at every multiple of four and lowering the universal three-dijoin threshold from nine to eight. The proof is 100% self-contained and computer-free, combining mixed two-edge-cut reduction, an inclusion-minimal nontrivial three-edge shore $Q$, a fill-and-empty asymmetric extension lemma with post-coloring exit orientation, multi-root-set branchings with zero-cost low patterns, truncated supermodular uncrossing, simultaneous nonterminal cubic removals, a disjoint degree-two terminal load budget, and direct global closure without nontrivial three-edge cuts.
2. **Theorem 2 (Self-Contained Spanning-Tree Peeling and Mixed Independent Sets):** Via an elementary unimodular vertex lemma for intersecting crossing-modular systems (zero external box-TDI or $k = 2$ base citations):
   - **(a) Spanning-Tree Packing $+1$:** If $|C \cap H_0| \ge k$ ($k \ge 2$) for every dicut $C$ and $(V, H_0)$ contains $k - 1$ arc-disjoint spanning trees, then $H_0$ packs $k$ disjoint dijoins (implying $\nu(D) \ge t + 1$ for every $2t$-edge-connected digraph, $\nu \ge 3$ at $\tau = 4$ for $4$-edge-connected digraphs, $\nu \ge 4$ at $\tau = 6$ for $6$-edge-connected digraphs, and $\nu \ge 3$ at $\tau \ge 3$ with at most $5$ disjoint $3$-edge shores).
   - **(b) Local Two-Tree Shortcut:** At $t \ge 5$, two local spanning trees yield the stronger three-color extension even with two-edge low dicuts.
   - **(c) Mixed Independent-Set Extension Below $2n - 2$ Edges:** Extends $\tau \ge 3 \implies \nu \ge 3$ below two spanning trees, realized by an explicit infinite $3$-edge-connected $\tau = 3$ family $D_s$ ($s \ge 2$) on $n = 3s + 1$ vertices with $m = 5s + 1 = \frac{5}{3}(n - 1) + 1 < 2n - 2$ arcs.
3. **Theorem 3 (Strength and $d$-Edge-Connected Linear Bounds):** If the Tutte-Nash-Williams strength satisfies $\sigma(G) > 1$, then $\nu(D) \ge \lceil (\frac{1}{2} - \frac{1}{2\sigma(G)})\tau(D) \rceil$. If $G$ is $d$-edge-connected with $d \ge 4$, then $\nu(D) \ge \lfloor (\frac{1}{2} - \frac{1}{d})\tau(D) \rfloor + 1$, giving $\lfloor 3\tau(D)/10 \rfloor + 1$ at $d = 5$ ($\tau = 7 \implies 3$, $\tau = 10 \implies 4$ without Tutte's $3$-flow conjecture) and $\lfloor \tau(D)/3 \rfloor + 1$ at $d = 6$ (improving the $3$-flow bound $\lceil \tau/3 \rceil$ at every multiple of $3$).
4. **Theorem 4 (Vertex-Parity Characterization, Circular-Flow Barrier, and Exact $\tau = 7$ Barrier):** Exact vertex-parity lattice realization of balanced splits via elementary path reversal, circular-flow barrier $\alpha(G) = 1 - 2/\phi_c(G)$ for cut-oblivious rounding, and an explicit $234$-vertex, $459$-edge ($< 2n - 2$) $3$-edge-connected digraph $D_{234}$ with $\tau = \nu = 7$, zero nontrivial $3$-edge cuts, and universal single-root fractional dual ratio $B/L_0 = 282/144 = 47/24 < 2$ for every one of its $234$ roots.

## Files

- `paper.pdf`: 18-page AMS journal (`amsart`) preprint PDF (v2.0, SHA-256 `e9da747549a90661c57ed0a1f0024f25ab7f3ce1fabbe851aaa10ff3f5f2e9d4`).
- `paper.tex`: Complete LaTeX source (v2.0).
- `verify/lean4/`: Complete end-to-end pure-kernel Lean 4 formalization (`18,488` lines across `13` files, `62/62` standard-axiom declarations in `WoodallStrictQuarter/Audit.lean`).
- `verify/`: Self-contained zero-float Python verification suite (`replay.sh`, `core/`, `stress_audit.py`, `verify_ds_family.py`).
- `REPLAY.md`: Complete Lean 4 and Python replay instructions and cryptographic receipts.

## Disclosure

AI mathematical reasoning tools across multiple model families assisted with proof development, independent adversarial auditing, Lean 4 formalization, exposition, and verification scripting. Every theorem, corollary, proposition, and barrier construction is proved completely and analytically without computer assistance and is formally machine-checked end-to-end in Lean 4 (`verify/lean4/`, `0` `sorry`, `0` `native_decide`, standard axioms only), while every auxiliary test and barrier check is independently replayed without floats or external solvers by `bash verify/replay.sh`. Independent human specialist peer review remains pending.
