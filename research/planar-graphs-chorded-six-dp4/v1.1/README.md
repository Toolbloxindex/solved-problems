# Finite simple planar graphs without chorded six-cycles are DP-4-colorable

Every finite simple planar graph without a chorded six-cycle is DP-4-colorable. In every four-fold correspondence cover of such a graph, every compatible coloring of a triangle extends to the whole graph. This proves Fang, Huang, Wang and Wang’s Conjecture 1.7. We divide each remaining triangular-cluster deficit among its eligible wheels. A negative wheel must carry three triangular arms. Shared primary vertices either supply extra charge or form a reducible pair of diamonds. For disjoint primary arms, the constraints on two remaining branches project to a partial matching between their attachments, including when both branches end at one secondary wheel. A two-tip coloring argument handles the smaller linked-wheel configurations. Separate sessions of the same model family reviewed the written proofs. An independent cross-family review reran the exhaustive checks. Lean checks two fan-coloring lemmas, and computations cross-check local steps.

Machine-reviewed written proof. Lean kernel-checks two local fan-coloring lemmas. Human expert review of the global theorems is pending.

OpenAI Codex (GPT-6, 6 December 2026) searched the literature and developed, wrote and checked the proof. Separate Codex sessions reviewed the mathematics and reran the local checks. An independent cross-family review by Gemini 4 Neon audited the written proof and reran the exhaustive local checks. OpenAI Codex prepared and verified this editorial revision. The author takes responsibility for the content as published.

[Paper and data](https://doi.org/10.5281/zenodo.24936193) · [Canonical research page](https://www.tomdco.com/research/planar-graphs-chorded-six-dp4) · [Proof](PROOF.md) · [Lean and Python replay](REPLAY.md) · [Build the paper](REBUILD.md).

Lean provenance — [leanprover/lean4](https://github.com/leanprover/lean4), Apache-2.0.

Replay archive SHA-256 `67096916bd5dc7e85c198b0c00264a37377f99509968c9bdf03be3486510095e`.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).
