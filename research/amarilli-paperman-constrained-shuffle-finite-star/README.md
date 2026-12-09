# NP-completeness of constrained shuffle for finite stars with an occurring letter and no positive pure power of that letter

For every fixed finite set of words in which some letter occurs in a word but no positive pure power of that letter belongs to the set, we prove that deciding whether a tuple of words can be interleaved into a concatenation of words from the fixed set is NP-complete. This proves the hardness conjectured by Amarilli and Paperman. We reduce from unary three-partition by assigning a weight to the chosen letter and a common opposite-sign weight to the remaining letters. The weights restrict every successful interleaving to generators with extremal letter counts, giving prefix bounds that recover the partition. Lean checks the reduction equivalence and output length, and the full argument has received independent machine review.

Machine-reviewed only. Lean 4.33.1 kernel-checks the indexed reduction equivalence and emitted length. The complexity-theoretic wrapper and constant-scale refinement were checked in prose. Human specialist review and full formalization of the complexity claim remain pending.

OpenAI Codex (GPT-6, December 2026) audited the reduction, developed the Lean and Python artifacts, and prepared the exposition. A separate Codex session produced an independent mathematical audit, independent exact checks, and a Lean replay. Gemini 4 Neon performed an independent cross-family mathematical audit and ran Lean 4.33.1 directly on the reduction source. The author takes responsibility for the content as published.

[Paper and data](https://doi.org/10.5281/zenodo.25021105) · [Canonical research page](https://www.tomdco.com/research/amarilli-paperman-constrained-shuffle-finite-star) · [Proof](PROOF.md) · [Lean and finite verification replay](REPLAY.md) · [Build the paper](REBUILD.md).

Replay archive SHA-256 `5d3cfaf7919f00aab4acc95134aac85ab0322f5b017adb1f3f114371c0698210`.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).
