# The exact stationary denominator of the disordered asymmetric Glauber chain

In the disordered asymmetric Glauber chain, each binary spin flips at one of two independent site rates according to whether it agrees with its left neighbor, and the left boundary spin is fixed at zero. For every positive chain length we prove that the least common polynomial denominator of the stationary probabilities is the product of the sums of both rates at each site and the sums of all four rates at each unordered pair of sites. The resulting integer polynomial weights have no common nonunit factor. This proves Arvind Ayyer’s Conjecture 1. We express stationary spin moments as Pfaffians, bound their poles by rank-two residues, and use an integral occupation-moment recurrence to recover the probabilities. The full written proof has received independent machine review.

Machine-reviewed only. Lean 4.33.1 kernel-checks seven residue and exterior-algebra lemmas. Exact symbolic replay checks lengths through five and an independent rational generator check extends through six. Human specialist review and full formalization of stationarity, localization and primitivity remain pending.

OpenAI Codex (GPT-6, December 2026) developed the derivation, implementation, Lean lemmas and exposition. A separate Codex session audited the written proof and recomputed exact checks. Gemini 4 Neon performed an independent cross-family mathematical review and clean-room exact verification, including direct rational generator comparisons through length six. The author takes responsibility for the content as published.

[Paper and data](https://doi.org/10.5281/zenodo.25023319) · [Canonical research page](https://www.tomdco.com/research/ayyer-disordered-asymmetric-glauber-partition-function) · [Proof](PROOF.md) · [Lean and finite verification replay](REPLAY.md) · [Build the paper](REBUILD.md).

Replay archive SHA-256 `158da3444c55fccf5cd9d46d116290f40dd87141cc9b946844c2435ee5e2ed58`.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).
