# An upper factor-complexity exponent within 0.00000002 of log(3)/log(3/2) for smooth binary words

Let p(n) count all finite smooth words of length n over {1,2}, and set ρ = log(3)/log(3/2). We prove p(n) = O(n^β), where β = 1 + log(2)/log(λ), λ = (3/2)(1 − α²)/√(1 + α²), and α = 1/18750. The exponent satisfies 0 < β − ρ < 0.00000002. Averaging reciprocal squared lengths over complementary pairs in the strong bispecial tree cancels the linear letter-frequency error. The same argument gives the conjectured order Θ(n^ρ) if the frequency of 2 in sufficiently long smooth words is within O((log n)^(−1/2−η)) of one half uniformly for some η > 0. The unconditional exact order remains open.

Written proof with independent machine review. Human expert review and Lean verification are pending.

OpenAI Codex (GPT-6, 8 December 2026) developed and drafted the argument and wrote the finite controls. A separate Codex session audited the proof and wrote the independent checks. A further Codex session prepared the paper and release and replayed both checks. The author takes responsibility for the content as published.

[Paper and data](https://doi.org/10.5281/zenodo.24974212) · [Canonical research page](https://www.tomdco.com/research/cassaigne-smooth-words-bispecial) · [Proof](PROOF.md) · [Finite verification replay](REPLAY.md) · [Build the paper](REBUILD.md).

Replay archive SHA-256 `225f12452e23c2eda7243630014c6b784808601c0e7d070b75d05ec9a674c988`.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).
