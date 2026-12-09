# The constrained secret-key bound for binary XOR sources equals mutual information

For every joint law of two binary observations and an eavesdropper who sees their exclusive-or, we prove that Abin and Gohari's constrained upper bound on the secret-key rate equals the mutual information between the two observations. This holds for every residual-entropy threshold from zero to the entropy of the eavesdropper's observation. On any block of independent copies, the bound equals the block mutual information throughout the corresponding threshold range. A decomposition into at most four product laws with a common parity distribution gives a feasible auxiliary, and the chain rule gives the lower bound. The written proof has independent machine review.

Written proof with independent machine review. Human expert review and Lean kernel verification are pending.

OpenAI Codex (GPT-6 family, 9 December 2026) assisted the derivation, implementation and exposition. Gemini 4 Neon independently reviewed the argument and repeated symbolic and finite checks. The author takes responsibility for the content as published.

[Paper and data](https://doi.org/10.5281/zenodo.24995057) · [Canonical research page](https://www.tomdco.com/research/abin-gohari-xor-source-key-capacity) · [Proof](PROOF.md) · [Finite verification replay](REPLAY.md) · [Build the paper](REBUILD.md).

Replay archive SHA-256 `0fa3d921d019948bf6d09d8070d0e1c33a9c1fe34723a2e61494590bae42ca71`.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).
