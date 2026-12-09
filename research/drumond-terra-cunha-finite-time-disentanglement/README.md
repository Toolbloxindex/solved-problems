# Finite-time disentanglement occurs exactly when a continuous bipartite quantum evolution leaves local unitary conjugations

Consider a continuous family of completely positive trace-preserving maps starting at the identity on a finite-dimensional bipartite quantum system with both local dimensions at least two. An initially entangled state becomes separable throughout an open interval of positive times if and only if some map in the family is outside the local unitary conjugations. This proves the conjecture of Drumond, Duarte, Terra Cunha and Nemes for all such systems. The proof turns equality in a white-noise separability bound into a purity constraint on channels near the identity. Tests on overlapping coordinate subspaces then force locality. The paper also characterizes time-homogeneous generators that avoid disentanglement and gives a trace identity for dissipative generators in equal local dimensions. Independent AI reviews checked the written proof. Human specialist review and a full Lean formalization remain pending.

The written proof received independent OpenAI Codex and Gemini 4 Neon reviews. Lean checks eleven component lemmas. Exact Python replay certifies 23 finite examples. Human specialist review and a full Lean formalization remain pending.

OpenAI Codex developed the argument and prepared the Lean lemmas and numerical certificates. A separate Codex session audited the proof and replayed the certificates with separate exact code. Gemini 4 Neon independently audited the proof and recomputed selected identities and examples in Python on 9 December 2026. A separate Codex session prepared this edition. The author takes responsibility for the content as published.

[Paper and data](https://doi.org/10.5281/zenodo.25025785) · [Canonical research page](https://www.tomdco.com/research/drumond-terra-cunha-finite-time-disentanglement) · [Proof overview](PROOF.md) · [Finite verification replay](REPLAY.md) · [Build the paper](REBUILD.md).

Replay archive SHA-256 `300af10eb17275486ca9bf17b200b4d8b3cace96a900d71e75dc5bae21aa54db`.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).
