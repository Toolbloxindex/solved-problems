# Binary universal partial cycles of diamondicity one at every power-of-two order from four

A binary universal partial cycle of order n and diamondicity one is a cyclic word over {0, 1, *} in which every window of length n contains exactly one wildcard * and every binary word of length n is matched by exactly one window. Such cycles can exist only when n is a power of two. We prove that they exist for every order 2^k with k ≥ 2, resolving Conjecture 9.1 of Fillmore, Goeckner, Kirsch, Martin and McGinnis and the existence question in Sawada's Problem 17. The construction pulls back matchings that are invariant under the complemented cycling register along the XOR of the two halves of a word, which doubles the order, starting from an explicit order-8 seed. The proof has been formalized in Lean 4 with Mathlib.

Machine-reviewed only. Lean verifies the formal theorem. Independent human review is pending.

OpenAI Codex (GPT-6) developed the proof, code and Lean 4 formalization. Claude Opus assisted with exposition and typesetting. Gemini 4 Neon independently reviewed the original proof and the formalization and manuscript in version 2.0. Tomás Correia takes responsibility for the content as published.

[Paper and data](https://doi.org/10.5281/zenodo.24963594) · [Canonical research page](https://www.tomdco.com/research/binary-upcycle-powers-two) · [Proof](PROOF.md) · [Lean theorem](lean/BinaryUpcycles.lean) · [Replay](REPLAY.md) · [Build the paper](REBUILD.md).

Replay archive SHA-256 `5bd961ae3eb0963fde439cded313d9a434b2a343562c42fc98b24506a338b66f`.

License for text and PDF is [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean and Python code are [Apache-2.0](LICENSE-APACHE-2.0.txt).
