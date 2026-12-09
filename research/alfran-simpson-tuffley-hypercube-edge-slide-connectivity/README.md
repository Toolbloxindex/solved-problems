# Hypercube edge-slide graphs are connected exactly for irreducible or quasi-irreducible signatures

An edge slide replaces a spanning-tree edge of a hypercube by the opposite edge of a square when the result is still a spanning tree. A signature counts the tree edges in each coordinate direction. It is irreducible if its restriction to no proper nonempty set of directions is a signature of the corresponding smaller cube. We prove that in every positive dimension the edge-slide graph of trees with a given signature is connected exactly when the signature is irreducible or becomes irreducible by repeatedly deleting a direction containing every possible edge in the remaining cube. This proves Conjecture 8.1 of Al Fran, Simpson and Tuffley. We construct a splitting signature by balancing lower-face counts and reduce upper-face reconfiguration to a tile puzzle. In dimensions at least six, a vacancy bound lets us interchange tiles while preserving eligibility. Exhaustive computation in dimension five completes the induction. The proof received independent AI review, and Lean checks auxiliary results.

Computer-assisted proof with independent AI mathematical review and partial Lean 4 verification. Human expert review is pending.

OpenAI Codex (GPT-6, 9 December 2026) developed and wrote the proof, code and checks. An independent Codex session reviewed the proof and replayed the verification. Gemini 4 Neon independently reviewed the proof, recomputed dimension five from scratch and replayed the Lean components. A separate Codex session prepared the preprint and website summary. The author takes responsibility for the content as published.

[Paper and data](https://doi.org/10.5281/zenodo.25025938) · [Canonical research page](https://www.tomdco.com/research/alfran-simpson-tuffley-hypercube-edge-slide-connectivity) · [Proof](PROOF.md) · [Finite verification replay](REPLAY.md) · [Build the paper](REBUILD.md).

Replay archive SHA-256 `f97b64f9153659b2550d0999ad280ec3d1c329e803b9ec08c93ae6323314f7b3`.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).
