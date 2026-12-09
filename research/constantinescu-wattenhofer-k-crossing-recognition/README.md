# NP-completeness of k-switch matrix and k-crossing election recognition for every fixed k at least four

For every fixed integer at least four, deciding whether the rows of a binary matrix can be ordered so that each column changes value at most that many times is NP-complete. The same holds for deciding whether voters with strict rankings can be ordered so that each candidate pair changes relative order at most that many times. These results prove two conjectures of Constantinescu and Wattenhofer. For odd bounds, auxiliary columns force two designated rows to be the endpoints, reducing the problem to consecutive blocks of ones. For even bounds, closing a row order into a cycle gives the corresponding circular-block problem. The written proof has independent machine review.

Written proof with independent machine review. Human expert review and Lean formalization are pending.

OpenAI Codex (GPT-6 family, 9 December 2026) assisted in developing the odd-bound reduction, drafting the paper and implementing finite checks. A separate Codex session reviewed the proof and wrote an independent checker. Gemini 4 Neon independently audited the full argument and repeated both exhaustive endpoint checks using a separate implementation. The author takes responsibility for the content as published.

[Paper and data](https://doi.org/10.5281/zenodo.25018894) · [Canonical research page](https://www.tomdco.com/research/constantinescu-wattenhofer-k-crossing-recognition) · [Proof](PROOF.md) · [Finite verification replay](REPLAY.md) · [Build the paper](REBUILD.md).

Replay archive SHA-256 `7695f328cfddec4d03c918d4152c68dc987dcd6d025539ba342571fa00fdbbdf`.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).
