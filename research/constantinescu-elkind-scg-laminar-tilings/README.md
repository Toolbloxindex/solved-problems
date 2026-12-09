# Canonical Chamberlin–Courant tilings of rectangular single-crossing grids are laminar

Place voters with strict candidate rankings on a finite rectangular grid and suppose that each pairwise comparison changes at most once along every shortest path. For any nonempty committee, give each voter their highest-ranked member. The voters assigned to each active candidate form a rectangle, and recursive full row or column cuts separate these rectangles without splitting any of them. We prove this by finding a cut from the earliest winning row among candidates sharing two comparison thresholds. It follows that every such election has a laminar optimal Chamberlin–Courant assignment at its original committee budget, as conjectured by Constantinescu and Elkind, and their dynamic program computes the exact optimum in polynomial time. Lean checks the structural theorem and the transfer of optimality, and the written proof has independent machine review.

Lean checks canonical laminarity and optimality transfer with zero axioms. The written proof has independent machine review. Human specialist review is pending.

OpenAI Codex (GPT-6 family, 9 December 2026) developed and wrote the proof from an AI-scouted strategy, formalized the structural theorem and optimality transfer in Lean, and ran the computational checks. Google Gemini 4 Neon independently audited the full written argument, replayed the computations and ran separate exhaustive and adversarial checks. OpenAI Codex prepared and checked the publication artifacts. The author takes responsibility for the content as published.

[Paper and data](https://doi.org/10.5281/zenodo.25025676) · [Canonical research page](https://www.tomdco.com/research/constantinescu-elkind-scg-laminar-tilings) · [Proof](PROOF.md) · [Lean and computational replay](REPLAY.md) · [Build the paper](REBUILD.md).

Replay archive SHA-256 `d53246c6214ccf4e4736fdcca3b23cdd291ee873524ec70f338660e49d5b99f7`.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).
