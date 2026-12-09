# Expected internal-equilibrium density strictly increases with player count in two-strategy games with independent standard Gaussian payoff differences

In a two-strategy evolutionary game with independent standard Gaussian payoff differences, the continuous expected density of internal equilibria strictly increases with the integer number of players from two onward, at every positive ratio of the two strategy frequencies. This proves Conjecture 1 of Manh Hong Duong and The Anh Han. Gaussian conditioning and binomial moments give the density formula. A lower bound for the ratio of consecutive Legendre polynomials and exact positive polynomial expansions prove the quartic inequality that controls the density comparison. Lean checks the quartic and strict monotonicity of the explicit formula, and the written argument identifies the formula with the expected density. The proof has independent machine review.

Lean 4.33.1 checks the Legendre quartic and strict monotonicity of the explicit density. The written Gaussian expected-root identification received independent machine review. Human specialist review is pending.

OpenAI Codex (GPT-6, 9 December 2026) developed and formalized the proof, produced exact replays and prepared the publication. A separate GPT-6 session audited the mathematics and replayed the Lean modules. Gemini 4 Neon independently reviewed the mathematics, recomputed the certificates and verified the Lean 4.33.1 proofs. The author takes responsibility for the content as published.

[Paper and data](https://doi.org/10.5281/zenodo.25023328) · [Canonical research page](https://www.tomdco.com/research/duong-han-random-evolutionary-equilibria-density-monotonicity) · [Proof](PROOF.md) · [Finite verification replay](REPLAY.md) · [Build the paper](REBUILD.md).

Replay archive SHA-256 `dd244af1be3ced54af001155f688ff669bf2850095c8fc9082178fe3b352dc6d`.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).
