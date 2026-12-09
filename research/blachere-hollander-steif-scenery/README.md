# No bad configurations above four-fifths bias in one-dimensional random walk in random scenery

Consider a walk on the integers with independent, identically distributed steps that either hold or move one site. Assign independent fair binary colors to the sites, independently of the walk, and record the color at each visit. For every right-step probability conditional on moving strictly above four fifths and every holding probability below one, the conditional law of the initial color given the future record has a version continuous at every record. This proves Conjecture 1.4 of Blachère, den Hollander and Steif. The analytic proof bounds the effect of changing a finite record beyond a common prefix by an exponentially decreasing function of the prefix length. It unfolds the path at a prescribed edge while controlling conditional weights and newly created cut times.

Written analytic proof with independent AI review and supplementary exact finite checks. Human expert review and Lean formalization remain pending.

OpenAI Codex (GPT-6, December 2026) derived the proof, implemented the finite diagnostics and prepared the exposition. Gemini 4 Neon independently reviewed the argument and ran separate diagnostics. The author takes responsibility for the content as published.

[Paper and data](https://doi.org/10.5281/zenodo.24990469) · [Canonical research page](https://www.tomdco.com/research/blachere-hollander-steif-scenery) · [Proof](PROOF.md) · [Finite verification replay](REPLAY.md) · [Build the paper](REBUILD.md).

Replay archive SHA-256 `b01fd9a6efd1238a917ad08de5562d4de1bced3084b1de8aa5cd6555231209a0`.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).
