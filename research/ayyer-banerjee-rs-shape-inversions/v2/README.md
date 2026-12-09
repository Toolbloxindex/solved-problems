# Counting permutations of fixed Robinson–Schensted shape with inversion excess below the shortest column height

Fix a nonempty Robinson–Schensted shape and a nonnegative integer smaller than its shortest column height. The number of permutations of that shape with this many inversions above the minimum is the number of distinct orderings of the column heights times the number of colored partitions of the excess, with two colors for each gap between consecutive columns. With zero colors, only the empty partition is counted. This proves the counting conjecture of Ayyer and Banerjee. We recover the column heights as lengths of decreasing piles and encode the piles by two words whose inversion numbers add to the excess. We also prove that the excess of any permutation is at least its number of columns minus its number of direct-sum components, the factors obtained by cutting wherever every preceding entry is smaller than every subsequent entry. This reduces the counting problem at fixed excess to bounded width. The written proofs have received independent machine review.

Machine-reviewed only. Human expert and Lean verification are pending.

OpenAI Codex (GPT-6 family, 9 December 2026) assisted with the proofs, code, exposition, independent review and publication preparation. Gemini 4 Neon independently audited the consolidated proof and replayed the two-word check. Exact Codex model variants were unavailable. The author takes responsibility for the content as published.

[Paper and data](https://doi.org/10.5281/zenodo.25005215) · [Canonical research page](https://www.tomdco.com/research/ayyer-banerjee-rs-shape-inversions) · [Proof](PROOF.md) · [Finite verification replay](REPLAY.md) · [Build the paper](REBUILD.md).

Replay archive SHA-256 `c6771bd83b49e6e8cb7de7acf567574376d14528f7ade55b864a1a9c01b9a9b7`.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).
