# No order-31 geodetic block of diameter three and minimum degree at least three

**Computer-verified result, 5 December 2026 UTC.** Both searches completed their entire rooted-tree domains with zero matches. Full archive readback and the separate degree histogram check passed, and fresh residue-57 replays reproduced both deterministic digests.

## Theorem

There is no finite simple 2-connected graph on 31 vertices with a unique shortest path between each vertex pair, diameter exactly three, and minimum degree at least three.

## Proof

Root a putative graph at a vertex of minimum degree. Self-centeredness makes its root eccentricity three. The shortest paths from the root form a spanning tree of height three. Each nonroot vertex has one preceding-layer neighbor, so every nontree edge lies within a distance layer. The root and any vertex at distance three have disjoint open neighborhoods that exclude both endpoints. The root degree is therefore at most fourteen. This covers the degree range three through fourteen without restricting the graph's degree sequence. [Self-centeredness theorem](https://link.springer.com/article/10.1007/BF02579221) · [Reduction and search completeness](METHOD.md)

The preorder and star-partition programs independently enumerate the eligible rooted trees and exhaust their same-layer edge completions up to isomorphism. They implement the sibling-leaf orbit rule separately. Its transpositions fix the partial state and retain a representative of every feasible isomorphism class. The programs use breadth-first and Floyd–Warshall terminal checks respectively. Both partitions cover all 64 residues. An independent coefficient calculation checks the rooted-tree total and the auditor verifies canonical tree uniqueness, residue coverage and terminal counters. [Orbit argument](ORBIT-RULE.md) · [Coverage receipt](census31.json) · [Archive hashes](census31.sha256)

| Method | Residues | Rooted tree shapes | Search nodes | Matching graphs | CPU seconds |
| --- | ---: | ---: | ---: | ---: | ---: |
| Preorder | 64 | 11,084,994 | 611,472,910 | 0 | 4,358.25 |
| Star partitions | 64 | 11,084,994 | 946,497,692 | 0 | 7,986.79 |

## Scope and assurance

Together with the published earlier censuses, this puts any example in Etgar and Linial's Problem 1 at order 32 or higher. Stober and Weiß had excluded the regular case at order 31. The targeted literature check found no prior all-degree exclusion at order 31 and no resolution of unrestricted existence. [Problem 1](https://arxiv.org/html/2208.06324) · [Stober–Weiß](https://doi.org/10.37236/13950) · [Orders 26–29](https://doi.org/10.5281/zenodo.24845422) · [Order 30](https://doi.org/10.5281/zenodo.24852047) · [Novelty check](NOVELTY.md)

The programs share the mathematical reduction and orbit argument. The transcripts record coverage and counters and support deterministic replay. Their assurance depends on the exhaustive-search arguments. OpenAI Codex (GPT-6 family) assisted the code, computation, literature checks and write-up. The result has machine review, with no Lean certificate or human expert verification. [Builds](build.log) · [Verification](verification.log) · [Fresh replays](final-replay.log) · [Replay instructions](REPLAY.md)
