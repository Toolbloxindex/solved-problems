# An explicit bound for tree–odd-cycle Ramsey thresholds and exact values at lengths 5, 7, 9 and 11

For odd m ≥ 5, let f(m) be the least threshold such that R(Tₙ, Cₘ) = 2n−1 for every tree on n ≥ f(m) vertices. We prove f(m) ≤ m−1−⌊(√(8m+9)−1)/4⌋ using the Erdős–Sós equality theorem and the extremal classification for odd cycles. The exact thresholds at lengths 5, 7, 9 and 11 are 3, 5, 6 and 7 respectively. The value at length 5 also follows from prior work. The length-11 case uses a finite-order median-degree theorem in Lin and You’s long-cycle proof. These results address part of Huang, Zhang and Chen’s conjecture.

Written proof with independent machine review. The claims have no human expert sign-off or Lean proof. DRAT certificates cover the smallest tested cases. Independent exhaustive checks cover all six tree shapes at cycle length 9. At cycle length 11 two exhaustive runs timed out, and the all-tree claim rests on the written deduction.

OpenAI Codex (GPT-6, session model variant unspecified) derived the proof, wrote the software and exposition, and independently reviewed the result in a separate session on 6 December 2026. The author takes responsibility for the content as published.

[Readable PDF](tree-odd-cycle-ramsey-threshold.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.24900666) · [Website](https://www.tomdco.com/research/tree-odd-cycle-ramsey-threshold) · [Replay](code/README.md) · [Independent review](REVIEW.md)

Text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## References

- [Burr, Erdős, Faudree, Rousseau and Schelp, original question, p. 511 (1982)](https://www.renyi.hu/~p_erdos/1982-28.pdf#page=11).
- [Huang, Zhang and Chen, statement of Conjecture 1 (2026)](https://arxiv.org/html/2607.17831v1#S1).
- [Riordan and Scott, A short proof of the Erdős–Sós Conjecture, Theorem 2 (2026)](https://arxiv.org/html/2609.15893v3#S4).
- [Füredi and Gunderson, Extremal numbers for odd cycles, Theorem 1 (2015)](https://arxiv.org/pdf/1310.6766#page=3).
- [Lin and You, The Ramsey threshold for trees versus odd cycles, Proposition 4.2 (2026)](https://arxiv.org/html/2609.00944v2#S4).
