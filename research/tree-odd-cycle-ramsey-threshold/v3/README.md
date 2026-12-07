# Explicit tree-odd-cycle Ramsey bounds and computer-assisted thresholds through length 21

We give written and computer-assisted partial results on Huang, Zhang and Chen's conjectured Ramsey threshold for trees versus odd cycles. The all-tree threshold is exact at every odd cycle length from 5 through 21. For every odd m ≥ 1000 and every integer n ≥ ⌈17071m/20000⌉, we prove R(T_n,C_m) = 2n−1 for every n-vertex tree T_n. The finite cases use closed cores of longest blue cycles and spanning-path endpoint checks. The uniform bound uses a Hamilton-cycle exchange in a closed core, an attachment-degree bound and a greedy red embedding.

Written and computer-assisted proofs of partial results on the tree-odd-cycle threshold conjecture.

The consolidated edition has independent machine review. Separate computations audit the finite checks. Human expert review and Lean kernel verification of the Ramsey statements remain outstanding.

OpenAI Codex (GPT-6, session model variant unspecified) derived and checked the deductions, wrote and ran the computations, checked the literature, and assembled and edited the paper. Separate Codex sessions independently reviewed the component proofs and the consolidation. Tomás Correia takes responsibility for the published content.

[Proof summary](PROOF.md) · [PDF](tree-odd-cycle-ramsey-threshold.pdf) · [DOI](https://doi.org/10.5281/zenodo.24920487) · [Research page](https://www.tomdco.com/research/tree-odd-cycle-ramsey-threshold) · [Replay](REPLAY.md) · [Previous edition](https://doi.org/10.5281/zenodo.24902100)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Lean code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## References

- [Burr, Erdős, Faudree, Rousseau and Schelp, p. 511](https://www.renyi.hu/~p_erdos/1982-28.pdf#page=11)
- [Huang, Zhang and Chen, Conjecture 1](https://arxiv.org/html/2607.17831v1#S1)
- [Lin and You, Theorem 1.3 and concluding remarks](https://arxiv.org/html/2609.00944v2)
- [Füredi and Gunderson, Theorem 1 and equation (1)](https://arxiv.org/pdf/1310.6766#page=3)
- [Füredi, Kostochka, Luo and Verstraëte, Theorem 2.2](https://arxiv.org/pdf/1704.02866v1#page=3)
- [Wood, Theorem 1](https://arxiv.org/html/2609.17877v1#S1)
- [Correia, version 1.0, 6 December 2026](https://doi.org/10.5281/zenodo.24900666)
- [Correia, version 2.0, 6 December 2026](https://doi.org/10.5281/zenodo.24902100)
