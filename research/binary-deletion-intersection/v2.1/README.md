# Computer-assisted exact maxima for five deletions from length 30,022 and counterexamples at every radius of at least five for binary two-deletion-correcting codes

For binary two-deletion-correcting codes, we prove the exact radius-five maximum $N(n,3,5)=10n^2-196n+1014$ for $n\ge30{,}022$, determine the unrestricted values at lengths 13 through 18, and maximize within the class attaining both lower-radius maxima for $n\ge13$. The unrestricted $N(n,3,5)$ remains open for $19\le n\le30{,}021$. A self-contained alternating-interval transfer and a finite loss enumeration give the radius-five upper bounds. An independent AI re-implementation from a different model family reproduced 12,064 reachable vertices, 338 viable vertices, 438 viable arcs, 896 ordered pairs, and the exhaustive census values 155, 230 and 324 at lengths 13 through 15. Our explicit pair refutes Wang, Fang, Li and Fu’s Conjecture 1 for $t\ge5$ and $n\ge\max\{t+8,2t+2\}$, with direct counts at the cutoff cases $(13,5)$ and $(14,6)$. The pair ties $M(n,t)$ for $t\ge7$ on $t+8\le n\le2t+1$. We also give sharp maxima and all maximizing pairs at offsets one, two and three and for each fixed greater offset beyond an explicit sufficient cutoff. Human expert and Lean verification are pending.

The unrestricted radius-five maximum remains open for lengths 19 through 30,021. The radius-five transfer and loss calculation are derived in the text, removing reliance on Fang’s preprint for Theorem 1.

Machine-reviewed only. Human expert and Lean verification are pending.

OpenAI Codex (GPT-6) developed and revised the mathematical arguments, implemented the exact computations and prepared the exposition. Separate AI sessions reviewed the written proofs. A different model family independently re-implemented the loss-106 graph and checked the three smallest radius-five census values by exhaustive C++ computation. Tomás Correia takes responsibility for the published content.

[Proof](PROOF.md) · [PDF](binary-deletion-intersection.pdf) · [DOI](https://doi.org/10.5281/zenodo.24910183) · [Research page](https://www.tomdco.com/research/binary-deletion-intersection) · [Replay](REPLAY.md) · [Previous edition](https://doi.org/10.5281/zenodo.24900305)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## References

- [Wang, Fang, Li and Fu, Conjecture 1](https://arxiv.org/html/2601.06503v2#S5)
- [Wang, Fang, Li and Fu, Theorem 6](https://arxiv.org/html/2601.06503v2#S2.Thmtheorem6)
- [Sun and Ge, Theorem 1.1 and maximal-subsequence bounds](https://arxiv.org/html/2606.25822v1#Thmtheorem1)
- [Yiheng Fang, Theorem 1, Corollary 2 and Appendix A](https://hexagonmath.org/pdf/2612.00024v1#page=2)
- [Gabrys and Yaakobi, Section II, Lemmas 1–2 and Eq. (6)](https://yaakobi.net.technion.ac.il/files/2017/03/60_Reconstruction_Deletion_ISIT16.pdf#page=2)
- [Tomás Correia, previous edition](https://doi.org/10.5281/zenodo.24900305)
