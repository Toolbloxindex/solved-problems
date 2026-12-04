# A computer-assisted exclusion of 14-fold planar covers of $K_{1,2,2,2}$

**Computer-assisted result. The exhaustive search is machine-checked (two independent implementations, replayable certificates). The reduction argument was written and reviewed by AI agents (OpenAI Codex) and an independent AI red-team found no gap. It has NOT yet been checked by a human expert. AI-assisted; author: Tomás Correia.**

A hypothetical 14-fold planar cover of the complete multipartite graph $K_{1,2,2,2}$ would contain a semi-cover with at most ten vertices per opposite pair of labels. We enumerate the possible cores and check the ways to place positive triangles in their faces. Each of the 14 configurations that passes the port quotas requires a two-triangle disk with no planar embedding. The search excludes all 304,029,696 numbered allocations. Together with the published bound and the even-fold theorem, the exclusion gives a lower bound of 16 for the fold of any planar cover.

**Theorem.** There is no 14-fold planar cover of $K_{1,2,2,2}$. Consequently, $K_{1,2,2,2}$ has no planar cover of positive fold less than 16.

- [Download the PDF](negami-fold14.pdf)
- [Zenodo preprint and replay archive (10.5281/zenodo.24842695)](https://doi.org/10.5281/zenodo.24842695)
- [Replay instructions](REPLAY.md), [search and checkers](p1s2), [certificates](p1s2/cert), and [SHA-256 manifest](SHA256SUMS)
- [Independent AI red-team review](redteam/REDTEAM.md)

The paper and certificates are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The code is available under [Apache-2.0](LICENSE-APACHE-2.0.txt).
