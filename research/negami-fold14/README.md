# A computer-assisted exclusion of 14-fold planar covers of $K_{1,2,2,2}$

Tomás Correia · Independent researcher · 4 December 2026 · Version 1.2

**Computer-assisted result. The finite search is machine-checked by two implementations with replayable certificates. The mathematical reduction and its correspondence to the code await human expert review.**

We give a computer-assisted exclusion of 14-fold planar covers of $K_{1,2,2,2}$, raising the lower bound on any planar cover of this graph to 16 by reducing to an exhaustive search over finite disk semi-covers whose certificates are machine-checked, with the reduction and its correspondence to the code awaiting human expert review.

**Theorem.** There is no 14-fold planar cover of $K_{1,2,2,2}$. Consequently, $K_{1,2,2,2}$ has no planar cover of positive fold less than 16.

- [Read the paper](negami-fold14.pdf) · [LaTeX and BibTeX](paper/) · [Buildable source archive](negami-fold14-sources.tar.gz)
- [Research website](https://www.tomdco.com/proofs/negami-fold14)
- [Zenodo preprint and replay archive (10.5281/zenodo.24843416)](https://doi.org/10.5281/zenodo.24843416)
- [Replay instructions](REPLAY.md), [search and checkers](p1s2), [certificates](p1s2/cert), and [SHA-256 manifest](SHA256SUMS)
- [Independent AI red-team review](redteam/REDTEAM.md)

## AI-use statement

OpenAI Codex (GPT-6 family) developed the mathematical reduction, implemented the search and independent checker, and drafted the exposition. A separate Codex session reviewed the reduction and replayed the certificates. Codex also revised the exposition and checked the bibliography for version 1.1. Codex corrected the release checker for version 1.2. The author takes responsibility for the content as published.

## Data and code availability

The SHA-256 of `negami-fold14-certificates.tar.gz` is `0f5bc92efc2953aa68667128c3cbad4e15ddf6357966c2efd40dc19ee59a019e`.
The paper and certificates are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The code is available under [Apache-2.0](LICENSE-APACHE-2.0.txt).

## How to cite

Tomás Correia. *A computer-assisted exclusion of 14-fold planar covers of $K_{1,2,2,2}$*. Version 1.2, 2026. Zenodo. [10.5281/zenodo.24843416](https://doi.org/10.5281/zenodo.24843416).
