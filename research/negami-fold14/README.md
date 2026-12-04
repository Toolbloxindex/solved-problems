# A computer-assisted exclusion of planar covers of $K_{1,2,2,2}$ below fold 20

Tomás Correia · Independent researcher · 4 December 2026 · Version 3.0

**Computer-assisted result. The finite search is machine-checked by two implementations with replayable certificates. An independent AI red-team found no gap. Human expert review of the mathematical reduction and its code correspondence is pending.**

We exclude 18-fold planar covers of $K_{1,2,2,2}$ and hence all positive folds below 20. A tighter perimeter bound reduces the semi-cover search to 858 quota-feasible cases. Two implementations verify every disk decision and reject all 544 candidate port joins. Human expert review of the reduction and its implementation is pending.

**Theorem.** There is no 18-fold planar cover of $K_{1,2,2,2}$. Consequently there is no planar cover of this graph of positive fold less than 20.

- [Website entry](https://www.tomdco.com/research/negami-fold14)
- [Read the paper](negami-below-fold20.pdf) · [LaTeX and BibTeX](paper-v3/) · [Buildable sources](negami-below-fold20-sources.tar.gz)
- [Cite version 3.0 on Zenodo](https://doi.org/10.5281/zenodo.24849683) · [Previous edition](https://doi.org/10.5281/zenodo.24845436)
- [Download certificates and replay code](negami-fold18-certificates.tar.gz) · [Replay instructions](REPLAY-v3.md) · [Independent red-team and checker impact audit](redteam-v3/REDTEAM.md)

## AI-use statement

OpenAI Codex (GPT-6 family) derived the perimeter bound, implemented and ran the search, and drafted the exposition. An independent Codex session audited the previous checker bug, checked the cited results, reviewed the argument, replayed the certificates and performed independent spot tests. Claude directed the research stages. The author takes responsibility for the content as published.

## Data and code availability

The SHA-256 of `negami-fold18-certificates.tar.gz` is `cd15961e9d955e238944773323205830518c731de5faa3b552e3ab1c65f88798`.

**License** · text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · computational code [Apache-2.0](LICENSE-APACHE-2.0.txt).

## How to cite

Tomás Correia. *A computer-assisted exclusion of planar covers of $K_{1,2,2,2}$ below fold 20*. Version 3.0, 2026. Zenodo. [10.5281/zenodo.24849683](https://doi.org/10.5281/zenodo.24849683).
