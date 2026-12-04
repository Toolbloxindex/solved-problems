# A computer-assisted exclusion of planar covers of $K_{1,2,2,2}$ below fold 18

Tomás Correia · Independent researcher · 4 December 2026 · Version 2.0

**Computer-assisted result. The finite search is machine-checked by two implementations with replayable certificates. An independent AI red-team found no gap. Human expert review of the mathematical reduction and its code correspondence is pending.**

We exclude 14-fold and 16-fold planar covers of $K_{1,2,2,2}$ and hence all positive folds below 18 by applying the semi-cover reduction of Annor, Nikolayevsky and Payne and its strict long-lift bound to an exhaustive search verified by two implementations, with human expert review of the reduction and its implementation pending.

**Theorem.** There is no planar cover of $K_{1,2,2,2}$ of positive fold less than 18. The two new exclusions relative to the published lower bound are folds 14 and 16.

- [Read the paper](negami-below-fold18.pdf) · [LaTeX and BibTeX](paper-v2/) · [Buildable source archive](negami-below-fold18-sources.tar.gz)
- [Zenodo preprint and replay archive (10.5281/zenodo.24845436)](https://doi.org/10.5281/zenodo.24845436) · [Mathematical Research](https://www.tomdco.com/proofs/negami-fold14)
- [Certificates and replay code](negami-fold16-certificates.tar.gz) · [Independent AI red-team review](redteam-v2/REDTEAM.md) · [Spot tests](redteam-v2/spot_test.py)
- [Earlier fold-14 edition (10.5281/zenodo.24843416)](https://doi.org/10.5281/zenodo.24843416)

## Replay

Extract the certificate archive in a new directory. Its SHA-256 is 27e7626724dfec10f5f932b29fdcf6a2f9d7dd8d7d957b81cc4085543890e58c.

    sha256sum -c p1s5/COMPUTATION.SHA256SUMS
    nice -n 10 python3 -I -B p1s5/run.py generate replay
    nice -n 10 python3 -I -B p1s5/run.py verify replay
    diff -rq p1s5/cert replay

For the independent spot tests, copy redteam-v2/ into that directory as
well as p1s2/cert/ from the [pinned fold-14 release](https://github.com/Toolbloxindex/solved-problems/tree/2460fdcce6fcc783f0928e6033a13b04dc6d0f36/research/negami-fold14).

## AI-use statement

OpenAI Codex (GPT-6 family) developed the mathematical reduction, implemented the search and checkers, and drafted the exposition. A separate Codex session checked the cited results, reviewed the argument, replayed the certificates and performed independent spot tests. Claude directed the research stages. The author takes responsibility for the content as published.

## Data and code availability

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).

## How to cite

Tomás Correia. *A computer-assisted exclusion of planar covers of $K_{1,2,2,2}$ below fold 18*. Version 2.0, 2026. Zenodo. [10.5281/zenodo.24845436](https://doi.org/10.5281/zenodo.24845436).
