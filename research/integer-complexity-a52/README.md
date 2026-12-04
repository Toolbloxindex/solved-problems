# Integer complexity of $2^a3^b$ through $a=52$ (computer-verified)

**Computer-verified result: two independently implemented pipelines agree on all 3,672,706 frontier records, with replayable certificates. Not Lean-formalized; not yet checked by a human expert. AI-assisted (OpenAI Codex); author: Tomás Correia.**

Tomás Correia · Independent researcher · Version 1.0 · 4 December 2026

For all integers $0\leq a\leq52$ and $b\geq0$ with $a+b>0$, the integer complexity of $2^a3^b$ is $2a+3b$.
The computation applies Harry Altman's low-defect polynomial method and extends his published all-$b$ bound $a\leq48$ ([arXiv v2, Theorem 1.6](https://arxiv.org/abs/1606.03635v2), [journal version, Theorem 3](https://math.colgate.edu/~integers/s45/s45.pdf)).

- [Article PDF](integer-complexity-a52.pdf) and [LaTeX source](paper/proof.tex) with [BibTeX references](paper/references.bib)
- [Zenodo preprint and data](https://doi.org/10.5281/zenodo.24842952)
- [Data and code archive](integer-complexity-a52-certificates.tar.gz), [SHA-256 manifest](SHA256SUMS), and [replay instructions](REPLAY.md)
- [Research website](https://www.tomdco.com/research/integer-complexity-a52)

OpenAI Codex derived the specialized reduction from Altman’s method, implemented and cross-checked the computation, drafted the exposition, and reviewed the replay evidence. Tomás Correia takes responsibility for the content as published.

Original research text and data are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
Original code is available under [Apache-2.0](LICENSE-APACHE-2.0.txt).

**How to cite.** Correia, Tomás (2026). *Integer complexity of $2^a3^b$ through $a=52$ (computer-verified)*. Version 1.0. Zenodo. [10.5281/zenodo.24842952](https://doi.org/10.5281/zenodo.24842952).
