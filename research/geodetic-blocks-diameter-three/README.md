# A computer-verified census of geodetic blocks of diameter three beyond order 25

**Computer-verified, two independent implementations, no human expert check.**

Tomás Correia · Independent researcher · Version 1.0 · 4 December 2026

We exhaust all possible shortest-path trees and same-layer edge completions at orders 26, 27, 28, and 29, finding no finite simple 2-connected geodetic graph of diameter exactly three and minimum degree at least three. Computer-verified, two independent implementations, no human expert check.

This finite-order exclusion leaves the existence question at higher orders open. The two programs share a mathematical reduction. The search transcripts support deterministic replay and coverage checks. A formal proof certificate remains future work.

- [Article PDF](geodetic-blocks-diameter-three.pdf) and [LaTeX and BibTeX sources](paper/)
- [Zenodo paper and certificates](https://doi.org/10.5281/zenodo.24845422)
- [Download the certificate archive](https://zenodo.org/records/24845422/files/geodetic-blocks-diameter-three-certificates.tar.gz?download=1)
- [Replay instructions](REPLAY.md) and [certificate SHA-256 manifest](CERTIFICATE-SHA256SUMS)
- [Mathematical Research page](https://www.tomdco.com/research/geodetic-blocks-diameter-three)

Certificate archive SHA-256: `77c939102b37ce3747e9fc3099fc0244608431ea28341899e43a189bf388ec5d`.

OpenAI Codex (GPT-6 family) developed the search and coverage audit, ran both implementations and the controls, checked the references, and drafted the paper. Claude scoped the research and continuation. The author takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).
