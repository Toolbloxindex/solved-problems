# Every knot closure of a positive length-29 four-braid followed by two negative full twists has Jones polynomial different from 1: a computer-assisted proof

Tomás Correia · Independent researcher · Version 2.0 · 5 December 2026

We prove by exact computation that every knot closure of a positive length-29 four-braid followed by two negative full twists has normalized Jones polynomial different from 1. This is the entire two-negative-full-twist family in Korzun, Lanina and Sleptsov’s proposed writhe-five search. Two exhaustive scans use opposite Garside normal forms and different modular bracket evaluations. An explicit member has crossing number 27 and braid index four. The exact computation was independently reproduced; the result is machine-reviewed only.

**Theorem.** In $B_4$, put $\Delta=\sigma_1\sigma_2\sigma_3\sigma_1\sigma_2\sigma_1$. For every positive word $b$ of length 29 in the standard generators, if $K=\widehat{b\Delta^{-4}}$ is a knot, then $V_K(t)\ne1$, normalized by $V_U=1$. This family contains a knot of crossing number 27 and braid index four.

**Carried-forward corollary.** For every positive length-17 word $b_1$ in the standard generators of $B_4$, if $K=\widehat{b_1\Delta^{-2}}$ is a knot, then $V_K(t)\ne1$. The independent project computation appeared on 5 December 2026 in [version 1](https://doi.org/10.5281/zenodo.24862208). The exact result follows from the [7 September 2018 opening theorem of Tuzun and Sikora](https://arxiv.org/abs/1809.02285v1) by the Artin shortening and Morton bound given in the paper.

Full refers only to the fixed writhe-five, two-negative-full-twist family. The general Jones unknot conjecture, unrestricted four-braid detection, and larger fixed-twist families are not settled here. No human expert review or Lean verification has been completed.

Exact computation independently reproduced; machine-reviewed only.

OpenAI Codex (GPT-6 family) performed the length-29 reduction, coding, computation and separate red-team review. OpenAI Responses API (gpt-6.2-sol high) assisted version 1 and prepared this edition. OpenAI Codex checked and released this edition. The author takes responsibility for the content as published.

[Article PDF](jones-positive-length-29-four-braids-two-negative-full-twists.pdf) · [LaTeX](jones-positive-length-29-four-braids-two-negative-full-twists.tex) · [Bibliography](references.bib) · [Replay](REPLAY.md) · [Zenodo](https://doi.org/10.5281/zenodo.24865902) · [Canonical research page](https://www.tomdco.com/research/jones-positive-length-17-four-braids-negative-full-twist)

Certificate archive SHA-256 `32bb37c900f3bd190819844c2e7177d056c547b97b192153ca32b4e2619c31b0`. See [the Zenodo record](https://doi.org/10.5281/zenodo.24865902) for the exact archive.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code [Apache-2.0](LICENSE-APACHE-2.0.txt).
