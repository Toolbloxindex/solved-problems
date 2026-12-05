# Every knot closure of a positive length-41 four-braid followed by three negative full twists has Jones polynomial different from 1: a computer-assisted proof

Tomás Correia · Independent researcher · Version 3.0 · 5 December 2026

We prove by exact computation that every knot closure of a positive length-41 four-braid followed by three negative full twists has normalized Jones polynomial different from 1. This completes the fixed three-twist family in the writhe-five search of Korzun, Lanina and Sleptsov. A positive-conjugacy reduction yields a cover tested by bilinear bracket evaluations in two finite fields. An explicit member has braid index four, crossing number at least 47 and minimum Jones degree −13, which separates it from the prior length-29 family. The exhaustive exclusion was independently reproduced in a separate implementation and is machine-reviewed only.

**Theorem.** In $B_4$, put $\Delta=\sigma_1\sigma_2\sigma_3\sigma_1\sigma_2\sigma_1$. For every positive word $b$ of length 41 in the standard generators, if $K=\widehat{b\Delta^{-6}}$ is a knot, then $V_K(t)\ne1$, normalized by $V_U=1$. The closure $\widehat{\sigma_1^{39}\sigma_2\sigma_3\Delta^{-6}}$ has braid index four and crossing number at least 47, with Jones degree range $[-13,29]$, lowest coefficient $-1$, and HOMFLYPT extremal $v$-degrees $2,8$ and maximum $z$-degree $44$. It lies outside the entire length-29 two-negative-full-twist family.

**Carried-forward base.** [Version 2](https://doi.org/10.5281/zenodo.24865902) proved the entire length-29 family with a witness of crossing number 27 and braid index four. The present independent review replayed all 46 base-case receipts.

**Carried-forward corollary.** For every positive length-17 word $b_1$ in the standard generators of $B_4$, if $K=\widehat{b_1\Delta^{-2}}$ is a knot, then $V_K(t)\ne1$. The independent project computation appeared on 5 December 2026 in [version 1](https://doi.org/10.5281/zenodo.24862208). The exact result follows from the [7 September 2018 opening theorem of Tuzun and Sikora](https://arxiv.org/abs/1809.02285v1) by the Artin shortening and Morton bound given in the paper.

The result covers the full fixed three-negative-full-twist family at writhe five. Unrestricted writhe-five detection, unrestricted four-braid detection, and the general Jones unknot conjecture remain open in the literature checked. No human expert review or Lean verification has been completed.

Exact computation independently reproduced; machine-reviewed only.

OpenAI Responses API (gpt-6.2-sol high) developed the length-41 reduction, wrote and ran the code, and produced the manuscript. A separate GPT-6.2 Sol high session reviewed the argument and ran independent exact checks. OpenAI Codex (GPT-6 family) prepared this publication. Earlier editions used OpenAI Codex and OpenAI Responses API for the computations and review. The author takes responsibility for the content as published.

[Article PDF](jones-positive-length-41-four-braids-three-negative-full-twists.pdf) · [LaTeX](jones-positive-length-41-four-braids-three-negative-full-twists.tex) · [Bibliography](references.bib) · [Replay](REPLAY.md) · [Zenodo](https://doi.org/10.5281/zenodo.24873758) · [Canonical research page](https://www.tomdco.com/research/jones-positive-length-17-four-braids-negative-full-twist)

Certificate archive SHA-256 `58614345cd4f8b720c3ead7e29ed9546f697587fd4eeb15c9ec3886468a34157`. See [the Zenodo record](https://doi.org/10.5281/zenodo.24873758) for the exact archive.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code [Apache-2.0](LICENSE-APACHE-2.0.txt).
