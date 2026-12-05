# With zero extendible 5-flow counts, universal equalities and nonnegativity force bad cycle counts to vanish exactly through length 11 (computer-assisted)

If extendible 5-flow boundary counts are zero, universal equalities and nonnegativity force the other counts to vanish through cycle length 11 only.

For $3\le n\le11$, every nonnegative vector in the partition-incidence span that vanishes on all cycle-extendible nowhere-zero 5-flow boundaries is zero. For every $n\ge12$, a dihedrally invariant integral incidence vector instead vanishes on every extendible boundary and is strictly positive on every nonextendible boundary. It satisfies all universal homogeneous count equalities and gives positive totals on every replacement support meeting the bad set, including each one-edge contraction.

The witness concerns universal homogeneous count equalities for unrestricted networks and coordinate nonnegativity. Its realizability as the count vector of an actual cubic exterior is outside the result. The girth bound remains 12 in the checked literature. Tutte’s conjecture, extra exterior constraints and replacements supported entirely on extendible boundaries remain outside the conclusion.

Machine-reviewed only: independently AI-reviewed written proof with independently reproduced exact finite computations; no Lean formalization or human expert review.

OpenAI Responses API (gpt-6.2-sol high) developed the proof, code, computations and draft. OpenAI Codex (GPT-6 family) independently reviewed the result and ran a separate exact implementation. OpenAI Codex prepared and checked the publication. The author takes responsibility for the content as published.

[PDF](cycle-five-flow-positivity-cutoff.pdf) · [DOI](https://doi.org/10.5281/zenodo.24864519) · [Canonical research page](https://www.tomdco.com/research/cycle-five-flow-positivity-cutoff) · [Replay](REPLAY.md) · [Metadata](metadata.json)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## Prior results

Zhentao Li posed the Farkas question in 2007 and credited Sergei Norine with the earlier ordinary span obstruction. The length-11 good rank was recorded by Korcsok (2015) and the length-12 good rank by Hušek, Korcsok and Šámal (2016). The project’s 5 December 2026 span article (DOI 10.5281/zenodo.24862778) supplies the Fourier identification. This standalone follow-up gives the strict-sign witness and exact positivity cutoff. See the [priority record](novelty.json).

- [Li (2007), Theorem 2.3.3, the paragraph after Corollary 5.0.5 and §5.2](https://www.collectionscanada.gc.ca/obj/thesescanada/vol2/002/MR35279.PDF#page=74)
- [Korcsok (2015), Theorem 2.10 and Table 2.3](https://invenio.nusl.cz/record/467347?ln=en)
- [Hušek, Korcsok and Šámal (2016), Theorem 4 and Table 1](https://bgw.labri.fr/2016/bgw2016-booklet.pdf#page=170)
- [Kochol (2010), girth at least eleven](https://doi.org/10.1016/j.jctb.2009.12.001)
- [Tutte (1954), original 5-flow conjecture](https://doi.org/10.4153/cjm-1954-010-9)
- [Correia (2026), earlier project span paper](https://doi.org/10.5281/zenodo.24862778)
