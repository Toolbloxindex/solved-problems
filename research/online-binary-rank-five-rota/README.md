# Five sequential bases of F₂⁵ admit irrevocable row assignments with five basis columns

A deterministic algorithm assigns each of five sequential bases of F₂⁵ to columns irrevocably, using the current and earlier rows, so every final column is a basis. Labelled repetitions across rows are permitted. The result gives an online partition of five disjoint bases of a rank-five binary matroid into five transversal bases using independence queries on revealed elements.

The theorem answers Question 2.1 in dimension five over F₂. The matroid corollary assumes a binary representation exists and uses queries only on the revealed restriction. Other ranks, other fields and the general rank-five matroid problem remain outside this result. The finite-game approach comes from Tomás Correia’s separate online graphic edition of 5 December 2026, DOI 10.5281/zenodo.24862039.

Machine-reviewed only. The finite computation was independently reproduced. Human expert review, Lean formalization and formal verification of the checkers remain outstanding.

OpenAI Codex (GPT-6 family) developed the proof and code, ran the checks and searched the literature. Separate Codex sessions independently reviewed the result and prepared this edition. Tomás Correia takes responsibility for the content as published.

Text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Replay code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

[Research page](https://www.tomdco.com/research/online-binary-rank-five-rota) · [Zenodo](https://doi.org/10.5281/zenodo.24865975) · [PDF](online-binary-rank-five-rota.pdf) · [Replay](REPLAY.md)

## References

- Statement author: Tomás Correia.
- [Guus P. Bollen and Jan Draisma, Question 2.1 (2013 preprint, 2015 journal article)](https://arxiv.org/pdf/1312.5953v3#page=2).
- [Guus P. Bollen, On an online version of Rota’s basis conjecture (2014), Theorem 4.2](https://pure.tue.nl/ws/portalfiles/portal/47000103/784914-1.pdf#page=24).
- [Kirchweger, Scheucher and Szeider, A SAT Attack on Rota’s Basis Conjecture (2022), §5.1](https://doi.org/10.4230/LIPIcs.SAT.2022.4).
- [Tomás Correia, online graphic edition and finite-game method (5 December 2026)](https://doi.org/10.5281/zenodo.24862039).
