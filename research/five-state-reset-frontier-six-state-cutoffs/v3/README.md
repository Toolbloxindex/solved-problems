# The complete five-state basic reset frontier and six-state threshold-six bounds: a computer-assisted 3119-letter maximum for ranks five and six and a 5000-letter cutoff for all ranks

For basic synchronizing five-state DFAs, the possible alphabet sizes at exact reset thresholds 3, 4, 5 and 6 are, respectively, 1–2219, 1–1319, 2–407 and 2–203. These complete the five-state fixed-alphabet frontier. The largest five-state alphabet with threshold at least 6 has 215 letters and attains threshold 7. On six states the largest basic alphabets at thresholds at least 3 and at least 4 have 35027 and 15551 letters, respectively, attained at those exact thresholds. A 5039-letter six-state example attains threshold 5. The six-state upper bounds at thresholds 3 and 4 also apply to nonsynchronizing alphabets. On six states, exact threshold 5 is attained for precisely 1–11519 basic letters. The unique largest alphabet avoiding reset words of length at most four consists of all nonidentity maps of ranks five and six. If such an alphabet includes a map of rank at most four, it has at most 10799 letters. Every basic six-state alphabet of at least 9500 letters resets in at most five steps. The largest reset threshold is 5 for 9500–11519 letters and 4 for 11520–15551 letters. For six-state basic alphabets of ranks five and six, exact threshold six occurs precisely at sizes 2–3119. At 3119 letters the optimizer is unique up to relabeling, and avoidance through length six forces at most 3118 letters in this rank class. For each n≥3 the distinguished-state family attains exact threshold n at every size from 2 through ((n−1)²+1)(n−1)!−1 with ranks at least n−1. Every basic six-state alphabet of at least 5000 letters resets within five steps, without any rank restriction. Thus 3119≤M₆(6)≤4999 and d(6,k)=5 for 5000≤k≤11519.

The five-state family uses previously published exact rows at thresholds 1, 2 and 7–16. The sharp 3119-letter maximum at threshold at least six applies to ranks five and six. On six states the exact fixed-alphabet maximum remains unresolved for sizes 360–4999, the unrestricted at-least-six maximum lies in 3119–4999, and the 359-letter threshold-13 proposal remains open. External priority checks were targeted.

Machine-reviewed only. Independent implementations exhaust the decisive cutoffs and check the extremizing alphabets. The all-state construction has an independently reviewed written proof. The upper computations are rerunnable and have no portable upper certificate, Lean proof or human expert confirmation.

OpenAI Codex (GPT-6 family) assisted the mathematical reductions, implementation, computations, literature review, exposition and publication of Version 3, with a separate Codex session conducting the independent review. OpenAI Responses API (gpt-6.2-sol high) assisted Version 2, and the earlier editions record their AI provenance. The author takes responsibility for the content as published.

[PDF](five-state-reset-frontier-six-state-cutoffs.pdf) · [DOI](https://doi.org/10.5281/zenodo.24870147) · [Research page](https://www.tomdco.com/research/five-state-reset-frontier-six-state-cutoffs) · [Replay](REPLAY.md) · [Version 2](https://doi.org/10.5281/zenodo.24869011)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## References

- [Michiel de Bondt, Slowly synchronizing DFAs of 7 states and maximal slowly synchronizing DFAs, §3 and Figs. 3–4 (2019)](https://arxiv.org/abs/1902.05331v1)
- [Michiel de Bondt, Henk Don and Hans Zantema, DFAs and PFAs with Long Shortest Synchronizing Word Length, Theorem 1 (2017)](https://arxiv.org/abs/1703.07618v3)
- [Henk Don, Hans Zantema and Michiel de Bondt, Slowly synchronizing automata with fixed alphabet size (2021)](https://doi.org/10.1016/j.ic.2020.104614)
- [Fixed-alphabet preprint, §4.4 (version 5, 2017)](https://arxiv.org/abs/1609.06853v5)
- [Ján Černý, A Note on Homogeneous Experiments with Finite Automata (1964, English translation 2019)](https://doi.org/10.25596/jalc-2019-123)
- [Ján Černý, Alica Pirická and Blanka Rosenauerová, On directable automata (1971)](https://www.kybernetika.cz/content/1971/4/289)
- [Tomás Correia, earlier threshold-13 structural bounds (5 December 2026), separate project provenance](https://doi.org/10.5281/zenodo.24865844)
- [Tomás Correia, version 1 of this article (5 December 2026)](https://doi.org/10.5281/zenodo.24867563)
- [Costanza Catalano and Raphaël M. Jungers, On Randomized Generation of Slowly Synchronizing Automata (2018)](https://doi.org/10.4230/LIPIcs.MFCS.2018.48)
- [Catalano and Jungers, expanded preprint (version 2, 2018)](https://arxiv.org/abs/1805.06723v2)
- [François Gonze, Vladimir V. Gusev, Balázs Gerencsér, Raphaël M. Jungers and Mikhail V. Volkov, On the interplay between Babai and Cerny's conjectures, §2.2 (2017)](https://arxiv.org/abs/1704.04047v2)
- [Tomás Correia, version 2 of this article (5 December 2026)](https://doi.org/10.5281/zenodo.24869011)
