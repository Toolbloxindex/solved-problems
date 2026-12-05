# Alphabet bounds for basic six-state DFAs at reset threshold 13: maximum pair reset distance at most three, maximum pair reset distance and minimum rank both four, or no strong connectivity

For a basic six-state synchronizing DFA of reset threshold 13, the maximum alphabet size is 359 when every pair resets in at most three steps, and 125 when the maximum pair reset distance and the minimum letter rank are both four. Without strong connectivity there are at most 133 letters, and the exact maximum with a sink is 37. The three possible sink distance profiles have maxima 29, 37, and 34. For any n ≥ 3 at threshold 3n−5 with maximum pair reset distance at most three, the alphabet is contained in a relabeling of de Bondt’s construction, which uniquely attains 359 letters in the six-state class.

This establishes restricted cases of Michiel de Bondt’s conjecture, not the unrestricted upper bound. A six-state threshold-13 counterexample with at least 360 letters would have to be strongly connected and have either maximum pair reset distance four and minimum letter rank five, or maximum pair reset distance at least five. Figure 4 of the source, together with the known six-state threshold bound of 25, also rules out thresholds above 13 at 360 or more letters.

Machine-reviewed only. The containment theorem and reductions are written and independently AI-reviewed. The finite maxima use exact interval search, witness BFS, and, for the sink upper cutoffs, additional SAT certificates checked in LRAT. No Lean formalization or human expert audit.

OpenAI Responses API, gpt-6.2-sol high, assisted with mathematical development, literature checks, code, replay, independent red-team review, and exposition.

[PDF](six-state-threshold-13-alphabet-bounds.pdf) · [DOI](https://doi.org/10.5281/zenodo.24865844) · [Research page](https://www.tomdco.com/research/six-state-threshold-13-alphabet-bounds) · [Replay](REPLAY.md)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## References

- Michiel de Bondt, [*Slowly synchronizing DFAs of 7 states and maximal slowly synchronizing DFAs*](https://arxiv.org/abs/1902.05331v1), 14 February 2019, §3, p. 12 and Figs. 3–4. Conjecture, attaining construction, and small-state alphabet ranges.
- Michiel de Bondt, Henk Don and Hans Zantema, [*DFAs and PFAs with Long Shortest Synchronizing Word Length*](https://arxiv.org/abs/1703.07618v3), DLT 2017, Theorem 1. Small-state threshold bound.
- Statement author: Tomás Correia. Stage 1 (5 December 2026, `a6e2b3e`) was this campaign's distinct internal perturbation result and is not included in this edition.
