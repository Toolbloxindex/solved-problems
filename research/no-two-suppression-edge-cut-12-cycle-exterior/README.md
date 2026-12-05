# No Two-Edge Cut Uses Two Suppression Edges After Suppressing a Connected Bridgeless 12-Cycle Exterior in a Smallest Counterexample to Tutte’s Nowhere-Zero 5-Flow Conjecture

**Theorem.** Let $G$ minimize $|V|+|E|$ among counterexamples to William Thomas Tutte’s nowhere-zero 5-flow conjecture. If $C$ is a 12-cycle with connected bridgeless exterior $H=G-V(C)$, then the cubic graph obtained by suppressing the degree-two vertices of $H$ has no two-edge cut consisting entirely of edges created by suppression.

This excludes one type of two-edge cut at the known girth-12 threshold. Cuts containing an unsuppressed edge, girth at least 13, and the general conjecture remain open.

Machine-reviewed only. An independent AI review checked the written reduction and reproduced the exact finite step. Human expert verification and Lean formalization remain outstanding. Two C++20 checkers each tested 60,984 labelled orders and excluded all 42,504 cut-admissible orders in 691 symmetry classes. Both rejected their empty-compatibility controls.

OpenAI Codex (GPT-6) developed the proof, code and exposition on 5 December 2026 UTC. A separate OpenAI Codex (GPT-6) session reviewed the proof and wrote the independent checker. Codex prepared and verified this edition. Tomás Correia takes responsibility for the content as published.

[PDF](no-two-suppression-edge-cut-12-cycle-exterior.pdf) · [DOI](https://doi.org/10.5281/zenodo.24867306) · [Research page](https://www.tomdco.com/research/no-two-suppression-edge-cut-12-cycle-exterior) · [Replay](REPLAY.md)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## References

- William Thomas Tutte, conjecture and source statement (1954). Tomás Correia, statement author for this result.
- [William Thomas Tutte, A Contribution to the Theory of Chromatic Polynomials (1954), Conjecture II and pp. 83–84](https://doi.org/10.4153/CJM-1954-010-9)
- [Martin Kochol, Reduction of the 5-Flow Conjecture to cyclically 6-edge-connected snarks (2004), Theorem 1](https://doi.org/10.1016/S0095-8956(03)00080-7)
- [Radek Hušek, Peter Korcsok and Robert Šámal, On Girth of Minimal Counterexample to 5-Flow Conjecture (2016), Theorem 4](https://bgw.labri.fr/2016/bgw2016-booklet.pdf#page=168)
- [Zhentao Li, Algebraic Methods for Reducibility in Nowhere-Zero Flows (2007), §2.2](https://uwspace.uwaterloo.ca/bitstreams/4737c361-063f-416a-862d-b6551f288a3d/download#page=33)
