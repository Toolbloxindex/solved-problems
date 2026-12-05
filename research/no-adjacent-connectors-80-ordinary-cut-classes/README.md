# Neither End Has Adjacent Connectors in 80 of 87 Admissible Ordinary Two-Edge Cut Classes of Suppressed Connected Bridgeless 12-Cycle Exteriors in a Smallest Tutte 5-Flow Counterexample

**Theorem.** Let $G$ minimize $|V|+|E|$ among counterexamples to William Thomas Tutte’s nowhere-zero 5-flow conjecture. Let $C$ be a 12-cycle with connected bridgeless exterior $H=G-V(C)$. Consider a two-edge cut of the suppression of $H$ whose two edges are already present in $H$. Label the spokes by their lifted cut ends, using 0 for an end with no more spokes than the other. Canonicalize the word by rotation, reversal, and exchange of the symbols when the ends both have six spokes. An order is cut-admissible if putting the two ends on opposite sides and distributing the twelve cycle vertices arbitrarily always makes a cut of size at least six. Only cut-admissible orders can occur. For 80 of the 87 cut-admissible classes, neither lifted end of the cut has an internal edge joining its two connector endpoints. The seven unresolved canonical words are 010101011111 and 010101101111 (4+8), 000101101111, 000110011111, 000110101111 and 001010011111 (5+7), and 000010101111 (6+6).

This is a structural special case at the girth-12 baseline. The seven listed adjacency orders, cuts with nonadjacent connectors at both ends, girth at least 13, and the general conjecture remain open.

Machine-reviewed only. An independent AI review checked the written reduction and reproduced the full exact computation. Human expert verification and Lean formalization remain outstanding. The C++20 author checker and independent Python 3.14.4 checker replayed all 80 certified classes, covering 1,743 of 1,887 cut-admissible labelled orders, 34,694 proof nodes and 2,112,789 conditional rank exclusions.

OpenAI Codex (GPT-6) developed the proof, code and exposition on 5 December 2026 UTC. A separate OpenAI Codex (GPT-6) session reviewed the proof and wrote the independent full checker. Codex prepared and verified this edition. Tomás Correia takes responsibility for the content as published.

[PDF](no-adjacent-connectors-80-ordinary-cut-classes.pdf) · [DOI](https://doi.org/10.5281/zenodo.24869564) · [Research page](https://www.tomdco.com/research/no-adjacent-connectors-80-ordinary-cut-classes) · [Replay](REPLAY.md)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## References

- [William Thomas Tutte, A Contribution to the Theory of Chromatic Polynomials (1954), Conjecture II and pp. 83–84](https://doi.org/10.4153/CJM-1954-010-9). William Thomas Tutte posed the conjecture.
- Tomás Correia, statement author for this result.
- [Paul D. Seymour, Nowhere-Zero 6-Flows (1981), (2.1)](https://www.math.ru.nl/OpenGraphProblems/Moniek/Nowhere-Zero6-Flows.pdf#page=2)
- [Martin Kochol, Reduction of the 5-Flow Conjecture to cyclically 6-edge-connected snarks (2004), Theorem 1](https://doi.org/10.1016/S0095-8956(03)00080-7)
- [Radek Hušek, Peter Korcsok and Robert Šámal, On Girth of Minimal Counterexample to 5-Flow Conjecture (2016), Theorem 4](https://bgw.labri.fr/2016/bgw2016-booklet.pdf#page=168)
