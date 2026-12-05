# No Two-Edge Cut Contains Exactly One Suppression Edge in the Suppressed Connected Bridgeless Exterior of a 12-Cycle in a Smallest Counterexample to Tutte’s Nowhere-Zero 5-Flow Conjecture

**Theorem.** Let $G$ minimize $|V|+|E|$ among counterexamples to William Thomas Tutte’s nowhere-zero 5-flow conjecture. Let $C$ be a 12-cycle with connected bridgeless exterior $H=G-V(C)$, and let $K$ be obtained by suppressing the degree-two vertices of $H$. Then $K$ has no two-edge cut containing exactly one edge created by suppression.

This excludes one type of two-edge cut at the known girth-12 threshold. Cuts of two ordinary edges, girth at least 13, and the general conjecture remain open.

Machine-reviewed only. An independent AI review checked the written reduction and reproduced the exact finite step. Human expert verification and Lean formalization remain outstanding. The full C++20 certificate replay checked 7,392 cut-admissible labelled orders in 316 symmetry classes. The independent review enumerated all orders and separately checked five case trees, including every quartet closure, and three rejection controls.

OpenAI Codex (GPT-6) developed the proof, code and exposition on 5 December 2026 UTC. A separate OpenAI Codex (GPT-6) session reviewed the proof and wrote an independent spot checker. Codex prepared and verified this edition. Tomás Correia takes responsibility for the content as published.

[PDF](no-single-suppression-edge-cut-12-cycle-exterior.pdf) · [DOI](https://doi.org/10.5281/zenodo.24868902) · [Research page](https://www.tomdco.com/research/no-single-suppression-edge-cut-12-cycle-exterior) · [Replay](REPLAY.md)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## References

- [William Thomas Tutte, A Contribution to the Theory of Chromatic Polynomials (1954), Conjecture II and pp. 83–84](https://doi.org/10.4153/CJM-1954-010-9). William Thomas Tutte posed the conjecture.
- Tomás Correia, statement author for this result.
- [Paul D. Seymour, Nowhere-Zero 6-Flows (1981), (2.1)](https://www.math.ru.nl/OpenGraphProblems/Moniek/Nowhere-Zero6-Flows.pdf#page=2)
- [Martin Kochol, Reduction of the 5-Flow Conjecture to cyclically 6-edge-connected snarks (2004), Theorem 1](https://doi.org/10.1016/S0095-8956(03)00080-7)
- [Radek Hušek, Peter Korcsok and Robert Šámal, On Girth of Minimal Counterexample to 5-Flow Conjecture (2016), Theorem 4](https://bgw.labri.fr/2016/bgw2016-booklet.pdf#page=168)
