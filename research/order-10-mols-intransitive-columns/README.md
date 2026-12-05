# No order-ten orthogonal triple from column permutations with a common fixed column and an intransitive action on the other nine columns

An order-ten Latin square and two independently symbol-relabelled column copies cannot be pairwise orthogonal if both column maps fix a common column and their group is intransitive on the other nine columns.

A special case of Jäger, Markström, Öhman and Shcherbak’s Question 14. Fixed column maps and symbol bijections give isotopisms on every common row prefix. The transitive action and distinct-equality-column cases are outside this edition. The general stepwise co-isotopic, co-isotopic and unrestricted cases remain open in the cited literature.

Machine-reviewed only. A separate GPT-6 Codex session independently enumerated all 24 classes, rebuilt the checker with GCC 15.2.0 and replayed all 11 exact-cover trees (4,978,597 nodes). A second search using the original square roles confirmed every certificate case. The order-three branch relies on the published computation of McKay, Meynert and Myrvold. Its scope was checked against the source, and its computation was outside the replay. Human expert review and Lean verification remain outstanding.

GPT-6 Codex assisted the mathematics, code and exposition. Separate GPT-6 Codex sessions performed the independent machine review and checked external precedence for this edition.

[PDF](order-10-mols-intransitive-columns.pdf) · [DOI](https://doi.org/10.5281/zenodo.24866138) · [Research page](https://www.tomdco.com/research/order-10-mols-intransitive-columns) · [Replay](REPLAY.md)

License for text and PDF is [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## References

- [Gerold Jäger, Klas Markström, Lars-Daniel Öhman and Denys Shcherbak](https://doi.org/10.37236/9049), *Enumeration of Sets of Mutually Orthogonal Latin Rectangles* (2024), Definitions 1–2 and Question 14.
- Statement credit goes to the Tomás Correia research project with GPT-6 Codex assistance.
- [Brendan D. McKay, Alison Meynert and Wendy Myrvold](https://doi.org/10.1002/jcd.20105), *Small Latin squares, quasigroups, and loops* (2007), §4 of the [author manuscript](https://cs.anu.edu.au/people/Brendan.McKay/papers/ls_final_corr.pdf#page=18).
- [A. D. Keedwell](https://combinatorialpress.com/ars/vol9/), *Concerning the existence of triples of pairwise almost orthogonal 10×10 Latin squares* (1980), pp. 3–10.
