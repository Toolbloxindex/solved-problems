# Computer-assisted census bounds: at least 111,445 non-left-orderable fundamental groups and at least 191,594 three-way equivalences among Dunfield’s 307,301 distinct hyperbolic rational homology 3-spheres

Among the 307,301 distinct hyperbolic rational homology 3-spheres in Dunfield’s census, at least 111,445 have non-left-orderable fundamental group. For at least 191,594 census members the three statements in Dunfield’s Conjecture 1.2 are equivalent. Every primitive slope in the closed archived F₂ L-space intervals of o9_20903 and t06728 gives a filling with non-left-orderable fundamental group.

[Paper page](https://www.tomdco.com/research/dunfield-census-lower-bounds) · [Zenodo and citation](https://doi.org/10.5281/zenodo.24856717)

## Scope and precedence

The bounds concern this fixed census. The three conditions are left-orderable fundamental group, nonminimal Heegaard Floer homology over F₂, and existence of a co-orientable taut foliation. The separate interval result includes both endpoints for both named parents. The endpoints contribute zero to the census increment. The literature checked yielded neither aggregate bound nor a whole-interval proof for either named parent. The four endpoint proofs independently recheck prior cases from Dunfield’s 2019 archive and the graph-manifold theorem of Hanselman, Rasmussen, Rasmussen and Watson (2015 preprint, 2020 journal), using Boyer and Clay (2017). Alternate surgery descriptions may give earlier proofs for individual census rows.

## Verification

Computer-verified and independently replayed. Human expert review and Lean formalization remain pending. The computation uses Dunfield’s archived census, hyperbolicity, distinctness and Floer inputs, and SnapPy 3.3.2 for marked groups and triangulations. Complementary slope arcs, remaining census classifications and the general L-space conjecture remain open here.

Archive SHA-256 `902c73317fa955da532d8d597f36b4dbe75810a517c7a418977bd0a9cb11dbc4`. [Replay instructions](https://github.com/Toolbloxindex/solved-problems/blob/main/research/dunfield-census-lower-bounds/v1.2/REPLAY.md).

## AI use and licence

OpenAI Codex (GPT-6 family) developed the mathematical reduction and code, ran the computation and drafted the technical note. A separate Codex session reviewed the mathematics and independently replayed the checks. Codex (GPT-6 family) prepared this edition. The author takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Replay code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
