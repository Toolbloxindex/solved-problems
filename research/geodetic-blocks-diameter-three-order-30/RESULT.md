# A computer-verified census of geodetic blocks of diameter three beyond order 25

Tomás Correia · Independent researcher · Version 1.0 · 4 December 2026 UTC

**Computer-verified, two independent implementations, no human expert check.**

We exhaust all possible shortest-path trees and same-layer edge completions at orders 26, 27, 28, and 29, finding no finite simple 2-connected geodetic graph of diameter exactly three and minimum degree at least three.

## Result

At every order from 26 through 29, both programs found zero isomorphism
classes of finite simple 2-connected geodetic graphs of diameter exactly
three and minimum degree at least three. Combined with the Stober–Weiß
census through order 25, any such graph has at least 30 vertices.
Etgar and Linial's existence question remains open.

| Order | Trees per method | Primary nodes | Independent nodes | Primary CPU s | Independent CPU s |
|---:|---:|---:|---:|---:|---:|
| 26 | 916,630 | 31,674,818 | 52,029,590 | 258.21 | 421.50 |
| 27 | 1,519,010 | 64,895,964 | 105,848,190 | 630.84 | 620.52 |
| 28 | 2,515,737 | 185,348,331 | 280,370,021 | 960.38 | 2336.24 |
| 29 | 4,135,616 | 380,782,364 | 587,715,040 | 2128.96 | 3870.18 |

Each of the two implementations exhausted all 32 shards at each certified
order. The order-28 primary run and eight independent shards came from P5S2.
P5S3 verified the inherited bytes and ran the remaining 24 independent shards.
See the paper for the reductions, algorithm differences, positive controls,
and coverage proof. The two programs share the reduction to shortest-path
trees and have independently implemented enumerators, propagation, and checks.

[Paper PDF](paper/geodetic-blocks-diameter-three.pdf) · [Checklist](paper/CHECKLIST.md) · [Run record](stage3/execution.txt) · [Replay evidence](stage3/replaycheck.txt)

## Data and code availability

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/);
code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

Certificate archive SHA-256: 77c939102b37ce3747e9fc3099fc0244608431ea28341899e43a189bf388ec5d

[Zenodo preprint and certificates](https://doi.org/10.5281/zenodo.24845422) · [Proof page](https://www.tomdco.com/proofs/geodetic-blocks-diameter-three) · [GitHub](https://github.com/Toolbloxindex/solved-problems/tree/2d2ac70fad919e26b5bf7bfe4d8f5c875a27a213/research/geodetic-blocks-diameter-three) · [Local SHA-256 manifest](SHA256SUMS)

## AI use

OpenAI Codex (GPT-6 family) developed the search and coverage audit, ran both implementations and the controls, checked the references, and drafted the paper. Claude scoped the research and continuation. The author takes responsibility for the content as published.

## Earlier diameter-six pilot

Choose an endpoint of a diametral path as the root. Geodetic blocks with minimum degree at least three are 3-connected [EL24, Theorem 1.1]. Each internal distance layer therefore has width at least three, since it separates the root from the opposite endpoint. Every vertex in the final layer has a unique previous-layer neighbor and all its other neighbors lie in the same layer, so its width is also at least three.

There are 60,803,671 unordered rooted trees across the 792 width profiles satisfying these necessary conditions. To count them, let \(F(w)\) count multisets of root branches with total layer profile \(w\), and let \(T(b)\) count individual branch shapes of profile \(b\) with one branch root. For a nonempty profile, \(w_1 F(w)=\sum_{k,b}T(b)F(w-kb)\), with \(k\ge 1\) and \(kb\le w\) componentwise. A fixed multiset contributes once for each branch type and each positive multiplicity up to its multiplicity in that multiset. The same recurrence provides integer weights for uniform sampling of shapes. The pilot ran the primary completion algorithm on 96 independently sampled trees with replacement and found zero matches. Each sample ran in its own process. That driver used 0.459 CPU seconds, projecting to about 81 CPU hours if used unchanged for the whole root domain. A batched search would have a different cost profile. The published unrestricted diameter-six frontier remains order 25, and its regular subcase is excluded through order 32 [SW26, Table 4 and §7]. [Sample](stage2/diameter6-sample.tsv) · [Pilot results](stage2/diameter6-pilot.tsv)

## References

The full verified bibliography is in [BibTeX](paper/references.bib) with
[metadata evidence](paper/reference-check.json).

- **[Ore62]** Øystein Ore. *Theory of Graphs*. AMS Colloquium Publications 38. American Mathematical Society, Providence, RI, 1962. [DOI](https://doi.org/10.1090/coll/038)
- **[MFO23]** Gil Kalai, Isabella Novik, Francisco Santos, and Volkmar Welker, organizers. *Geometric, Algebraic, and Topological Combinatorics*. Oberwolfach Reports 20(4), 3249–3318, 2024. Report 58/2023, 10–15 December 2023. Problem 1 by Nati Linial with Jordan Smith, collected by Edward Swartz, p. 3305. [DOI](https://doi.org/10.4171/OWR/2023/58) · [Problem session](https://ems.press/content/serial-article-files/48169?nt=1#page=57)
- **[EL24]** Asaf Etgar and Nati Linial. *On the connectivity and diameter of geodetic graphs*. European Journal of Combinatorics 116, 103886, 2024. [DOI](https://doi.org/10.1016/j.ejc.2023.103886) · [arXiv v2](https://arxiv.org/abs/2208.06324v2)
- **[PS84]** K. R. Parthasarathy and N. Srinivasan. *Geodetic blocks of diameter three*. Combinatorica 4(2–3), 197–206, 1984. [DOI](https://doi.org/10.1007/BF02579221)
- **[SW26]** Florian Stober and Armin Weiß. *Geodetic Graphs: Experiments and New Constructions*. The Electronic Journal of Combinatorics 33(3), P3.64, 2026. [DOI](https://doi.org/10.37236/13950)
- **[FV20]** Carlos E. Frasser and George N. Vostrov. *Geodetic Graphs Homeomorphic to a Given Geodetic Graph*. International Journal of Graph Theory and its Applications 3(1), 13–44, 2020. [Published article](https://www.mililink.com/upload/article/107744499ijgta_v3i1_13-44.pdf) · [arXiv v1](https://arxiv.org/abs/1611.01873v1)
- **[HS60]** Alan J. Hoffman and Robert R. Singleton. *On Moore Graphs with Diameters 2 and 3*. IBM Journal of Research and Development 4(5), 497–504, 1960. [DOI](https://doi.org/10.1147/rd.45.0497)

## How to cite

Tomás Correia (2026). *A computer-verified census of geodetic blocks of diameter three beyond order 25*. Version 1.0. Zenodo.
[DOI 10.5281/zenodo.24845422](https://doi.org/10.5281/zenodo.24845422).
