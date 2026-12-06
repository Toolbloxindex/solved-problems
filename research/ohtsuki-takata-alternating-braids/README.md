# The essential-corner residual is ±1/(1−x₇) and never squares to 1 at admissible critical points of the fixed downward-oriented 8₁₆ braid

For the fixed downward-oriented open 8₁₆ braid, with the essential-corner omissions of Garoufalidis and Yoon and the specified one-hot edge flattening, the normalization residual at every admissible Yokota critical point is ±1/(1−x₇), with square different from 1. An exact polynomial calculation excludes x₇ = 2. This computer-verified calculation concerns one diagram and one prescription.

Machine-reviewed only. Two independent Python 3.14.4 checkers verify the edge flattening and the exact root exclusion. Human expert and Lean verification remain outstanding.

OpenAI Codex (GPT-6 family) assisted the derivation, implementation, exposition and independent machine review in separate sessions. Tomás Correia takes responsibility for the published content.

[Readable proof](PROOF.md) · [PDF](ohtsuki-takata-alternating-braids.pdf) · [DOI](https://doi.org/10.5281/zenodo.24899924) · [Research page](https://www.tomdco.com/research/ohtsuki-takata-alternating-braids) · [Replay](REPLAY.md)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Python code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## References

- Alexander R. Pierson (19 November 2026), *The 1-Loop and Ohtsuki-Takata Invariants for Alternating Braids*, Theorem 3.1 and the following note. [arXiv v1](https://arxiv.org/html/2611.26790v1#S3)
- Tomás Correia, statement and exact calculation (6 December 2026), following the same day's numerical probe.
- Stavros Garoufalidis and Seokbeom Yoon (2026), *1-loop equals torsion for two-bridge knots*, Figures 5–6, Lemma 4.9 and Appendix B. [arXiv v2](https://arxiv.org/pdf/2411.03801v2#page=8)
- Tomotada Ohtsuki and Toshie Takata (2015), *On the Kashaev invariant and the twisted Reidemeister torsion of two-bridge knots*, §4.1, pp. 896–897. [Geometry & Topology](https://msp.org/gt/2015/19-2/gt-v19-n2-p03-p.pdf#page=45)
- Charles Livingston and Allison H. Moore, *KnotInfo*, $8_{16}$ entry, braid notation. [KnotInfo](https://knotinfo.org/results.php?searchmode=singleknot&singleknot=8_16&submittype=singleknot)
