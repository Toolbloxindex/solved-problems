# An Exact Seven-Vertex Upper Bound Below 0.557305 for Turán's Tetrahedron Problem

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25262954](https://doi.org/10.5281/zenodo.25262954); concept DOI [10.5281/zenodo.25262953](https://doi.org/10.5281/zenodo.25262953))
**Canonical research page:** [www.tomdco.com/research/turan-tetrahedron-0557305](https://www.tomdco.com/research/turan-tetrahedron-0557305)

## Summary

Proves an exact rational upper bound for the ordinary Turán density of the $3$-uniform tetrahedron $K_4^{(3)}$,
$$\frac{5}{9} \le \pi\bigl(K_4^{(3)}\bigr) \le \frac{13712639322115603}{24605275456776000} < 0.557305,$$
and establishes the same bound for the Lagrangian of every finite $K_4^{(3)}$-free $3$-graph. This strictly beats earlier bounds including Razborov ($0.561666$), Baber ($0.5615$), Jeong et al. ($0.557789$, `arXiv:2609.27495v2`), Lidický and Volec ($0.557522$, `arXiv:2610.33850`), and the $0.55733$ private-communication benchmark reported in Lidický and Volec (Table 2). The proof combines exact sampling with replacement on seven slots, $26$ explicit integer Gram factor matrices ($15,527$ flag coordinates, $2,431$ columns, $1,491,675$ integer entries), a signed Lagrangian degree-stationarity identity over five-vertex rooted patterns, and exhaustive exact-integer evaluation over all $1,295,600$ seven-vertex $K_4^{(3)}$-free isomorphism classes ($6,328,684,392$ labelled graphs). Also includes self-contained verified proofs of the $5/9$ ($K_4^{(3)}$) and $2/7$ ($K_4^{(3)-}$) lower constructions.

## Files

- `paper.pdf`: Compiled 6-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_turan_3graph.py`: Standalone zero-float exact Python 3 verification script (standard library only; SHA-256 `c4e2dc052ed164534e452db3b2f7a31483b38b657ed83ee34eed92f75f51dec1`; `1,295,600` classes, `6,328,684,392` labelled graphs, `88` independent $S_7$ permutation expansions, exit 0, zero failures, peak RSS `147,660 KiB` under `235 MB` `RLIMIT_AS`).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_turan_3graph.py
```

## Provenance and Disclosure

The numerical search started from Lidický and Volec's public seven-vertex ordinary tetrahedron certificate (`certificates/turan_K4.txt`, [lidicky.name/pub/lpsdp](https://lidicky.name/pub/lpsdp/), `arXiv:2610.33850`) and flag ordering, combined with Jeong et al.'s degree-stationarity differential framework (`arXiv:2609.27495v2`). The bundled verifier implements its own seven-vertex enumeration and exact integer arithmetic from scratch. AI mathematical reasoning tools assisted with certificate optimization, independent two-family adversarial audit, exposition, and verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
