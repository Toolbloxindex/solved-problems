# Seven-Vertex Codegree-Weighted Flag-Algebra Bounds for the Tetrahedron and Tight Five-Cycle

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25267510](https://doi.org/10.5281/zenodo.25267510); concept DOI [10.5281/zenodo.25267509](https://doi.org/10.5281/zenodo.25267509))
**Canonical research page:** [www.tomdco.com/research/codegree-turan-k43-c53](https://www.tomdco.com/research/codegree-turan-k43-c53)

## Summary

Establishes two exact, zero-float seven-vertex codegree-weighted flag-algebra upper bounds for the minimum-codegree Turán densities of the $3$-uniform tetrahedron $K_4^{(3)}$ and the tight $5$-cycle $C_5^{(3)}$:

- **Tetrahedron $K_4^{(3)}$ (Czygrinow-Nagle conjecture $\gamma(K_4^{(3)}) = 1/2$):** proves $1/2 \le \gamma(K_4^{(3)}) \le 4197828327025049 / 8178470552215120 \approx 0.5132779167 < 0.513278$, closing **$54.21\%$** of the remaining gap from Balogh, Clemen, and Lidický's $0.529$ to $1/2$ via $38$ explicit integer Cholesky/LDL$^T$-factored PSD blocks (including $10$ codegree-weighted blocks of type sizes $3, 4, 5$) evaluated across all $1,295,600$ unlabelled seven-vertex $K_4^{(3)}$-free $3$-graphs ($6,328,684,392$ labelled graphs).
- **Tight $5$-cycle $C_5^{(3)}$ ($\gamma(C_5^{(3)}) = 1/3$ conjectured):** proves $1/3 \le \gamma(C_5^{(3)}) \le 674050423146576 / 1859625033914899 \approx 0.3624657717 < 0.362466$, closing **$55.83\%$** of the remaining gap from Balogh, Clemen, and Lidický's $0.3993$ to $1/3$ via $35$ explicit integer PSD blocks across all $497,783$ unlabelled seven-vertex $C_5^{(3)}$-free $3$-graphs ($2,342,442,087$ labelled graphs).
- **Zero-float exact verification:** eliminates floating-point rounding completely by using exact integer rational certificates $S = L^\top D L$ ($D > 0$), exact Burnside orbit-sum completeness checks, and exact pair-averaged codegree slack identities on every seven-vertex host graph.

## Files

- `paper.pdf`: Compiled 6-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_codegree_k43.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `427f41de9d05369938db6128dc58ba9a4e016d31be6d549678c1ad108a2593e0`; `30,602,063` exact checks, `0` failures, `~1m56s`, peak RSS `164 MiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_codegree_k43.py
python3 -I -B -O verify_codegree_k43.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof discovery, independent two-family adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
