# Certified Local Algorithms for Independent Sets and Max-Cut in Large-Girth Regular Graphs

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25269244](https://doi.org/10.5281/zenodo.25269244); concept DOI [10.5281/zenodo.25269243](https://doi.org/10.5281/zenodo.25269243))
**Canonical research page:** [www.tomdco.com/research/large-girth-regular-indep-maxcut](https://www.tomdco.com/research/large-girth-regular-indep-maxcut)

## Summary

Establishes six rigorously certified, zero-floating-point world records on the independence ratio $i_\infty(d)$ and Max-Cut edge fraction $c_\infty(d)$ of every finite simple $d$-regular graph of sufficiently large girth via explicit finite-radius local algorithms:

- **Independence ratios via reverse one-sided edge-permission fold-unfolding:** $i_\infty(3) \ge 0.445464$ ($+0.000137$ over Csóka's uncertified `0.445327`, explicit girth $2^{413242} + 2$), $i_\infty(5) \ge 0.365276$ ($+0.005976$ over `0.35930`, closing `30.1%` of the gap to Harangi's RSB ceiling `0.379170`, girth $2^{75954} + 2$), and $i_\infty(6) \ge 0.336039$ ($+0.003079$ over `0.33296`, closing `15.4%` of the gap to `0.352899`, girth $2^{101138} + 2$), alongside certified $i_\infty(4) \ge 0.400880$ (explicitly noting Csóka's uncertified `0.404073`).
- **Max-Cut ratios via finite-radius Gaussian waves (`N = 10^98`, girth `2*10^98 + 82`) and local cleanup:** $c_\infty(3) \ge 0.912920$ (2-pass alternating-path cleanup, beating `0.9068`--`0.912` and statistical estimate `0.9127`), $c_\infty(4) \ge 0.844349$ ($+0.011016$ over $5/6$, closing `31.9%` of the gap to Harangi `0.867901`), and $c_\infty(5) \ge 0.812440$ ($+0.011035$ over Csóka-Fekete-Nagy-Szemerédi 2025 `0.801405`, closing `33.2%` of the gap to `0.834638`), via deterministic priority-charged flips.
- **Exact integer enclosures of Harangi's 2022/2025 RSB upper formulas:** independent zero-float verification of the 2-RSB and 1-RSB upper bounds on the same script.

## Files

- `paper.pdf`: Compiled 7-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_large_girth_indep.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `327b936a17254c18866aaf9680eb4e611b9c288440c479140872b02917699682`; `2,253,836` exact checks, `0` failures, `67.3s`, peak RSS `46.4 MiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_large_girth_indep.py
python3 -I -B -O verify_large_girth_indep.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
