# Two Upper Boundary Steps and Forest Incomparability Graphs for the Cross-Product Inequality

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25291312](https://doi.org/10.5281/zenodo.25291312); concept DOI [10.5281/zenodo.25291311](https://doi.org/10.5281/zenodo.25291311))
**Canonical research page:** [www.tomdco.com/research/cross-product-conjecture-bft](https://www.tomdco.com/research/cross-product-conjecture-bft)

## Summary

Establishes three unconditional partial results for the 1995 Brightwell-Felsner-Trotter cross-product conjecture on linear extensions of finite posets of arbitrary width (while general width-three and unrestricted CPC remain open): (1) proves exact CPC with sharp constant 1 across the two topmost layers k >= K - 2 or l >= L - 2, upgrading both single-vanishing boundary inequalities of Chan-Pak-Panova (Canad. J. Math. 77, 2025, Theorem 1.2) from constants strictly below 1 to exact constant 1 and covering an adjacent strictly positive interior layer via an exact nonnegative weighted decomposition of the first two filter layers; (2) proves exact CPC whenever every connected component of the incomparability graph on R = {v : v || y} is either a tree or uniform relative to D and U (with arbitrary width on D and U), immediately resolving exact CPC with constant 1 for all posets that are 3-thin relative to {x, y, z} (upgrading Chan-Pak-Panova Theorem 1.3 from 1/2 + 1/3072 to 1); and (3) proves a general reflected chain-plus-block sum inequality for arbitrary incomparable extra blocks E via an explicit two-diagonal rational mass transport and a fixed-rank ambient-poset Markov exchange coupling. Prior overlapping claims in Virtanen (2026), Zhang (2026), and Nanjie Ma's December 2026 Zenodo manuscripts are explicitly credited in Section 8.

## Files

- `paper.pdf`: Compiled AMS journal (`amsart`) preprint PDF (11 pages; SHA-256 `c7bb7ec21cd977d7847ecbf7d22c74be87d434262cdfbfb08381ced142862a9d`).
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard (`25118710`).
- `verify_cross_product.py`: Standalone exact zero-float Python 3 verification script (837 lines; standard library only; SHA-256 `fd3476c8b3c80008365aafaea513a7bd88272b5e7b630b91b4ba4bcc3bbc8cd6`).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
prlimit --as=235000000:235000000 python3 verify_cross_product.py
prlimit --as=235000000:235000000 python3 -O verify_cross_product.py
```

Both commands exit `0` with byte-identical stdout (SHA-256 `42dbad66d367a2237db8fd6f70ba85936798becd4eccc257788f1ba2e658eed5`), verifying all 6,847,212 squares across all 2,450 non-isomorphic posets up to n = 7, 291,033 coupled generator rows, 94,652 upper-boundary expansions, 58,017 rectangles, 443,281 strip tests, 325,697 extra-block tests, 9 larger marked examples (chain span up to 7), and 20 signed GCPC counterexamples.

## Disclosure

AI-assisted mathematical reasoning with independent cross-family adversarial audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
