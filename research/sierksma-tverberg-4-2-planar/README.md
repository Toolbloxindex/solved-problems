# Four-Part Tverberg Partitions in the Plane and in Higher Dimensions (Version 2.0)

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 2.0 (18 December 2026; DOI [10.5281/zenodo.25381968](https://doi.org/10.5281/zenodo.25381968); supersedes Version 1.0 `10.5281/zenodo.25291829`; Concept DOI [10.5281/zenodo.25291828](https://doi.org/10.5281/zenodo.25291828))
**Canonical research page:** [www.tomdco.com/research/sierksma-tverberg-4-2-planar](https://www.tomdco.com/research/sierksma-tverberg-4-2-planar)

## Summary

Proves two independent theorems on the number of unordered four-part Tverberg partitions of labelled point sets in Euclidean spaces without external topological machinery, completely machine-checked end to end in Lean 4 (`verify/lean4/`):

1. **Theorem 1 (`Tv_4(2) = 36`, Planar Four-Part Sierksma Conjecture):** Every configuration of `10` labelled points in `R^2` (without any general-position restriction) admits at least `36` unordered four-part Tverberg partitions, matching the sharp `6^d` simplex-and-barycenter witness (`Remark 1.1`). The proof tracks an `8`-bit moving-viewpoint angular word along all `45` segments of a generic drawing, applies two `24`-row integer potential tables satisfying an exact segment-cancellation identity (`Lemma 2.1`) and an exhaustive `960`-case local integer check (`Lemma 3.1`), excludes every even total below `36` by floor rounding (`9 T + 16 floor(T/12) >= 340`), and passes to arbitrary configurations by perturbation and compactness.
2. **Theorem 2 (`6 T >= 2^{m + ceil(m/2)}`, All-Dimensional Exponential Base `sqrt(8)` for `r = 4`):** For every `d >= 1` (`m = d + 1`) and every configuration of `3m + 1` labelled points in `R^d`, constructs a perturbation-invariant symmetric bilinear form over `F_4` on the kernel of a square-zero translation operator (`Lemma 4.1`), evaluates its rank algebraically on a tensor-product subspace via symplectic normal form and sequential single-variable involutory elimination in `F_4[u_1, ..., u_m]/(u_i^2)` (`Lemma 5.1`), and proves `liminf Tv_4(d)^{1/d} >= sqrt(8)`.

## Files

- `paper.pdf`: Compiled AMS journal (`amsart`) preprint PDF (8 pages; SHA-256 `067df7709af104742f0761045157e8038f000214eb0b60590c400d0dce33141c`).
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard (`25118710`).
- `verify/lean4/`: Complete end-to-end zero-sorry Lean 4 formalization (`14,121` lines across `13` Lean files, `leanprover/lean4:v4.37.0-rc1` + Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, `0` errors, `0` warnings under `-DwarningAsError=true`, `0` `native_decide`, all `39` audited declarations in `SierksmaTv42/Audit.lean` depending exclusively on `[propext, Classical.choice, Quot.sound]`).
- `verify_tverberg_sierksma.py`: Standalone exact zero-float Python 3 verification script (409 lines; standard library only; SHA-256 `59d87ab79b81f897148a9d8af07773217893a0ea53d1734c43f34d047bce5e3a`).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Machine-Checked Lean 4 Replay

```bash
cd verify/lean4
lake build
lake env lean SierksmaTv42/Audit.lean
```

## Standalone Exact-Arithmetic Python Replay

```bash
prlimit --as=235000000:235000000 python3 verify_tverberg_sierksma.py
prlimit --as=235000000:235000000 python3 -O verify_tverberg_sierksma.py
```

Both commands exit `0` with byte-identical stdout (SHA-256 `6be2f4de3cbd6711b265c458d456f48dd5286df8ecc2c3630b63ef5d2a37fa9f`) in `0.18s` (`13,028 KiB` normal / `13,272 KiB` `-O`).

## Disclosure

AI-assisted mathematical reasoning, standalone exact Python verification, and complete end-to-end machine-checked Lean 4 formalization with independent cross-family adversarial audit. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
