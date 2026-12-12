# Verification

**Verdict**  `LEAN4_FULL_FORMALIZATION_COMPLETE`

## Reproduce the build

Use the supplied toolchain `leanprover/lean4:v4.33.1` and run the following
command in the project root with Lake on the path.

```sh
LEAN_NUM_THREADS=2 nice -n 10 lake build
```

The project uses the existing Mathlib checkout at revision
`0df444a360eaa60ab8c11dca51a86af692955474` and the supplied manifest.
The library treats warnings as errors. The complete default target built
successfully with 2,777 jobs, zero errors and zero warnings. A first build
does substantial integer arithmetic. Lake caches the checked modules for
subsequent runs.

[PPT2Dim10.lean](PPT2Dim10.lean) imports
[AxiomsCheck.lean](PPT2Dim10/AxiomsCheck.lean), which imports
[Main.lean](PPT2Dim10/Main.lean). All 69 project Lean files, including
the root, are reachable through these imports. The audit runs as part
of the default target. Every one of the 60 `#print axioms` reports gave
the same list.

```text
[propext, Classical.choice, Quot.sound]
```

This includes `QCh.verified`, the closed proof of the numerical
certificates, as well as `QCh.dimension_ten`, `QCh.cube_rank_one`,
`QCh.pairing_rational` and both operational index theorems.
No additional logical assumptions enter these results.

## What Lean checks

| Source | Verification |
| --- | --- |
| [SeedChecks](PPT2Dim10/SeedChecks.lean) and [Seed](PPT2Dim10/Seed.lean) | Gram identity for all 100 by 100 entries, strict dominance, triangular invertibility, positivity of the correction, both partial symmetries and trace balance |
| [Kernel](PPT2Dim10/Kernel.lean), [Tests](PPT2Dim10/Tests.lean) and [Schur](PPT2Dim10/Schur.lean) | Correctness of fraction-free elimination and conversion from finite integer tests to real positive semidefiniteness |
| [SpecNum](PPT2Dim10/SpecNum.lean), [Bounds](PPT2Dim10/Bounds.lean) and [Gap](PPT2Dim10/Gap.lean) | All 8,008 full-column selections and 11,440 last-seven-column selections, then the homogeneous product inequality |
| [Witness](PPT2Dim10/Witness.lean), [ScoreOptim](PPT2Dim10/ScoreOptim.lean) and [Pairing](PPT2Dim10/Pairing.lean) | Pullback, row totals for the trace, strictly negative sum, inverse cancellation and exact normalization |
| [Complexification](PPT2Dim10/Complexification.lean) and [Statements](PPT2Dim10/Statements.lean) | Scalar extension, complex product tests via transpose averaging, and nonnegativity on every separable input |
| [FactorChecks](PPT2Dim10/FactorChecks.lean) and [PackedSemantics](PPT2Dim10/PackedSemantics.lean) | Both local matrices in all 308 pairs are positive semidefinite, and their sum of products agrees after local scalings |
| [Remainder](PPT2Dim10/Remainder.lean), [Rectangles](PPT2Dim10/Rectangles.lean) and [Cube](PPT2Dim10/Cube.lean) | All 10,000 error bounds, a real product decomposition of the remainder and the exact reconstruction of the physical cube |
| [Index](PPT2Dim10/Index.lean), [RankOne](PPT2Dim10/RankOne.lean) and [Operational](PPT2Dim10/Operational.lean) | Finite sums, exact ranks, equivalence with the arbitrary-reference definition, and the least positive exponent |

### Integer elimination

At a positive pivot, `pivot` checks divisibility of every Schur numerator
by the previous divisor. `schur_id` proves the completed-square identity.
The include and exclude branches of `ck` cover the principal submatrices
of the required sizes. `ck_good` proves this by induction and `Good.sub`
handles any injection of the selected indices. For semidefinite factors,
`psd` also permits a zero pivot when its remaining column vanishes.
Symmetry supplies the corresponding row. `checked_psd` discharges the
matrix-level claim.

The two shifted Gram matrices are checked against the exact integer
witness rows in `test10` and `test7`. The shift is \(2^{268}\) on the
integer scale. This avoids an auxiliary rounding estimate. `swap_bound`
transfers the row Gram estimate to a bound on the action of the square
matrix on vectors.

### Packed matrix products

The four indices \(i,j,a,b\) become superoperator row \(10i+j\) and
column \(10a+b\). Each row is represented by an integer
\(\sum_{j=0}^{99} y_j(2^w)^j\). A dot product against such rows
computes all 100 output coefficients. Each coefficient gets a bias
\(2^{w-1}\) before extraction. If \(m\) is the inner dimension and the
two entry bounds are \(2^e,2^d\), the strict inequality
\(m\,2^e2^d<2^{w-1}\) prevents carry or borrow between digits.

| Product | \(m\) | \(e\) | \(d\) | Width \(w\) |
| --- | ---: | ---: | ---: | ---: |
| Channel numerator times itself | 100 | 4920 | 4920 | 15360 |
| Square numerator times channel numerator | 100 | 9850 | 4920 | 15360 |
| Left and right factor tables | 308 | 2030 | 2030 | 4096 |

[Literals.lean](PPT2Dim10/Literals.lean) generates candidate numerical
expressions. The row modules prove the equalities and bounds from the
original data by `decide +kernel`. [PackProof.lean](PPT2Dim10/PackProof.lean)
proves digit extraction and `product_ok`, so equality of the packed
integers implies equality of every matrix entry.
[Link.lean](PPT2Dim10/Link.lean) and
[ProductChecks.lean](PPT2Dim10/ProductChecks.lean) join the row proofs
with `pack_split`. `assemble` builds the proposition `Checked` from the
completed tests. `verified` supplies it unconditionally. The subsequent
proofs use `Checked.square` and `Checked.cube` to recover ordinary Choi
contraction.

## Optional reference comparison

The formal proof is self-contained with respect to the supplied external
construction. Python is only needed to compare the embedded data to the
reference. Run the following from the project directory with Python 3.11
or later.

```sh
python3 scripts/check_data.py ../../astra-wave1/quantum-ppt3-ipt2
```

The read-only comparison passed for all six regenerated files.
`Data.lean`, `SeedChecks.lean`, `ScoreOptim.lean`, `SpecNum.lean`,
`Factors.lean` and `FactorChecks.lean` agreed byte for byte.

The reference's auxiliary iteration produces the triangular factor
\(B=VS\). Lean takes this exact integer \(B\), the correction
\(S R_0 S\), and the scale constants as data. It proves the properties
of the resulting map directly. In the witness calculation the Lean
names `R` and `S` denote denominator-cleared \(X^{-T}\) and
\(Y^{-1}D_{\rm out}\), respectively. The latter is distinct from the
diagonal scaling in \(B\). The cube comparison groups the reference
product terms by common factors. Lean verifies the grouped factors
and the entire residual against the composed channel. Neither the
search for the data nor the Python implementation is a premise of any
Lean theorem.
