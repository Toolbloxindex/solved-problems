# Verification record

Verdict `LEAN4_FULL_FORMALIZATION_COMPLETE`

## Environment

The project uses the supplied `leanprover/lean4:v4.33.1` toolchain. The existing Mathlib checkout and the package manifest both select commit `0df444a360eaa60ab8c11dca51a86af692955474`. Run `lake exe cache get && lake build` to download precompiled Mathlib oleans and rebuild locally.

## Reproduction

Run this from the directory containing `lakefile.toml`, with the configured Lean toolchain and shared dependencies available.

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 nice -n 10 lake build
```

The default target imports [AxiomsCheck.lean](PPTkUnbounded/AxiomsCheck.lean), which imports [Main.lean](PPTkUnbounded/Main.lean). A check of the transitive import graph found every project source file reachable from the default target. The build uses the supplied warning-as-error setting. Each local module imports the preceding module in a single chain.

## Results

* The default build succeeded with zero errors and zero warnings. A second default build also passed and replayed the dependency reports.
* The final project has 32 Lean files, including the root module. The largest source file is `PPTkUnbounded/Basic.lean` at 7,179 bytes. Total Lean source size is 137,619 bytes.
* Builds ran sequentially with two Lean threads and niceness 10. The full rebuild peaked at 1,540,248 KiB maximum resident set size, measured with GNU time. The 3 GiB limit corresponds to 3,145,728 KiB.
* A scan of the Lean sources found no proof placeholders, custom postulates, native decision procedures, unchecked definitions, or implementation overrides. All delivered sources and reports pass the punctuation check.
* The proof uses symbolic finite sets and matrices. The build needs no generated matrix tables, numerical certificates, external solvers, or execution of the reference verifier.

## Dependency audit

The output of each of the 14 `#print axioms` commands was checked against exactly `[propext, Classical.choice, Quot.sound]`.

| Part of the proof | Checked declarations |
| --- | --- |
| Definitions and equivalences | `PPT.sep_iff_finite`, `PPT.eb_iff_breaks`, `PPT.power_entry` |
| Construction and transfer | `PPT.reach`, `PPT.forward`, `PPT.core`, `PPT.certify` |
| Joint result | `simultaneous_index`, `unital_posdef_unbounded_index` |
| Arbitrary prescribed power | `pptk_unbounded_index_real`, `pptk_unbounded_index_complex` |
| Third power | `ppt3_disproved_real`, `ppt3_disproved_complex` |
| Unboundedness | `no_uniform_eb_bound` |

The audit concerns the Lean declarations in this project. The statements are matched to the requested mathematical claims in [STATEMENT_CHECK.md](STATEMENT_CHECK.md).
