# Exact Replay Instructions

## 1. Replay the End-to-End Lean 4 Formalization

Toolchain: `leanprover/lean4:v4.37.0-rc1` with Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```bash
cd verify/lean4
lake build
lake env lean DeltaMatroidULC/Audit.lean
```

Expected result:
- `lake build` compiles all `9` source files (`11,220` lines) under `-DwarningAsError=true`, `autoImplicit = false`, and `relaxedAutoImplicit = false` with `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` custom axioms, and `0` `native_decide`.
- `lake env lean DeltaMatroidULC/Audit.lean` prints `#print axioms` for all `56` exported declarations (including `DeltaMatroidULC.delta_matroid_ulc_master`), each depending exclusively on `[propext, Classical.choice, Quot.sound]`.

## 2. Verify the Zero-Float Integer Certificate

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_delta_matroid_ulc.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_delta_matroid_ulc.py
```

Expected output:
- Exhaustive census through $n = 5$: `3, 15, 155, 5959, 4980259` labelled delta-matroids (exact cube faces `3, 9, 27, 81, 243`, `0` failures)
- `Morales (1, 8, 24, 32, 9) distinct nonempty face restrictions 13`
- `Duchamp (1, 8, 24, 29, 9) distinct nonempty face restrictions 15`
- `partition matrices 274 averaging steps 37`
- `signed Gram [[2, 0], [0, 2]] forward profile (111, 156, 182, 256)`
- `forward Hessian determinant divided by d -420765180347936221075035648659601431481738588632691699306474237408`
- `stress 5..10` (`1,120` trials per dimension, `6,720` total)
- `sample SHA256 b678e4b24f7ee53cafb7df86cdd8a80bcdd76a4a3953a176e3650802a854ac71`
- `All checks passed.` (~6.8s, peak RSS ~93.5 MiB, byte-identical output in normal and `-O` modes)
- SHA-256 of `verify_delta_matroid_ulc.py`: `d6d1014c3419ecd39527da1509fbf11967b82c5504afa4fbd495f792c27bf064`

## 3. Rebuild the Preprint PDF

```bash
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
```
