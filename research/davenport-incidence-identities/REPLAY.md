# Exact Replay Instructions

## 1. Replay the End-to-End Lean 4 Formalization

Toolchain: `leanprover/lean4:v4.37.0-rc1` with Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```bash
cd verify/lean4
lake build
lake env lean DavenportIncidence/Audit.lean
```

Expected result:
- `lake build` compiles all `11` source files (`8,240` lines) under `-DwarningAsError=true`, `autoImplicit = false`, and `relaxedAutoImplicit = false` (`6,877` Lake jobs) with `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` custom axioms, and `0` `native_decide`.
- `lake env lean DavenportIncidence/Audit.lean` prints `#print axioms` for all `53` exported declarations (including `DavenportIncidence.davenport_incidence_master`), each depending exclusively on `[propext, Classical.choice, Quot.sound]`.

## 2. Verify the Zero-Float Integer Certificate

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_davenport_incidence.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_davenport_incidence.py
```

Expected stdout SHA-256: `ee81950188f2f3c3bdbc58acc1d4d8d9a147a6636203e79dbb93938d63d8fc03` (`0.71s`, `15.3 MB` peak RSS, byte-identical under normal and `-O` execution).

## 3. Rebuild the Preprint PDF

```bash
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
```
