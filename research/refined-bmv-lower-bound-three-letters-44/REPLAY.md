# Verification Replay Log: `refined-bmv-lower-bound-three-letters-44` (v2.0)

- **Version:** 2.0 (Zenodo DOI `10.5281/zenodo.25361586`, Concept DOI `10.5281/zenodo.25344300`)
- **SHA-256 (`paper.pdf` v2.0):** `e8ff529492109de452bc101e60de57660b7f447b3845de00ff82bbb3c7a7d941`
- **SHA-256 (`verify_bmv_lower.py`):** `6cf6bccd90425df31bcc5ff5e0982a6cdd87b726fdd7ab6a2a585db1a08a0933`

## 1. Lean 4 Formalization Replay (`verify/lean4/`)

- **Toolchain:** `leanprover/lean4:v4.37.0-rc1` with Mathlib4 (`rev 31ce06eaadf4a200c0e1407c5f10953cf606b8f8`)
- **Flags:** `-DwarningAsError=true`, `autoImplicit = false`, `relaxedAutoImplicit = false`
- **Modules:** `12` files, `12,158` lines total (`RefinedBMV.lean`, `Basic.lean`, `Case33.lean`, `Case44.lean`, `KernelRule.lean`, `SplitM3.lean`, `UpperAnchorZ.lean`, `LowerAnchorX.lean`, `ALT.lean`, `Equality.lean`, `Main.lean`, `AxiomsCheck.lean`)

```bash
cd verify/lean4
lake build
lake env lean RefinedBMV/AxiomsCheck.lean
```

- **Build result:** `Build completed successfully (6459 jobs).` (`0` errors, `0` warnings)
- **Axiom check:** All `26` checked theorems depend exclusively on `[propext, Classical.choice, Quot.sound]` (`0` sorry, `0` custom axioms, `0` `native_decide`).

## 2. Standalone Exact-Arithmetic Python Replay

```bash
unset PYTHONPATH
prlimit --as=235000000:235000000 python3 -I -B verify_bmv_lower.py > out_normal.txt
prlimit --as=235000000:235000000 python3 -I -B -O verify_bmv_lower.py > out_opt.txt
cmp out_normal.txt out_opt.txt
sha256sum out_normal.txt
```

- **Imports:** `fractions`, `itertools`, `math` (Python standard library only; `0` floats, `0` `ast.Div`, `0` `ast.Assert`)
- **SHA-256 (`stdout`, 16 lines, 961 bytes):** `a03f1f9ae253349e451a3eb3a49f631d035ac1a8a625615737be85e841162f10`
