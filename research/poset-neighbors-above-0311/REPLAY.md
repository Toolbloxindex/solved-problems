# Reproducibility Guide: `poset-neighbors-above-0311` (Edition v2.0)

## 1. Pure-Kernel Lean 4 Formalization

Location: `verify/lean4/` (`41,994` lines across `35` Lean 4 files).
Toolchain: `leanprover/lean4:v4.37.0-rc1` with Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, `-DwarningAsError=true`, `autoImplicit = false`, `relaxedAutoImplicit = false`.

```bash
cd verify/lean4
lake build
lake env lean -DwarningAsError=true PosetNeighbors0311/Audit.lean
```

Expected result:
- `lake build` exits `0` with zero errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.
- `Audit.lean` runs `#print axioms` on `35` exported theorems and core supporting lemmas (including `thm_neighbor_gt_311`, `thm_exact_one_third_classes`, `thm_width_two_ge_third`, `thm_height_le_two_ge_third`, `thm_size_le_nine_ge_third`, `thm_sharpness_one_third`, `AlexandrovFenchel.SimpleSpec.mixedVol_logConcave`, `KahnSaks.lem_kahn_saks_logconcave`, `KahnSaks.lem_kahn_saks_no_internal_zeros`, all prefix certificates, and `checkSmallTree_root_sound`), confirming `35/35` depend exclusively on `[propext, Classical.choice, Quot.sound]`.

## 2. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_poset_neighbors_030.py
# Expected: 808be14b2fde501b518ffc697f614c121f663be4e59c83c212a67026aea7d6a4

prlimit --as=235000000:235000000 -- python3 -I -B verify_poset_neighbors_030.py
```

Expected result:
- Exit code `0`, `7,878,433` exact integer/rational checks, `0` failures (~20s, peak RSS `14,796 KiB`).
- Verifies all rational grid gap inequalities, the shifted ideal-weight displacement bound ($\le 0.967967 < 0.975$), all $63$ multivariate binomial-orthant prefix certificates ($1,549$ deadline orders, $2,016$ splits, $3,565$ positive leaves), and the complete $n \le 9$ census ($162,245$ retained reduced nonchains, $0$ counterexamples).

## 3. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
