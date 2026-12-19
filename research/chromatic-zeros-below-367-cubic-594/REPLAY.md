# Reproducibility Guide: `chromatic-zeros-below-367-cubic-594` (v2.0 Lean 4 Verified)

## 1. Machine-Checked Lean 4 Verification (`verify/lean4/`)

Requires `elan` / Lean `v4.37.0-rc1` (pinned in `verify/lean4/lean-toolchain` and `verify/lean4/lake-manifest.json` with Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`).

```bash
cd verify/lean4
lake build
lake env lean ChromaticZeros/Audit.lean
```

Expected result:
- `Build completed successfully (5961 jobs).` with `-DwarningAsError=true`, `autoImplicit = false`, `relaxedAutoImplicit = false` (`37` Lean files, `29,329` lines, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide`).
- All `216/216` phase-bin post-fixpoint certificates are checked via pure kernel `decide +kernel`.
- `ChromaticZeros/Audit.lean` reports all `23/23` public theorems and certificate coverage declarations (`thm_weighted_general`, `thm_weighted_triangle_free`, `thm_small_delta3`..`6`, `cor_deg_general`, `cor_deg_triangle_free`, `cor_subcubic_six`, `fieldZ_eq_coloringZ`, `exterior_zero_free`, and `Cert.*Bins_{ok,cover}`) depend solely on `[propext, Classical.choice, Quot.sound]`.

## 2. Exact Zero-Float Python Verification

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_chromatic_zeros_new.py
# Expected: e46476cb97a0f3680181ba22169cbe3c814284cd9e252ad339031da240356f83

prlimit --as=235000000:235000000 -- python3 -I -B verify_chromatic_zeros_new.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_chromatic_zeros_new.py
```

Expected result:
- Exit code `0`, `8,138` exact integer/rational checks across `216` contiguous phase bins, `0` failures (`~16.3s`, peak RSS `14,624 KiB`).

## 3. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
