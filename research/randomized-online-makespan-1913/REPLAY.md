# Reproducibility Guide: `randomized-online-makespan-1913` (v2.0, Lean 4 Verified)

## 1. End-to-End Lean 4 Formalization (`verify/lean4/`)

Requires Lean 4 (`leanprover/lean4:v4.37.0-rc1`) and Lake.

```bash
cd verify/lean4
lake build
lake env lean RandomizedMakespan1913/Audit.lean
```

Expected result:
- `Build completed successfully (6703 jobs)` under `-DwarningAsError=true`, `autoImplicit = false`, with zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
- All 14 audited declarations (`thm_upper_1913`, `alg1913_competitive`, `lem_reduce`, `lem_start_unified`, `lem_capB`, `lem_B_start_extra`, `assertion1_minA_lt_X`, `assertion2_no_joint_min`, `thm_lower_158337`, `lb_yao_ratio_bound`, `cor_asymptotic_bounds`, `Cert.allOuterEntries_valid`, `Cert.allOuterEntries_covers`, `Cert.checkATerminal_ok`) depend exclusively on standard axioms `[propext, Classical.choice, Quot.sound]` (or fewer).

## 2. Exact Zero-Float Python Verification

Requires Python 3.10+ on 64-bit Linux (standard library only; zero external dependencies).

```bash
sha256sum verify_randomized_makespan.py
# Expected: 99cc0e98aaf8649b301cc6544553a39c4282ed2425d15e67971998852cc9c3a5

prlimit --as=235000000:235000000 -- python3 -I -B verify_randomized_makespan.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_randomized_makespan.py
```

## 3. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
