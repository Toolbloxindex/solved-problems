# Verification Report: `ChristandlPPT2` (v3.0)

## Environment and Build Configuration

- **Paper:** `christandl-ppt2-d4-clifford` v3.0 (`10.5281/zenodo.25098858`; concept `10.5281/zenodo.25076156`)
- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib pin:** `0df444a360eaa60ab8c11dca51a86af692955474`
- **Compiler flags:** `-DwarningAsError=true`, `autoImplicit = false`, `relaxedAutoImplicit = false`
- **Build mode:** Offline pure-kernel verification (`--offline`, `LEAN_NUM_THREADS=2`)

## File Inventory and LOC Breakdown

| File | LOC | Contents |
| --- | ---: | --- |
| `ChristandlPPT2.lean` | 8 | Root module importing all 8 submodules |
| `ChristandlPPT2/Basic.lean` | 1993 | Matrix ops, Choi/PPT/EB/Sep, PSD functional calculus, range compression, nuclear/CCNR/CMC norms |
| `ChristandlPPT2/CliffordSp2.lean` | 985 | Canonical `Cl_5` gammas, `sp(2)` generators, symplectic involution `tau`, exact `6+10` Choi composition |
| `ChristandlPPT2/Lemma1_CliffordBall.lean` | 718 | Lemma 1 (`lemma1_clifford_ball`), `ppt_SF_le_F0`, `ppt_SG_le_G0` |
| `ChristandlPPT2/Lemma2_OperatorBall.lean` | 1894 | Kadison-Schwarz, Caratheodory compactness + Hahn-Banach duality, Lemma 2, Gell-Mann completeness, Werner sharpness & Clifford separation |
| `ChristandlPPT2/TheoremsABC.lean` | 1899 | Theorems A, B, `GL_15(R)` Corollary, rank-1-output blind spot (`prop_blindspot_*`), Theorem C |
| `ChristandlPPT2/TheoremsDEFG.lean` | 2277 | Theorem D, Corollary 1.7 (qubit-wire `PPT^2` + `d=4` bound), Theorem E (`A+` and `A'`), Theorem F (Cartan deflation + `Horodecki_Pbit_R8^2`), Theorem G (Breuer-Hall CP/PPT & witness no-go) |
| `ChristandlPPT2/TheoremH_WitnessData.lean` | 346 | Exact Gaussian-integer data (`C_int`, Cholesky factors, `adj(F0)`, `det(F0)`, CCNR/CMC integer factors) |
| `ChristandlPPT2/TheoremH.lean` | 1640 | Theorem H(1) + sharpness, strict `l1`-diagonal dominance + integer Cholesky, pure-kernel `C_int` certificates (Theorem H(2)), Example `ex:bt22` |
| `scripts/audit_axioms.lean` | 171 | Verbatim `#check` and `#print axioms` audit for all 53 main declarations |
| **Total** | **11931** | **100% pure-kernel, 0 `sorry`, 0 warnings** |

## Clean From-Scratch Rebuild

Command:
```bash
rm -rf .lake/build && /usr/bin/time -p env LEAN_NUM_THREADS=2 nice -n 10 lake build ChristandlPPT2 --offline
```

Result:
- **Status:** `Build completed successfully (2657 jobs).` (exit code `0`, `0` errors, `0` warnings)
- **Wall-clock time (`real`):** `117.10s` (`user 340.57s`, `sys 12.21s`)

## Axiom Audit

Command:
```bash
LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

Result:
- **Status:** Exit code `0`, `0` errors, `0` warnings (`18s`)
- **Audited declarations:** 53 main theorems, corollaries, propositions, and lemmas
- **Axioms used across every single declaration:** `[propext, Classical.choice, Quot.sound]` ONLY
- **Forbidden trust axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, custom axioms):** `0`

## Hygiene Scan

Scanned all `.lean` files (`ChristandlPPT2.lean`, `ChristandlPPT2/*.lean`, `scripts/audit_axioms.lean`), `STATEMENT_CHECK.md`, and `VERIFICATION.md`:

- `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern`, `partial def`, `set_option`: **0 violations**
- Unicode em dashes (`U+2014`): **0 violations**
- Internal path leaks: **0 violations**
- `STATEMENT_CHECK.md` line count: strictly `<= 60` lines
