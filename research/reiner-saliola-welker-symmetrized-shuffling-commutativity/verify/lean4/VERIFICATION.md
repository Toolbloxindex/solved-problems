# Verification Report: `RSWShuffling` (Lean 4.33.1)

## 1. Environment and Build Configuration

- **Lean toolchain:** `leanprover/lean4:v4.33.1` (`lean-toolchain`)
- **Mathlib commit:** `0df444a360eaa60ab8c11dca51a86af692955474` (`lakefile.toml`)
- **Compiler flags:** `-DwarningAsError=true`, `autoImplicit = false`, `relaxedAutoImplicit = false`
- **Build command (clean rebuild from scratch):**
  ```bash
  rm -rf .lake/build
  LEAN_NUM_THREADS=2 nice -n 10 lake build RSWShuffling --offline
  ```
- **Axiom audit command:**
  ```bash
  LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
  ```

## 2. Clean Rebuild Result

- **Status:** Passed (`Build completed successfully (3209 jobs).`, exit code `0`)
- **Measured clean wall time (`LEAN_NUM_THREADS=2 nice -n 10`):** `948.84 s` (`15m 49s` wall; `4900.94 s` user; `87.46 s` sys)
- **Compiler diagnostics:** `0` errors, `0` warnings
- **Proof hygiene:** `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`, `0` `unsafe`, `0` `implemented_by`, `0` `@[extern]`, `0` `partial def`

## 3. Module Inventory and LOC Breakdown

| File | LOC | Role |
| :--- | ---: | :--- |
| `RSWShuffling/Basic.lean` | 1,334 | Core definitions (`noninv`, `nu`, partition classes, `K_elem`, eigenvalue lifting) |
| `RSWShuffling/ForwardCommute.lean` | 2,915 | Commutativity of all hook pairs and all matching pairs |
| `RSWShuffling/PairSpaces.lean` | 1,069 | Ordered-pair representations `V^+`, `V^-`, `rhoOrd`, projectors `projU`, `projW` |
| `RSWShuffling/HookSpectrum.lean` | 3,846 | Exact spectrum of hook shuffles on `U` and `W` |
| `RSWShuffling/PolyLegendre.lean` | 1,588 | Polynomial/Legendre root-separation engine |
| `RSWShuffling/HookNoncomm.lean` | 3,671 | Noncommutativity of hook vs. non-hook partitions |
| `RSWShuffling/ContrastGrid.lean` | 2,749 | Four-edge contrast grid on `U` |
| `RSWShuffling/MixedContrast.lean` | 3,887 | Contrast evaluations for mixed partitions |
| `RSWShuffling/MixedNoncomm.lean` | 3,690 | Noncommutativity of mixed vs. matching and distinct top-part pairs |
| `RSWShuffling/BernsteinOverlap.lean` | 5,167 | Bernstein-basis overlap bounds for equal top parts |
| `RSWShuffling/SameTopNoncomm.lean` | 4,090 | Equal-top-part noncommutativity and **Theorem 1** (`theorem_1_commutativity_classification`) |
| `RSWShuffling/ExteriorGap.lean` | 2,311 | Exterior powers `Lambda^r V_0`, `projAlt`, `2 x 2` Gram-weight lifting, gap monomials |
| `RSWShuffling/SharedPlacement.lean` | 2,042 | Shared-placement counting formulas for `K_elem` columns |
| `RSWShuffling/TriplePairSector.lean` | 3,786 | Alternating-pair sector for `(3, 2^k, 1^m)` |
| `RSWShuffling/TripleGram.lean` | 3,696 | `Lambda^3 V_0` Gram-weight matrices for `(3, 2^k, 1^m)` |
| `RSWShuffling/TripleIrrational.lean` | 5,344 | All `(3, 2^k, 1^m)` cases and **Theorem 2** (`theorem_2_triple_irrational`) |
| `RSWShuffling/FourAltDisc.lean` | 2,646 | Alternating-pair discriminant `D(n, k)`, pure-kernel range checks, and **Theorem 3** (`theorem_3_four_irrational`) |
| `RSWShuffling/FourIrrational.lean` | 2,870 | Symmetric-pair discriminant `F(n, k)`, divisor criterion, `O(N (1 + log N)^15)` bound, and **Theorem 4** (`theorem_4_four_density_one`) |
| `RSWShuffling/NonVacuity.lean` | 199 | Concrete small-`n` non-vacuity witnesses (`n = 4, 5, 6, 7, 13, 18`) |
| `RSWShuffling.lean` | 19 | Library root importing all 19 modules |
| `scripts/audit_axioms.lean` | 13 | Axiom audit driver (`#print axioms`) |
| **Total** | **56,932** | **21 Lean files (`56,919` library LOC + `13` audit LOC)** |

## 4. Verbatim `#print axioms` Output

Executed via `LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean` (exit code `0`):

```text
'RSWShuffling.theorem_1_commutativity_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'RSWShuffling.theorem_2_triple_irrational' depends on axioms: [propext, Classical.choice, Quot.sound]
'RSWShuffling.theorem_3_four_irrational' depends on axioms: [propext, Classical.choice, Quot.sound]
'RSWShuffling.theorem_4_four_density_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RSWShuffling.nonvacuity_comm_hooks_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RSWShuffling.nonvacuity_comm_matchings_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RSWShuffling.nonvacuity_noncomm_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RSWShuffling.nonvacuity_triple_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'RSWShuffling.nonvacuity_four_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'RSWShuffling.nonvacuity_four_density' depends on axioms: [propext, Classical.choice, Quot.sound]
```
