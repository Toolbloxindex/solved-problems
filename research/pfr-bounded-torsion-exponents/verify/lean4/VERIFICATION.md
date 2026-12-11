# Verification Report: `PFRTorsion`

## Toolchain & Build Configuration

- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib revision:** `0df444a360eaa60ab8c11dca51a86af692955474`
- **Compiler flags:** `-DwarningAsError=true`, `autoImplicit = false`, `relaxedAutoImplicit = false`
- **Build mode:** Offline build against pre-cached Mathlib packages (`LEAN_NUM_THREADS=2 nice -n 10 lake build PFRTorsion --offline`)

## Module Inventory & LOC Breakdown

| File | LOC | Scope |
| --- | ---: | --- |
| `PFRTorsion.lean` | 5 | Root library entrypoint importing all 5 submodules |
| `PFRTorsion/Entropy.lean` | 1514 | Finite-type `Dist`, base-2 Shannon entropy `H`, KL nonnegativity, chain rule, submodularity, data processing |
| `PFRTorsion/Ruzsa.lean` | 1830 | Ruzsa distance, multidistance, fibring identity, Ruzsa submodularity, KVM, hom sum contraction, zero-distance subgroups, entropic BSG, Bukh self-dilate bounds `bukhF` |
| `PFRTorsion/PenaltyAndEnsemble.lean` | 2250 | One/two-sided admissible penalties, compact simplex attainment, Liao KL penalty `tauA`, composition-series subgroup shrinking, covering bridges, `G^N` chain-power ensemble lemma |
| `PFRTorsion/Theorem1Factorization.lean` | 1367 | Theorem 1 prime-factorization proof, prime powers, `2`-groups (`13a - 5`, `2*K^(13a - 4)`, `2*K^(26a - 9)`), matching `Omega(log m)` lower bound on `ZMod (2^(2*h))` |
| `PFRTorsion/Theorem2OddTorsion.lean` | 2672 | Multidistance chain rule, Latin-square `p x p` array, balanced dilate bound, exact `Delta`-cancellation, Theorem 2 (`O(p^2)`), `F_3^n` record (`3*K^33`), Corollary 2.1 unified `O(m^2)` bound |
| **Library subtotal** | **9638** | |
| `scripts/audit_axioms.lean` | 171 | `#print axioms`, verbatim signature checks, concrete non-vacuity witnesses |
| **Total Lean source** | **9809** | |
| `STATEMENT_CHECK.md` | 55 | Verbatim core declarations and manuscript fidelity map |

## Clean From-Scratch Build & Audit Timing

Commands executed after `rm -rf .lake/build`:

```bash
rm -rf .lake/build
/usr/bin/time -p env LEAN_NUM_THREADS=2 nice -n 10 lake build PFRTorsion --offline
LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

Results:
- Clean rebuild status: **PASS** (`exit code 0`, `Build completed successfully (2243 jobs).`, zero warnings)
- Clean rebuild timing: `real 88.26s`, `user 215.54s`, `sys 8.57s`
- Audit script status: **PASS** (`exit code 0`, zero warnings with `-DwarningAsError=true`)

## External Hypothesis Boundary

- **100% unconditional (zero external hypotheses):** `theorem_1_prime_factorization_asym`, `theorem_1_prime_factorization`, `corollary_prime_power`, `corollary_prime_factorization`, `corollary_two_groups`, `corollary_two_group_lower_bound`, `theorem_2_odd_torsion_multi`, `theorem_2_odd_torsion_pfr`, `theorem_2_odd_torsion_covering`, `theorem_2_odd_prime_covering`, and `corollary_f3_world_record`.
- **Explicit hypothesis parameter `hB₂ : ValidDiagBound 2 8` (Liao 2024):** `corollary_two_groups_B2_eight`, `corollary_two_groups_covering_diff`, `corollary_two_groups_covering_add`, and `corollary_unified_all_torsion`.

## Static Hygiene Audit

Scanned all 7 `.lean` files plus `STATEMENT_CHECK.md` and `VERIFICATION.md`:
- `sorry`, `admit`, custom `axiom`: **0**
- `native_decide`, `unsafe`, `implemented_by`, `@[extern`, `partial def`, `set_option`: **0**
- Unicode em dash (U+2014): **0**
- Internal filesystem path prefixes: **0**

## Verbatim `#print axioms` Output

All 40 audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`):

```text
'PFRTorsion.theorem_1_prime_factorization_asym' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.theorem_1_prime_factorization' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.corollary_prime_power' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.corollary_prime_factorization' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.corollary_two_groups' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.corollary_two_groups_B2_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.corollary_two_groups_covering_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.corollary_two_groups_covering_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.corollary_two_group_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.theorem_2_odd_torsion_multi' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.theorem_2_odd_torsion_pfr' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.theorem_2_odd_torsion_covering' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.theorem_2_odd_prime_covering' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.corollary_f3_world_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.corollary_unified_all_torsion' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.DKL_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.H_chain_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.I_cmut_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.H_submodularity' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.ruzsaDist_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.ruzsaDist_fibring_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.ruzsaDist_map_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.ruzsaDist_fibres_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.ruzsa_submodularity' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.kvm_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.hom_sum_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.zero_multiDist_eq_uniform_coset' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.entropic_bsg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.bukh_self_dilate' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.bukhF_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.exists_min_phi' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.tauA_twoSidedAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.tauA_uniformSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.exists_shrunk_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.covering_of_tauA_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.chain_power_ensemble' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.multidistance_chain_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.balanced_dilate_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.Audit.nonvacuity_torsion_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRTorsion.Audit.nonvacuity_f3_covering' depends on axioms: [propext, Classical.choice, Quot.sound]
```
