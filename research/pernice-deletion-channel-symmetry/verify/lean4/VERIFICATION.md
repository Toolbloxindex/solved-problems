# Verification Report: `PerniceBDC` (Lean 4.33.1)

## Summary

- **Target:** Conjecture IV.3 (Section IV.B; 15th numbered theorem-like item) and Definition II.6 of Francisco Pernice, *"On the Symmetries of the Deletion Channel"*, *58th Annual Allerton Conference on Communication, Control, and Computing* (2022), pp. 1-6 (`doi:10.1109/Allerton49937.2022.9929324`, `arXiv:2202.03633v2`).
- **Outcome:** Proved completely for all deletion probabilities `d ∈ (0, 1)` and all blocklengths `n ∈ ℕ`, together with exact `V_4` classification of both Pernice's all-length channel group (`ChannelGroup d`), Polyanskiy's unrestricted all-length group (`UnrestrictedChannelGroup d`), and the independent fixed-blocklength group (`FixedLengthChannelGroup d n`), exact Burnside orbit counts, and the `q`-ary classification (`n = 2` enlargement `q! * 2^(C(q, 2))` vs `n ≥ 3` collapse to `2 * q!`).
- **Toolchain:** `leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- **Compiler Flags:** `-DwarningAsError=true`, `autoImplicit = false`, `relaxedAutoImplicit = false`.
- **Clean Rebuild Timing:** `real 26.54s` (`user 42.37s`, `sys 6.14s`), `Build completed successfully (3012 jobs)`, `0` warnings, `0` errors.
- **Total Lean 4 LOC:** `3,915` lines (`3,791` library lines across `PerniceBDC.lean` + 5 submodules, plus `124` lines in `scripts/audit_axioms.lean`).

## File Inventory

| File | LOC | Contents |
|---|---|---|
| `PerniceBDC.lean` | 5 | Library root importing all 5 submodules |
| `PerniceBDC/Basic.lean` | 660 | Bernoulli(`d`) deletion masks `deleteBy`/`dcProb`, `subseqCount`, normalization, support iff `List.Sublist`, channel groups, canonical symmetries |
| `PerniceBDC/Reconstruction.lean` | 332 | Set-level 1-deletion neighborhood `del1Set`, constant-word lemma, Theorem 1 (`del1Set_injective`) for all `n ≥ 3` and arbitrary alphabet `α` |
| `PerniceBDC/SubwordPoset.lean` | 1,119 | Length preservation, appending separation lemma, upper-set characterization, exact binomial upper-set cardinality, Theorem 2 (`IsTruncSublistAut` and `IsSublistAut` classifications) |
| `PerniceBDC/MainTheorem.lean` | 1,471 | Support-to-poset bridges (Theorem 3), BDC all-length and fixed-length `V_4` classifications, `pernice_conjecture_IV_3`, sharpness, Burnside orbit count (Theorem 4), `q`-ary `n = 2` vs `n ≥ 3` phase transition (Theorem 5) |
| `PerniceBDC/NonVacuity.lean` | 204 | Five concrete non-vacuity and sharpness controls (`dcProb (1/2)`, boundary `d = 0, 1`, `n = 2` collision, `(q = 3, n = 2)` order `48 > 12`, concrete orbits and Burnside counts) |
| `scripts/audit_axioms.lean` | 124 | Standalone axiom and verbatim signature audit (47 `#print axioms` checks + 6 verbatim `example` signature checks) |

## Reproducible Verification Commands

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 nice -n 10 lake build PerniceBDC
LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

## Hygiene Audit

- `sorry`: `0` occurrences
- `admit`: `0` occurrences
- Custom `axiom`: `0` occurrences
- `native_decide`: `0` occurrences
- `unsafe`: `0` occurrences
- `implemented_by`: `0` occurrences
- `@[extern`: `0` occurrences
- `partial def`: `0` occurrences
- `set_option`: `0` occurrences
- Unicode em dash (`U+2014`): `0` occurrences

## Axiom Audit Output (`scripts/audit_axioms.lean`, exit 0, 0 warnings)

All 47 audited declarations depend strictly on standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]` (with `mem_del1Set_iff_eraseIdx` depending only on `[propext, Quot.sound]`):

- `PerniceBDC.pernice_conjecture_IV_3`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.pernice_orbit_card_four_of_ge_three`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.pernice_orbit_card_small`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.bdc_orbit_count_burnside`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.bdc_channelGroup_eq_V4`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.bdc_unrestrictedChannelGroup_eq_V4`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.bdc_channelGroup_card`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.bdc_witness_unique_and_involution`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.bdc_fixedLengthChannelGroup_eq_V4`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.bdc_fixedLength_card_zero`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.bdc_fixedLength_card_one`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.bdc_fixedLength_card_ge_two`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.fixedLengthChannelGroup_eq_fixedLengthLe`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.qary_channelGroup_iff`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.qary_unrestrictedChannelGroup_iff`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.qary_channelGroup_eq_unrestricted`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.qary_witness_unique`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.qary_channelGroup_card`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.qary_fixedLengthChannelGroup_iff_ge_three`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.qary_fixedLengthChannelGroup_card_ge_three`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.qary_fixedLengthChannelGroup_card_two`: `[propext, Classical.choice, Quot.sound]`
- `PerniceBDC.control1_dcProb_concrete` through `PerniceBDC.control5_concrete_orbits_and_burnside`: `[propext, Classical.choice, Quot.sound]`
- All 21 audited supporting lemmas across `Basic`, `Reconstruction`, `SubwordPoset`, and `MainTheorem`: `[propext, Classical.choice, Quot.sound]` (or `[propext, Quot.sound]`).
