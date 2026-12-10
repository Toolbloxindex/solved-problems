# Lean 4 Verification Report: Non-Unimodal `EF1_outer` Spectrum on `G_8^+` (Disproof of Chen-Zwicker Conjecture 1)

## 1. Executive Summary

This standalone Lean 4 formalization provides a complete, machine-checked, unconditional proof of **Theorem 1.1** (exact `EF1_outer` existence spectrum `<yes, no, yes, no, YES>` of the 8-vertex, 12-edge connected graph `G_8^+`) and **Corollary 1.2** (disproof of **Conjecture 1** of Jiehua Chen and William S. Zwicker, *Cutsets and EF1 Fair Division of Graphs*, AAMAS 2024, pp. 2192-2194; `arXiv:2402.05884v1`, p. 20).

The counterexample graph `G_8^+` (`G8`) has vertex set `V8 = {a, b, c, u, v, la, lb, lc}` and 12 edges: the hub triangle `{a, b, c} ≅ K_3`, all 6 edges connecting `{u, v}` to `{a, b, c}` (with `u` and `v` nonadjacent), and 3 pendant leaves `la - a`, `lb - b`, `lc - c`. The formalization establishes from first principles:

1. **Theorem 1.1 (`G8_exact_spectrum`, `G8_exact_spectrum_CA`, `G8_exact_spectrum_CM`):** Across all integer agent counts `n >= 1`, `G_8^+` realizes the exact spectrum `<yes, no, yes, no, YES>` under both common additive (`CA`) and common monotone (`CM`) valuations, with optimal per-regime valuation-class strength:
   - `n = 1` (`yes`, `AM`): connected `EF1_outer` exists trivially (`A_0 = V`).
   - `n = 2` (`no`, `CA`): under `w2 = (1, 1, 1, 0, 0, 1, 1, 1)`, no connected allocation (empty bundles permitted) satisfies plain `EF1`, hence none satisfies `EF1_outer`.
   - `n = 3` (`yes`, `CM`): for every common monotone valuation on connected subsets, connected `EF1_outer` exists via the `S_3` arm-sorting reduction and exact 8-branch closed-form construction (Branches A1, A2, A3, B1a, B1b, B2a, B2b, B2c).
   - `n = 4` (`no`, `CA`): under the uniform additive valuation `w4 ≡ 1`, no connected allocation (empty bundles permitted) satisfies plain `EF1`, hence none satisfies `EF1_outer`.
   - `n = 5` (`yes`, `AM`): for every arbitrary monotone 5-agent profile, connected `EF1_outer` exists via the three-phase Meta-Item Replacement Dominance serial dictatorship and unified arm-complement matching dichotomies.
   - `n >= 6` (`yes`, `AM`): for every `n >= 6` and every arbitrary monotone profile, connected `EF1_outer` exists (`n = 6` via self-contained two-phase meta-item dominance; `n = 7` via singleton serial dictatorship plus neighbor attachment; `n >= 8` via direct singletons plus empty shares).
2. **Corollary 1.2 (`chen_zwicker_conjecture1_false`):** There exists a finite connected graph (`G_8^+`) whose existence spectrum fails unimodality (`IsUnimodal`) simultaneously under `CA` and `CM` valuations, and under both `EF1_outer` and plain `EF1`.
3. **Concrete Non-Vacuity Controls:** Machine-checked proofs confirm `|V(G_8^+)| = 8`, `|E(G_8^+)| = 12`, `G_8^+` is connected, `IsConnected` rejects `{u, v}`, `IsOuter` distinguishes non-cut vertices from cut vertices (`a` in `{a, la}` vs `{a, la, u}`), `w4` admits an explicit connected `EF1_outer` allocation at `n = 2`, `w2` admits an explicit connected `EF1_outer` allocation at `n = 3`, and `IsUnimodal` is genuinely inhabited on the complete graph `K_3`.

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/audit_axioms.lean` |
| Library LOC (9 `.lean` files) | `3,877` LOC (`4,031` LOC including `scripts/audit_axioms.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `24.84s` (`1,337` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/audit_axioms.lean`) | `2.18s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `27.02s` |
| Kernel Axioms (`#print axioms`, 31 declarations) | Strictly subsets of `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `set_option`) | `0` hits in library sources (`0` non-`#print axioms` hits in `scripts/audit_axioms.lean`) |
| Em-Dash Scan (`U+2014`) | `0` hits across all `.lean` and `.md` files |

---

## 2. Reproducing the Verification

From the project root directory (with `lean-toolchain` set to `leanprover/lean4:v4.33.1` and `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 lake build ChenZwickerEF1 --offline
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

Note: `lakefile.toml` specifies `moreLeanArgs = ["-DwarningAsError=true"]` on the `ChenZwickerEF1` library target. If reproducing against a freshly downloaded Mathlib cache instead of a local package directory, remove the local `packagesDir` line in `lakefile.toml` and omit `--offline`.

---

## 3. Module Inventory and LOC

| File | LOC | Mathematical Role |
|---|---:|---|
| `ChenZwickerEF1/Defs.lean` | 460 | Core connected fair-division model (`IsConnected`, `IsOuter`, `ConnectedAllocation`, `MonotoneVal`, `ofWeights`, `AMClass`, `CMClass`, `CAClass`, `IsEF1`, `IsEF1Outer`, `YesEF1Outer`, `YesPlainEF1`, `NoPlainEF1`, `IsUnimodal`, `not_isUnimodal_of_oscillation`, baseline/outer certification lemmas, graph isomorphism transport). |
| `ChenZwickerEF1/GraphG8.lean` | 848 | Definition of `V8` and `G8` (`G_8^+`), `card_V8` (`8`), `card_edgeFinset_G8` (`12`), `G8_connected`, hub/leaf/arm API over `Fin 3`, exact algebraic connectivity characterization `isConnected_G8_iff`, `S_3` arm automorphism `armAut`, unified arm-complement matching theorem `exists_arm_matching`, and Hall dichotomies (`hall1_dichotomy`, `hall2_adj_pair`, `hall2_dichotomy`, `hall_n6_dichotomy`). |
| `ChenZwickerEF1/Impossibility.lean` | 234 | Regime `n = 1` (`G8_n1_yes_AM`), regime `n = 2` impossibility under `w2 = (1,1,1,0,0,1,1,1)` (`G8_n2_w2_not_EF1`, `G8_n2_no_CA`), and regime `n = 4` impossibility under uniform `w4 ≡ 1` (`G8_n4_w4_not_EF1`, `G8_n4_no_CA`). |
| `ChenZwickerEF1/N3CM.lean` | 439 | Regime `n = 3` (`G8_n3_yes_CM`): `S_3` arm-sorting reduction plus complete 8-branch closed-form `EF1_outer` construction (Branches A1, A2, A3, B1a, B1b, B2a, B2b, B2c) with explicit outer-vertex witnesses. |
| `ChenZwickerEF1/MetaItemDominance.lean` | 605 | Tie-broken strict lexicographic serial dictatorship (`prefers`, `pickBest`, `pickBest_eq_of_mem`, non-dependent `sdPicked`, `sdPick`, `sdUnpicked`), strong prefix inclusion invariant and Meta-Item Replacement Dominance Lemma (`meta_item_dominance`), canonical tie-breaker `canonicalKey`, and generic attachment constructor/certifier (`sd_attach_allocation`). |
| `ChenZwickerEF1/N5AM.lean` | 679 | Pool definitions (`pool1`, `pool2`, `pool3`), arm-insertion connectivity, and 3-phase constructive proof of `n = 5` for all arbitrary monotone valuations (`G8_n5_yes_AM`, all 5 terminal branches). |
| `ChenZwickerEF1/Tail.lean` | 285 | Tail regime `n >= 6` for all arbitrary monotone valuations: self-contained 2-phase dominance for `n = 6` (`G8_n6_yes_AM`), 1-unpicked neighbor attachment for `n = 7` (`G8_n7_yes_AM`), singleton/empty assignment for `n >= 8` (`G8_nge8_yes_AM`), and combined `G8_tail_yes_AM`. |
| `ChenZwickerEF1/Main.lean` | 319 | Headline theorems (`G8_exact_spectrum`, `G8_exact_spectrum_CA`, `G8_exact_spectrum_CM`, `chen_zwicker_conjecture1_false`) and non-vacuity control theorems (`G8_control_structure`, `G8_n2_uniform_yes`, `G8_n3_w2_explicit_yes`, `K3_unimodal_control`). |
| `ChenZwickerEF1.lean` | 8 | Root library aggregator importing all 8 modules. |
| `scripts/audit_axioms.lean` | 154 | Independent `#print axioms` audit on 31 declarations plus 10 explicit type-signature and concrete non-vacuity `example` checks. |
| **Total** | **4,031** | (`3,877` library LOC + `154` audit script LOC) |

---

## 4. Exact Headline Theorem Signatures (`ChenZwickerEF1/Main.lean`)

```lean
theorem G8_exact_spectrum :
    YesEF1Outer G8 (AMClass G8) 1 ∧
    NoPlainEF1  G8 (CAClass G8) 2 ∧
    YesEF1Outer G8 (CMClass G8) 3 ∧
    NoPlainEF1  G8 (CAClass G8) 4 ∧
    YesEF1Outer G8 (AMClass G8) 5 ∧
    (∀ n, 6 ≤ n → YesEF1Outer G8 (AMClass G8) n)

theorem G8_exact_spectrum_CA :
    YesEF1Outer G8 (CAClass G8) 1 ∧
    NoPlainEF1  G8 (CAClass G8) 2 ∧
    YesEF1Outer G8 (CAClass G8) 3 ∧
    NoPlainEF1  G8 (CAClass G8) 4 ∧
    (∀ n, 5 ≤ n → YesEF1Outer G8 (CAClass G8) n)

theorem G8_exact_spectrum_CM :
    YesEF1Outer G8 (CMClass G8) 1 ∧
    NoPlainEF1  G8 (CMClass G8) 2 ∧
    YesEF1Outer G8 (CMClass G8) 3 ∧
    NoPlainEF1  G8 (CMClass G8) 4 ∧
    (∀ n, 5 ≤ n → YesEF1Outer G8 (CMClass G8) n)

theorem chen_zwicker_conjecture1_false :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      G.Connected ∧
      ¬ IsUnimodal (YesEF1Outer G (CAClass G)) ∧
      ¬ IsUnimodal (YesEF1Outer G (CMClass G)) ∧
      ¬ IsUnimodal (YesPlainEF1 G (CAClass G)) ∧
      ¬ IsUnimodal (YesPlainEF1 G (CMClass G))
```

---

## 5. Exact Kernel Axiom Audit (`scripts/audit_axioms.lean`)

Running `LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/audit_axioms.lean` exited with code `0`, `0` warnings, in `2.18s`, printing:

```text
'ChenZwickerEF1.G8_exact_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.G8_exact_spectrum_CA' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.G8_exact_spectrum_CM' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.chen_zwicker_conjecture1_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.G8_ge5_yes_AM' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.G8_control_structure' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.G8_n2_uniform_yes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.G8_n3_w2_explicit_yes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.K3_unimodal_control' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.card_V8' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.card_edgeFinset_G8' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.G8_connected' depends on axioms: [propext]
'ChenZwickerEF1.isConnected_G8_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.exists_arm_matching' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.hall1_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.hall2_adj_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.hall2_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.hall_n6_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.G8_n1_yes_AM' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.G8_n2_w2_not_EF1' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.G8_n2_no_CA' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.G8_n3_yes_CM' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.G8_n4_w4_not_EF1' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.G8_n4_no_CA' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.meta_item_dominance' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.sd_attach_allocation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.G8_n5_yes_AM' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.G8_n6_yes_AM' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.G8_n7_yes_AM' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.G8_nge8_yes_AM' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenZwickerEF1.G8_tail_yes_AM' depends on axioms: [propext, Classical.choice, Quot.sound]
```
