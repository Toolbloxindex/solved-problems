# Lean 4 Verification Report: Quantitative Resolution of Crawford-Kahrl et al. Conjecture 4.15

## 1. Executive Summary

This standalone Lean 4 formalization provides a complete, machine-checked, zero-`sorry` proof resolving **Conjecture 4.15** of **Peter Crawford-Kahrl, Robert R. Nerem, Bree Cummins, and Tomas Gedeon**, *"Genetic networks encode secrets of their past"*, *Journal of Theoretical Biology* **541** (2022), 111092 (`doi:10.1016/j.jtbi.2022.111092`, `arXiv:2107.12352v1`, Section 4.4, Eq. (8), p. 9), across all 8 graph models (labeled and unlabeled, undirected and directed, loopless and looped) and every finite label alphabet of size `q ≥ 2`, together with exact counterexamples to variable-`p_G` monotonicity.

From first principles over finite edge-labeled graphs (`Slot m n → Option (Fin q)`), the formalization proves:

1. **Exact Definitions, `S_n`-Invariance & Corollary 4.12 (`CrawfordKahrlGedeon/Basic.lean`):** Formalizes all four base models (`GraphModel`: `undirLoopless`, `undirLooped`, `dirLoopless`, `dirLooped`), `Slot m n`, `LGraph m n q`, vertex duplication `dupVertex`, pairwise distinguishability `Distinguishable`, `distGraph`, `Dnum := (distGraph G).cliqueNum`, empirical edge distribution `empDist`, random relabeling probability `relabelProb`, `expectedD`, distinguishability deviation `distDev`, `inUn`, `inUnPt`, `MulAction (Equiv.Perm (Fin n)) (LGraph m n q)`, isomorphism invariance, and **CKNCG Corollary 4.12** (`cor4_12_dupVertex_Dnum_le`: `Dnum (dupVertex G d) ≤ Dnum G`).
2. **Pairwise Edge-Disjointness & Vertex-Deletion Alteration (`CrawfordKahrlGedeon/DisjointnessAndAlteration.lean`):** Proves **Lemma 2** (`lemma2_common_nb_and_disjoint`: common non-loop out-neighbor preservation and `2|C|` pairwise edge-disjoint witness slots across all 4 models), **Lemma 3** (`lemma3_alteration_inequality`: `Dnum H ≥ |V_H| - |F(H)|`), exact per-pair collision bound (`pair_indist_prob_le`), and **Proposition 1** (`prop1_deterministic_typical`, `prop1_inUnPt`).
3. **Finite Hoeffding Concentration & Sharp `n ≥ 74` Threshold (`CrawfordKahrlGedeon/Concentration.lean`):** Proves self-contained finite-sum Bernoulli-MGF Hoeffding bounds (`bernoulli_mgf_le`, `hoeffding_bin_upper/lower/two_sided`), **Lemma 1** (`lemma1_edge_increment`: `0 ≤ Δ_d(G)/M ≤ 2/(n-1)`), **Lemma 4** (`lemma4_hoeffding_concentration`: explicit tail `B_lab(n, q)`), **Lemma 5** (`lemma5_uniform_collision_bound`: `γ(D_d(G)) ≤ 29/49 < 3/5` for `n ≥ 49`), **Lemma 6** (`lemma6_sharp_threshold`: `((n+1).choose 2) * (3/5)^c0 < 1` for all `n ≥ 74, q ≥ 2`), and `labeled_quantitative_bound`.
4. **Counterexamples to Variable-`p_G` Monotonicity & Unbounded Collapse (`CrawfordKahrlGedeon/Counterexamples.lean`):** Proves **Theorem 1(a)** (`theorem1a_minimal_witnesses`: 4-vertex paw `215/128 → 209/125` in `.undirLoopless` and `.dirLoopless`, 3-vertex looped `7/4 → 1093/625` in `.undirLooped`), **Theorem 1(b)** (`theorem1b_balanced_witness`: balanced `K_6 ⊔ K_{1,45} ⊔ 30 K_2` with `p_G = (1/2, 1/2) → (2/3, 1/3)` and `84115/16384 ≤ expectedD G`, `expectedD (D_h(G)) ≤ 2636516/531441` via algebraic `K_6` partition-lattice Möbius inversion), and **Theorem 1(c)** (`theorem1c_bipartite_collapse`, `theorem1c_bipartite_limits`: `K_{2^r, r} ⊔ K_{1, r 2^r}` yielding additive drop `→ -∞` and multiplicative ratio `→ 0`).
5. **Burnside Transfer, Asymmetry Bound & All-8-Models Resolution (`CrawfordKahrlGedeon/BurnsideAsymmetry.lean`):** Proves **Lemma 7** (`lemma7_burnside_transfer` via `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`), **Lemma 8** (`lemma8_orbit_deficit`: `M - c(π) ≥ s(n-2)/4` across all 4 models), **Proposition 2** (`prop2_asymmetry_bound`: explicit asymmetry tail `R_aut(n, q)` for `n ≥ 16`), **Theorem 2** (`theorem2_quantitative_conjecture415`: quantitative exponential error bounds and `Filter.Tendsto` to `1` across all 4 labeled and all 4 unlabeled models), and **Corollary 1** (`cor1_pointwise_deviation_decrease`: `distDev (dupVertex G d) < distDev G` for all `d`).
6. **Non-Vacuity Controls & Combined Theorem (`CrawfordKahrlGedeon/NonVacuity.lean`):** Instantiates CKNCG Fig. 1 (`control1_fig1_ckncg`), exact small-order censuses `0/3` (`n = 2`) and `12/27` (`n = 3`) (`control2_small_order_censuses`), the sharp `n = 74, q = 2` boundary (`control3_sharp_threshold_74`), the explicit `r = 6` bipartite collapse witness (`control4_bipartite_r6_witness`), and the combined theorem `crawford_kahrl_gedeon_conjecture_4_15`.

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/audit_axioms.lean` |
| Total Library LOC (7 `.lean` files) | `10,160` LOC (`10,392` LOC including `scripts/audit_axioms.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `95.37s` (`2,244` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/audit_axioms.lean`) | `2.80s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `98.18s` |
| Kernel Axioms (`#print axioms`, 44 declarations) | Strictly `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern`, `partial def`, `set_option`) | `0` hits across all 7 library files (`0` non-comment/non-`#print axioms` hits in audit script) |
| Em-Dash (`U+2014`) & Internal-Path Scan | `0` hits across all `.lean` and `.md` files |

---

## 2. Reproducing the Verification

From the project root directory (with `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 nice -n 10 lake build CrawfordKahrlGedeon --offline
LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

Note: `lakefile.toml` sets `moreLeanArgs = ["-DwarningAsError=true"]` on the `CrawfordKahrlGedeon` library target. If reproducing against a freshly fetched Mathlib cache instead of a local package directory, remove the `packagesDir` line in `lakefile.toml` and drop `--offline`.

---

## 3. Module Inventory & LOC

| File | LOC | Build Time | Mathematical Role |
|---|---:|---:|---|
| `CrawfordKahrlGedeon/Basic.lean` | 889 | 3.8s | Unified 4-model `GraphModel`, `Slot`, `LGraph`, `dupVertex`, `Distinguishable`, `Dnum`, `empDist`, `relabelProb`, `expectedD`, `distDev`, `inUn`, `inUnPt`, `S_n` `MulAction`, `UnlabeledGraph`, and CKNCG Corollary 4.12 (`cor4_12_dupVertex_Dnum_le`). |
| `CrawfordKahrlGedeon/DisjointnessAndAlteration.lean` | 708 | 3.4s | Non-loop out-neighborhoods, collision probability, Lemma 2 (`lemma2_common_nb_and_disjoint`), Lemma 3 (`lemma3_alteration_inequality`), `pair_indist_prob_le`, and Proposition 1 (`prop1_deterministic_typical`, `prop1_inUnPt`). |
| `CrawfordKahrlGedeon/Concentration.lean` | 1,391 | 23s | Self-contained finite Bernoulli-MGF Hoeffding tails (`bernoulli_mgf_le`, `hoeffding_bin_*`), Lemma 1 (`lemma1_edge_increment`), Lemma 4 (`lemma4_hoeffding_concentration`, `B_lab`), Lemma 5 (`lemma5_uniform_collision_bound`), Lemma 6 (`lemma6_sharp_threshold`, `n ≥ 74`), and `labeled_quantitative_bound`. |
| `CrawfordKahrlGedeon/Counterexamples.lean` | 5,300 | 50s | Theorem 1(a) (`theorem1a_minimal_witnesses`: 4-vertex paw & 3-vertex looped), Theorem 1(b) (`theorem1b_balanced_witness`: `K_6 ⊔ K_{1,45} ⊔ 30 K_2` via algebraic `K_6` partition-lattice Möbius inversion), and Theorem 1(c) (`theorem1c_bipartite_collapse`, `theorem1c_bipartite_limits`: `K_{2^r, r} ⊔ K_{1, r 2^r}`). |
| `CrawfordKahrlGedeon/BurnsideAsymmetry.lean` | 1,119 | 14s | Lemma 7 (`lemma7_burnside_transfer`), `card_fixedBy_eq_pow_slotOrbitCount`, Lemma 8 (`lemma8_orbit_deficit`), Proposition 2 (`prop2_asymmetry_bound`, `R_aut`), Theorem 2 (`theorem2_quantitative_conjecture415` across all 8 models), and Corollary 1 (`cor1_pointwise_deviation_decrease`). |
| `CrawfordKahrlGedeon/NonVacuity.lean` | 747 | 10s | Concrete non-vacuity controls (`control1_fig1_ckncg`, `control2_small_order_censuses`, `control3_sharp_threshold_74`, `control4_bipartite_r6_witness`) and combined theorem `crawford_kahrl_gedeon_conjecture_4_15`. |
| `CrawfordKahrlGedeon.lean` | 6 | 1.6s | Root library aggregator importing all 6 submodules. |
| `scripts/audit_axioms.lean` | 232 | 2.80s | Independent `#print axioms` audit on 44 exported declarations plus 17 verbatim headline signature checks and 4 non-vacuity control checks. |
| **Total** | **10,392** | **98.18s** | (`10,160` library LOC + `232` audit script LOC; `95.37s` clean build + `2.80s` audit) |

---

## 4. Exact Kernel Axiom Audit (`scripts/audit_axioms.lean`)

Running `LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean` exited with code `0`, `0` warnings, in `2.80s`, printing:

```text
'CrawfordKahrlGedeon.crawford_kahrl_gedeon_conjecture_4_15' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.cor4_12_dupVertex_Dnum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.theorem1a_minimal_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.theorem1b_balanced_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.theorem1c_bipartite_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.theorem1c_bipartite_limits' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.theorem2_quantitative_conjecture415' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.cor1_pointwise_deviation_decrease' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.control1_fig1_ckncg' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.control2_small_order_censuses' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.control3_sharp_threshold_74' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.control4_bipartite_r6_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.card_LGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.Dnum_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.expectedD_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.inUn_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.inUnPt_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.inUn_of_inUnPt' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.lemma2_common_nb_and_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.lemma3_alteration_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.pair_indist_prob_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.prop1_deterministic_typical' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.prop1_inUnPt' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.bernoulli_mgf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.hoeffding_bin_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.hoeffding_bin_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.hoeffding_bin_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.lemma1_edge_increment' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.lemma4_hoeffding_concentration' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.lemma5_uniform_collision_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.lemma6_sharp_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.inUnPt_of_events' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.labeled_quantitative_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.k6_expectedD_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.k6_expectedD_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.k6_expected_max4_third' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.expected_distinct_rows_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.expectedDA_half_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.expectedDA_third_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.bipCollapseG_expectedDA_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.lemma7_burnside_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.card_fixedBy_eq_pow_slotOrbitCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.lemma8_orbit_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrawfordKahrlGedeon.prop2_asymmetry_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. Hygiene Verification

All static hygiene checks passed with zero violations:

```bash
# Forbidden code tokens across all 7 library .lean files (0 hits)
grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|partial[[:space:]]+def|set_option)\b|@\[extern' \
  CrawfordKahrlGedeon.lean CrawfordKahrlGedeon/

# Em-dash (U+2014) check across all .lean and .md files (0 hits)
python3 -c 'import pathlib; hits=[f for f in list(pathlib.Path(".").rglob("*.lean"))+list(pathlib.Path(".").rglob("*.md")) if ".lake" not in f.parts and "\u2014" in f.read_text()]; print("em_dash_hits:", len(hits))'

# Line count gate on STATEMENT_CHECK.md (< 60 lines)
wc -l STATEMENT_CHECK.md
```
