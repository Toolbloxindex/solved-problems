# Lean 4 Verification Report: Disproof of Cranston-West Conjecture 9 (MED Decomposition of Cubic Graphs)

## 1. Executive Summary

This standalone Lean 4 formalization provides a complete, machine-checked, zero-`sorry` proof disproving **Conjecture 9** of **Daniel W. Cranston** and **Douglas B. West** (*SIAM J. Discrete Math.* 23(2), 2009, 872-881; `arXiv:0806.1348v1`), which asked whether every 2-connected graph with maximum degree 3 admits a MED decomposition (Definition 4: a partition of the edge set into a matching `G_1`, a union of vertex-disjoint even cycles `G_2`, and a collection of pairwise vertex-disjoint 6-vertex double-stars `G_3` whose combined leaf set is independent in the ambient graph `G`).

From first principles over Mathlib's `SimpleGraph` API, the formalization proves:

1. **Faithful MED Definitions & Isomorphism Invariance (`CranstonWestMED/Basic.lean`):** Formalizes `IsCubic`, `Is3Connected`, `HasProper3EdgeColoring`, `InTriangle`, `IsTriangleCovering`, `IsMatchingGraph`, `IsEvenCycleUnion`, `IsIndepDoubleStars`, `IsMEDDecomp`, and `HasMED`, together with degree-sum identities (`degree_triple_sum`, `med_degree_cases`) and graph-isomorphism transport (`isMEDDecomp_transport`, `hasMED_iso_iff`).
2. **Triangle Exclusion Obstruction & Exact Dichotomy (`CranstonWestMED/TriangleExclusion.lean`):** `lemma1_triangle_exclusion` proves that no vertex lying in a triangle of a simple cubic graph can serve as a degree-3 center of any double-star component of `G_3`. `theorem1_triangle_covering_dichotomy` establishes that whenever every edge of a simple cubic graph has at least one endpoint in a triangle (`IsTriangleCovering`), a MED decomposition exists if and only if the graph is 3-edge-colorable (`HasMED G <-> HasProper3EdgeColoring G`).
3. **Partial Truncation, Connectivity, and Off-Center Lifting (`CranstonWestMED/Truncation.lean`):** `prop1_cubic_kappa_eq_lambda` proves vertex 3-connectivity equals edge 3-connectivity for simple cubic graphs of order at least 4. `lemma2_partialTrunc_props` proves that partial truncation `partialTrunc H S` adds `2 * S.card` vertices and preserves simplicity/cubicity, 3-connectivity, and 3-edge-colorability, while making the resulting graph triangle-covering whenever `S` is a vertex cover (and conversely when `H` is triangle-free). `lemma3_off_center_lifting` and `lemma3_partialTrunc_lifting` prove that truncating vertices outside the double-star center set preserves MED decompositions. `lemma4b_disjoint_triangles` proves distinct triangles in 3-connected cubic graphs of order at least 5 are pairwise vertex-disjoint.
4. **Petersen Graph, Minimal `G_22`, Theorem 4, and Theorem 2 (`CranstonWestMED/PetersenAndMinimal.lean`):** Constructs the explicit `Fin 10` Petersen graph `petGraph` (3-connected, cubic, triangle-free, non-3-edge-colorable, edge-transitive, with explicit Figure 1 MED witness `pet_fig1_med`) and the explicit computable `Fin 22` counterexample `G22` isomorphic to `partialTrunc petGraph petMinCover` (`g22_counterexample`: cubic, 3-connected, triangle-covering, `not HasMED G22`). `theorem4_pet_partial_truncations` and `theorem4_pet_counts` classify all `2^10 = 1,024` partial truncations of `petGraph`: exactly `76` (the vertex covers) fail MED and `948` (all non-covers) admit MED. `theorem2_all_even_counterexamples` applies the `+6` full-triangle truncation induction from base orders `22, 24, 26` to produce 3-connected simple cubic triangle-covering counterexamples of EVERY even order `n >= 22`.
5. **Truncated Isaacs Flower Snarks (`CranstonWestMED/IsaacsSnarks.lean`):** Defines the Isaacs flower snark `isaacsSnark k` on `Fin k x Fin 4` for all `k`. `lemma6_isaacs_props` gives self-contained proofs that for every odd `k >= 5`, `isaacsSnark k` is cubic, 3-connected (via edge-cut analysis + Proposition 1), non-3-edge-colorable (via the Klein four-group petal parity/toggling invariant), and has exact vertex cover number `2 * k + 1`. `theorem5_truncated_isaacs` and `theorem5_isaacs_min_and_full` deduce 3-connected simple cubic counterexamples of order `4k + 2|S|` for every vertex cover `S`, and in particular orders `8k + 2` and `12k`.
6. **Concrete Non-Vacuity Controls (`CranstonWestMED/NonVacuity.lean`):** Certifies `control_pet_has_med` (Petersen Fig. 1 positive MED witness), `control_trunc_K4` (12-vertex `Tr(K_4)` triangle-covering positive MED control), `control_example10_no_med` (16-vertex Cranston-West Example 10 `G_ex10`: cubic, not 3-connected, `not HasMED`), and the unified top-level theorem `disproof_cranston_west_conjecture9`.

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/audit_axioms.lean` |
| Total Library LOC (7 `.lean` files) | `6,906` LOC (`7,143` LOC including `scripts/audit_axioms.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `83.00s` (`1,282` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/audit_axioms.lean`) | `2.39s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `85.39s` |
| Kernel Axioms (`#print axioms`, 93 declarations) | Strictly a subset of `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `set_option`) | `0` non-comment code hits across all 7 library files (`0` non-comment/non-`#print axioms` hits in audit script) |
| Em-Dash Scan (`U+2014`) & Internal Path Scan | `0` hits across all `.lean` and `.md` files |

---

## 2. Reproducing the Verification

From the project root directory (with `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 lake build CranstonWestMED --offline
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

Note: `lakefile.toml` sets `moreLeanArgs = ["-DwarningAsError=true"]` on the `CranstonWestMED` library target. If reproducing against a freshly fetched Mathlib cache instead of a local package directory, remove the `packagesDir` line in `lakefile.toml` and drop `--offline`.

---

## 3. Module Inventory & LOC

| File | LOC | Mathematical Role |
|---|---:|---|
| `CranstonWestMED/Basic.lean` | 530 | Faithful Definition 4 (`IsCubic`, `Is3Connected`, `HasProper3EdgeColoring`, `InTriangle`, `IsTriangleCovering`, `IsMatchingGraph`, `IsEvenCycleUnion`, `IsIndepDoubleStars`, `IsMEDDecomp`, `HasMED`), degree-sum identities, and isomorphism invariance (`isMEDDecomp_transport`, `hasMED_iso_iff`). |
| `CranstonWestMED/TriangleExclusion.lean` | 595 | Even-cycle 2-edge-coloring (`isEvenCycleUnion_two_coloring`), Lemma 1 (`lemma1_triangle_exclusion`), 3-edge-coloring to MED construction (`hasMED_of_hasProper3EdgeColoring`), and Theorem 1 (`theorem1_triangle_covering_dichotomy`). |
| `CranstonWestMED/Truncation.lean` | 2,552 | Edge cuts, Proposition 1 (`prop1_cubic_kappa_eq_lambda`), single-vertex and partial truncation (`singleTrunc`, `partialTrunc`, `partialTruncInsertIso`), Lemma 2 (`lemma2_partialTrunc_props`), Lemma 3 (`lemma3_off_center_lifting`, `lemma3_partialTrunc_lifting`), and Lemma 4(b) (`lemma4b_disjoint_triangles`). |
| `CranstonWestMED/PetersenAndMinimal.lean` | 1,401 | Explicit `Fin 10` Petersen graph (`pet_props`, `pet_edge_transitive`, `pet_fig1_med`), explicit computable `Fin 22` counterexample `G22` (`g22_counterexample`), Theorem 4 (`theorem4_pet_partial_truncations`, `theorem4_pet_counts`), and Theorem 2 (`theorem2_all_even_counterexamples` for every even `n >= 22`). |
| `CranstonWestMED/IsaacsSnarks.lean` | 1,400 | Isaacs flower snarks `isaacsSnark k` on `Fin k x Fin 4`, Lemma 6 (`lemma6_isaacs_props`: cubic, 3-connected, non-3-edge-colorable, `vertexCoverNum = 2k + 1` for odd `k >= 5`), and Theorem 5 (`theorem5_truncated_isaacs`, `theorem5_isaacs_min_and_full`). |
| `CranstonWestMED/NonVacuity.lean` | 422 | Concrete controls (`control_pet_has_med`, `control_trunc_K4`, `control_example10_no_med` on `G_ex10`) and top-level `disproof_cranston_west_conjecture9`. |
| `CranstonWestMED.lean` | 6 | Root library aggregator importing all 6 modules. |
| `scripts/audit_axioms.lean` | 237 | Independent `#print axioms` audit on all 93 exported theorems and lemmas plus verbatim headline signature `example` checks. |
| **Total** | **7,143** | (`6,906` library LOC + `237` audit script LOC) |

---

## 4. Exact Kernel Axiom Audit (`scripts/audit_axioms.lean`)

Running `LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/audit_axioms.lean` exited with code `0`, `0` warnings, in `2.39s`, printing:

```text
'CranstonWestMED.disproof_cranston_west_conjecture9' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.lemma1_triangle_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.hasMED_of_hasProper3EdgeColoring' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.theorem1_triangle_covering_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.prop1_cubic_kappa_eq_lambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.lemma2_partialTrunc_props' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.lemma3_off_center_lifting' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.lemma3_partialTrunc_lifting' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.lemma4b_disjoint_triangles' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.pet_props' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.pet_edge_transitive' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.pet_fig1_med' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.g22_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.theorem4_pet_partial_truncations' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.theorem4_pet_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.theorem2_all_even_counterexamples' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.lemma6_isaacs_props' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.theorem5_truncated_isaacs' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.theorem5_isaacs_min_and_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.control_pet_has_med' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.control_trunc_K4' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.control_example10_no_med' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.degree_congr_fintype' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.isCubic_iff_dec' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.isMEDDecomp_iff_dec' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.hasMED_of_isMEDDecomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.neighborFinset_sup' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.degree_sup_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.degree_triple_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.ncard_neighborSet_eq_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.isCycles_iff_degree_zero_or_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.med_degree_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.bot_connectedComponent_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.isEvenCycleUnion_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.isIndepDoubleStars_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.iso_degree_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.isCubic_iso_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.is3Connected_of_iso' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.is3Connected_iso_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.hasProper3EdgeColoring_of_iso' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.hasProper3EdgeColoring_iso_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.inTriangle_iso_iff' depends on axioms: [propext, Quot.sound]
'CranstonWestMED.isTriangleCovering_iso_iff' depends on axioms: [propext, Quot.sound]
'CranstonWestMED.transportGraph_le' depends on axioms: [propext, Quot.sound]
'CranstonWestMED.transportGraph_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.transportGraph_sup' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.connectedComponent_supp_transport' depends on axioms: [propext, Quot.sound]
'CranstonWestMED.isMEDDecomp_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.hasMED_of_iso' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.hasMED_iso_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.cycle_supp_ncard_eq_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.cycle_getElem_support_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.cycle_edge_getElem' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.cycle_adj_support_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.cycle_even_two_color_proper' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.isEvenCycleUnion_two_coloring' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.mem_edgeCut_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.mk_mem_edgeCut' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.edgeCut_compl' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.isEdgeConnected_three_iff_edgeCut' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.cubic_edgeCut_ge_three_of_card_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.cubicNbrEquiv_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.cubicNbrEquiv_bijective_of_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.singleTruncWith_isCubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.singleTruncWith_is3Connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.singleTruncWith_hasProper3EdgeColoring_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.card_truncVert' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.slotMatches_mkTruncIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.slotMatches_mkTruncOut' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.truncVert_eq_mkTruncOut' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.truncVert_eq_mkTruncIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.truncType_insert_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.partialTruncInsertIso_inl_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.partialTruncInsertIso_inr_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.partialTrunc_isCubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.petAdj_symm' depends on axioms: [propext]
'CranstonWestMED.petAdj_irrefl' depends on axioms: [propext]
'CranstonWestMED.pet_isCubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.pet_cliqueFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.pet_is3Connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.pet_not_3ec' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.petMinCover_isVertexCover' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.isaacs_isCubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.isaacs_is3Connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.isaacs_not_3ec' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.isaacsMinCover_props' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.isaacs_vertexCoverNum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.K4_isCubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.K4_is3Connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.K4_hasProper3EdgeColoring' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.G_ex10_isCubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.G_ex10_not_is3Connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'CranstonWestMED.G_ex10_not_hasMED' depends on axioms: [propext, Classical.choice, Quot.sound]
```
