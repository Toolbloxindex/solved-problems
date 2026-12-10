import CranstonWestMED

/-!
# Independent Audit Script: Disproof of Cranston-West Conjecture 9

Verifies exact theorem signatures, concrete non-vacuity controls, and Lean 4 kernel axiom
dependencies across every exported theorem and lemma in all 6 library submodules of
`CranstonWestMED`. Every checked declaration must depend strictly on a subset of
`[propext, Classical.choice, Quot.sound]`, with zero `sorryAx` and zero `Lean.ofReduceBool`.
-/

namespace CranstonWestMED.Audit

open SimpleGraph

-- ============================================================================
-- 1. Headline Theorems & Concrete Non-Vacuity Controls
-- ============================================================================

#print axioms CranstonWestMED.disproof_cranston_west_conjecture9
#print axioms CranstonWestMED.lemma1_triangle_exclusion
#print axioms CranstonWestMED.hasMED_of_hasProper3EdgeColoring
#print axioms CranstonWestMED.theorem1_triangle_covering_dichotomy
#print axioms CranstonWestMED.prop1_cubic_kappa_eq_lambda
#print axioms CranstonWestMED.lemma2_partialTrunc_props
#print axioms CranstonWestMED.lemma3_off_center_lifting
#print axioms CranstonWestMED.lemma3_partialTrunc_lifting
#print axioms CranstonWestMED.lemma4b_disjoint_triangles
#print axioms CranstonWestMED.pet_props
#print axioms CranstonWestMED.pet_edge_transitive
#print axioms CranstonWestMED.pet_fig1_med
#print axioms CranstonWestMED.g22_counterexample
#print axioms CranstonWestMED.theorem4_pet_partial_truncations
#print axioms CranstonWestMED.theorem4_pet_counts
#print axioms CranstonWestMED.theorem2_all_even_counterexamples
#print axioms CranstonWestMED.lemma6_isaacs_props
#print axioms CranstonWestMED.theorem5_truncated_isaacs
#print axioms CranstonWestMED.theorem5_isaacs_min_and_full
#print axioms CranstonWestMED.control_pet_has_med
#print axioms CranstonWestMED.control_trunc_K4
#print axioms CranstonWestMED.control_example10_no_med

-- ============================================================================
-- 2. All Remaining Exported Lemmas Across Every Library Module
-- ============================================================================

-- Basic
#print axioms CranstonWestMED.degree_congr_fintype
#print axioms CranstonWestMED.isCubic_iff_dec
#print axioms CranstonWestMED.isMEDDecomp_iff_dec
#print axioms CranstonWestMED.hasMED_of_isMEDDecomp
#print axioms CranstonWestMED.neighborFinset_sup
#print axioms CranstonWestMED.degree_sup_of_disjoint
#print axioms CranstonWestMED.degree_triple_sum
#print axioms CranstonWestMED.ncard_neighborSet_eq_degree
#print axioms CranstonWestMED.isCycles_iff_degree_zero_or_two
#print axioms CranstonWestMED.med_degree_cases
#print axioms CranstonWestMED.bot_connectedComponent_supp
#print axioms CranstonWestMED.isEvenCycleUnion_bot
#print axioms CranstonWestMED.isIndepDoubleStars_bot
#print axioms CranstonWestMED.iso_degree_eq
#print axioms CranstonWestMED.isCubic_iso_iff
#print axioms CranstonWestMED.is3Connected_of_iso
#print axioms CranstonWestMED.is3Connected_iso_iff
#print axioms CranstonWestMED.hasProper3EdgeColoring_of_iso
#print axioms CranstonWestMED.hasProper3EdgeColoring_iso_iff
#print axioms CranstonWestMED.inTriangle_iso_iff
#print axioms CranstonWestMED.isTriangleCovering_iso_iff
#print axioms CranstonWestMED.transportGraph_le
#print axioms CranstonWestMED.transportGraph_disjoint
#print axioms CranstonWestMED.transportGraph_sup
#print axioms CranstonWestMED.connectedComponent_supp_transport
#print axioms CranstonWestMED.isMEDDecomp_transport
#print axioms CranstonWestMED.hasMED_of_iso
#print axioms CranstonWestMED.hasMED_iso_iff

-- TriangleExclusion
#print axioms CranstonWestMED.cycle_supp_ncard_eq_length
#print axioms CranstonWestMED.cycle_getElem_support_eq_iff
#print axioms CranstonWestMED.cycle_edge_getElem
#print axioms CranstonWestMED.cycle_adj_support_succ
#print axioms CranstonWestMED.cycle_even_two_color_proper
#print axioms CranstonWestMED.isEvenCycleUnion_two_coloring

-- Truncation
#print axioms CranstonWestMED.mem_edgeCut_iff
#print axioms CranstonWestMED.mk_mem_edgeCut
#print axioms CranstonWestMED.edgeCut_compl
#print axioms CranstonWestMED.isEdgeConnected_three_iff_edgeCut
#print axioms CranstonWestMED.cubic_edgeCut_ge_three_of_card_le_two
#print axioms CranstonWestMED.cubicNbrEquiv_bijective
#print axioms CranstonWestMED.cubicNbrEquiv_bijective_of_exists
#print axioms CranstonWestMED.singleTruncWith_isCubic
#print axioms CranstonWestMED.singleTruncWith_is3Connected
#print axioms CranstonWestMED.singleTruncWith_hasProper3EdgeColoring_iff
#print axioms CranstonWestMED.card_truncVert
#print axioms CranstonWestMED.slotMatches_mkTruncIn
#print axioms CranstonWestMED.slotMatches_mkTruncOut
#print axioms CranstonWestMED.truncVert_eq_mkTruncOut
#print axioms CranstonWestMED.truncVert_eq_mkTruncIn
#print axioms CranstonWestMED.truncType_insert_ne
#print axioms CranstonWestMED.partialTruncInsertIso_inl_fst
#print axioms CranstonWestMED.partialTruncInsertIso_inr_fst
#print axioms CranstonWestMED.partialTrunc_isCubic

-- PetersenAndMinimal
#print axioms CranstonWestMED.petAdj_symm
#print axioms CranstonWestMED.petAdj_irrefl
#print axioms CranstonWestMED.pet_isCubic
#print axioms CranstonWestMED.pet_cliqueFree
#print axioms CranstonWestMED.pet_is3Connected
#print axioms CranstonWestMED.pet_not_3ec
#print axioms CranstonWestMED.petMinCover_isVertexCover

-- IsaacsSnarks
#print axioms CranstonWestMED.isaacs_isCubic
#print axioms CranstonWestMED.isaacs_is3Connected
#print axioms CranstonWestMED.isaacs_not_3ec
#print axioms CranstonWestMED.isaacsMinCover_props
#print axioms CranstonWestMED.isaacs_vertexCoverNum

-- NonVacuity
#print axioms CranstonWestMED.K4_isCubic
#print axioms CranstonWestMED.K4_is3Connected
#print axioms CranstonWestMED.K4_hasProper3EdgeColoring
#print axioms CranstonWestMED.G_ex10_isCubic
#print axioms CranstonWestMED.G_ex10_not_is3Connected
#print axioms CranstonWestMED.G_ex10_not_hasMED

-- ============================================================================
-- 3. Explicit Headline Signature Checks
-- ============================================================================

/-- Exact signature check: Lemma 1 (Triangle Exclusion). -/
example {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G)
    {G₁ G₂ G₃ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₃.Adj]
    (hpart : G₁ ⊔ G₂ ⊔ G₃ = G ∧ Disjoint G₁ G₂ ∧ Disjoint G₁ G₃ ∧ Disjoint G₂ G₃)
    (hG₃ : IsIndepDoubleStars G G₃) {v : V} (htri : InTriangle G v) :
    G₃.degree v ≠ 3 :=
  lemma1_triangle_exclusion G hcub hpart hG₃ htri

/-- Exact signature check: Theorem 1 (Exact Triangle-Covering Dichotomy). -/
example {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : IsCubic G) (htc : IsTriangleCovering G) :
    HasMED G ↔ HasProper3EdgeColoring G :=
  theorem1_triangle_covering_dichotomy G hcub htc

/-- Exact signature check: Proposition 1 (`κ = λ` for cubic graphs of order `≥ 4`). -/
example {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : IsCubic G) (hcard : 4 ≤ Fintype.card V) :
    Is3Connected G ↔ G.IsEdgeConnected 3 :=
  prop1_cubic_kappa_eq_lambda G hcub hcard

/-- Exact signature check: Lemma 2 (Partial Truncation Properties). -/
example {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcub : IsCubic H) (S : Finset V) :
    let G := partialTrunc H S
    Fintype.card (TruncVert S) = Fintype.card V + 2 * S.card ∧
    (haveI := Classical.decRel G.Adj; IsCubic G) ∧
    (Is3Connected H → Is3Connected G) ∧
    (HasProper3EdgeColoring G ↔ HasProper3EdgeColoring H) ∧
    (H.IsVertexCover (S : Set V) → IsTriangleCovering G) ∧
    (H.CliqueFree 3 → IsTriangleCovering G → H.IsVertexCover (S : Set V)) :=
  lemma2_partialTrunc_props H hcub S

/-- Exact signature check: Lemma 3 (Off-Center MED Lifting). -/
example {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcub : IsCubic H)
    (G₁ G₂ G₃ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₃.Adj]
    (hmed : IsMEDDecomp H G₁ G₂ G₃) (w : V) (hw : G₃.degree w ≠ 3) :
    ∃ G₁' G₂' G₃',
      haveI := Classical.decRel G₁'.Adj
      haveI := Classical.decRel G₃'.Adj
      IsMEDDecomp (singleTrunc H w) G₁' G₂' G₃' ∧
      ∀ v : V, (hvw : v ≠ w) → G₃'.degree (Sum.inl ⟨v, hvw⟩) = 3 ↔ G₃.degree v = 3 :=
  lemma3_off_center_lifting H hcub G₁ G₂ G₃ hmed w hw

/-- Exact signature check: Explicit 22-vertex counterexample `G22`. -/
example : IsCubic G22 ∧ Is3Connected G22 ∧ IsTriangleCovering G22 ∧ ¬ HasMED G22 :=
  g22_counterexample

/-- Exact signature check: Theorem 4 (All 1,024 Partial Truncations of Petersen). -/
example (S : Finset (Fin 10)) :
    HasMED (partialTrunc petGraph S) ↔ ¬ petGraph.IsVertexCover (S : Set (Fin 10)) :=
  theorem4_pet_partial_truncations S

example :
    let covers := Finset.univ.filter (fun S : Finset (Fin 10) =>
      @decide (¬ HasMED (partialTrunc petGraph S)) (Classical.propDecidable _))
    let meds := Finset.univ.filter (fun S : Finset (Fin 10) =>
      @decide (HasMED (partialTrunc petGraph S)) (Classical.propDecidable _))
    covers.card = 76 ∧ meds.card = 948 :=
  theorem4_pet_counts

/-- Exact signature check: Theorem 2 (Counterexamples of Every Even Order `n ≥ 22`). -/
example (n : ℕ) (hn : 22 ≤ n) (heven : Even n) :
    ∃ G : SimpleGraph (Fin n),
      haveI := Classical.decRel G.Adj
      IsCubic G ∧ Is3Connected G ∧ IsTriangleCovering G ∧ ¬ HasMED G :=
  theorem2_all_even_counterexamples n hn heven

/-- Exact signature check: Lemma 6 and Theorem 5 (Truncated Isaacs Flower Snarks). -/
example (k : ℕ) (hk : 5 ≤ k) (hodd : Odd k) :
    IsCubic (isaacsSnark k) ∧ Is3Connected (isaacsSnark k) ∧
    ¬ HasProper3EdgeColoring (isaacsSnark k) ∧
    (isaacsSnark k).vertexCoverNum = (2 * k + 1 : ℕ) :=
  lemma6_isaacs_props k hk hodd

example (k : ℕ) (hk : 5 ≤ k) (hodd : Odd k)
    (S : Finset (Fin k × Fin 4)) (hS : (isaacsSnark k).IsVertexCover (S : Set _)) :
    let G := partialTrunc (isaacsSnark k) S
    Fintype.card (TruncVert S) = 4 * k + 2 * S.card ∧
    (haveI := Classical.decRel G.Adj; IsCubic G) ∧
    Is3Connected G ∧ IsTriangleCovering G ∧ ¬ HasMED G :=
  theorem5_truncated_isaacs k hk hodd S hS

example (k : ℕ) (hk : 5 ≤ k) (hodd : Odd k) :
    (∃ G : SimpleGraph (Fin (8 * k + 2)),
      haveI := Classical.decRel G.Adj; IsCubic G ∧ Is3Connected G ∧ ¬ HasMED G) ∧
    (∃ G : SimpleGraph (Fin (12 * k)),
      haveI := Classical.decRel G.Adj; IsCubic G ∧ Is3Connected G ∧ ¬ HasMED G) :=
  theorem5_isaacs_min_and_full k hk hodd

/-- Exact signature check: Non-Vacuity Controls (Petersen Fig. 1, `Tr(K_4)`, Example 10). -/
example :
    (IsCubic petGraph ∧ Is3Connected petGraph ∧ ¬ HasProper3EdgeColoring petGraph ∧ HasMED petGraph) ∧
    (Fintype.card (TruncVert (Finset.univ : Finset (Fin 4))) = 12 ∧
      (haveI := Classical.decRel truncK4.Adj; IsCubic truncK4) ∧
      Is3Connected truncK4 ∧ IsTriangleCovering truncK4 ∧
      HasProper3EdgeColoring truncK4 ∧ HasMED truncK4) ∧
    (IsCubic G_ex10 ∧ ¬ Is3Connected G_ex10 ∧ ¬ HasMED G_ex10) :=
  ⟨control_pet_has_med, control_trunc_K4, control_example10_no_med⟩

end CranstonWestMED.Audit
