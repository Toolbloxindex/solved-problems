module

public import WoodallStrictQuarter.Unimodular
public import WoodallStrictQuarter.Branchings

@[expose] public section

namespace WoodallStrictQuarter

open Digraph

/-!
# Self-Contained Spanning-Tree Peeling (Section 6: Theorem 2 and Corollary 2.1)

This module proves Theorem 2(a), Theorem 2(b) (local two-tree shortcut at `t ≥ 5`),
Theorem 2(c) (mixed independent-set extension below `2n - 2` edges, together with the
explicit 3-edge-connected family `D_s` on `n = 3s + 1` vertices with `m = 5s + 1` arcs
and `τ(D_s) = ν(D_s) = 3` for all `s ≥ 2`), and Corollary 2.1(i)-(iii).
-/

section Helpers

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- External-incidence multiplicity `a(Z) = 1_Z(h) + 1_Z(x) + 1_Z(y)` of a local shore
(counting terminal coincidences with multiplicity). -/
def extInc (h x y : V) (Z : Finset V) : ℕ :=
  (if h ∈ Z then 1 else 0) + (if x ∈ Z then 1 else 0) + (if y ∈ Z then 1 else 0)

lemma extInc_univ (h x y : V) : extInc h x y Finset.univ = 3 := by
  simp [extInc]

lemma extInc_add_compl (h x y : V) (Z : Finset V) :
    extInc h x y Z + extInc h x y Zᶜ = 3 := by
  unfold extInc
  simp only [Finset.mem_compl]
  by_cases hh : h ∈ Z <;> by_cases hx : x ∈ Z <;> by_cases hy : y ∈ Z <;> simp [hh, hx, hy]

/-- A local shore `(L, h, x, y)` satisfying the inherited connectivity inequalities `(2.1)`
and inherited dicut inequalities `(2.2)` with parameter `t`. -/
structure IsLocalShore (L : Digraph V E) (h x y : V) (t : ℕ) : Prop where
  conn : ∀ Z : Finset V, IsShore Z →
    2 ≤ L.cutDeg Z ∧ (3 + if 1 < Z.card then 1 else 0) ≤ L.cutDeg Z + extInc h x y Z
  dicut : ∀ I : Finset V, L.IsIdealShore I →
    (h ∉ I → t - (if x ∈ I ∨ y ∈ I then 1 else 0) ≤ L.outDeg I) ∧
    (h ∈ I ∧ x ∈ I ∧ y ∈ I → t ≤ L.outDeg I)

/-- A high ideal shore of a local shore `(L, h, x, y)` has `H = 0` or `H = X = Y = 1`. -/
def IsHighIdeal (h x y : V) (I : Finset V) : Prop :=
  h ∉ I ∨ (h ∈ I ∧ x ∈ I ∧ y ∈ I)

lemma isDicutShore_of_isIdealShore_of_spanningTree {D : Digraph V E} {T : Finset E}
    (hT : D.IsSpanningTree T) {U : Finset V} (hU : D.IsIdealShore U) :
    D.IsDicutShore U := by
  refine ⟨hU, ?_⟩
  rcases hT.cut_inter_nonempty hU.1 with ⟨e, he⟩
  rw [Finset.mem_inter, D.cut_eq_outArcs_of_inDeg_zero hU.2] at he
  exact Finset.card_pos.mpr ⟨e, he.1⟩

omit [DecidableEq E] in
lemma idealShore_crossingFamily (D : Digraph V E)
    [DecidablePred (fun U : Finset V => D.IsIdealShore U)] :
    IsCrossingFamily (Finset.univ.filter fun U : Finset V => D.IsIdealShore U) := by
  refine ⟨?_, ?_⟩
  · intro U hU; exact (Finset.mem_filter.mp hU).2.1
  · intro A hA B hB hcr
    have hA' := (Finset.mem_filter.mp hA).2
    have hB' := (Finset.mem_filter.mp hB).2
    constructor
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨isShore_iff.mpr ⟨hcr.1, (isShore_iff.mp hA'.1).2.mono
          (Finset.compl_subset_compl.mpr Finset.inter_subset_left)⟩,
         Digraph.inDeg_inter_eq_zero hA'.2 hB'.2⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨isShore_iff.mpr ⟨hA'.1.1.mono Finset.subset_union_left, hcr.2.2.2⟩,
         Digraph.inDeg_union_eq_zero hA'.2 hB'.2⟩⟩

omit [DecidableEq E] in
lemma filterShore_crossingFamily (D : Digraph V E)
    [DecidablePred (fun W : Finset V => D.IsFilterShore W)] :
    IsCrossingFamily (Finset.univ.filter fun W : Finset V => D.IsFilterShore W) := by
  refine ⟨?_, ?_⟩
  · intro W hW; exact (Finset.mem_filter.mp hW).2.1
  · intro A hA B hB hcr
    have hA' := (Finset.mem_filter.mp hA).2
    have hB' := (Finset.mem_filter.mp hB).2
    constructor
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨isShore_iff.mpr ⟨hcr.1, (isShore_iff.mp hA'.1).2.mono
          (Finset.compl_subset_compl.mpr Finset.inter_subset_left)⟩,
         Digraph.outDeg_inter_eq_zero hA'.2 hB'.2⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨isShore_iff.mpr ⟨hA'.1.1.mono Finset.subset_union_left, hcr.2.2.2⟩,
         Digraph.outDeg_union_eq_zero hA'.2 hB'.2⟩⟩

omit [Fintype V] in
lemma sum_divergence_ind_eq_outArcs_inter (D : Digraph V E) (H₀ : Finset E)
    {U : Finset V} (hU : D.inDeg U = 0) :
    ∑ v ∈ U, D.divergence (fun e => if e ∈ H₀ then (1 : ℤ) else 0) v =
      ((D.outArcs U ∩ H₀).card : ℤ) := by
  rw [D.sum_divergence_eq_cut]
  have hin : D.inArcs U = ∅ := Finset.card_eq_zero.mp hU
  rw [hin, Finset.sum_empty, sub_zero, Finset.sum_boole, Finset.filter_mem_eq_inter]

lemma outArcs_inter_crossingModular (D : Digraph V E) (H₀ : Finset E) (c : ℤ)
    (C : Finset (Finset V)) (hC : ∀ U ∈ C, D.inDeg U = 0) :
    IsCrossingModular C (fun U => ((D.outArcs U ∩ H₀).card : ℤ) - c) := by
  intro A hA B hB _
  let g : V → ℤ := D.divergence (fun e => if e ∈ H₀ then (1 : ℤ) else 0)
  have h1 := sum_divergence_ind_eq_outArcs_inter D H₀ (hC A hA)
  have h2 := sum_divergence_ind_eq_outArcs_inter D H₀ (hC B hB)
  have h3 := sum_divergence_ind_eq_outArcs_inter D H₀ (Digraph.inDeg_inter_eq_zero (hC A hA) (hC B hB))
  have h4 := sum_divergence_ind_eq_outArcs_inter D H₀ (Digraph.inDeg_union_eq_zero (hC A hA) (hC B hB))
  have hmod : ∑ v ∈ A, g v + ∑ v ∈ B, g v = ∑ v ∈ A ∩ B, g v + ∑ v ∈ A ∪ B, g v := by
    rw [add_comm (∑ v ∈ A ∩ B, g v), Finset.sum_union_inter]
  dsimp only [g] at hmod
  dsimp only
  omega

/-- Single-tree peeling step shared by Theorem 2(a) and Theorem 2(c). -/
lemma lem_peel_one_tree (D : Digraph V E) (H₀ T₁ : Finset E) (k : ℕ) (hk : 2 ≤ k)
    (hT₁_sub : T₁ ⊆ H₀) (hT₁ : D.IsSpanningTree T₁)
    (hdicut : ∀ U : Finset V, D.IsIdealShore U → k ≤ (D.outArcs U ∩ H₀).card)
    (hrem : ∀ U : Finset V, D.IsIdealShore U → k - 2 ≤ (D.outArcs U ∩ (H₀ \ T₁)).card) :
    ∃ J₁ : Finset E, J₁ ⊆ T₁ ∧ D.IsDijoin J₁ ∧
      ∀ U : Finset V, D.IsIdealShore U → k - 1 ≤ (D.outArcs U ∩ (H₀ \ J₁)).card := by
  classical
  let C₁ : Finset (Finset V) := Finset.univ.filter (fun U : Finset V => D.IsIdealShore U)
  let C₂ : Finset (Finset V) := Finset.univ.filter (fun W : Finset V => D.IsFilterShore W)
  have hC₁ : IsCrossingFamily C₁ := idealShore_crossingFamily D
  have hC₂ : IsCrossingFamily C₂ := filterShore_crossingFamily D
  let f₁ : Finset V → ℤ := fun U => ((D.outArcs U ∩ H₀).card : ℤ) - ((k : ℤ) - 1)
  let f₂ : Finset V → ℤ := fun _ => -1
  have hf₁ : IsCrossingModular C₁ f₁ :=
    outArcs_inter_crossingModular D H₀ ((k : ℤ) - 1) C₁ (fun U hU => (Finset.mem_filter.mp hU).2.2)
  have hf₂ : IsCrossingModular C₂ f₂ := fun _ _ _ _ _ => rfl
  let g₀ : V → ℤ := D.divergence (fun e => if e ∈ H₀ then (1 : ℤ) else 0)
  let x' : V → ℝ := fun v => (g₀ v : ℝ) / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsum' : ∑ v : V, x' v = 0 := by
    simp only [x', ← Finset.sum_div]
    have h0 : ∑ v : V, g₀ v = 0 := D.sum_divergence_univ _
    have h0' : ∑ v : V, (g₀ v : ℝ) = 0 := by exact_mod_cast h0
    rw [h0', zero_div]
  have hsum_U : ∀ U : Finset V, D.inDeg U = 0 →
      ∑ v ∈ U, x' v = ((D.outArcs U ∩ H₀).card : ℝ) / (k : ℝ) := by
    intro U hU
    simp only [x', ← Finset.sum_div]
    have h := sum_divergence_ind_eq_outArcs_inter D H₀ hU
    have h' : ∑ v ∈ U, (g₀ v : ℝ) = ((D.outArcs U ∩ H₀).card : ℝ) := by
      rw [← Int.cast_sum, show ∑ x ∈ U, g₀ x = ((D.outArcs U ∩ H₀).card : ℤ) from h, Int.cast_natCast]
    rw [h']
  have hx₁' : ∀ U ∈ C₁, ∑ v ∈ U, x' v ≤ (f₁ U : ℝ) := by
    intro U hU
    have hUI : D.IsIdealShore U := (Finset.mem_filter.mp hU).2
    rw [hsum_U U hUI.2]
    have hd : (k : ℝ) ≤ ((D.outArcs U ∩ H₀).card : ℝ) := by exact_mod_cast hdicut U hUI
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [f₁]
    push_cast
    rw [div_le_iff₀ hk_pos]
    nlinarith
  have hx₂' : ∀ W ∈ C₂, ∑ v ∈ W, x' v ≤ (f₂ W : ℝ) := by
    intro W hW
    have hWF : D.IsFilterShore W := (Finset.mem_filter.mp hW).2
    have hWcI : D.IsIdealShore Wᶜ := Digraph.isFilterShore_iff_isIdealShore_compl.mp hWF
    have hcomp : ∑ v ∈ W, x' v + ∑ v ∈ Wᶜ, x' v = 0 := by
      rw [Finset.sum_add_sum_compl, hsum']
    have hWc_val := hsum_U Wᶜ hWcI.2
    have hd : (k : ℝ) ≤ ((D.outArcs Wᶜ ∩ H₀).card : ℝ) := by exact_mod_cast hdicut Wᶜ hWcI
    dsimp only [f₂]
    push_cast
    have hge1 : (1 : ℝ) ≤ ((D.outArcs Wᶜ ∩ H₀).card : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos, one_mul]; exact hd
    linarith
  rcases lem_unimodular_vertex C₁ C₂ f₁ f₂ hC₁ hC₂ hf₁ hf₂ x' hsum' hx₁' hx₂' with
    ⟨x, hsumx, hx₁, hx₂⟩
  rcases exists_tree_transshipment hT₁ x hsumx with ⟨z, hz_out, hdiv⟩
  let J₁ : Finset E := T₁.filter (fun e => 1 ≤ z e)
  have hJ₁_sub : J₁ ⊆ T₁ := Finset.filter_subset _ _
  have hsum_cut_T₁ : ∀ U : Finset V, D.IsIdealShore U →
      ∑ e ∈ D.outArcs U ∩ T₁, z e = ∑ v ∈ U, x v := by
    intro U hU
    have h1 : ∑ v ∈ U, x v = ∑ v ∈ U, D.divergence z v :=
      Finset.sum_congr rfl (fun v _ => (hdiv v).symm)
    rw [h1, D.sum_divergence_eq_cut]
    have hin : D.inArcs U = ∅ := Finset.card_eq_zero.mp hU.2
    rw [hin, Finset.sum_empty, sub_zero]
    refine Finset.sum_subset Finset.inter_subset_left ?_
    intro e he hnot
    exact hz_out e (fun hT => hnot (Finset.mem_inter.mpr ⟨he, hT⟩))
  have hx_ge1 : ∀ U : Finset V, D.IsIdealShore U → 1 ≤ ∑ v ∈ U, x v := by
    intro U hU
    have hUc : Uᶜ ∈ C₂ := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Digraph.isIdealShore_iff_isFilterShore_compl.mp hU⟩
    have h2 := hx₂ Uᶜ hUc
    have hcomp : ∑ v ∈ U, x v + ∑ v ∈ Uᶜ, x v = 0 := by
      rw [Finset.sum_add_sum_compl, hsumx]
    dsimp only [f₂] at h2
    omega
  refine ⟨J₁, hJ₁_sub, ?_, ?_⟩
  · -- `J₁` is a dijoin of `D`.
    intro U hU
    rw [D.cut_eq_outArcs_of_inDeg_zero hU.1.2]
    have hge := hx_ge1 U hU.1
    rw [← hsum_cut_T₁ U hU.1] at hge
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle0 : ∑ e ∈ D.outArcs U ∩ T₁, z e ≤ 0 := by
      refine Finset.sum_nonpos fun e he => ?_
      have he' := Finset.mem_inter.mp he
      by_contra hpos
      push Not at hpos
      have heJ : e ∈ J₁ := Finset.mem_filter.mpr ⟨he'.2, hpos⟩
      have : e ∈ D.outArcs U ∩ J₁ := Finset.mem_inter.mpr ⟨he'.1, heJ⟩
      rw [hemp] at this
      exact Finset.notMem_empty e this
    omega
  · -- Residual set `H₀ \ J₁` hits every ideal shore at least `k - 1` times.
    intro U hU
    have hsplit_H₀ : D.outArcs U ∩ H₀ = (D.outArcs U ∩ (H₀ \ T₁)) ∪ (D.outArcs U ∩ T₁) := by
      ext e
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro ⟨ho, hH⟩
        by_cases hT : e ∈ T₁
        · exact Or.inr ⟨ho, hT⟩
        · exact Or.inl ⟨ho, hH, hT⟩
      · rintro (⟨ho, hH, _⟩ | ⟨ho, hT⟩)
        · exact ⟨ho, hH⟩
        · exact ⟨ho, hT₁_sub hT⟩
    have hdisj_H₀ : Disjoint (D.outArcs U ∩ (H₀ \ T₁)) (D.outArcs U ∩ T₁) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
    have hsplit_res : D.outArcs U ∩ (H₀ \ J₁) =
        (D.outArcs U ∩ (H₀ \ T₁)) ∪ (D.outArcs U ∩ (T₁ \ J₁)) := by
      ext e
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro ⟨ho, hH, hnJ⟩
        by_cases hT : e ∈ T₁
        · exact Or.inr ⟨ho, hT, hnJ⟩
        · exact Or.inl ⟨ho, hH, hT⟩
      · rintro (⟨ho, hH, hnT⟩ | ⟨ho, hT, hnJ⟩)
        · exact ⟨ho, hH, fun hJ => hnT (hJ₁_sub hJ)⟩
        · exact ⟨ho, hT₁_sub hT, hnJ⟩
    have hdisj_res : Disjoint (D.outArcs U ∩ (H₀ \ T₁)) (D.outArcs U ∩ (T₁ \ J₁)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).1
    rw [hsplit_res, Finset.card_union_of_disjoint hdisj_res]
    have hq := hrem U hU
    by_cases hq_ge : k - 1 ≤ (D.outArcs U ∩ (H₀ \ T₁)).card
    · omega
    · have hq_eq : (D.outArcs U ∩ (H₀ \ T₁)).card = k - 2 := by omega
      have hcard_H₀ : (D.outArcs U ∩ H₀).card = (k - 2) + (D.outArcs U ∩ T₁).card := by
        rw [hsplit_H₀, Finset.card_union_of_disjoint hdisj_H₀, hq_eq]
      have hup : ∑ v ∈ U, x v ≤ f₁ U :=
        hx₁ U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)
      rw [← hsum_cut_T₁ U hU] at hup
      dsimp only [f₁] at hup
      rw [hcard_H₀] at hup
      -- `∑_{e ∈ out(U) ∩ T₁} z e ≤ |out(U) ∩ T₁| - 1`, so some `e ∈ out(U) ∩ T₁` has `z e ≤ 0`.
      have hex : (D.outArcs U ∩ (T₁ \ J₁)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hge_all : ((D.outArcs U ∩ T₁).card : ℤ) ≤ ∑ e ∈ D.outArcs U ∩ T₁, z e := by
          have h1 : ((D.outArcs U ∩ T₁).card : ℤ) = ∑ _e ∈ D.outArcs U ∩ T₁, (1 : ℤ) := by
            simp
          rw [h1]
          refine Finset.sum_le_sum fun e he => ?_
          have he' := Finset.mem_inter.mp he
          by_contra hlt
          push Not at hlt
          have hnJ : e ∉ J₁ := fun hJ => by
            have := (Finset.mem_filter.mp hJ).2
            omega
          have : e ∈ D.outArcs U ∩ (T₁ \ J₁) :=
            Finset.mem_inter.mpr ⟨he'.1, Finset.mem_sdiff.mpr ⟨he'.2, hnJ⟩⟩
          rw [hemp] at this
          exact Finset.notMem_empty e this
        omega
      have hpos : 1 ≤ (D.outArcs U ∩ (T₁ \ J₁)).card := Finset.card_pos.mpr hex
      omega

end Helpers

/-! ### Theorem 2(a): Spanning-tree packing + 1 -/

section Theorem2a

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Theorem 2(a) (Spanning-tree packing + 1): if `H₀ ⊆ E` hits every dicut of `D` at least `k ≥ 2`
times and contains `k - 1` pairwise arc-disjoint spanning trees of `V`, then `H₀` contains `k`
pairwise arc-disjoint dijoins of `D`. -/
theorem thm_tree_peeling (D : Digraph V E) (k : ℕ) (hk : 2 ≤ k) :
    ∀ (H₀ : Finset E),
      (∀ I : Finset V, D.IsDicutShore I → k ≤ (D.cut I ∩ H₀).card) →
      (∃ T : Fin (k - 1) → Finset E,
        (∀ i, T i ⊆ H₀ ∧ D.IsSpanningTree (T i)) ∧
        Pairwise (fun i j => Disjoint (T i) (T j))) →
      ∃ J : Fin k → Finset E,
        (∀ i, J i ⊆ H₀ ∧ D.IsDijoin (J i)) ∧
        Pairwise (fun i j => Disjoint (J i) (J j)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro H₀ hdicut ⟨T, hT, _⟩
    let T₁ := T ⟨0, by omega⟩
    have hT₁_sub : T₁ ⊆ H₀ := (hT ⟨0, by omega⟩).1
    have hT₁_tree : D.IsSpanningTree T₁ := (hT ⟨0, by omega⟩).2
    have hdicut_ideal : ∀ U : Finset V, D.IsIdealShore U → 2 ≤ (D.outArcs U ∩ H₀).card := by
      intro U hU
      have hUd := isDicutShore_of_isIdealShore_of_spanningTree hT₁_tree hU
      simpa [D.cut_eq_outArcs_of_inDeg_zero hU.2] using hdicut U hUd
    rcases lem_peel_one_tree D H₀ T₁ 2 (le_refl 2) hT₁_sub hT₁_tree hdicut_ideal
        (fun _ _ => Nat.zero_le _) with ⟨J₁, hJ₁_sub, hJ₁_dij, hH₁⟩
    let J₂ : Finset E := H₀ \ J₁
    have hJ₂_dij : D.IsDijoin J₂ := by
      intro U hU
      rw [D.cut_eq_outArcs_of_inDeg_zero hU.1.2]
      exact Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hH₁ U hU.1))
    refine ⟨![J₁, J₂], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨Finset.Subset.trans hJ₁_sub hT₁_sub, hJ₁_dij⟩
      · exact ⟨Finset.sdiff_subset, hJ₂_dij⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact disjoint_sdiff_self_right
      · exact disjoint_sdiff_self_left
      · exact (hij rfl).elim
  | succ m hm ih =>
    intro H₀ hdicut ⟨T, hT, hT_disj⟩
    have hm1 : 0 < m := by omega
    let T₁ := T ⟨0, hm1⟩
    have hT₁_sub : T₁ ⊆ H₀ := (hT ⟨0, hm1⟩).1
    have hT₁_tree : D.IsSpanningTree T₁ := (hT ⟨0, hm1⟩).2
    have hdicut_ideal : ∀ U : Finset V, D.IsIdealShore U → m + 1 ≤ (D.outArcs U ∩ H₀).card := by
      intro U hU
      have hUd := isDicutShore_of_isIdealShore_of_spanningTree hT₁_tree hU
      simpa [D.cut_eq_outArcs_of_inDeg_zero hU.2] using hdicut U hUd
    -- Each of the remaining `m - 1` spanning trees `T (i + 1)` lies in `H₀ \ T₁` and crosses `U`.
    let T' : Fin (m - 1) → Finset E := fun i => T ⟨i.1 + 1, by omega⟩
    have hT'_sub_sdiff : ∀ i : Fin (m - 1), T' i ⊆ H₀ \ T₁ := by
      intro i
      rw [Finset.subset_sdiff]
      refine ⟨(hT ⟨i.1 + 1, by omega⟩).1, hT_disj (by intro h; have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hrem : ∀ U : Finset V, D.IsIdealShore U → m - 1 ≤ (D.outArcs U ∩ (H₀ \ T₁)).card := by
      intro U hU
      have hpick : ∀ i : Fin (m - 1), ∃ e ∈ D.outArcs U ∩ T' i, True := by
        intro i
        rcases ((hT ⟨i.1 + 1, by omega⟩).2).cut_inter_nonempty hU.1 with ⟨e, he⟩
        rw [D.cut_eq_outArcs_of_inDeg_zero hU.2] at he
        exact ⟨e, he, trivial⟩
      let pick : Fin (m - 1) → E := fun i => (hpick i).choose
      have hpick_mem : ∀ i, pick i ∈ D.outArcs U ∩ T' i := fun i => (hpick i).choose_spec.1
      have hpick_in : ∀ i, pick i ∈ D.outArcs U ∩ (H₀ \ T₁) := fun i =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hpick_mem i)).1,
          hT'_sub_sdiff i (Finset.mem_inter.mp (hpick_mem i)).2⟩
      have hpick_inj : Function.Injective pick := by
        intro i j hij
        by_contra hne
        have hdisj : Disjoint (T' i) (T' j) :=
          hT_disj (by intro h; apply hne; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega)
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_inter.mp (hpick_mem i)).2
          (hij ▸ (Finset.mem_inter.mp (hpick_mem j)).2)
      have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (m - 1)))) pick
        (fun i _ => Finset.mem_coe.mpr (hpick_in i))
        (fun i _ j _ h => hpick_inj h)
      simpa using hcard
    rcases lem_peel_one_tree D H₀ T₁ (m + 1) (by omega) hT₁_sub hT₁_tree hdicut_ideal
        (by simpa using hrem) with ⟨J₁, hJ₁_sub, hJ₁_dij, hH₁⟩
    let H₁ : Finset E := H₀ \ J₁
    have hT'_sub_H₁ : ∀ i : Fin (m - 1), T' i ⊆ H₁ := fun i =>
      Finset.Subset.trans (hT'_sub_sdiff i) (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hJ₁_sub)
    have hH₁_dicut : ∀ I : Finset V, D.IsDicutShore I → m ≤ (D.cut I ∩ H₁).card := by
      intro I hI
      rw [D.cut_eq_outArcs_of_inDeg_zero hI.1.2]
      simpa using hH₁ I hI.1
    have hT'_pack : ∃ T₂ : Fin (m - 1) → Finset E,
        (∀ i, T₂ i ⊆ H₁ ∧ D.IsSpanningTree (T₂ i)) ∧
        Pairwise (fun i j => Disjoint (T₂ i) (T₂ j)) := by
      refine ⟨T', fun i => ⟨hT'_sub_H₁ i, (hT ⟨i.1 + 1, by omega⟩).2⟩, ?_⟩
      intro i j hij
      exact hT_disj (by intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega)
    rcases ih H₁ hH₁_dicut hT'_pack with ⟨J', hJ', hJ'_disj⟩
    refine ⟨Fin.cons J₁ J', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ⟨Finset.Subset.trans hJ₁_sub hT₁_sub, hJ₁_dij⟩
      · intro j
        exact ⟨Finset.Subset.trans (hJ' j).1 Finset.sdiff_subset, (hJ' j).2⟩
    · intro i j
      refine Fin.cases
        (Fin.cases (fun hij => (hij rfl).elim)
          (fun j' _ => Disjoint.mono_right (hJ' j').1 disjoint_sdiff_self_right) j)
        (fun i' => Fin.cases
          (fun _ => Disjoint.mono_left (hJ' i').1 disjoint_sdiff_self_left)
          (fun j' hij => hJ'_disj (fun h => hij (congrArg Fin.succ h))) j) i

end Theorem2a

/-! ### Theorem 2(b): Local two-tree shortcut at `t ≥ 5` -/

section Theorem2b

variable {Q E : Type*} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E]

/-- Theorem 2(b) (Local two-tree shortcut at `t ≥ 5`): if a local shore `(L, h, x, y)` satisfies
`(2.1)` and `(2.2)` with `t ≥ 5` and contains two edge-disjoint spanning trees, then `L` admits a
3-coloring in which colors `1` and `2` are full local dijoins and color `0` meets every high ideal
(`H = 0` or `H = X = Y = 1`). -/
theorem thm_local_w2 (L : Digraph Q E) (h x y : Q) (t : ℕ) (ht : 5 ≤ t)
    (hloc : IsLocalShore L h x y t)
    (T₁ T₂ : Finset E) (hT₁ : L.IsSpanningTree T₁) (hT₂ : L.IsSpanningTree T₂)
    (hdisj : Disjoint T₁ T₂) :
    ∃ col : E → Fin 3,
      (∀ I : Finset Q, L.IsIdealShore I →
        (∃ e ∈ L.outArcs I, col e = 1) ∧ (∃ e ∈ L.outArcs I, col e = 2)) ∧
      (∀ I : Finset Q, L.IsIdealShore I → IsHighIdeal h x y I →
        ∃ e ∈ L.outArcs I, col e = 0) := by
  classical
  let C₁ : Finset (Finset Q) := Finset.univ.filter (fun I : Finset Q => L.IsIdealShore I)
  let C₂ : Finset (Finset Q) := Finset.univ.filter
    (fun W : Finset Q => L.IsFilterShore W ∧ IsHighIdeal h x y Wᶜ)
  have hC₁ : IsCrossingFamily C₁ := idealShore_crossingFamily L
  have hhigh_inter : ∀ {I₁ I₂ : Finset Q}, IsHighIdeal h x y I₁ → IsHighIdeal h x y I₂ →
      IsHighIdeal h x y (I₁ ∩ I₂) := by
    rintro I₁ I₂ (h1 | ⟨h1h, h1x, h1y⟩) (h2 | ⟨h2h, h2x, h2y⟩)
    · exact Or.inl (fun hm => h1 (Finset.mem_inter.mp hm).1)
    · exact Or.inl (fun hm => h1 (Finset.mem_inter.mp hm).1)
    · exact Or.inl (fun hm => h2 (Finset.mem_inter.mp hm).2)
    · exact Or.inr ⟨Finset.mem_inter.mpr ⟨h1h, h2h⟩, Finset.mem_inter.mpr ⟨h1x, h2x⟩,
        Finset.mem_inter.mpr ⟨h1y, h2y⟩⟩
  have hhigh_union : ∀ {I₁ I₂ : Finset Q}, IsHighIdeal h x y I₁ → IsHighIdeal h x y I₂ →
      IsHighIdeal h x y (I₁ ∪ I₂) := by
    rintro I₁ I₂ (h1 | ⟨h1h, h1x, h1y⟩) (h2 | ⟨h2h, h2x, h2y⟩)
    · exact Or.inl (fun hm => (Finset.mem_union.mp hm).elim h1 h2)
    · exact Or.inr ⟨Finset.mem_union_right _ h2h, Finset.mem_union_right _ h2x,
        Finset.mem_union_right _ h2y⟩
    · exact Or.inr ⟨Finset.mem_union_left _ h1h, Finset.mem_union_left _ h1x,
        Finset.mem_union_left _ h1y⟩
    · exact Or.inr ⟨Finset.mem_union_left _ h1h, Finset.mem_union_left _ h1x,
        Finset.mem_union_left _ h1y⟩
  have hC₂ : IsCrossingFamily C₂ := by
    have hF := filterShore_crossingFamily L
    refine ⟨?_, ?_⟩
    · intro W hW; exact (Finset.mem_filter.mp hW).2.1.1
    · intro A hA B hB hcr
      have hA' := (Finset.mem_filter.mp hA).2
      have hB' := (Finset.mem_filter.mp hB).2
      have hFiu := hF.2 A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA'.1⟩)
        B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'.1⟩) hcr
      constructor
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hFiu.1).2, ?_⟩
        rw [Finset.compl_inter]
        exact hhigh_union hA'.2 hB'.2
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hFiu.2).2, ?_⟩
        rw [Finset.compl_union]
        exact hhigh_inter hA'.2 hB'.2
  let f₁ : Finset Q → ℤ := fun I => ((L.outArcs I ∩ Finset.univ).card : ℤ) - 2
  let f₂ : Finset Q → ℤ := fun _ => -1
  have hf₁ : IsCrossingModular C₁ f₁ :=
    outArcs_inter_crossingModular L Finset.univ 2 C₁ (fun I hI => (Finset.mem_filter.mp hI).2.2)
  have hf₂ : IsCrossingModular C₂ f₂ := fun _ _ _ _ _ => rfl
  -- Fractional witness `g = (1/4)(N_L 1 + 2 e_x + 2 e_y - 4 e_h)`.
  let g₀ : Q → ℤ := L.divergence (fun _ => (1 : ℤ))
  let g : Q → ℝ := fun v =>
    ((g₀ v : ℝ) + (if v = x then (2 : ℝ) else 0) + (if v = y then (2 : ℝ) else 0) -
      (if v = h then (4 : ℝ) else 0)) / 4
  have hsum_g : ∑ v : Q, g v = 0 := by
    simp only [g, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h0 : ∑ v : Q, (g₀ v : ℝ) = 0 := by exact_mod_cast L.sum_divergence_univ (fun _ => (1 : ℤ))
    simp [h0]; norm_num
  have hsum_g_I : ∀ I : Finset Q, L.inDeg I = 0 →
      ∑ v ∈ I, g v = ((L.outDeg I : ℝ) + (if x ∈ I then (2 : ℝ) else 0) +
        (if y ∈ I then (2 : ℝ) else 0) - (if h ∈ I then (4 : ℝ) else 0)) / 4 := by
    intro I hI
    simp only [g, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hdivI : ∑ v ∈ I, g₀ v = (L.outDeg I : ℤ) := by
      have := sum_divergence_ind_eq_outArcs_inter L Finset.univ hI
      simpa [g₀, outDeg] using this
    have hdivI' : ∑ v ∈ I, (g₀ v : ℝ) = (L.outDeg I : ℝ) := by exact_mod_cast hdivI
    have hxI : ∑ v ∈ I, (if v = x then (2 : ℝ) else 0) = if x ∈ I then 2 else 0 := by
      simp [Finset.sum_ite_eq']
    have hyI : ∑ v ∈ I, (if v = y then (2 : ℝ) else 0) = if y ∈ I then 2 else 0 := by
      simp [Finset.sum_ite_eq']
    have hhI : ∑ v ∈ I, (if v = h then (4 : ℝ) else 0) = if h ∈ I then 4 else 0 := by
      simp [Finset.sum_ite_eq']
    rw [hdivI', hxI, hyI, hhI]
  have hg_high : ∀ I : Finset Q, L.IsIdealShore I → IsHighIdeal h x y I →
      (1 : ℝ) ≤ ∑ v ∈ I, g v ∧ ∑ v ∈ I, g v ≤ (L.outDeg I : ℝ) - 2 := by
    intro I hI hhi
    rw [hsum_g_I I hI.2]
    rcases hhi with hh | ⟨hh, hx, hy⟩
    · have hd := (hloc.dicut I hI).1 hh
      have hd4 : (4 : ℝ) ≤ (L.outDeg I : ℝ) := by
        have : 4 ≤ L.outDeg I := by split_ifs at hd <;> omega
        exact_mod_cast this
      simp only [hh, ↓reduceIte, sub_zero]
      by_cases hx : x ∈ I <;> by_cases hy : y ∈ I <;> simp only [hx, hy, ↓reduceIte] <;>
        constructor <;> linarith
    · have hd := (hloc.dicut I hI).2 ⟨hh, hx, hy⟩
      have hd5 : (5 : ℝ) ≤ (L.outDeg I : ℝ) := by exact_mod_cast le_trans ht hd
      simp only [hh, hx, hy, ↓reduceIte]
      constructor <;> linarith
  have hx₁' : ∀ I ∈ C₁, ∑ v ∈ I, g v ≤ (f₁ I : ℝ) := by
    intro I hI
    have hII : L.IsIdealShore I := (Finset.mem_filter.mp hI).2
    dsimp only [f₁]
    simp only [Finset.inter_univ, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    change ∑ v ∈ I, g v ≤ (L.outDeg I : ℝ) - 2
    by_cases hhi : IsHighIdeal h x y I
    · exact (hg_high I hII hhi).2
    · rw [hsum_g_I I hII.2]
      have hd2 : (2 : ℝ) ≤ (L.outDeg I : ℝ) := by
        have hcut := (hloc.conn I hII.1).1
        rw [L.cutDeg_eq_outDeg_of_inDeg_zero hII.2] at hcut
        exact_mod_cast hcut
      have hh : h ∈ I := by
        by_contra hnh; exact hhi (Or.inl hnh)
      have hnotxy : ¬ (x ∈ I ∧ y ∈ I) := fun hxy => hhi (Or.inr ⟨hh, hxy.1, hxy.2⟩)
      by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
      · exact (hnotxy ⟨hx, hy⟩).elim
      · simp only [hh, hx, hy, ↓reduceIte]; linarith
      · simp only [hh, hx, hy, ↓reduceIte]; linarith
      · simp only [hh, hx, hy, ↓reduceIte]; linarith
  have hx₂' : ∀ W ∈ C₂, ∑ v ∈ W, g v ≤ (f₂ W : ℝ) := by
    intro W hW
    rcases (Finset.mem_filter.mp hW).2 with ⟨hWF, hWhi⟩
    have hWcI : L.IsIdealShore Wᶜ := Digraph.isFilterShore_iff_isIdealShore_compl.mp hWF
    have hcomp : ∑ v ∈ W, g v + ∑ v ∈ Wᶜ, g v = 0 := by
      rw [Finset.sum_add_sum_compl, hsum_g]
    have h1 := (hg_high Wᶜ hWcI hWhi).1
    dsimp only [f₂]
    push_cast
    linarith
  rcases lem_unimodular_vertex C₁ C₂ f₁ f₂ hC₁ hC₂ hf₁ hf₂ g hsum_g hx₁' hx₂' with
    ⟨xv, hsumx, hx₁, hx₂⟩
  rcases exists_tree_transshipment hT₁ xv hsumx with ⟨z, hz_out, hdiv⟩
  let J₁ : Finset E := T₁.filter (fun e => 1 ≤ z e)
  have hJ₁_sub : J₁ ⊆ T₁ := Finset.filter_subset _ _
  have hsum_cut_T₁ : ∀ I : Finset Q, L.IsIdealShore I →
      ∑ e ∈ L.outArcs I ∩ T₁, z e = ∑ v ∈ I, xv v := by
    intro I hI
    have h1 : ∑ v ∈ I, xv v = ∑ v ∈ I, L.divergence z v :=
      Finset.sum_congr rfl (fun v _ => (hdiv v).symm)
    rw [h1, L.sum_divergence_eq_cut]
    have hin : L.inArcs I = ∅ := Finset.card_eq_zero.mp hI.2
    rw [hin, Finset.sum_empty, sub_zero]
    refine Finset.sum_subset Finset.inter_subset_left ?_
    intro e he hnot
    exact hz_out e (fun hT => hnot (Finset.mem_inter.mpr ⟨he, hT⟩))
  -- `J₁` hits every high ideal.
  have hJ₁_high : ∀ I : Finset Q, L.IsIdealShore I → IsHighIdeal h x y I →
      (L.outArcs I ∩ J₁).Nonempty := by
    intro I hI hhi
    have hIc : Iᶜ ∈ C₂ := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Digraph.isIdealShore_iff_isFilterShore_compl.mp hI, by simpa using hhi⟩
    have h2 := hx₂ Iᶜ hIc
    have hcomp : ∑ v ∈ I, xv v + ∑ v ∈ Iᶜ, xv v = 0 := by
      rw [Finset.sum_add_sum_compl, hsumx]
    dsimp only [f₂] at h2
    have hge1 : 1 ≤ ∑ e ∈ L.outArcs I ∩ T₁, z e := by rw [hsum_cut_T₁ I hI]; omega
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle0 : ∑ e ∈ L.outArcs I ∩ T₁, z e ≤ 0 := by
      refine Finset.sum_nonpos fun e he => ?_
      have he' := Finset.mem_inter.mp he
      by_contra hpos
      push Not at hpos
      have : e ∈ L.outArcs I ∩ J₁ :=
        Finset.mem_inter.mpr ⟨he'.1, Finset.mem_filter.mpr ⟨he'.2, hpos⟩⟩
      rw [hemp] at this
      exact Finset.notMem_empty e this
    omega
  -- `H₁ := Finset.univ \ J₁` contains `T₂` and hits every ideal shore at least twice.
  let H₁ : Finset E := Finset.univ \ J₁
  have hT₂_sub_H₁ : T₂ ⊆ H₁ := by
    rw [Finset.subset_sdiff]
    exact ⟨Finset.subset_univ _, Disjoint.mono_right hJ₁_sub hdisj.symm⟩
  have hH₁_ge2 : ∀ I : Finset Q, L.IsDicutShore I → 2 ≤ (L.cut I ∩ H₁).card := by
    intro I hI
    rw [L.cut_eq_outArcs_of_inDeg_zero hI.1.2]
    have hsplit_all : L.outArcs I = (L.outArcs I ∩ (Finset.univ \ T₁)) ∪ (L.outArcs I ∩ T₁) := by
      ext e
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hT : e ∈ T₁ <;> simp [hT]
    have hdisj_all : Disjoint (L.outArcs I ∩ (Finset.univ \ T₁)) (L.outArcs I ∩ T₁) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
    have hsplit_H₁ : L.outArcs I ∩ H₁ =
        (L.outArcs I ∩ (Finset.univ \ T₁)) ∪ (L.outArcs I ∩ (T₁ \ J₁)) := by
      ext e
      simp only [H₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro ⟨ho, hnJ⟩
        by_cases hT : e ∈ T₁
        · exact Or.inr ⟨ho, hT, hnJ⟩
        · exact Or.inl ⟨ho, hT⟩
      · rintro (⟨ho, hnT⟩ | ⟨ho, hT, hnJ⟩)
        · exact ⟨ho, fun hJ => hnT (hJ₁_sub hJ)⟩
        · exact ⟨ho, hnJ⟩
    have hdisj_H₁ : Disjoint (L.outArcs I ∩ (Finset.univ \ T₁)) (L.outArcs I ∩ (T₁ \ J₁)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).1
    rw [hsplit_H₁, Finset.card_union_of_disjoint hdisj_H₁]
    have hq_ge1 : 1 ≤ (L.outArcs I ∩ (Finset.univ \ T₁)).card := by
      rcases hT₂.cut_inter_nonempty hI.1.1 with ⟨e, he⟩
      rw [L.cut_eq_outArcs_of_inDeg_zero hI.1.2, Finset.mem_inter] at he
      refine Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨he.1, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, Finset.disjoint_right.mp hdisj he.2⟩⟩⟩
    by_cases hq2 : 2 ≤ (L.outArcs I ∩ (Finset.univ \ T₁)).card
    · omega
    · have hq1 : (L.outArcs I ∩ (Finset.univ \ T₁)).card = 1 := by omega
      have hcard_all : (L.outArcs I).card = 1 + (L.outArcs I ∩ T₁).card := by
        conv_lhs => rw [hsplit_all]
        rw [Finset.card_union_of_disjoint hdisj_all, hq1]
      have hup := hx₁ I (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI.1⟩)
      rw [← hsum_cut_T₁ I hI.1] at hup
      dsimp only [f₁] at hup
      rw [Finset.inter_univ, hcard_all] at hup
      have hex : (L.outArcs I ∩ (T₁ \ J₁)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hge_all : ((L.outArcs I ∩ T₁).card : ℤ) ≤ ∑ e ∈ L.outArcs I ∩ T₁, z e := by
          have h1 : ((L.outArcs I ∩ T₁).card : ℤ) = ∑ _e ∈ L.outArcs I ∩ T₁, (1 : ℤ) := by simp
          rw [h1]
          refine Finset.sum_le_sum fun e he => ?_
          have he' := Finset.mem_inter.mp he
          by_contra hlt
          push Not at hlt
          have hnJ : e ∉ J₁ := fun hJ => by
            have := (Finset.mem_filter.mp hJ).2; omega
          have : e ∈ L.outArcs I ∩ (T₁ \ J₁) :=
            Finset.mem_inter.mpr ⟨he'.1, Finset.mem_sdiff.mpr ⟨he'.2, hnJ⟩⟩
          rw [hemp] at this
          exact Finset.notMem_empty e this
        omega
      have hpos : 1 ≤ (L.outArcs I ∩ (T₁ \ J₁)).card := Finset.card_pos.mpr hex
      omega
  -- Apply Theorem 2(a) at `k = 2` on `H₁` with spanning tree `T₂`!
  rcases thm_tree_peeling L 2 (le_refl 2) H₁ hH₁_ge2
      ⟨fun _ => T₂, fun _ => ⟨hT₂_sub_H₁, hT₂⟩, fun i j hij => (hij (Fin.ext (by omega))).elim⟩ with
    ⟨J, hJ, hJ_disj⟩
  let J₂ := J 0
  let J₃ := J 1
  have hJ₂_disj_J₁ : Disjoint J₁ J₂ := Disjoint.mono_right (hJ 0).1 disjoint_sdiff_self_right
  have hJ₃_disj_J₁ : Disjoint J₁ J₃ := Disjoint.mono_right (hJ 1).1 disjoint_sdiff_self_right
  have hJ₂_disj_J₃ : Disjoint J₂ J₃ := hJ_disj (by decide)
  let col : E → Fin 3 := fun e => if e ∈ J₂ then 1 else if e ∈ J₃ then 2 else 0
  refine ⟨col, ?_, ?_⟩
  · intro I hI
    have hId : L.IsDicutShore I := isDicutShore_of_isIdealShore_of_spanningTree hT₁ hI
    constructor
    · rcases (hJ 0).2 I hId with ⟨e, he⟩
      rw [Finset.mem_inter, L.cut_eq_outArcs_of_inDeg_zero hI.2] at he
      exact ⟨e, he.1, by simp [col, J₂, he.2]⟩
    · rcases (hJ 1).2 I hId with ⟨e, he⟩
      rw [Finset.mem_inter, L.cut_eq_outArcs_of_inDeg_zero hI.2] at he
      have hn2 : e ∉ J₂ := Finset.disjoint_right.mp hJ₂_disj_J₃ he.2
      exact ⟨e, he.1, by simp [col, J₂, J₃, hn2, he.2]⟩
  · intro I hI hhi
    rcases hJ₁_high I hI hhi with ⟨e, he⟩
    rw [Finset.mem_inter] at he
    have hn2 : e ∉ J₂ := Finset.disjoint_left.mp hJ₂_disj_J₁ he.2
    have hn3 : e ∉ J₃ := Finset.disjoint_left.mp hJ₃_disj_J₁ he.2
    exact ⟨e, he.1, by simp [col, J₂, J₃, hn2, hn3]⟩

end Theorem2b

/-! ### Theorem 2(c): Mixed independent-set extension below `2n - 2` edges and the `D_s` family -/

section Theorem2c

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Theorem 2(c) (Mixed independent-set extension): if every ideal shore of `D` has boundary at
least `3`, `I ⊆ V` is an independent set consisting exclusively of mixed vertices, and `T₁` is a
spanning tree containing all arcs incident to `I` such that `E \ T₁` is weakly connected on `V \ I`,
then `D` packs 3 pairwise arc-disjoint dijoins. -/
theorem thm_mixed_is_w2plus (D : Digraph V E)
    (hτ : ∀ U : Finset V, D.IsDicutShore U → 3 ≤ D.cutDeg U)
    (I : Finset V)
    (hIndep : ∀ e : E, ¬ (D.tail e ∈ I ∧ D.head e ∈ I))
    (hMixed : ∀ v ∈ I, 1 ≤ D.outDeg {v} ∧ 1 ≤ D.inDeg {v})
    (T₁ : Finset E) (hT₁ : D.IsSpanningTree T₁)
    (_hInc : ∀ e : E, D.tail e ∈ I ∨ D.head e ∈ I → e ∈ T₁)
    (hConnS : ∀ u ∈ Iᶜ, ∀ v ∈ Iᶜ, D.WeakReach (Finset.univ \ T₁) u v) :
    D.PacksDijoins 3 := by
  classical
  let S : Finset E := Finset.univ \ T₁
  -- Step 1: Every ideal shore `U` splits `Iᶜ` (neither `U ⊆ I` nor `Uᶜ ⊆ I`), so `|C(U) ∩ S| ≥ 1`.
  have hU_splits : ∀ U : Finset V, D.IsIdealShore U →
      (U ∩ Iᶜ).Nonempty ∧ (Uᶜ ∩ Iᶜ).Nonempty := by
    intro U hU
    constructor
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hUI : U ⊆ I := by
        intro v hv
        by_contra hnI
        have : v ∈ U ∩ Iᶜ := Finset.mem_inter.mpr ⟨hv, Finset.mem_compl.mpr hnI⟩
        rw [hemp] at this; exact Finset.notMem_empty v this
      rcases hU.1.1 with ⟨v, hvU⟩
      have hvI : v ∈ I := hUI hvU
      rcases Finset.card_pos.mp (hMixed v hvI).2 with ⟨e, he⟩
      rw [Digraph.inArcs, Finset.mem_filter] at he
      have hh : D.head e = v := Finset.mem_singleton.mp he.2.2
      have ht_not_I : D.tail e ∉ I := fun htI => hIndep e ⟨htI, hh ▸ hvI⟩
      have ht_not_U : D.tail e ∉ U := fun htU => ht_not_I (hUI htU)
      have he_inU : e ∈ D.inArcs U :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_not_U, hh ▸ hvU⟩
      have : 0 < D.inDeg U := Finset.card_pos.mpr ⟨e, he_inU⟩
      have := hU.2
      omega
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hUcI : Uᶜ ⊆ I := by
        intro v hv
        by_contra hnI
        have : v ∈ Uᶜ ∩ Iᶜ := Finset.mem_inter.mpr ⟨hv, Finset.mem_compl.mpr hnI⟩
        rw [hemp] at this; exact Finset.notMem_empty v this
      rcases (isShore_iff.mp hU.1).2 with ⟨v, hvUc⟩
      have hvI : v ∈ I := hUcI hvUc
      rcases Finset.card_pos.mp (hMixed v hvI).1 with ⟨e, he⟩
      rw [Digraph.outArcs, Finset.mem_filter] at he
      have ht : D.tail e = v := Finset.mem_singleton.mp he.2.1
      have hh_not_I : D.head e ∉ I := fun hhI => hIndep e ⟨ht ▸ hvI, hhI⟩
      have hh_in_U : D.head e ∈ U := by
        by_contra hnU
        exact hh_not_I (hUcI (Finset.mem_compl.mpr hnU))
      have ht_not_U : D.tail e ∉ U := ht ▸ Finset.mem_compl.mp hvUc
      have he_inU : e ∈ D.inArcs U :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_not_U, hh_in_U⟩
      have : 0 < D.inDeg U := Finset.card_pos.mpr ⟨e, he_inU⟩
      have := hU.2
      omega
  have hS_hits : ∀ U : Finset V, D.IsIdealShore U → 1 ≤ (D.outArcs U ∩ S).card := by
    intro U hU
    rcases (hU_splits U hU).1 with ⟨u, hu⟩
    rcases (hU_splits U hU).2 with ⟨v, hv⟩
    rw [Finset.mem_inter] at hu hv
    have hreach := hConnS u hu.2 v hv.2
    have hne := D.exists_cut_arc_of_weakReach hreach hu.1 (Finset.mem_compl.mp hv.1)
    rw [D.cut_eq_outArcs_of_inDeg_zero hU.2] at hne
    exact Finset.card_pos.mpr hne
  -- Step 2: Peel the first dijoin `J₁ ⊆ T₁` at `k = 3`.
  have hdicut3 : ∀ U : Finset V, D.IsIdealShore U → 3 ≤ (D.outArcs U ∩ Finset.univ).card := by
    intro U hU
    have hUd := isDicutShore_of_isIdealShore_of_spanningTree hT₁ hU
    have h := hτ U hUd
    rwa [D.cutDeg_eq_outDeg_of_inDeg_zero hU.2, Digraph.outDeg, ← Finset.inter_univ (D.outArcs U)] at h
  rcases lem_peel_one_tree D Finset.univ T₁ 3 (by omega) (Finset.subset_univ _) hT₁ hdicut3
      (by simpa [S] using hS_hits) with ⟨J₁, hJ₁_sub, hJ₁_dij, hH₁_ge2⟩
  let H₁ : Finset E := Finset.univ \ J₁
  -- Handle degenerate case where `Iᶜ` is empty (then `D` has no ideal shores at all!).
  by_cases hIc_empty : Iᶜ = ∅
  · refine ⟨fun _ => ∅, ?_, ?_⟩
    · intro _ U hU
      rcases (hU_splits U hU.1).1 with ⟨u, hu⟩
      rw [hIc_empty, Finset.inter_empty] at hu
      exact (Finset.notMem_empty u hu).elim
    · intro _ _ _; exact Finset.disjoint_empty_left _
  have hIc_ne : Iᶜ.Nonempty := Finset.ne_empty_iff_nonempty.mp hIc_empty
  rcases hIc_ne with ⟨u₀, hu₀⟩
  -- Step 3: Let `V₀` be the connected component of `(V, H₁)` containing `Iᶜ`.
  let V₀ : Finset V := D.compOf H₁ u₀
  have hS_sub_H₁ : S ⊆ H₁ := Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hJ₁_sub
  have hIc_sub_V₀ : Iᶜ ⊆ V₀ := by
    intro v hv
    exact D.mem_compOf_iff.mpr (weakReach_mono hS_sub_H₁ (hConnS u₀ hu₀ v hv))
  have hH₁_inside : ∀ e ∈ H₁, D.tail e ∈ V₀ ∧ D.head e ∈ V₀ := by
    intro e heH₁
    have hno_cross := D.cut_inter_empty_of_mem_comps (C := V₀) (H := H₁)
      (Finset.mem_image_of_mem _ (Finset.mem_univ u₀))
    have hsame : D.tail e ∈ V₀ ↔ D.head e ∈ V₀ := by
      constructor <;> intro h
      · by_contra hnh
        have : e ∈ D.cut V₀ ∩ H₁ := Finset.mem_inter.mpr
          ⟨Digraph.mem_cut.mpr (Or.inl ⟨h, hnh⟩), heH₁⟩
        rw [hno_cross] at this; exact Finset.notMem_empty e this
      · by_contra hnt
        have : e ∈ D.cut V₀ ∩ H₁ := Finset.mem_inter.mpr
          ⟨Digraph.mem_cut.mpr (Or.inr ⟨hnt, h⟩), heH₁⟩
        rw [hno_cross] at this; exact Finset.notMem_empty e this
    by_cases ht : D.tail e ∈ V₀
    · exact ⟨ht, hsame.mp ht⟩
    · exfalso
      have hh : D.head e ∉ V₀ := fun h => ht (hsame.mpr h)
      have htI : D.tail e ∈ I := by
        by_contra h; exact ht (hIc_sub_V₀ (Finset.mem_compl.mpr h))
      have hhI : D.head e ∈ I := by
        by_contra h; exact hh (hIc_sub_V₀ (Finset.mem_compl.mpr h))
      exact hIndep e ⟨htI, hhI⟩
  -- Build the induced digraph `D₀` on `V₀` with arc set `H₁`.
  let D₀ : Digraph ↥V₀ ↥H₁ :=
    ⟨fun e => ⟨D.tail e.1, (hH₁_inside e.1 e.2).1⟩,
     fun e => ⟨D.head e.1, (hH₁_inside e.1 e.2).2⟩⟩
  have hV₀_ne : Nonempty ↥V₀ := ⟨⟨u₀, D.self_mem_compOf H₁ u₀⟩⟩
  have hD₀_conn : D₀.IsWeaklyConnected Finset.univ := by
    intro a b
    have hreach_V : D.WeakReach H₁ a.1 b.1 :=
      weakReach_trans (weakReach_symm (D.mem_compOf_iff.mp a.2)) (D.mem_compOf_iff.mp b.2)
    have hlft : ∀ x y : V, D.WeakReach H₁ x y →
        ∀ (hx : x ∈ V₀) (hy : y ∈ V₀), D₀.WeakReach Finset.univ ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hr
      induction hr with
      | refl => intro hx hy; exact weakReach_refl D₀ Finset.univ ⟨x, hx⟩
      | @tail y z hr' hstep ih' =>
        intro hx hz
        rcases hstep with ⟨e, heH₁, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
        · have hy : y ∈ V₀ := ht ▸ (hH₁_inside e heH₁).1
          refine Relation.ReflTransGen.tail (ih' hx hy) ?_
          exact ⟨⟨e, heH₁⟩, Finset.mem_univ _, Or.inl ⟨Subtype.ext ht, Subtype.ext hh⟩⟩
        · have hy : y ∈ V₀ := hh ▸ (hH₁_inside e heH₁).2
          refine Relation.ReflTransGen.tail (ih' hx hy) ?_
          exact ⟨⟨e, heH₁⟩, Finset.mem_univ _, Or.inr ⟨Subtype.ext ht, Subtype.ext hh⟩⟩
    exact hlft a.1 b.1 hreach_V a.2 b.2
  rcases exists_spanningTree_of_weaklyConnected hD₀_conn with ⟨T₀, _, hT₀⟩
  -- Step 4: Apply Lemma 6.1 on `V₀` to the crossing family `C₁₀` of restricted ideal shores.
  let restrictV₀ : Finset V → Finset ↥V₀ := fun U => Finset.univ.filter (fun v : ↥V₀ => v.1 ∈ U)
  let C₁₀ : Finset (Finset ↥V₀) :=
    (Finset.univ.filter (fun U : Finset V => D.IsIdealShore U)).image restrictV₀
  let C₂₀ : Finset (Finset ↥V₀) := C₁₀.image compl
  have hres_prop : ∀ {U : Finset V}, D.IsIdealShore U →
      IsShore (restrictV₀ U) ∧ D₀.inDeg (restrictV₀ U) = 0 ∧
      D₀.outDeg (restrictV₀ U) = (D.outArcs U ∩ H₁).card := by
    intro U hU
    refine ⟨isShore_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · rcases (hU_splits U hU).1 with ⟨u, hu⟩
      rw [Finset.mem_inter] at hu
      exact ⟨⟨u, hIc_sub_V₀ hu.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1⟩⟩
    · rcases (hU_splits U hU).2 with ⟨v, hv⟩
      rw [Finset.mem_inter] at hv
      refine ⟨⟨v, hIc_sub_V₀ hv.2⟩, Finset.mem_compl.mpr ?_⟩
      simp [restrictV₀, Finset.mem_compl.mp hv.1]
    · rw [Digraph.inDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [Digraph.inArcs, Finset.mem_filter] at he
      have hnt : D.tail e.1 ∉ U := fun h => he.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hh : D.head e.1 ∈ U := (Finset.mem_filter.mp he.2.2).2
      have : e.1 ∈ D.inArcs U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt, hh⟩
      have hpos : 0 < D.inDeg U := Finset.card_pos.mpr ⟨e.1, this⟩
      have := hU.2; omega
    · unfold Digraph.outDeg
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        rw [Digraph.outArcs, Finset.mem_filter] at he
        refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp he.2.1).2, fun hh => he.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)⟩, e.2⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        rw [Finset.mem_inter, Digraph.outArcs, Finset.mem_filter] at he
        refine ⟨⟨e, he.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.1.2.1⟩,
          fun hh => he.1.2.2 (Finset.mem_filter.mp hh).2⟩, rfl⟩
  have hres_inter : ∀ A B : Finset V, restrictV₀ (A ∩ B) = restrictV₀ A ∩ restrictV₀ B := by
    intro A B; ext v; simp [restrictV₀]
  have hres_union : ∀ A B : Finset V, restrictV₀ (A ∪ B) = restrictV₀ A ∪ restrictV₀ B := by
    intro A B; ext v; simp [restrictV₀]
  have hC₁₀ : IsCrossingFamily C₁₀ := by
    refine ⟨?_, ?_⟩
    · intro U₀ hU₀
      rcases Finset.mem_image.mp hU₀ with ⟨U, hU, rfl⟩
      exact (hres_prop (Finset.mem_filter.mp hU).2).1
    · intro A₀ hA₀ B₀ hB₀ hcr
      rcases Finset.mem_image.mp hA₀ with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hB₀ with ⟨B, hB, rfl⟩
      have hA' := (Finset.mem_filter.mp hA).2
      have hB' := (Finset.mem_filter.mp hB).2
      constructor
      · have hAB_ne : (A ∩ B).Nonempty := by
          rcases hcr.1 with ⟨v, hv⟩
          rw [← hres_inter] at hv
          exact ⟨v.1, (Finset.mem_filter.mp hv).2⟩
        have hAB_ideal : D.IsIdealShore (A ∩ B) :=
          ⟨isShore_iff.mpr ⟨hAB_ne, (isShore_iff.mp hA'.1).2.mono
            (Finset.compl_subset_compl.mpr Finset.inter_subset_left)⟩,
           Digraph.inDeg_inter_eq_zero hA'.2 hB'.2⟩
        rw [← hres_inter]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB_ideal⟩)
      · have hAB_compl : (A ∪ B)ᶜ.Nonempty := by
          rcases hcr.2.2.2 with ⟨v, hv⟩
          rw [Finset.mem_compl, Finset.mem_union] at hv
          have hnot : v.1 ∉ A ∪ B := by
            intro h; apply hv
            rcases Finset.mem_union.mp h with h1 | h2
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
          exact ⟨v.1, Finset.mem_compl.mpr hnot⟩
        have hAB_ideal : D.IsIdealShore (A ∪ B) :=
          ⟨isShore_iff.mpr ⟨hA'.1.1.mono Finset.subset_union_left, hAB_compl⟩,
           Digraph.inDeg_union_eq_zero hA'.2 hB'.2⟩
        rw [← hres_union]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB_ideal⟩)
  have hC₂₀ : IsCrossingFamily C₂₀ := by
    refine ⟨?_, ?_⟩
    · intro W hW
      rcases Finset.mem_image.mp hW with ⟨U₀, hU₀, rfl⟩
      exact isShore_compl.mpr (hC₁₀.1 U₀ hU₀)
    · intro A hA B hB hcr
      rcases Finset.mem_image.mp hA with ⟨U₁, hU₁, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨U₂, hU₂, rfl⟩
      have hcr' : Crosses U₁ U₂ := by
        have h1 := hcr.1; have h2 := hcr.2.1; have h3 := hcr.2.2.1; have h4 := hcr.2.2.2
        rw [← Finset.compl_union] at h1
        rw [Finset.compl_union, compl_compl, compl_compl] at h4
        refine ⟨h4, ?_, ?_, h1⟩
        · simpa [Finset.sdiff_eq_inter_compl, Finset.inter_comm] using h3
        · simpa [Finset.sdiff_eq_inter_compl, Finset.inter_comm] using h2
      have hiu := hC₁₀.2 U₁ hU₁ U₂ hU₂ hcr'
      constructor
      · rw [← Finset.compl_union]
        exact Finset.mem_image_of_mem _ hiu.2
      · rw [← Finset.compl_inter]
        exact Finset.mem_image_of_mem _ hiu.1
  have hC₁₀_in0 : ∀ U₀ ∈ C₁₀, D₀.inDeg U₀ = 0 := by
    intro U₀ hU₀
    rcases Finset.mem_image.mp hU₀ with ⟨U, hU, rfl⟩
    exact (hres_prop (Finset.mem_filter.mp hU).2).2.1
  have hC₁₀_out2 : ∀ U₀ ∈ C₁₀, 2 ≤ D₀.outDeg U₀ := by
    intro U₀ hU₀
    rcases Finset.mem_image.mp hU₀ with ⟨U, hU, rfl⟩
    have hUI := (Finset.mem_filter.mp hU).2
    rw [(hres_prop hUI).2.2]
    simpa [H₁] using hH₁_ge2 U hUI
  let f₁ : Finset ↥V₀ → ℤ := fun U₀ => ((D₀.outArcs U₀ ∩ Finset.univ).card : ℤ) - 1
  let f₂ : Finset ↥V₀ → ℤ := fun _ => -1
  have hf₁ : IsCrossingModular C₁₀ f₁ :=
    outArcs_inter_crossingModular D₀ Finset.univ 1 C₁₀ hC₁₀_in0
  have hf₂ : IsCrossingModular C₂₀ f₂ := fun _ _ _ _ _ => rfl
  let g₀ : ↥V₀ → ℤ := D₀.divergence (fun _ => (1 : ℤ))
  let x' : ↥V₀ → ℝ := fun v => (g₀ v : ℝ) / 2
  have hsum' : ∑ v : ↥V₀, x' v = 0 := by
    simp only [x', ← Finset.sum_div]
    have h0 : ∑ v : ↥V₀, (g₀ v : ℝ) = 0 := by exact_mod_cast D₀.sum_divergence_univ _
    rw [h0, zero_div]
  have hsum_U₀ : ∀ U₀ ∈ C₁₀, ∑ v ∈ U₀, x' v = (D₀.outDeg U₀ : ℝ) / 2 := by
    intro U₀ hU₀
    simp only [x', ← Finset.sum_div]
    have h := sum_divergence_ind_eq_outArcs_inter D₀ Finset.univ (hC₁₀_in0 U₀ hU₀)
    simp only [Finset.inter_univ, Finset.mem_univ, ↓reduceIte] at h
    have h' : ∑ v ∈ U₀, (g₀ v : ℝ) = (D₀.outDeg U₀ : ℝ) := by
      rw [← Int.cast_sum, show ∑ x ∈ U₀, g₀ x = (D₀.outDeg U₀ : ℤ) from h, Int.cast_natCast]
    rw [h']
  have hx₁' : ∀ U₀ ∈ C₁₀, ∑ v ∈ U₀, x' v ≤ (f₁ U₀ : ℝ) := by
    intro U₀ hU₀
    rw [hsum_U₀ U₀ hU₀]
    dsimp only [f₁]
    simp only [Finset.inter_univ, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    have hd : (2 : ℝ) ≤ (D₀.outDeg U₀ : ℝ) := by exact_mod_cast hC₁₀_out2 U₀ hU₀
    change (D₀.outDeg U₀ : ℝ) / 2 ≤ (D₀.outDeg U₀ : ℝ) - 1
    linarith
  have hx₂' : ∀ W ∈ C₂₀, ∑ v ∈ W, x' v ≤ (f₂ W : ℝ) := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨U₀, hU₀, rfl⟩
    have hcomp : ∑ v ∈ U₀ᶜ, x' v + ∑ v ∈ U₀, x' v = 0 := by
      rw [add_comm, Finset.sum_add_sum_compl, hsum']
    rw [hsum_U₀ U₀ hU₀] at hcomp
    have hd : (2 : ℝ) ≤ (D₀.outDeg U₀ : ℝ) := by exact_mod_cast hC₁₀_out2 U₀ hU₀
    dsimp only [f₂]
    push_cast
    linarith
  rcases lem_unimodular_vertex C₁₀ C₂₀ f₁ f₂ hC₁₀ hC₂₀ hf₁ hf₂ x' hsum' hx₁' hx₂' with
    ⟨xv, hsumx, hx₁, hx₂⟩
  rcases exists_tree_transshipment hT₀ xv hsumx with ⟨z, hz_out, hdiv⟩
  let J₂₀ : Finset ↥H₁ := T₀.filter (fun e => 1 ≤ z e)
  let J₂ : Finset E := J₂₀.image Subtype.val
  let J₃ : Finset E := H₁ \ J₂
  have hJ₂_sub_H₁ : J₂ ⊆ H₁ := by
    intro e he; rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩; exact a.2
  have hJ₂_dij : D.IsDijoin J₂ := by
    intro U hU
    rw [D.cut_eq_outArcs_of_inDeg_zero hU.1.2]
    let U₀ := restrictV₀ U
    have hU₀ : U₀ ∈ C₁₀ := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU.1⟩)
    have h2 := hx₂ U₀ᶜ (Finset.mem_image_of_mem _ hU₀)
    have hcomp : ∑ v ∈ U₀, xv v + ∑ v ∈ U₀ᶜ, xv v = 0 := by
      rw [Finset.sum_add_sum_compl, hsumx]
    dsimp only [f₂] at h2
    have hge1 : 1 ≤ ∑ v ∈ U₀, xv v := by omega
    have hsum_z : ∑ e ∈ D₀.outArcs U₀ ∩ T₀, z e = ∑ v ∈ U₀, xv v := by
      have h1 : ∑ v ∈ U₀, xv v = ∑ v ∈ U₀, D₀.divergence z v :=
        Finset.sum_congr rfl (fun v _ => (hdiv v).symm)
      rw [h1, D₀.sum_divergence_eq_cut]
      have hin : D₀.inArcs U₀ = ∅ := Finset.card_eq_zero.mp (hC₁₀_in0 U₀ hU₀)
      rw [hin, Finset.sum_empty, sub_zero]
      refine Finset.sum_subset Finset.inter_subset_left ?_
      intro e he hnot
      exact hz_out e (fun hT => hnot (Finset.mem_inter.mpr ⟨he, hT⟩))
    rw [← hsum_z] at hge1
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle0 : ∑ e ∈ D₀.outArcs U₀ ∩ T₀, z e ≤ 0 := by
      refine Finset.sum_nonpos fun e he => ?_
      have he' := Finset.mem_inter.mp he
      by_contra hpos; push Not at hpos
      have heJ : e.1 ∈ J₂ := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he'.2, hpos⟩)
      have heout : e.1 ∈ D.outArcs U := by
        rw [Digraph.outArcs, Finset.mem_filter] at he' ⊢
        exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp he'.1.2.1).2,
          fun hh => he'.1.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)⟩
      have : e.1 ∈ D.outArcs U ∩ J₂ := Finset.mem_inter.mpr ⟨heout, heJ⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    omega
  have hJ₃_dij : D.IsDijoin J₃ := by
    intro U hU
    rw [D.cut_eq_outArcs_of_inDeg_zero hU.1.2]
    let U₀ := restrictV₀ U
    have hU₀ : U₀ ∈ C₁₀ := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU.1⟩)
    -- If some `e ∈ D₀.outArcs U₀` lies outside `J₂₀`, then `e.1 ∈ D.outArcs U ∩ J₃`.
    by_cases hex : ∃ e ∈ D₀.outArcs U₀, e ∉ J₂₀
    · rcases hex with ⟨e, heout, hnJ⟩
      refine ⟨e.1, Finset.mem_inter.mpr ⟨?_, Finset.mem_sdiff.mpr ⟨e.2, ?_⟩⟩⟩
      · rw [Digraph.outArcs, Finset.mem_filter] at heout ⊢
        exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp heout.2.1).2,
          fun hh => heout.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)⟩
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨a, ha, hEq⟩
        exact hnJ (Subtype.ext hEq ▸ ha)
    · exfalso
      push Not at hex
      have hsub_J₂ : D₀.outArcs U₀ ⊆ J₂₀ := fun e he => hex e he
      have hup := hx₁ U₀ hU₀
      dsimp only [f₁] at hup
      rw [Finset.inter_univ] at hup
      have hsum_z : ∑ e ∈ D₀.outArcs U₀, z e = ∑ v ∈ U₀, xv v := by
        have h1 : ∑ v ∈ U₀, xv v = ∑ v ∈ U₀, D₀.divergence z v :=
          Finset.sum_congr rfl (fun v _ => (hdiv v).symm)
        rw [h1, D₀.sum_divergence_eq_cut]
        have hin : D₀.inArcs U₀ = ∅ := Finset.card_eq_zero.mp (hC₁₀_in0 U₀ hU₀)
        rw [hin, Finset.sum_empty, sub_zero]
      rw [← hsum_z] at hup
      have hge : ((D₀.outArcs U₀).card : ℤ) ≤ ∑ e ∈ D₀.outArcs U₀, z e := by
        have h1 : ((D₀.outArcs U₀).card : ℤ) = ∑ _e ∈ D₀.outArcs U₀, (1 : ℤ) := by simp
        rw [h1]
        exact Finset.sum_le_sum fun e he => (Finset.mem_filter.mp (hsub_J₂ he)).2
      omega
  refine ⟨![J₁, J₂, J₃], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hJ₁_dij
    · exact hJ₂_dij
    · exact hJ₃_dij
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact Disjoint.mono_right hJ₂_sub_H₁ disjoint_sdiff_self_right
    · exact Disjoint.mono_right Finset.sdiff_subset disjoint_sdiff_self_right
    · exact Disjoint.mono_left hJ₂_sub_H₁ disjoint_sdiff_self_left
    · exact (hij rfl).elim
    · exact disjoint_sdiff_self_right
    · exact Disjoint.mono_left Finset.sdiff_subset disjoint_sdiff_self_left
    · exact disjoint_sdiff_self_left
    · exact (hij rfl).elim

/-! #### Explicit family `D_s` (`s ≥ 2`) at density `(5/3)(n - 1) + 1 < 2n - 2` -/

/-- Vertex type of the explicit digraph `D_s`: core `x_0, ..., x_{2s}` (`Sum.inl`) and
independent mixed set `v_0, ..., v_{s-1}` (`Sum.inr`). -/
abbrev DsVert (s : ℕ) := Fin (2 * s + 1) ⊕ Fin s

/-- Arc type of `D_s`: `3s` tree arcs (`Sum.inl (j, slot)`) and `2s + 1` cycle arcs (`Sum.inr i`). -/
abbrev DsArc (s : ℕ) := (Fin s × Fin 3) ⊕ Fin (2 * s + 1)

/-- Explicit 3-edge-connected digraph `D_s` (`s ≥ 2`) with `n = 3s + 1` vertices,
`m = 5s + 1 = (5/3)(n - 1) + 1 < 2n - 2` arcs, `τ(D_s) = 3`, and `ν(D_s) = 3`. -/
def Ds (s : ℕ) : Digraph (DsVert s) (DsArc s) where
  tail e := match e with
    | Sum.inl (j, slot) =>
        if slot.1 = 0 then Sum.inl ⟨2 * j.1, by omega⟩
        else if slot.1 = 1 then Sum.inl ⟨2 * j.1 + 1, by omega⟩
        else Sum.inr j
    | Sum.inr i =>
        if h : i.1 < 2 * s then Sum.inl i else Sum.inl ⟨0, by omega⟩
  head e := match e with
    | Sum.inl (j, slot) =>
        if slot.1 = 0 then Sum.inr j
        else if slot.1 = 1 then Sum.inr j
        else Sum.inl ⟨2 * j.1 + 2, by omega⟩
    | Sum.inr i =>
        if h : i.1 < 2 * s then Sum.inl ⟨i.1 + 1, by omega⟩ else Sum.inl ⟨2 * s, by omega⟩

lemma Ds_card_V (s : ℕ) : Fintype.card (DsVert s) = 3 * s + 1 := by
  simp [DsVert]; omega

lemma Ds_card_E (s : ℕ) : Fintype.card (DsArc s) = 5 * s + 1 := by
  simp [DsArc]; omega

/-- `D_s` (`s ≥ 2`) has strictly fewer than `2n - 2` arcs, so it cannot pack two disjoint
spanning trees. -/
lemma Ds_not_two_trees {s : ℕ} (hs : 2 ≤ s) :
    ¬ ∃ T₁ T₂ : Finset (DsArc s),
      (Ds s).IsSpanningTree T₁ ∧ (Ds s).IsSpanningTree T₂ ∧ Disjoint T₁ T₂ := by
  rintro ⟨T₁, T₂, hT₁, hT₂, hdisj⟩
  have hle : (T₁ ∪ T₂).card ≤ Fintype.card (DsArc s) := Finset.card_le_univ _
  have h1 := hT₁.2
  have h2 := hT₂.2
  rw [Finset.card_union_of_disjoint hdisj, Ds_card_E] at hle
  rw [Ds_card_V] at h1 h2
  omega

/-- The tree arc set `T₁` of `D_s` is a spanning tree of `D_s`. -/
lemma Ds_tree_isSpanningTree (s : ℕ) :
    (Ds s).IsSpanningTree (Finset.univ.filter (fun e : DsArc s => e.isLeft)) := by
  let T₁ : Finset (DsArc s) := Finset.univ.filter (fun e : DsArc s => e.isLeft)
  have hmem_T₁ : ∀ (j : Fin s) (slot : Fin 3), Sum.inl (j, slot) ∈ T₁ := by
    intro j slot; simp [T₁]
  -- Reachability from `x_0` to `x_{2k}` for all `k ≤ s`.
  have hreach_even : ∀ k (hk : 2 * k < 2 * s + 1),
      (Ds s).WeakReach T₁ (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨2 * k, hk⟩) := by
    intro k
    induction k with
    | zero => intro _; exact weakReach_refl _ _ _
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      let j : Fin s := ⟨m, by omega⟩
      have hstep1 : (Ds s).WeakReach T₁ (Sum.inl ⟨2 * m, by omega⟩) (Sum.inr j) := by
        simpa [Ds, j] using (Ds s).weakReach_of_mem (hmem_T₁ j ⟨0, by omega⟩)
      have hstep2 : (Ds s).WeakReach T₁ (Sum.inr j) (Sum.inl ⟨2 * (m + 1), hm⟩) := by
        have h := (Ds s).weakReach_of_mem (hmem_T₁ j ⟨2, by omega⟩)
        have heq : (⟨2 * j.1 + 2, by omega⟩ : Fin (2 * s + 1)) = ⟨2 * (m + 1), hm⟩ := by
          apply Fin.ext; dsimp [j]; omega
        simpa [Ds, j, heq] using h
      exact weakReach_trans hprev (weakReach_trans hstep1 hstep2)
  have hreach_from_zero : ∀ u : DsVert s,
      (Ds s).WeakReach T₁ (Sum.inl ⟨0, by omega⟩) u := by
    rintro (i | j)
    · by_cases heven : i.1 % 2 = 0
      · have hk : 2 * (i.1 / 2) = i.1 := by omega
        have h := hreach_even (i.1 / 2) (by omega)
        have heq : (⟨2 * (i.1 / 2), by omega⟩ : Fin (2 * s + 1)) = i := Fin.ext hk
        simpa [heq] using h
      · let m := i.1 / 2
        let j : Fin s := ⟨m, by omega⟩
        have hprev := hreach_even m (by omega)
        have hstep1 : (Ds s).WeakReach T₁ (Sum.inl ⟨2 * m, by omega⟩) (Sum.inr j) := by
          simpa [Ds, j] using (Ds s).weakReach_of_mem (hmem_T₁ j ⟨0, by omega⟩)
        have hstep2 : (Ds s).WeakReach T₁ (Sum.inr j) (Sum.inl i) := by
          have h := weakReach_symm ((Ds s).weakReach_of_mem (hmem_T₁ j ⟨1, by omega⟩))
          have heq : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * s + 1)) = i := by
            apply Fin.ext; dsimp [j, m]; omega
          simpa [Ds, j, heq] using h
        exact weakReach_trans hprev (weakReach_trans hstep1 hstep2)
    · have hprev := hreach_even j.1 (by omega)
      have hstep1 : (Ds s).WeakReach T₁ (Sum.inl ⟨2 * j.1, by omega⟩) (Sum.inr j) := by
        simpa [Ds] using (Ds s).weakReach_of_mem (hmem_T₁ j ⟨0, by omega⟩)
      exact weakReach_trans hprev hstep1
  refine ⟨?_, ?_⟩
  · intro u v
    exact weakReach_trans (weakReach_symm (hreach_from_zero u)) (hreach_from_zero v)
  · have hcard : T₁.card = 3 * s := by
      have hbij : T₁.card = Fintype.card (Fin s × Fin 3) := by
        refine Finset.card_bij (fun e he => match e with
          | Sum.inl p => p
          | Sum.inr _ => False.elim (by simp [T₁] at he)) ?_ ?_ ?_
        · intro e _; exact Finset.mem_univ _
        · intro e₁ h₁ e₂ h₂ h
          cases e₁ <;> cases e₂
          · exact congrArg Sum.inl h
          · simp [T₁] at h₂
          · simp [T₁] at h₁
          · simp [T₁] at h₁
        · intro p _
          exact ⟨Sum.inl p, by simp [T₁], rfl⟩
      rw [hbij]; simp [mul_comm]
    rw [hcard, Ds_card_V]

/-- `D_s` is 3-edge-connected for all `s ≥ 1`. -/
lemma Ds_edge_connected {s : ℕ} (hs : 1 ≤ s) : (Ds s).IsEdgeConnected 3 := by
  classical
  let T₁ : Finset (DsArc s) := Finset.univ.filter (fun e : DsArc s => e.isLeft)
  let S : Finset (DsArc s) := Finset.univ \ T₁
  let I : Finset (DsVert s) := Finset.univ.filter (fun v : DsVert s => v.isRight)
  have hT₁ := Ds_tree_isSpanningTree s
  -- Helper: any subset `Z` with `Z ∩ Iᶜ` nonempty and `Zᶜ ∩ Iᶜ` nonempty crosses `S` at least twice.
  have hcycle_ge2 : ∀ Z : Finset (DsVert s),
      (Z ∩ Iᶜ).Nonempty → (Zᶜ ∩ Iᶜ).Nonempty → 2 ≤ ((Ds s).cut Z ∩ S).card := by
    intro Z ⟨u, hu⟩ ⟨v, hv⟩
    rw [Finset.mem_inter] at hu hv
    have hu_left : ∃ a : Fin (2 * s + 1), u = Sum.inl a := by
      cases u with
      | inl a => exact ⟨a, rfl⟩
      | inr j => exfalso; exact (Finset.mem_compl.mp hu.2) (by simp [I])
    have hv_left : ∃ b : Fin (2 * s + 1), v = Sum.inl b := by
      cases v with
      | inl b => exact ⟨b, rfl⟩
      | inr j => exfalso; exact (Finset.mem_compl.mp hv.2) (by simp [I])
    rcases hu_left with ⟨a, rfl⟩
    rcases hv_left with ⟨b, rfl⟩
    have haZ : Sum.inl a ∈ Z := hu.1
    have hbZ : Sum.inl b ∉ Z := Finset.mem_compl.mp hv.1
    -- Define the two arc-disjoint paths in `S`: path 1 along `0 → 1 → ... → 2s`,
    -- path 2 going back via the wrap-around arc `x_0 → x_{2s}`!
    have hpath_seg : ∀ (p q : ℕ) (hp : p ≤ q) (hq : q < 2 * s + 1),
        (Ds s).WeakReach (Finset.univ.filter fun e : DsArc s =>
          match e with | Sum.inr i => p ≤ i.1 ∧ i.1 < q | Sum.inl _ => False)
          (Sum.inl ⟨p, by omega⟩) (Sum.inl ⟨q, hq⟩) := by
      intro p q hp hq
      induction q, hp using Nat.le_induction with
      | base => exact weakReach_refl _ _ _
      | succ m hpm ih =>
        have h1 := ih (by omega)
        have hmono : (Finset.univ.filter fun e : DsArc s =>
            match e with | Sum.inr i => p ≤ i.1 ∧ i.1 < m | Sum.inl _ => False) ⊆
          (Finset.univ.filter fun e : DsArc s =>
            match e with | Sum.inr i => p ≤ i.1 ∧ i.1 < m + 1 | Sum.inl _ => False) := by
          intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          cases e with | inl _ => exact he | inr i => exact ⟨he.1, by omega⟩
        have hstep : (Ds s).WeakReach (Finset.univ.filter fun e : DsArc s =>
            match e with | Sum.inr i => p ≤ i.1 ∧ i.1 < m + 1 | Sum.inl _ => False)
            (Sum.inl ⟨m, by omega⟩) (Sum.inl ⟨m + 1, hq⟩) := by
          let e : DsArc s := Sum.inr ⟨m, by omega⟩
          have he : e ∈ Finset.univ.filter (fun e : DsArc s =>
              match e with | Sum.inr i => p ≤ i.1 ∧ i.1 < m + 1 | Sum.inl _ => False) := by
            simp only [e, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have h := (Ds s).weakReach_of_mem he
          have hlt : m < 2 * s := by omega
          simpa [Ds, e, hlt] using h
        exact weakReach_trans (weakReach_mono hmono h1) hstep
    -- Without loss of generality `a.1 < b.1` or `b.1 < a.1` (they differ since `a ∈ Z, b ∉ Z`).
    have hab_ne : a.1 ≠ b.1 := fun h => hbZ (Fin.ext h ▸ haZ)
    -- Split `S` into `S₁` (indices between `min a b` and `max a b`) and `S₂ = S \ S₁`.
    let lo : ℕ := min a.1 b.1
    let hi : ℕ := max a.1 b.1
    have hlo_lt : lo < hi := by dsimp only [lo, hi]; omega
    let S₁ : Finset (DsArc s) := Finset.univ.filter fun e : DsArc s =>
      match e with | Sum.inr i => lo ≤ i.1 ∧ i.1 < hi | Sum.inl _ => False
    let S₂ : Finset (DsArc s) := Finset.univ.filter fun e : DsArc s =>
      match e with | Sum.inr i => i.1 < lo ∨ hi ≤ i.1 | Sum.inl _ => False
    have hS₁_sub : S₁ ⊆ S := by
      intro e he; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at he
      cases e with | inl _ => exact he.elim | inr _ => simp [S, T₁]
    have hS₂_sub : S₂ ⊆ S := by
      intro e he; simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at he
      cases e with | inl _ => exact he.elim | inr _ => simp [S, T₁]
    have hS_disj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      cases e with | inl _ => exact h1 | inr i => omega
    have hreach1 : (Ds s).WeakReach S₁ (Sum.inl ⟨lo, by omega⟩) (Sum.inl ⟨hi, by omega⟩) :=
      hpath_seg lo hi (le_of_lt hlo_lt) (by omega)
    have hreach2 : (Ds s).WeakReach S₂ (Sum.inl ⟨lo, by omega⟩) (Sum.inl ⟨hi, by omega⟩) := by
      have hsub1 : (Finset.univ.filter fun e : DsArc s =>
            match e with | Sum.inr i => 0 ≤ i.1 ∧ i.1 < lo | Sum.inl _ => False) ⊆ S₂ := by
        intro e he; simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        cases e with | inl _ => exact he | inr i => exact Or.inl he.2
      have h0_lo := weakReach_mono hsub1 (hpath_seg 0 lo (Nat.zero_le _) (by omega))
      have hsub2 : (Finset.univ.filter fun e : DsArc s =>
            match e with | Sum.inr i => hi ≤ i.1 ∧ i.1 < 2 * s | Sum.inl _ => False) ⊆ S₂ := by
        intro e he; simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        cases e with | inl _ => exact he | inr i => exact Or.inr he.1
      have hhi_2s := weakReach_mono hsub2 (hpath_seg hi (2 * s) (by dsimp only [hi]; omega) (by omega))
      have hwrap : (Ds s).WeakReach S₂ (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨2 * s, by omega⟩) := by
        let e : DsArc s := Sum.inr ⟨2 * s, by omega⟩
        have he : e ∈ S₂ := by
          simp only [S₂, e, Finset.mem_filter, Finset.mem_univ, true_and]; right; dsimp only [hi]; omega
        simpa [Ds, e] using (Ds s).weakReach_of_mem he
      exact weakReach_trans (weakReach_symm h0_lo) (weakReach_trans hwrap (weakReach_symm hhi_2s))
    -- One of `lo, hi` is `a`, the other is `b`, so `Z` separates `lo` and `hi` along both `S₁` and `S₂`.
    have hsep : (Sum.inl ⟨lo, by omega⟩ ∈ Z ∧ Sum.inl ⟨hi, by omega⟩ ∉ Z) ∨
        (Sum.inl ⟨hi, by omega⟩ ∈ Z ∧ Sum.inl ⟨lo, by omega⟩ ∉ Z) := by
      by_cases h : a.1 ≤ b.1
      · left
        have hlo_eq : (Sum.inl ⟨lo, by omega⟩ : DsVert s) = Sum.inl a :=
          congrArg Sum.inl (Fin.ext (min_eq_left h))
        have hhi_eq : (Sum.inl ⟨hi, by omega⟩ : DsVert s) = Sum.inl b :=
          congrArg Sum.inl (Fin.ext (max_eq_right h))
        exact ⟨hlo_eq ▸ haZ, hhi_eq ▸ hbZ⟩
      · right
        have h' : b.1 ≤ a.1 := by omega
        have hlo_eq : (Sum.inl ⟨lo, by omega⟩ : DsVert s) = Sum.inl b :=
          congrArg Sum.inl (Fin.ext (min_eq_right h'))
        have hhi_eq : (Sum.inl ⟨hi, by omega⟩ : DsVert s) = Sum.inl a :=
          congrArg Sum.inl (Fin.ext (max_eq_left h'))
        exact ⟨hhi_eq ▸ haZ, hlo_eq ▸ hbZ⟩
    have hex1 : ((Ds s).cut Z ∩ S₁).Nonempty := by
      rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (Ds s).exists_cut_arc_of_weakReach hreach1 h1 h2
      · exact (Ds s).exists_cut_arc_of_weakReach (weakReach_symm hreach1) h1 h2
    have hex2 : ((Ds s).cut Z ∩ S₂).Nonempty := by
      rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (Ds s).exists_cut_arc_of_weakReach hreach2 h1 h2
      · exact (Ds s).exists_cut_arc_of_weakReach (weakReach_symm hreach2) h1 h2
    rcases hex1 with ⟨e₁, he₁⟩
    rcases hex2 with ⟨e₂, he₂⟩
    rw [Finset.mem_inter] at he₁ he₂
    have hne : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp hS_disj he₁.2 (h ▸ he₂.2)
    have hsub : ({e₁, e₂} : Finset (DsArc s)) ⊆ (Ds s).cut Z ∩ S := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact Finset.mem_inter.mpr ⟨he₁.1, hS₁_sub he₁.2⟩
      · rw [Finset.mem_singleton.mp he']; exact Finset.mem_inter.mpr ⟨he₂.1, hS₂_sub he₂.2⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at hcard
  -- Now prove `cutDeg Z ≥ 3` for every shore `Z` of `Ds s`.
  intro Z hZ
  by_cases h1 : (Z ∩ Iᶜ).Nonempty
  · by_cases h2 : (Zᶜ ∩ Iᶜ).Nonempty
    · have hS2 := hcycle_ge2 Z h1 h2
      rcases hT₁.cut_inter_nonempty hZ with ⟨et, het⟩
      have hdisj_ST : Disjoint ((Ds s).cut Z ∩ S) ((Ds s).cut Z ∩ T₁) := by
        rw [Finset.disjoint_left]; intro e he1 he2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp he1).2).2 (Finset.mem_inter.mp he2).2
      have hsub : ((Ds s).cut Z ∩ S) ∪ ((Ds s).cut Z ∩ T₁) ⊆ (Ds s).cut Z :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj_ST] at hcard
      have ht1 : 1 ≤ ((Ds s).cut Z ∩ T₁).card := Finset.card_pos.mpr ⟨et, het⟩
      unfold Digraph.cutDeg
      omega
    · -- `Zᶜ ⊆ I`, pick any `v_j ∈ Zᶜ`: all 3 arcs incident to `v_j` go to `Iᶜ ⊆ Z`!
      rw [Finset.not_nonempty_iff_eq_empty] at h2
      have hZcI : Zᶜ ⊆ I := by
        intro v hv; by_contra hnI
        have : v ∈ Zᶜ ∩ Iᶜ := Finset.mem_inter.mpr ⟨hv, Finset.mem_compl.mpr hnI⟩
        rw [h2] at this; exact Finset.notMem_empty v this
      rcases (isShore_iff.mp hZ).2 with ⟨v, hvZc⟩
      have hvI : v ∈ I := hZcI hvZc
      cases v with
      | inl _ => simp [I] at hvI
      | inr j =>
        have hnotZ : Sum.inr j ∉ Z := Finset.mem_compl.mp hvZc
        have hcore_in_Z : ∀ i : Fin (2 * s + 1), Sum.inl i ∈ Z := by
          intro i; by_contra hni
          have : Sum.inl i ∈ I := hZcI (Finset.mem_compl.mpr hni)
          simp [I] at this
        let e0 : DsArc s := Sum.inl (j, ⟨0, by omega⟩)
        let e1 : DsArc s := Sum.inl (j, ⟨1, by omega⟩)
        let e2 : DsArc s := Sum.inl (j, ⟨2, by omega⟩)
        have hsub : ({e0, e1, e2} : Finset (DsArc s)) ⊆ (Ds s).cut Z := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | he'
          · exact Digraph.mem_cut.mpr (Or.inl ⟨by simpa [Ds, e0] using hcore_in_Z _, by simpa [Ds, e0] using hnotZ⟩)
          · rcases Finset.mem_insert.mp he' with rfl | he''
            · exact Digraph.mem_cut.mpr (Or.inl ⟨by simpa [Ds, e1] using hcore_in_Z _, by simpa [Ds, e1] using hnotZ⟩)
            · rw [Finset.mem_singleton.mp he'']
              exact Digraph.mem_cut.mpr (Or.inr ⟨by simpa [Ds, e2] using hnotZ, by simpa [Ds, e2] using hcore_in_Z _⟩)
        have hcard3 : ({e0, e1, e2} : Finset (DsArc s)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp [e0, e1, e2]
        simpa [Digraph.cutDeg, hcard3] using Finset.card_le_card hsub
  · -- `Z ⊆ I`, pick any `v_j ∈ Z`: all 3 arcs incident to `v_j` go to `Iᶜ ⊆ Zᶜ`!
    rw [Finset.not_nonempty_iff_eq_empty] at h1
    have hZI : Z ⊆ I := by
      intro v hv; by_contra hnI
      have : v ∈ Z ∩ Iᶜ := Finset.mem_inter.mpr ⟨hv, Finset.mem_compl.mpr hnI⟩
      rw [h1] at this; exact Finset.notMem_empty v this
    rcases hZ.1 with ⟨v, hvZ⟩
    have hvI : v ∈ I := hZI hvZ
    cases v with
    | inl _ => simp [I] at hvI
    | inr j =>
      have hcore_not_Z : ∀ i : Fin (2 * s + 1), Sum.inl i ∉ Z := by
        intro i hi
        have : Sum.inl i ∈ I := hZI hi
        simp [I] at this
      let e0 : DsArc s := Sum.inl (j, ⟨0, by omega⟩)
      let e1 : DsArc s := Sum.inl (j, ⟨1, by omega⟩)
      let e2 : DsArc s := Sum.inl (j, ⟨2, by omega⟩)
      have hsub : ({e0, e1, e2} : Finset (DsArc s)) ⊆ (Ds s).cut Z := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact Digraph.mem_cut.mpr (Or.inr ⟨by simpa [Ds, e0] using hcore_not_Z _, by simpa [Ds, e0] using hvZ⟩)
        · rcases Finset.mem_insert.mp he' with rfl | he''
          · exact Digraph.mem_cut.mpr (Or.inr ⟨by simpa [Ds, e1] using hcore_not_Z _, by simpa [Ds, e1] using hvZ⟩)
          · rw [Finset.mem_singleton.mp he'']
            exact Digraph.mem_cut.mpr (Or.inl ⟨by simpa [Ds, e2] using hvZ, by simpa [Ds, e2] using hcore_not_Z _⟩)
      have hcard3 : ({e0, e1, e2} : Finset (DsArc s)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp [e0, e1, e2]
      simpa [Digraph.cutDeg, hcard3] using Finset.card_le_card hsub

/-- `{x_0}` is a dicut shore of `D_s` (`s ≥ 1`) with boundary size `3`. -/
lemma Ds_x0_dicut {s : ℕ} (hs : 1 ≤ s) :
    (Ds s).IsDicutShore ({Sum.inl ⟨0, by omega⟩} : Finset (DsVert s)) ∧
    (Ds s).cutDeg ({Sum.inl ⟨0, by omega⟩} : Finset (DsVert s)) = 3 := by
  let x₀ : DsVert s := Sum.inl ⟨0, by omega⟩
  have hshore : IsShore ({x₀} : Finset (DsVert s)) := by
    refine isShore_iff.mpr ⟨Finset.singleton_nonempty x₀, ⟨Sum.inr ⟨0, hs⟩, Finset.mem_compl.mpr ?_⟩⟩
    simp [x₀]
  have hin0 : (Ds s).inDeg {x₀} = 0 := by
    rw [Digraph.inDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [Digraph.inArcs, Finset.mem_filter] at he
    have hh := Finset.mem_singleton.mp he.2.2
    cases e with
    | inl p =>
      rcases p with ⟨j, slot⟩
      dsimp only [Ds] at hh
      split_ifs at hh
      · have h0 := congrArg (fun x => match x with | Sum.inl a => a.1 | Sum.inr _ => 0) hh
        dsimp only [x₀] at h0; omega
    | inr i =>
      dsimp only [Ds] at hh
      split_ifs at hh
      · have h0 := congrArg (fun x => match x with | Sum.inl a => a.1 | Sum.inr _ => 0) hh
        dsimp only [x₀] at h0; omega
      · have h0 := congrArg (fun x => match x with | Sum.inl a => a.1 | Sum.inr _ => 0) hh
        dsimp only [x₀] at h0; omega
  let e0 : DsArc s := Sum.inl (⟨0, hs⟩, ⟨0, by omega⟩)
  let e1 : DsArc s := Sum.inr ⟨0, by omega⟩
  let e2 : DsArc s := Sum.inr ⟨2 * s, by omega⟩
  have hout_eq : (Ds s).outArcs {x₀} = {e0, e1, e2} := by
    ext e
    simp only [Digraph.outArcs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_insert]
    constructor
    · intro ⟨ht, _⟩
      cases e with
      | inl p =>
        rcases p with ⟨j, slot⟩
        dsimp only [Ds] at ht
        split_ifs at ht with h0 h1
        · left
          have hj : j = ⟨0, hs⟩ := by
            have h := congrArg (fun x => match x with | Sum.inl a => a.1 | Sum.inr _ => 0) ht
            dsimp only [x₀] at h
            exact Fin.ext (by dsimp; omega)
          have hsl : slot = ⟨0, by omega⟩ := Fin.ext h0
          simp [e0, hj, hsl]
        · exfalso
          have h := congrArg (fun x => match x with | Sum.inl a => a.1 | Sum.inr _ => 0) ht
          dsimp only [x₀] at h; omega
      | inr i =>
        dsimp only [Ds] at ht
        split_ifs at ht with hlt
        · right; left
          have hi : i = ⟨0, by omega⟩ := by
            have h := congrArg (fun x => match x with | Sum.inl a => a.1 | Sum.inr _ => 0) ht
            dsimp only [x₀] at h; exact Fin.ext h
          simp [e1, hi]
        · right; right
          have hi : i = ⟨2 * s, by omega⟩ := Fin.ext (by dsimp; omega)
          simp [e2, hi]
    · rintro (rfl | rfl | rfl)
      · simp [Ds, e0, x₀]
      · have hlt : 0 < 2 * s := by omega
        simp [Ds, e1, x₀, hlt]
      · simp [Ds, e2, x₀]; omega
  have hcard3 : ({e0, e1, e2} : Finset (DsArc s)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; have := congrArg (fun x => match x with | Sum.inr a => a.1 | Sum.inl _ => 0) h
      dsimp [e1, e2] at this; omega
    · simp [e0, e1, e2]
  have hout3 : (Ds s).outDeg {x₀} = 3 := by rw [Digraph.outDeg, hout_eq, hcard3]
  refine ⟨⟨⟨hshore, hin0⟩, by rw [hout3]; decide⟩, ?_⟩
  rw [(Ds s).cutDeg_eq_outDeg_of_inDeg_zero hin0, hout3]

/-- Summary theorem for the explicit family `D_s` (`s ≥ 2`) in Theorem 2(c). -/
theorem thm_Ds_family {s : ℕ} (hs : 2 ≤ s) :
    Fintype.card (DsVert s) = 3 * s + 1 ∧
    Fintype.card (DsArc s) = 5 * s + 1 ∧
    Fintype.card (DsArc s) < 2 * Fintype.card (DsVert s) - 2 ∧
    (Ds s).IsEdgeConnected 3 ∧
    (Ds s).HasDicut ∧
    (Ds s).tau = 3 ∧
    (Ds s).nu = 3 ∧
    (¬ ∃ T₁ T₂ : Finset (DsArc s),
      (Ds s).IsSpanningTree T₁ ∧ (Ds s).IsSpanningTree T₂ ∧ Disjoint T₁ T₂) := by
  have hs1 : 1 ≤ s := by omega
  have h3ec := Ds_edge_connected hs1
  rcases Ds_x0_dicut hs1 with ⟨hdic, hcut3⟩
  have hHas : (Ds s).HasDicut := ⟨_, hdic⟩
  have htau_ge : 3 ≤ (Ds s).tau := Digraph.edgeConnected_le_tau hHas h3ec
  have htau_le : (Ds s).tau ≤ 3 := le_trans ((Ds s).tau_le_cutDeg hdic) (le_of_eq hcut3)
  have htau : (Ds s).tau = 3 := le_antisymm htau_le htau_ge
  let T₁ : Finset (DsArc s) := Finset.univ.filter (fun e : DsArc s => e.isLeft)
  let I : Finset (DsVert s) := Finset.univ.filter (fun v : DsVert s => v.isRight)
  have hpack3 : (Ds s).PacksDijoins 3 := by
    refine thm_mixed_is_w2plus (Ds s) (fun U hU => h3ec U hU.1.1) I ?_ ?_ T₁
      (Ds_tree_isSpanningTree s) ?_ ?_
    · -- `I` is an independent set.
      intro e ⟨ht, hh⟩
      cases e with
      | inl p =>
        rcases p with ⟨j, slot⟩
        dsimp only [Ds] at ht hh
        split_ifs at ht hh <;> simp [I] at ht hh
      | inr i =>
        dsimp only [Ds] at ht
        split_ifs at ht <;> simp [I] at ht
    · -- Every vertex in `I` is mixed (`d⁺ ≥ 1`, `d⁻ ≥ 1`).
      intro v hv
      cases v with
      | inl _ => simp [I] at hv
      | inr j =>
        constructor
        · refine Finset.card_pos.mpr ⟨Sum.inl (j, ⟨2, by omega⟩), ?_⟩
          simp [Digraph.outArcs, Ds]
        · refine Finset.card_pos.mpr ⟨Sum.inl (j, ⟨0, by omega⟩), ?_⟩
          simp [Digraph.inArcs, Ds]
    · -- Every arc incident to `I` lies in `T₁`.
      intro e hinc
      cases e with
      | inl _ => simp [T₁]
      | inr i =>
        exfalso
        rcases hinc with ht | hh
        · dsimp only [Ds] at ht; split_ifs at ht <;> simp [I] at ht
        · dsimp only [Ds] at hh; split_ifs at hh <;> simp [I] at hh
    · -- `S = Finset.univ \ T₁` is weakly connected on `Iᶜ`.
      intro u hu v hv
      have hfrom0 : ∀ a : ℕ, (ha : a < 2 * s + 1) →
          (Ds s).WeakReach (Finset.univ \ T₁) (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨a, ha⟩) := by
        intro a
        induction a with
        | zero => intro _; exact weakReach_refl _ _ _
        | succ m ih =>
          intro hm
          have h1 := ih (by omega)
          have hlt : m < 2 * s := by omega
          have he : (Sum.inr ⟨m, by omega⟩ : DsArc s) ∈ Finset.univ \ T₁ := by
            simp [T₁]
          have hstep : (Ds s).WeakReach (Finset.univ \ T₁)
              (Sum.inl ⟨m, by omega⟩) (Sum.inl ⟨m + 1, hm⟩) := by
            simpa [Ds, hlt] using (Ds s).weakReach_of_mem he
          exact weakReach_trans h1 hstep
      cases u with
      | inr _ => exact ((Finset.mem_compl.mp hu) (by simp [I])).elim
      | inl a =>
        cases v with
        | inr _ => exact ((Finset.mem_compl.mp hv) (by simp [I])).elim
        | inl b =>
          exact weakReach_trans (weakReach_symm (hfrom0 a.1 a.2)) (hfrom0 b.1 b.2)
  have hnu_ge : 3 ≤ (Ds s).nu := (Digraph.le_nu_iff hHas).mpr hpack3
  have hnu_le : (Ds s).nu ≤ 3 := le_trans (Digraph.nu_le_tau hHas) (le_of_eq htau)
  have hnu : (Ds s).nu = 3 := le_antisymm hnu_le hnu_ge
  exact ⟨Ds_card_V s, Ds_card_E s, by rw [Ds_card_V, Ds_card_E]; omega,
    h3ec, hHas, htau, hnu, Ds_not_two_trees hs⟩

end Theorem2c

/-! ### Corollary 2.1: Consequences of spanning-tree peeling and Tutte-Nash-Williams -/

section Corollary21

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] [Fintype E] in
/-- Lifting a spanning tree of `D.delLoops` to a spanning tree of `D`. -/
lemma delLoops_spanningTree_lift (D : Digraph V E) {T : Finset {e : E // D.tail e ≠ D.head e}}
    (hT : D.delLoops.IsSpanningTree T) : D.IsSpanningTree (T.image Subtype.val) := by
  refine ⟨?_, ?_⟩
  · intro u v
    have hr := hT.1 u v
    induction hr with
    | refl => exact weakReach_refl D _ u
    | tail _ hstep ih =>
      rcases hstep with ⟨a, ha, hdir⟩
      exact Relation.ReflTransGen.tail ih ⟨a.1, Finset.mem_image_of_mem _ ha, hdir⟩
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact hT.2

/-- Corollary 2.1(i): if `τ(D) ≥ 3` and `D` contains two edge-disjoint spanning trees, then
`ν(D) ≥ 3`. -/
theorem cor_two_trees_nu3 (D : Digraph V E) (hD : D.HasDicut) (hτ : 3 ≤ D.tau)
    (T₁ T₂ : Finset E) (hT₁ : D.IsSpanningTree T₁) (hT₂ : D.IsSpanningTree T₂)
    (hdisj : Disjoint T₁ T₂) : 3 ≤ D.nu := by
  rw [Digraph.le_nu_iff hD]
  have hdicut : ∀ I : Finset V, D.IsDicutShore I → 3 ≤ (D.cut I ∩ Finset.univ).card := by
    intro I hI
    rw [Finset.inter_univ]
    exact le_trans hτ (D.tau_le_cutDeg hI)
  rcases thm_tree_peeling D 3 (by omega) Finset.univ hdicut
      ⟨![T₁, T₂], fun i => by fin_cases i <;> exact ⟨Finset.subset_univ _, ‹_›⟩,
        fun i j hij => by
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · exact hdisj
          · exact hdisj.symm
          · exact (hij rfl).elim⟩ with ⟨J, hJ, hJ_disj⟩
  exact ⟨J, fun i => (hJ i).2, hJ_disj⟩

/-- Corollary 2.1(ii): if `D` is `2s`-edge-connected (`s ≥ 1`) and has a dicut, then
`ν(D) ≥ s + 1`. -/
theorem cor_2s_edge_connected (D : Digraph V E) (s : ℕ) (hs : 1 ≤ s)
    (h2s : D.IsEdgeConnected (2 * s)) (hD : D.HasDicut) : s + 1 ≤ D.nu := by
  have hne : Nonempty V := by
    rcases hD with ⟨I, hI⟩; rcases hI.1.1.1 with ⟨v, _⟩; exact ⟨v⟩
  have hpart : ∀ P : Finset (Finset V), IsPartition P →
      s * (P.card - 1) ≤ D.delLoops.crossingCount P := by
    intro P hP
    by_cases hP1 : P.card ≤ 1
    · have : P.card - 1 = 0 := by omega
      rw [this, mul_zero]; exact Nat.zero_le _
    · have hsum := D.delLoops.sum_cutDeg_partition hP
      have hge : ∑ S ∈ P, (2 * s) ≤ ∑ S ∈ P, D.delLoops.cutDeg S := by
        refine Finset.sum_le_sum fun S hSP => ?_
        rw [D.delLoops_cutDeg S]
        have hS_shore : IsShore S := by
          refine isShore_iff.mpr ⟨hP.1 S hSP, ?_⟩
          have hP2 : 1 < P.card := by omega
          rcases Finset.exists_mem_ne hP2 S with ⟨S', hS'P, hneS⟩
          rcases hP.1 S' hS'P with ⟨v, hv⟩
          exact ⟨v, Finset.mem_compl.mpr (Finset.disjoint_right.mp (hP.2.1 hSP hS'P hneS.symm) hv)⟩
        exact h2s S hS_shore
      rw [Finset.sum_const, smul_eq_mul, hsum] at hge
      have hmul : P.card * (2 * s) = 2 * (s * P.card) := by ring
      have hsub : s * (P.card - 1) ≤ s * P.card := Nat.mul_le_mul_left s (Nat.sub_le _ _)
      omega
  rcases thm_tutte_nash_williams D.delLoops s hpart with ⟨T', hT', hT'_disj⟩
  rw [Digraph.le_nu_iff hD]
  have hdicut : ∀ I : Finset V, D.IsDicutShore I → s + 1 ≤ (D.cut I ∩ Finset.univ).card := by
    intro I hI
    rw [Finset.inter_univ]
    have h2 := h2s I hI.1.1
    unfold Digraph.cutDeg at h2
    omega
  have hT_pack : ∃ T : Fin ((s + 1) - 1) → Finset E,
      (∀ i, T i ⊆ Finset.univ ∧ D.IsSpanningTree (T i)) ∧
      Pairwise (fun i j => Disjoint (T i) (T j)) := by
    refine ⟨fun i => (T' ⟨i.1, by omega⟩).image Subtype.val, ?_, ?_⟩
    · intro i
      exact ⟨Finset.subset_univ _, delLoops_spanningTree_lift D (hT' ⟨i.1, by omega⟩)⟩
    · intro i j hij
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨a₂, ha₂, hEq⟩
      have hne' : (⟨i.1, by omega⟩ : Fin s) ≠ ⟨j.1, by omega⟩ := fun h =>
        hij (Fin.ext (congrArg Fin.val h))
      exact Finset.disjoint_left.mp (hT'_disj hne') ha₁ (Subtype.ext hEq ▸ ha₂)
  rcases thm_tree_peeling D (s + 1) (by omega) Finset.univ hdicut hT_pack with ⟨J, hJ, hJ_disj⟩
  exact ⟨J, fun i => (hJ i).2, hJ_disj⟩

/-- Specialization of Corollary 2.1(ii) at `s = 2`: every 4-edge-connected digraph with a dicut
satisfies `ν(D) ≥ 3`. -/
theorem cor_4ec_nu3 (D : Digraph V E) (h4 : D.IsEdgeConnected 4) (hD : D.HasDicut) : 3 ≤ D.nu :=
  cor_2s_edge_connected D 2 (by omega) h4 hD

/-- Specialization of Corollary 2.1(ii) at `s = 3`: every 6-edge-connected digraph with a dicut
satisfies `ν(D) ≥ 4`. -/
theorem cor_6ec_nu4 (D : Digraph V E) (h6 : D.IsEdgeConnected 6) (hD : D.HasDicut) : 4 ≤ D.nu :=
  cor_2s_edge_connected D 3 (by omega) h6 hD

/-- Corollary 2.1(iii): if `D` is 3-edge-connected, `τ(D) ≥ 3`, and `D` has at most five pairwise
disjoint 3-edge shores (including singleton degree-3 vertices), then `D` packs two disjoint spanning
trees and hence `ν(D) ≥ 3`. -/
theorem cor_at_most_five_3shores (D : Digraph V E)
    (h3 : D.IsEdgeConnected 3) (hD : D.HasDicut) (hτ : 3 ≤ D.tau)
    (hfives : ∀ F : Finset (Finset V),
      (∀ S ∈ F, IsShore S ∧ D.cutDeg S = 3) →
      (∀ S₁ ∈ F, ∀ S₂ ∈ F, S₁ ≠ S₂ → Disjoint S₁ S₂) →
      F.card ≤ 5) :
    (∃ T₁ T₂ : Finset E, D.IsSpanningTree T₁ ∧ D.IsSpanningTree T₂ ∧ Disjoint T₁ T₂) ∧
    3 ≤ D.nu := by
  classical
  have hne : Nonempty V := by
    rcases hD with ⟨I, hI⟩; rcases hI.1.1.1 with ⟨v, _⟩; exact ⟨v⟩
  have hpart : ∀ P : Finset (Finset V), IsPartition P →
      2 * (P.card - 1) ≤ D.delLoops.crossingCount P := by
    intro P hP
    by_cases hP1 : P.card ≤ 1
    · have : P.card - 1 = 0 := by omega
      rw [this, mul_zero]; exact Nat.zero_le _
    · have hS_shore : ∀ S ∈ P, IsShore S := by
        intro S hSP
        refine isShore_iff.mpr ⟨hP.1 S hSP, ?_⟩
        rcases Finset.exists_mem_ne (by omega : 1 < P.card) S with ⟨S', hS'P, hneS⟩
        rcases hP.1 S' hS'P with ⟨v, hv⟩
        exact ⟨v, Finset.mem_compl.mpr (Finset.disjoint_right.mp (hP.2.1 hSP hS'P hneS.symm) hv)⟩
      let F : Finset (Finset V) := P.filter (fun S => D.cutDeg S = 3)
      have hF_le5 : F.card ≤ 5 := by
        refine hfives F ?_ ?_
        · intro S hSF
          rcases Finset.mem_filter.mp hSF with ⟨hSP, h3S⟩
          exact ⟨hS_shore S hSP, h3S⟩
        · intro S₁ h₁ S₂ h₂ hne'
          exact hP.2.1 (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne'
      have hsum := D.delLoops.sum_cutDeg_partition hP
      have hge : ∑ S ∈ P, (4 : ℕ) ≤ ∑ S ∈ P, (D.delLoops.cutDeg S + if S ∈ F then 1 else 0) := by
        refine Finset.sum_le_sum fun S hSP => ?_
        rw [D.delLoops_cutDeg S]
        have h3S := h3 S (hS_shore S hSP)
        by_cases hSF : S ∈ F
        · simp only [hSF, ↓reduceIte]; omega
        · have hne3 : D.cutDeg S ≠ 3 := fun h => hSF (Finset.mem_filter.mpr ⟨hSP, h⟩)
          simp only [hSF, ↓reduceIte]; omega
      rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, hsum,
          Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at hge
      have hFb : ({S ∈ P | D.cutDeg S = 3} : Finset (Finset V)).card ≤ 5 := hF_le5
      omega
  rcases thm_tutte_nash_williams D.delLoops 2 hpart with ⟨T', hT', hT'_disj⟩
  let T₁ : Finset E := (T' 0).image Subtype.val
  let T₂ : Finset E := (T' 1).image Subtype.val
  have hT₁ : D.IsSpanningTree T₁ := delLoops_spanningTree_lift D (hT' 0)
  have hT₂ : D.IsSpanningTree T₂ := delLoops_spanningTree_lift D (hT' 1)
  have hdisj : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨a₂, ha₂, hEq⟩
    exact Finset.disjoint_left.mp (hT'_disj (by decide : (0 : Fin 2) ≠ 1)) ha₁ (Subtype.ext hEq ▸ ha₂)
  exact ⟨⟨T₁, T₂, hT₁, hT₂, hdisj⟩, cor_two_trees_nu3 D hD hτ T₁ T₂ hT₁ hT₂ hdisj⟩

end Corollary21

end WoodallStrictQuarter
