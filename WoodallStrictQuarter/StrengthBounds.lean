module

public import WoodallStrictQuarter.Charging

@[expose] public section

namespace WoodallStrictQuarter

open Digraph

/-!
# Strength and High Edge-Connectivity Bounds (Section 7: Theorem 3)

This module proves Theorem 3 of `paper.tex`:
- `strength D`: the undirected multigraph strength
  `σ(G) = min { e_G(P) / (|P| - 1) : P partition of V with |P| ≥ 2 }`.
- **Theorem 3(a) (`thm_strength_bound`)**: if `D` is weakly connected with a dicut and
  `σ(D) > 1`, then `⌈(1/2 - 1/(2 σ(D))) τ(D)⌉ ≤ ν(D)`.
- **Theorem 3(b) (`thm_d_edge_connected_bound`)**: if `D` is `d`-edge-connected with `d ≥ 4`
  and has a dicut, then `⌊(1/2 - 1/d) τ(D)⌋ + 1 ≤ ν(D)`.
- Corollaries `cor_5_ec` (`⌊3 τ / 10⌋ + 1 ≤ ν`) and `cor_6_ec` (`⌊τ / 3⌋ + 1 ≤ ν`).
-/

section StrengthBounds

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

open Classical in
/-- Strength `σ(D) = min_{P partition, |P| ≥ 2} e_G(P) / (|P| - 1)` of the underlying multigraph
(`0` if `|V| ≤ 1`). -/
noncomputable def strength (D : Digraph V E) : ℝ :=
  let parts : Finset (Finset (Finset V)) :=
    Finset.univ.filter fun P => IsPartition P ∧ 2 ≤ P.card
  if h : parts.Nonempty then
    parts.inf' h fun P => (D.crossingCount P : ℝ) / ((P.card - 1 : ℕ) : ℝ)
  else 0

omit [DecidableEq E] in
lemma strength_mul_le_crossingCount (D : Digraph V E) {P : Finset (Finset V)}
    (hP : IsPartition P) (hP2 : 2 ≤ P.card) :
    strength D * ((P.card - 1 : ℕ) : ℝ) ≤ (D.crossingCount P : ℝ) := by
  classical
  let parts : Finset (Finset (Finset V)) :=
    Finset.univ.filter fun Q => IsPartition Q ∧ 2 ≤ Q.card
  have hPmem : P ∈ parts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP, hP2⟩
  have hne : parts.Nonempty := ⟨P, hPmem⟩
  have hle : strength D ≤ (D.crossingCount P : ℝ) / ((P.card - 1 : ℕ) : ℝ) := by
    unfold strength
    dsimp only
    split_ifs with hne'
    · exact Finset.inf'_le (fun Q => (D.crossingCount Q : ℝ) / ((Q.card - 1 : ℕ) : ℝ))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP, hP2⟩)
    · exact (hne' ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP, hP2⟩⟩).elim
  have hpos : (0 : ℝ) < ((P.card - 1 : ℕ) : ℝ) := by
    have : 0 < P.card - 1 := by omega
    exact_mod_cast this
  exact (le_div_iff₀ hpos).mp hle

omit [Fintype E] [DecidableEq E] in
/-- Components of any spanning subgraph `H` form a partition of `V`. -/
lemma isPartition_comps (D : Digraph V E) (H : Finset E) : IsPartition (D.comps H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Z hZ
    rcases Finset.mem_image.mp hZ with ⟨u, _, rfl⟩
    exact ⟨u, D.self_mem_compOf H u⟩
  · intro A hA B hB hAB
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro v hvA hvB
    rcases Finset.mem_image.mp hA with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨w, _, rfl⟩
    have h1 : D.compOf H u = D.compOf H v := compOf_eq_iff.mpr (mem_compOf_iff.mp hvA)
    have h2 : D.compOf H w = D.compOf H v := compOf_eq_iff.mpr (mem_compOf_iff.mp hvB)
    exact hAB (h1.trans h2.symm)
  · ext v
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨D.compOf H v, Finset.mem_image_of_mem _ (Finset.mem_univ v), D.self_mem_compOf H v⟩

omit [DecidableEq E] in
/-- Every arc crossing between distinct components of `lightEdges w l` is heavy (`w e ≥ l`). -/
lemma crossingCount_comps_light_le_heavy (D : Digraph V E) (w : E → ℕ) (l : ℕ) :
    D.crossingCount (D.comps (lightEdges w l)) ≤ (heavyEdges w l).card := by
  refine Finset.card_le_card fun e he => ?_
  have hcross := (Finset.mem_filter.mp he).2
  have hnotL : e ∉ lightEdges w l := by
    intro heL
    have hcomp_mem : D.compOf (lightEdges w l) (D.tail e) ∈ D.comps (lightEdges w l) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact hcross _ hcomp_mem ⟨D.self_mem_compOf _ _, mem_compOf_iff.mpr (weakReach_of_mem heL)⟩
  have hge : l ≤ w e := by
    by_contra hlt
    exact hnotL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩

/-- Shared integer load lower bound `τ * L_0 ≤ 2 * W` for single-root rows on a weakly connected
digraph. -/
lemma tau_mul_mass_le_two_totalWeight {D : Digraph V E} (hconn : D.IsWeaklyConnectedGraph)
    {Rrows Brows : Finset (Finset V)}
    (hR_id : ∀ I ∈ Rrows, D.IsIdealShore I)
    (hB_fl : ∀ F ∈ Brows, D.IsFilterShore F)
    {kR kB : Finset V → ℕ}
    (hRsupp : ∀ U, U ∉ Rrows → kR U = 0)
    (hBsupp : ∀ U, U ∉ Brows → kB U = 0) :
    D.tau * (∑ I ∈ Rrows, kR I + ∑ F ∈ Brows, kB F) ≤ 2 * ∑ e : E, natWeight D kR kB e := by
  let w := natWeight D kR kB
  let r := natRedLoad D kR
  let s := natBlueLoad D kB
  have hrowR : ∀ I ∈ Rrows, D.tau * kR I ≤ D.outDeg I * kR I := by
    intro I hI
    have hId := hR_id I hI
    have hout_pos : 0 < D.outDeg I := by
      rw [← D.cutDeg_eq_outDeg_of_inDeg_zero hId.2]
      rcases (D.isWeaklyConnected_iff_cut_inter_nonempty Finset.univ).mp hconn I hId.1 with ⟨e, he⟩
      exact Finset.card_pos.mpr ⟨e, (Finset.mem_inter.mp he).1⟩
    have htau_le := D.tau_le_cutDeg ⟨hId, hout_pos⟩
    rw [D.cutDeg_eq_outDeg_of_inDeg_zero hId.2] at htau_le
    exact Nat.mul_le_mul_right _ htau_le
  have hrowB : ∀ F ∈ Brows, D.tau * kB F ≤ D.inDeg F * kB F := by
    intro F hF
    have hFl := hB_fl F hF
    have hFc : D.IsIdealShore Fᶜ := Digraph.isFilterShore_iff_isIdealShore_compl.mp hFl
    have hout_pos : 0 < D.outDeg Fᶜ := by
      rw [← D.cutDeg_eq_outDeg_of_inDeg_zero hFc.2]
      rcases (D.isWeaklyConnected_iff_cut_inter_nonempty Finset.univ).mp hconn Fᶜ hFc.1 with ⟨e, he⟩
      exact Finset.card_pos.mpr ⟨e, (Finset.mem_inter.mp he).1⟩
    have htau_le := D.tau_le_cutDeg ⟨hFc, hout_pos⟩
    rw [Digraph.cutDeg_compl, D.cutDeg_eq_inDeg_of_outDeg_zero hFl.2] at htau_le
    exact Nat.mul_le_mul_right _ htau_le
  have hsum_r : ∑ I ∈ Rrows, D.outDeg I * kR I = ∑ e : E, r e := by
    have hsub : ∑ I ∈ Rrows, D.outDeg I * kR I = ∑ I : Finset V, D.outDeg I * kR I :=
      Finset.sum_subset (Finset.subset_univ _) fun I _ hI => by rw [hRsupp I hI, mul_zero]
    rw [hsub]
    have h1 : ∀ I : Finset V, D.outDeg I * kR I = ∑ e : E, if e ∈ D.outArcs I then kR I else 0 := by
      intro I; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul]; rfl
    rw [Finset.sum_congr rfl fun I _ => h1 I, Finset.sum_comm]
    rfl
  have hsum_s : ∑ F ∈ Brows, D.inDeg F * kB F = ∑ e : E, s e := by
    have hsub : ∑ F ∈ Brows, D.inDeg F * kB F = ∑ F : Finset V, D.inDeg F * kB F :=
      Finset.sum_subset (Finset.subset_univ _) fun F _ hF => by rw [hBsupp F hF, mul_zero]
    rw [hsub]
    have h1 : ∀ F : Finset V, D.inDeg F * kB F = ∑ e : E, if e ∈ D.inArcs F then kB F else 0 := by
      intro F; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul]; rfl
    rw [Finset.sum_congr rfl fun F _ => h1 F, Finset.sum_comm]
    rfl
  have hle_rs : ∑ e : E, r e + ∑ e : E, s e ≤ 2 * ∑ e : E, w e := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have hr : r e ≤ w e := le_max_left _ _
    have hs : s e ≤ w e := le_max_right _ _
    omega
  calc D.tau * (∑ I ∈ Rrows, kR I + ∑ F ∈ Brows, kB F)
      = ∑ I ∈ Rrows, D.tau * kR I + ∑ F ∈ Brows, D.tau * kB F := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ I ∈ Rrows, D.outDeg I * kR I + ∑ F ∈ Brows, D.inDeg F * kB F :=
        Nat.add_le_add (Finset.sum_le_sum hrowR) (Finset.sum_le_sum hrowB)
    _ = ∑ e : E, r e + ∑ e : E, s e := by rw [hsum_r, hsum_s]
    _ ≤ 2 * ∑ e : E, w e := hle_rs

/-- **Theorem 3(a) (Strength Bound):**
For every weakly connected finite digraph `D` having a dicut with undirected strength
`σ = strength D > 1`,
`⌈(1/2 - 1/(2 σ)) * τ(D)⌉₊ ≤ ν(D)`. -/
theorem thm_strength_bound (D : Digraph V E)
    (hconn : D.IsWeaklyConnectedGraph) (hD : D.HasDicut) (hσ : 1 < strength D) :
    Nat.ceil ((1 / 2 - 1 / (2 * strength D)) * (D.tau : ℝ)) ≤ D.nu := by
  classical
  rcases hD with ⟨I₀, hI₀⟩
  rcases hI₀.1.1.1 with ⟨o, _⟩
  have : Nonempty V := ⟨o⟩
  have hD' : D.HasDicut := ⟨I₀, hI₀⟩
  let Rrows : Finset (Finset V) := Finset.univ.filter fun I => D.IsIdealShore I ∧ o ∉ I
  let Brows : Finset (Finset V) := Finset.univ.filter fun F => D.IsFilterShore F ∧ o ∉ F
  let h : ℝ := (1 / 2 - 1 / (2 * strength D)) * (D.tau : ℝ)
  have hσ_pos : 0 < strength D := by linarith
  -- Dual inequality `(1/2 - 1/(2σ)) τ L_0 ≤ treeReserve` on real masses via homogeneous lift!
  let f : ((Finset V → ℝ) × (Finset V → ℝ)) → ℝ :=
    fun m => h * (∑ I ∈ Rrows, m.1 I + ∑ F ∈ Brows, m.2 F)
  let g : ((Finset V → ℝ) × (Finset V → ℝ)) → ℝ := fun m => treeReserve D m.1 m.2
  have hdual_real : ∀ mR mB : Finset V → ℝ,
      (∀ U, 0 ≤ mR U) → (∀ U, U ∉ Rrows → mR U = 0) →
      (∀ U, 0 ≤ mB U) → (∀ U, U ∉ Brows → mB U = 0) →
      f (mR, mB) ≤ g (mR, mB) := by
    refine lift_nat_to_real_support Rrows Brows f g ?_ ?_ ?_ ?_ ?_
    · exact continuous_const.mul
        ((continuous_finset_sum_real _ _ fun I _ => (continuous_apply I).comp continuous_fst).add
         (continuous_finset_sum_real _ _ fun F _ => (continuous_apply F).comp continuous_snd))
    · exact continuous_treeReserve D
    · intro c mR mB _
      dsimp only [f]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]; ring
    · intro c mR mB hc
      exact treeReserve_smul hconn hc mR mB
    · intro kR kB hkR hkB
      let w := natWeight D kR kB
      let M := natMaxWeight D kR kB
      have hM : ∀ e : E, w e ≤ M := fun e => natWeight_le_natMaxWeight D kR kB e
      have hKruskal := treeReserve_nat_eq_kruskal hconn kR kB
      dsimp only [f, g]
      rw [hKruskal.2]
      -- Per-level inequality: `(1 - 1/σ) m_l ≤ m_l - (n_l - 1)`.
      have hlevel : ∀ l ∈ Finset.Icc 1 M,
          (1 - 1 / strength D) * ((heavyEdges w l).card : ℝ) ≤
            (((heavyEdges w l).card - (D.numComps (lightEdges w l) - 1) : ℕ) : ℝ) := by
        intro l hl
        have hle := hKruskal.1 l hl
        rw [Nat.cast_sub hle]
        by_cases h2 : 2 ≤ D.numComps (lightEdges w l)
        · have hpart := isPartition_comps D (lightEdges w l)
          have hstr := strength_mul_le_crossingCount D hpart h2
          have hcross_le : (D.crossingCount (D.comps (lightEdges w l)) : ℝ) ≤
              ((heavyEdges w l).card : ℝ) := by
            exact_mod_cast crossingCount_comps_light_le_heavy D w l
          have hmul_le : strength D * ((D.numComps (lightEdges w l) - 1 : ℕ) : ℝ) ≤
              ((heavyEdges w l).card : ℝ) := le_trans hstr hcross_le
          have hdiv : ((D.numComps (lightEdges w l) - 1 : ℕ) : ℝ) ≤
              ((heavyEdges w l).card : ℝ) / strength D := (le_div_iff₀' hσ_pos).mpr hmul_le
          have hEq : (1 - 1 / strength D) * ((heavyEdges w l).card : ℝ) =
              ((heavyEdges w l).card : ℝ) - ((heavyEdges w l).card : ℝ) / strength D := by
            ring
          linarith
        · have hnc_pos := D.numComps_pos (lightEdges w l)
          have hnc1 : D.numComps (lightEdges w l) - 1 = 0 := by omega
          rw [hnc1, Nat.cast_zero, sub_zero]
          have hcoeff : 1 - 1 / strength D ≤ 1 := by
            have : 0 ≤ 1 / strength D := by positivity
            linarith
          nlinarith [Nat.cast_nonneg (α := ℝ) (heavyEdges w l).card]
      have hsum_lvl := Finset.sum_le_sum hlevel
      rw [← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum] at hsum_lvl
      have hW_eq : ∑ l ∈ Finset.Icc 1 M, (heavyEdges w l).card = ∑ e : E, w e :=
        (sum_eq_sum_heavy Finset.univ w M (fun e _ => hM e)).symm
      rw [hW_eq] at hsum_lvl
      have htauW := tau_mul_mass_le_two_totalWeight hconn
        (fun I hI => (Finset.mem_filter.mp hI).2.1)
        (fun F hF => (Finset.mem_filter.mp hF).2.1) hkR hkB
      have htauW_r : (D.tau : ℝ) * (∑ I ∈ Rrows, (kR I : ℝ) + ∑ F ∈ Brows, (kB F : ℝ)) ≤
          2 * ((∑ e : E, w e : ℕ) : ℝ) := by
        have h1 : ((D.tau * (∑ I ∈ Rrows, kR I + ∑ F ∈ Brows, kB F) : ℕ) : ℝ) ≤
            ((2 * ∑ e : E, w e : ℕ) : ℝ) := by exact_mod_cast htauW
        simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_sum] using h1
      have hcoeff_nn : 0 ≤ 1 - 1 / strength D := by
        have h1 : 1 / strength D ≤ 1 := (div_le_one hσ_pos).mpr (le_of_lt hσ)
        linarith
      have hhalf : h * (∑ I ∈ Rrows, (kR I : ℝ) + ∑ F ∈ Brows, (kB F : ℝ)) =
          ((1 - 1 / strength D) / 2) *
            ((D.tau : ℝ) * (∑ I ∈ Rrows, (kR I : ℝ) + ∑ F ∈ Brows, (kB F : ℝ))) := by
        dsimp only [h]; ring
      rw [hhalf]
      have hstep : ((1 - 1 / strength D) / 2) *
            ((D.tau : ℝ) * (∑ I ∈ Rrows, (kR I : ℝ) + ∑ F ∈ Brows, (kB F : ℝ))) ≤
          ((1 - 1 / strength D) / 2) * (2 * ((∑ e : E, w e : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left htauW_r (by linarith)
      have hring : ((1 - 1 / strength D) / 2) * (2 * ((∑ e : E, w e : ℕ) : ℝ)) =
          (1 - 1 / strength D) * ((∑ e : E, w e : ℕ) : ℝ) := by ring
      linarith
  -- Apply non-strict separation + real rounding!
  have hsep : ∀ mR mB : Finset V → ℝ,
      (∀ U, 0 ≤ mR U) → (∀ U, U ∉ Rrows → mR U = 0) →
      (∀ U, 0 ≤ mB U) → (∀ U, U ∉ Brows → mB U = 0) →
      ∑ I ∈ Rrows, h * mR I + ∑ F ∈ Brows, h * mB F ≤ treeReserve D mR mB := by
    intro mR mB hRnn hRs hBnn hBs
    have hle := hdual_real mR mB hRnn hRs hBnn hBs
    dsimp only [f, g] at hle
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    exact hle
  rcases lem_reserve_nonstrict_sep hconn Rrows Brows (fun _ => h) (fun _ => h) hsep with
    ⟨p, a, b, hp, hab, ha_ge, hb_ge⟩
  rcases lem_rounding_real hconn hp hab with ⟨R, hR_real, hB_real⟩
  let k : ℕ := Nat.ceil h
  have hk_pos : 1 ≤ k := by
    have htau_pos : (0 : ℝ) < (D.tau : ℝ) := by exact_mod_cast D.tau_pos hD'
    have hcoeff_pos : 0 < 1 / 2 - 1 / (2 * strength D) := by
      have : 1 / (2 * strength D) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hh_pos : 0 < h := mul_pos hcoeff_pos htau_pos
    exact Nat.ceil_pos.mpr hh_pos
  have hpack : D.PacksDijoins k := by
    refine packsDijoins_of_single_root_split D hk_pos o R ?_ ?_
    · intro I hI ho
      have hmem : I ∈ Rrows := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI, ho⟩
      have hle : h ≤ ((D.outArcs I ∩ R).card : ℝ) := le_trans (ha_ge I hmem) (hR_real I hI.2)
      rw [D.cut_eq_outArcs_of_inDeg_zero hI.2]
      exact Nat.ceil_le.mpr hle
    · intro F hF ho
      have hmem : F ∈ Brows := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF, ho⟩
      have hle : h ≤ ((D.inArcs F ∩ (Finset.univ \ R)).card : ℝ) :=
        le_trans (hb_ge F hmem) (hB_real F hF.2)
      rw [D.cut_eq_inArcs_of_outDeg_zero hF.2, Finset.compl_eq_univ_sdiff]
      exact Nat.ceil_le.mpr hle
  exact (D.le_nu_iff hD').mpr hpack

/-- **Theorem 3(b) (Strict `d`-Edge-Connected Bound):**
For every `d`-edge-connected finite digraph `D` (`d ≥ 4`) having a dicut,
`⌊(1/2 - 1/d) * τ(D)⌋₊ + 1 ≤ ν(D)`. -/
theorem thm_d_edge_connected_bound (D : Digraph V E) {d : ℕ} (hd : 4 ≤ d)
    (hdec : D.IsEdgeConnected d) (hD : D.HasDicut) :
    Nat.floor ((1 / 2 - 1 / (d : ℝ)) * (D.tau : ℝ)) + 1 ≤ D.nu := by
  classical
  rcases hD with ⟨I₀, hI₀⟩
  rcases hI₀.1.1.1 with ⟨o, _⟩
  have : Nonempty V := ⟨o⟩
  have hD' : D.HasDicut := ⟨I₀, hI₀⟩
  have hconn : D.IsWeaklyConnectedGraph := isWeaklyConnected_of_edgeConnected (by omega) hdec
  let Rrows : Finset (Finset V) := Finset.univ.filter fun I => D.IsIdealShore I ∧ o ∉ I
  let Brows : Finset (Finset V) := Finset.univ.filter fun F => D.IsFilterShore F ∧ o ∉ F
  let k : ℕ := Nat.floor ((1 / 2 - 1 / (d : ℝ)) * (D.tau : ℝ)) + 1
  -- Integer-mass inequality `2 * d * B ≥ (d - 2) * τ * L_0 + 4 * M`, lifted to `ℝ`!
  let f : ((Finset V → ℝ) × (Finset V → ℝ)) → ℝ :=
    fun m => ((d - 2 : ℕ) : ℝ) * (D.tau : ℝ) * (∑ I ∈ Rrows, m.1 I + ∑ F ∈ Brows, m.2 F) +
      4 * maxWeight D m.1 m.2
  let g : ((Finset V → ℝ) × (Finset V → ℝ)) → ℝ := fun m => 2 * (d : ℝ) * treeReserve D m.1 m.2
  have hdual_real : ∀ mR mB : Finset V → ℝ,
      (∀ U, 0 ≤ mR U) → (∀ U, U ∉ Rrows → mR U = 0) →
      (∀ U, 0 ≤ mB U) → (∀ U, U ∉ Brows → mB U = 0) →
      f (mR, mB) ≤ g (mR, mB) := by
    refine lift_nat_to_real_support Rrows Brows f g ?_ ?_ ?_ ?_ ?_
    · exact (continuous_const.mul
        ((continuous_finset_sum_real _ _ fun I _ => (continuous_apply I).comp continuous_fst).add
         (continuous_finset_sum_real _ _ fun F _ => (continuous_apply F).comp continuous_snd))).add
        (continuous_const.mul (continuous_maxWeight D))
    · exact continuous_const.mul (continuous_treeReserve D)
    · intro c mR mB hc
      dsimp only [f]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, maxWeight_smul D hc]; ring
    · intro c mR mB hc
      dsimp only [g]
      rw [treeReserve_smul hconn hc]; ring
    · intro kR kB hkR hkB
      let w := natWeight D kR kB
      let M := natMaxWeight D kR kB
      have hM : ∀ e : E, w e ≤ M := fun e => natWeight_le_natMaxWeight D kR kB e
      have hKruskal := treeReserve_nat_eq_kruskal hconn kR kB
      dsimp only [f, g]
      rw [← natMaxWeight_cast, hKruskal.2]
      suffices hnat : (d - 2) * D.tau * (∑ I ∈ Rrows, kR I + ∑ F ∈ Brows, kB F) + 4 * M ≤
          2 * d * ∑ l ∈ Finset.Icc 1 M, ((heavyEdges w l).card - (D.numComps (lightEdges w l) - 1)) by
        have hr : (((d - 2) * D.tau * (∑ I ∈ Rrows, kR I + ∑ F ∈ Brows, kB F) + 4 * M : ℕ) : ℝ) ≤
            ((2 * d * ∑ l ∈ Finset.Icc 1 M,
              ((heavyEdges w l).card - (D.numComps (lightEdges w l) - 1)) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] using hr
      -- Per-level `ℕ` inequality: `(d - 2) * m_l + 2 ≤ d * (m_l - (n_l - 1))`.
      have hlevel : ∀ l ∈ Finset.Icc 1 M,
          (d - 2) * (heavyEdges w l).card + 2 ≤
            d * ((heavyEdges w l).card - (D.numComps (lightEdges w l) - 1)) := by
        intro l hl
        have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
        have hlM : l ≤ M := (Finset.mem_Icc.mp hl).2
        have hnc_pos := D.numComps_pos (lightEdges w l)
        have hml_ge := hKruskal.1 l hl
        by_cases h2 : 2 ≤ D.numComps (lightEdges w l)
        · have h2m := sum_cutDeg_comps_le_two_heavy D w l
          have hshore : ∀ Z ∈ D.comps (lightEdges w l), IsShore Z := by
            intro Z hZ
            rcases Finset.mem_image.mp hZ with ⟨u, _, rfl⟩
            refine isShore_iff.mpr ⟨⟨u, D.self_mem_compOf _ u⟩, ?_⟩
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hemp
            have h1 : D.comps (lightEdges w l) = {Finset.univ} := by
              ext W; simp only [Digraph.comps, Finset.mem_image, Finset.mem_univ, true_and,
                Finset.mem_singleton]
              constructor
              · rintro ⟨a, rfl⟩
                have ha : a ∈ D.compOf (lightEdges w l) u := hemp.symm ▸ Finset.mem_univ a
                exact (compOf_eq_iff.mpr (weakReach_symm (mem_compOf_iff.mp ha))).trans hemp
              · rintro rfl; exact ⟨u, hemp⟩
            have hnc1 : D.numComps (lightEdges w l) = 1 := by
              unfold Digraph.numComps; rw [h1]; simp
            omega
          have hdn : d * D.numComps (lightEdges w l) ≤ 2 * (heavyEdges w l).card := by
            calc d * D.numComps (lightEdges w l)
                = ∑ _Z ∈ D.comps (lightEdges w l), d := by
                  unfold Digraph.numComps; rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ Z ∈ D.comps (lightEdges w l), D.cutDeg Z :=
                  Finset.sum_le_sum fun Z hZ => hdec Z (hshore Z hZ)
              _ ≤ 2 * (heavyEdges w l).card := h2m
          have hsub : d * ((heavyEdges w l).card - (D.numComps (lightEdges w l) - 1)) +
              d * (D.numComps (lightEdges w l) - 1) = d * (heavyEdges w l).card := by
            rw [← mul_add, Nat.sub_add_cancel hml_ge]
          have hsub2 : d * (D.numComps (lightEdges w l) - 1) + d =
              d * D.numComps (lightEdges w l) := by
            rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ D.numComps (lightEdges w l))]
          have hsub3 : (d - 2) * (heavyEdges w l).card + 2 * (heavyEdges w l).card =
              d * (heavyEdges w l).card := by
            rw [← add_mul, Nat.sub_add_cancel (by omega)]
          omega
        · have hnc1 : D.numComps (lightEdges w l) = 1 := by omega
          have hml_pos : 1 ≤ (heavyEdges w l).card := by
            have hEne : (Finset.univ : Finset E).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have hM0 : M = 0 := by dsimp only [M, natMaxWeight]; simp [hemp]
              omega
            rcases Finset.exists_mem_eq_sup' hEne w with ⟨e₀, _, hsup⟩
            have hMe₀ : M = w e₀ := by
              dsimp only [M, natMaxWeight]; simp only [hEne, ↓reduceDIte]; exact hsup
            exact Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
          rw [hnc1, Nat.sub_self, Nat.sub_zero]
          have hsplit : (d - 2) * (heavyEdges w l).card + 2 * (heavyEdges w l).card =
              d * (heavyEdges w l).card := by
            rw [← add_mul, Nat.sub_add_cancel (by omega)]
          omega
      have htot := Finset.sum_le_sum hlevel
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
          smul_eq_mul, Nat.card_Icc] at htot
      have hW_eq : ∑ l ∈ Finset.Icc 1 M, (heavyEdges w l).card = ∑ e : E, w e :=
        (sum_eq_sum_heavy Finset.univ w M (fun e _ => hM e)).symm
      rw [hW_eq] at htot
      have hMsub : M + 1 - 1 = M := by omega
      rw [hMsub] at htot
      have htauW := tau_mul_mass_le_two_totalWeight hconn
        (fun I hI => (Finset.mem_filter.mp hI).2.1)
        (fun F hF => (Finset.mem_filter.mp hF).2.1) hkR hkB
      have hmul_tau : (d - 2) * D.tau * (∑ I ∈ Rrows, kR I + ∑ F ∈ Brows, kB F) ≤
          2 * ((d - 2) * ∑ e : E, w e) := by
        calc (d - 2) * D.tau * (∑ I ∈ Rrows, kR I + ∑ F ∈ Brows, kB F)
            = (d - 2) * (D.tau * (∑ I ∈ Rrows, kR I + ∑ F ∈ Brows, kB F)) := by ring
          _ ≤ (d - 2) * (2 * ∑ e : E, w e) := Nat.mul_le_mul_left _ htauW
          _ = 2 * ((d - 2) * ∑ e : E, w e) := by ring
      calc (d - 2) * D.tau * (∑ I ∈ Rrows, kR I + ∑ F ∈ Brows, kB F) + 4 * M
          ≤ 2 * ((d - 2) * ∑ e : E, w e) + 2 * (2 * M) := by omega
        _ = 2 * ((d - 2) * ∑ e : E, w e + 2 * M) := by ring
        _ ≤ 2 * (d * ∑ l ∈ Finset.Icc 1 M, ((heavyEdges w l).card - (D.numComps (lightEdges w l) - 1))) :=
            Nat.mul_le_mul_left 2 (by simpa only [mul_comm M 2] using htot)
        _ = 2 * d * ∑ l ∈ Finset.Icc 1 M, ((heavyEdges w l).card - (D.numComps (lightEdges w l) - 1)) := by ring
  -- Verify strict dual inequality `dualCost < treeReserve` for all nonzero masses on `(Rrows, Brows)`!
  have hstrict : ∀ mR mB : Finset V → ℝ,
      (∀ U, 0 ≤ mR U) → (∀ U, U ∉ Rrows → mR U = 0) →
      (∀ U, 0 ≤ mB U) → (∀ U, U ∉ Brows → mB U = 0) →
      (∃ U, 0 < mR U) ∨ (∃ U, 0 < mB U) →
      dualCost (singleRootJ o k) (singleRootJ o k) mR mB < treeReserve D mR mB := by
    intro mR mB hRnn hRs hBnn hBs hnz
    have h4B := hdual_real mR mB hRnn hRs hBnn hBs
    dsimp only [f, g] at h4B
    have hM_pos : 0 < maxWeight D mR mB := by
      rcases hnz with ⟨I, hIpos⟩ | ⟨F, hFpos⟩
      · have hImem : I ∈ Rrows := by by_contra h; have := hRs I h; linarith
        have hI := (Finset.mem_filter.mp hImem).2.1
        have hcut_pos : 0 < (D.outArcs I).card := by
          change 0 < D.outDeg I
          rw [← D.cutDeg_eq_outDeg_of_inDeg_zero hI.2]
          exact lt_of_lt_of_le (by omega) (hdec I hI.1)
        rcases Finset.card_pos.mp hcut_pos with ⟨e₀, he₀⟩
        have hre : mR I ≤ redLoad D mR e₀ := by
          unfold redLoad
          have h1 : (if e₀ ∈ D.outArcs I then mR I else 0) ≤
              ∑ U : Finset V, if e₀ ∈ D.outArcs U then mR U else 0 :=
            Finset.single_le_sum (f := fun U => if e₀ ∈ D.outArcs U then mR U else 0)
              (fun U _ => by split_ifs; exact hRnn U; exact le_refl 0) (Finset.mem_univ I)
          simpa [he₀] using h1
        have hwe : mR I ≤ edgeWeight D mR mB e₀ := le_trans hre (le_max_left _ _)
        unfold maxWeight
        have hEne : (Finset.univ : Finset E).Nonempty := ⟨e₀, Finset.mem_univ e₀⟩
        simp only [hEne, ↓reduceDIte]
        exact lt_of_lt_of_le hIpos (le_trans hwe (Finset.le_sup' _ (Finset.mem_univ e₀)))
      · have hFmem : F ∈ Brows := by by_contra h; have := hBs F h; linarith
        have hF := (Finset.mem_filter.mp hFmem).2.1
        have hcut_pos : 0 < (D.inArcs F).card := by
          change 0 < D.inDeg F
          rw [← D.cutDeg_eq_inDeg_of_outDeg_zero hF.2]
          exact lt_of_lt_of_le (by omega) (hdec F hF.1)
        rcases Finset.card_pos.mp hcut_pos with ⟨e₀, he₀⟩
        have hse : mB F ≤ blueLoad D mB e₀ := by
          unfold blueLoad
          have h1 : (if e₀ ∈ D.inArcs F then mB F else 0) ≤
              ∑ U : Finset V, if e₀ ∈ D.inArcs U then mB U else 0 :=
            Finset.single_le_sum (f := fun U => if e₀ ∈ D.inArcs U then mB U else 0)
              (fun U _ => by split_ifs; exact hBnn U; exact le_refl 0) (Finset.mem_univ F)
          simpa [he₀] using h1
        have hwe : mB F ≤ edgeWeight D mR mB e₀ := le_trans hse (le_max_right _ _)
        unfold maxWeight
        have hEne : (Finset.univ : Finset E).Nonempty := ⟨e₀, Finset.mem_univ e₀⟩
        simp only [hEne, ↓reduceDIte]
        exact lt_of_lt_of_le hFpos (le_trans hwe (Finset.le_sup' _ (Finset.mem_univ e₀)))
    have hC_eq : dualCost (singleRootJ o k) (singleRootJ o k) mR mB =
        ((k - 1 : ℕ) : ℝ) * (∑ I ∈ Rrows, mR I + ∑ F ∈ Brows, mB F) := by
      unfold dualCost
      have h1 : ∑ I : Finset V, ((singleRootJ o k I - 1 : ℕ) : ℝ) * mR I =
          ((k - 1 : ℕ) : ℝ) * ∑ I ∈ Rrows, mR I := by
        rw [← Finset.sum_subset (Finset.subset_univ Rrows)
          (fun I _ hI => by rw [hRs I hI, mul_zero]), Finset.mul_sum]
        refine Finset.sum_congr rfl fun I hI => ?_
        have ho := (Finset.mem_filter.mp hI).2.2
        rw [singleRootJ_eq]; simp [ho]
      have h2 : ∑ F : Finset V, ((singleRootJ o k F - 1 : ℕ) : ℝ) * mB F =
          ((k - 1 : ℕ) : ℝ) * ∑ F ∈ Brows, mB F := by
        rw [← Finset.sum_subset (Finset.subset_univ Brows)
          (fun F _ hF => by rw [hBs F hF, mul_zero]), Finset.mul_sum]
        refine Finset.sum_congr rfl fun F hF => ?_
        have ho := (Finset.mem_filter.mp hF).2.2
        rw [singleRootJ_eq]; simp [ho]
      rw [h1, h2, ← mul_add]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hcoeff_nn : 0 ≤ (1 / 2 - 1 / (d : ℝ)) * (D.tau : ℝ) := by
      have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h1 : 1 / (d : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hd4
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (1 / 2 - 1 / (d : ℝ)) * (D.tau : ℝ) := by
      have hk1 : k - 1 = Nat.floor ((1 / 2 - 1 / (d : ℝ)) * (D.tau : ℝ)) := by dsimp only [k]; omega
      rw [hk1]
      exact Nat.floor_le hcoeff_nn
    have h2d_le : 2 * (d : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ ((d - 2 : ℕ) : ℝ) * (D.tau : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hk_le (by linarith : (0 : ℝ) ≤ 2 * (d : ℝ))
      have hd_cast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      have hring : 2 * (d : ℝ) * ((1 / 2 - 1 / (d : ℝ)) * (D.tau : ℝ)) =
          ((d : ℝ) - 2) * (D.tau : ℝ) := by
        have hne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
        field_simp [hne]
      rw [hd_cast]; linarith
    have hL0_nn : 0 ≤ ∑ I ∈ Rrows, mR I + ∑ F ∈ Brows, mB F :=
      add_nonneg (Finset.sum_nonneg fun I _ => hRnn I) (Finset.sum_nonneg fun F _ => hBnn F)
    have h2d_C : 2 * (d : ℝ) * dualCost (singleRootJ o k) (singleRootJ o k) mR mB <
        2 * (d : ℝ) * treeReserve D mR mB := by
      rw [hC_eq]
      have hstep := mul_le_mul_of_nonneg_right h2d_le hL0_nn
      nlinarith
    nlinarith
  rcases lem_strict_separation hconn Rrows Brows (singleRootJ o k) (singleRootJ o k) hstrict with
    ⟨p, a, b, hp, hab, ha_gt, hb_gt⟩
  rcases lem_rounding hconn Rrows Brows (singleRootJ o k) (singleRootJ o k)
      (fun I hI => (Finset.mem_filter.mp hI).2.1.2)
      (fun F hF => (Finset.mem_filter.mp hF).2.1.2)
      hp hab ha_gt hb_gt with ⟨R, hR, hB⟩
  have hk_pos : 1 ≤ k := by dsimp only [k]; omega
  have hpack : D.PacksDijoins k := by
    refine packsDijoins_of_single_root_split D hk_pos o R ?_ ?_
    · intro I hI ho
      have hj : singleRootJ o k I = k := by rw [singleRootJ_eq]; simp [ho]
      have hmem : I ∈ Rrows := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI, ho⟩
      rw [D.cut_eq_outArcs_of_inDeg_zero hI.2]
      exact hj ▸ hR I hmem
    · intro F hF ho
      have hj : singleRootJ o k F = k := by rw [singleRootJ_eq]; simp [ho]
      have hmem : F ∈ Brows := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF, ho⟩
      rw [D.cut_eq_inArcs_of_outDeg_zero hF.2, Finset.compl_eq_univ_sdiff]
      exact hj ▸ hB F hmem
  exact (D.le_nu_iff hD').mpr hpack

/-- Corollary of Theorem 3(b) for 5-edge-connected digraphs: `⌊3 τ / 10⌋ + 1 ≤ ν`. -/
theorem cor_5_ec (D : Digraph V E) (h5 : D.IsEdgeConnected 5) (hD : D.HasDicut) :
    3 * D.tau / 10 + 1 ≤ D.nu := by
  have h := thm_d_edge_connected_bound D (d := 5) (by omega) h5 hD
  have hfl : 3 * D.tau / 10 ≤ Nat.floor ((1 / 2 - 1 / ((5 : ℕ) : ℝ)) * (D.tau : ℝ)) := by
    refine Nat.le_floor ?_
    have hdiv : 10 * (3 * D.tau / 10) ≤ 3 * D.tau := Nat.mul_div_le (3 * D.tau) 10
    have hdiv_r : (10 : ℝ) * ((3 * D.tau / 10 : ℕ) : ℝ) ≤ 3 * (D.tau : ℝ) := by exact_mod_cast hdiv
    norm_num
    linarith
  omega

/-- Corollary of Theorem 3(b) for 6-edge-connected digraphs: `⌊τ / 3⌋ + 1 ≤ ν`. -/
theorem cor_6_ec (D : Digraph V E) (h6 : D.IsEdgeConnected 6) (hD : D.HasDicut) :
    D.tau / 3 + 1 ≤ D.nu := by
  have h := thm_d_edge_connected_bound D (d := 6) (by omega) h6 hD
  have hfl : D.tau / 3 ≤ Nat.floor ((1 / 2 - 1 / ((6 : ℕ) : ℝ)) * (D.tau : ℝ)) := by
    refine Nat.le_floor ?_
    have hdiv : 3 * (D.tau / 3) ≤ D.tau := Nat.mul_div_le D.tau 3
    have hdiv_r : (3 : ℝ) * ((D.tau / 3 : ℕ) : ℝ) ≤ (D.tau : ℝ) := by exact_mod_cast hdiv
    norm_num
    linarith
  omega

end StrengthBounds

end WoodallStrictQuarter
