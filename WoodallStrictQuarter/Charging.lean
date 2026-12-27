module

public import WoodallStrictQuarter.LocalInterface
public import WoodallStrictQuarter.Rounding

@[expose] public section

namespace WoodallStrictQuarter

open Digraph

/-!
# Simultaneous Cubic Removals, Laminar Charging, and Theorem 1 (Section 5)

This module proves:
- Lemma 5.1 (`lem_red_simultaneous_removal`, `lem_blue_simultaneous_removal`):
  simultaneous removal of nonterminal cubic vertices from ideals and filters.
- Lemma 5.2 (`lem_chain_identity_red`, `lem_chain_identity_blue`, `lem_disjoint_slot_budget`):
  chain identity `P_v = min(r_e, r_f)` on laminar supports and the disjoint slot budget
  `H_* ≤ P_* + P_priv` and `P_priv + F_* ≤ D_0`.
- Lemma 5.3 (`lem_local_charging_nat`): Kruskal layer decomposition and the local charging
  inequality `4 B ≥ 4 C_* + M`, yielding `IsAsymColoring` on every reduced local shore
  (`thm_local_asymColoring`).
- Section 5.3 (`lem_global_charging_nat`, `lem_global_no_nontriv_3cut`): global charging
  `4 B ≥ 4 C_* + 3a + 2b ≥ 4 C_* + 2M` when no nontrivial 3-edge cut exists.
- **Theorem 1 (`thm_strict_quarter`)**: every finite digraph `D` with a dicut and `τ(D) ≥ 4`
  packs at least `⌊τ(D)/4⌋ + 1` pairwise arc-disjoint dijoins, together with the headline
  corollaries `τ ≥ 8 → ν ≥ 3`, `τ ≥ 12 → ν ≥ 4`, and `τ ≥ 16 → ν ≥ 5`.
-/

/-! ### Integer-mass dual quantities and Kruskal reserve identity -/

section HomogAndKruskal

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Integer-mass red arc load. -/
def natRedLoad (D : Digraph V E) (kR : Finset V → ℕ) (e : E) : ℕ :=
  ∑ I : Finset V, if e ∈ D.outArcs I then kR I else 0

/-- Integer-mass blue arc load. -/
def natBlueLoad (D : Digraph V E) (kB : Finset V → ℕ) (e : E) : ℕ :=
  ∑ F : Finset V, if e ∈ D.inArcs F then kB F else 0

/-- Integer-mass arc weight `w_e = max(r_e, s_e)`. -/
def natWeight (D : Digraph V E) (kR kB : Finset V → ℕ) (e : E) : ℕ :=
  max (natRedLoad D kR e) (natBlueLoad D kB e)

/-- Integer-mass maximum arc weight `M = max_e w_e` (`0` if `E` is empty). -/
def natMaxWeight (D : Digraph V E) (kR kB : Finset V → ℕ) : ℕ :=
  if h : (Finset.univ : Finset E).Nonempty then
    Finset.univ.sup' h (natWeight D kR kB)
  else 0

/-- Integer-mass dual cost `C_*`. -/
def natDualCost (jR jB kR kB : Finset V → ℕ) : ℕ :=
  ∑ I : Finset V, (jR I - 1) * kR I + ∑ F : Finset V, (jB F - 1) * kB F

lemma natRedLoad_cast (D : Digraph V E) (kR : Finset V → ℕ) (e : E) :
    (natRedLoad D kR e : ℝ) = redLoad D (fun U => (kR U : ℝ)) e := by
  unfold natRedLoad redLoad
  push_cast
  refine Finset.sum_congr rfl fun I _ => by split_ifs <;> simp

lemma natBlueLoad_cast (D : Digraph V E) (kB : Finset V → ℕ) (e : E) :
    (natBlueLoad D kB e : ℝ) = blueLoad D (fun U => (kB U : ℝ)) e := by
  unfold natBlueLoad blueLoad
  push_cast
  refine Finset.sum_congr rfl fun F _ => by split_ifs <;> simp

lemma natWeight_cast (D : Digraph V E) (kR kB : Finset V → ℕ) (e : E) :
    (natWeight D kR kB e : ℝ) = edgeWeight D (fun U => (kR U : ℝ)) (fun U => (kB U : ℝ)) e := by
  unfold natWeight edgeWeight
  rw [Nat.cast_max, natRedLoad_cast, natBlueLoad_cast]

lemma natMaxWeight_cast (D : Digraph V E) (kR kB : Finset V → ℕ) :
    (natMaxWeight D kR kB : ℝ) = maxWeight D (fun U => (kR U : ℝ)) (fun U => (kB U : ℝ)) := by
  unfold natMaxWeight maxWeight
  split_ifs with hE
  · refine le_antisymm ?_ ?_
    · rcases Finset.exists_mem_eq_sup' hE (natWeight D kR kB) with ⟨e₀, he₀, hsup⟩
      rw [hsup, natWeight_cast]
      exact Finset.le_sup' _ he₀
    · rw [Finset.sup'_le_iff]
      intro e he
      rw [← natWeight_cast]
      exact_mod_cast Finset.le_sup' (natWeight D kR kB) he
  · simp

omit [DecidableEq V] in
lemma natDualCost_cast (jR jB kR kB : Finset V → ℕ) :
    (natDualCost jR jB kR kB : ℝ) = dualCost jR jB (fun U => (kR U : ℝ)) (fun U => (kB U : ℝ)) := by
  unfold natDualCost dualCost
  push_cast
  rfl

lemma natWeight_le_natMaxWeight (D : Digraph V E) (kR kB : Finset V → ℕ) (e : E) :
    natWeight D kR kB e ≤ natMaxWeight D kR kB := by
  unfold natMaxWeight
  have hne : (Finset.univ : Finset E).Nonempty := ⟨e, Finset.mem_univ e⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (natWeight D kR kB) (Finset.mem_univ e)

/-- Exact Kruskal reserve formula for integer-mass weights:
`treeReserve D kR kB = ∑_{l=1}^M (m_l - (n_l - 1))`. -/
lemma treeReserve_nat_eq_kruskal [Nonempty V] {D : Digraph V E}
    (hconn : D.IsWeaklyConnectedGraph) (kR kB : Finset V → ℕ) :
    let w := natWeight D kR kB
    let M := natMaxWeight D kR kB
    (∀ l ∈ Finset.Icc 1 M, D.numComps (lightEdges w l) - 1 ≤ (heavyEdges w l).card) ∧
    treeReserve D (fun U => (kR U : ℝ)) (fun U => (kB U : ℝ)) =
      ((∑ l ∈ Finset.Icc 1 M, ((heavyEdges w l).card - (D.numComps (lightEdges w l) - 1)) : ℕ) : ℝ) := by
  intro w M
  have hle : ∀ l ∈ Finset.Icc 1 M, D.numComps (lightEdges w l) - 1 ≤ (heavyEdges w l).card := by
    intro l _
    have hunion : lightEdges w l ∪ heavyEdges w l = Finset.univ := by
      ext e; simp only [lightEdges, heavyEdges, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]; omega
    have hdrop := D.numComps_le_add_sdiff (Finset.subset_union_left (s₁ := lightEdges w l)
      (s₂ := heavyEdges w l))
    rw [hunion, (D.isWeaklyConnected_iff_numComps_eq_one Finset.univ).mp hconn] at hdrop
    have hsdiff : (Finset.univ \ lightEdges w l).card ≤ (heavyEdges w l).card := by
      refine Finset.card_le_card fun e he => ?_
      have hnl : ¬ w e < l := by
        intro hlt
        exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    omega
  refine ⟨hle, ?_⟩
  have hM : ∀ e : E, w e ≤ M := fun e => natWeight_le_natMaxWeight D kR kB e
  rcases D.exists_kruskal_spanningTree hconn w M hM with ⟨T₀, hT₀, hT₀_wt⟩
  have hspec := treeReserve_eq_sub_min hconn (fun U => (kR U : ℝ)) (fun U => (kB U : ℝ))
  rcases hspec.2 with ⟨T₁, hT₁, hT₁_eq⟩
  have hle1 : ∑ e ∈ T₀, (w e : ℝ) ≤ ∑ e ∈ T₁, (w e : ℝ) := by
    have h1 := D.kruskal_tree_weight_ge w M hM hT₁
    rw [← hT₀_wt] at h1
    exact_mod_cast h1
  have hle2 : ∑ e ∈ T₁, (w e : ℝ) ≤ ∑ e ∈ T₀, (w e : ℝ) := by
    have h0 := hspec.1 T₀ hT₀
    have hsub : ∀ T : Finset E, ∑ e ∈ T, edgeWeight D (fun U => (kR U : ℝ)) (fun U => (kB U : ℝ)) e =
        ∑ e ∈ T, (w e : ℝ) := fun T => Finset.sum_congr rfl fun e _ => (natWeight_cast D kR kB e).symm
    rw [hsub T₁] at hT₁_eq
    rw [hsub T₀] at h0
    linarith
  have hmin_eq : ∑ e ∈ T₁, edgeWeight D (fun U => (kR U : ℝ)) (fun U => (kB U : ℝ)) e =
      ((∑ l ∈ Finset.Icc 1 M, (D.numComps (lightEdges w l) - 1) : ℕ) : ℝ) := by
    have hsub : ∑ e ∈ T₁, edgeWeight D (fun U => (kR U : ℝ)) (fun U => (kB U : ℝ)) e =
        ∑ e ∈ T₁, (w e : ℝ) := Finset.sum_congr rfl fun e _ => (natWeight_cast D kR kB e).symm
    rw [hsub, le_antisymm hle2 hle1, ← Nat.cast_sum, hT₀_wt]
  have hW_eq : totalWeight D (fun U => (kR U : ℝ)) (fun U => (kB U : ℝ)) =
      ((∑ l ∈ Finset.Icc 1 M, (heavyEdges w l).card : ℕ) : ℝ) := by
    unfold totalWeight
    have h1 : ∑ e : E, edgeWeight D (fun U => (kR U : ℝ)) (fun U => (kB U : ℝ)) e =
        ((∑ e : E, w e : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun e _ => (natWeight_cast D kR kB e).symm
    rw [h1, sum_eq_sum_heavy Finset.univ w M (fun e _ => hM e)]
    rfl
  have hnat_add : ∑ l ∈ Finset.Icc 1 M, ((heavyEdges w l).card - (D.numComps (lightEdges w l) - 1)) +
      ∑ l ∈ Finset.Icc 1 M, (D.numComps (lightEdges w l) - 1) =
      ∑ l ∈ Finset.Icc 1 M, (heavyEdges w l).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => Nat.sub_add_cancel (hle l hl)
  have hreal_add : ((∑ l ∈ Finset.Icc 1 M,
        ((heavyEdges w l).card - (D.numComps (lightEdges w l) - 1)) : ℕ) : ℝ) +
      ((∑ l ∈ Finset.Icc 1 M, (D.numComps (lightEdges w l) - 1) : ℕ) : ℝ) =
      ((∑ l ∈ Finset.Icc 1 M, (heavyEdges w l).card : ℕ) : ℝ) := by
    exact_mod_cast hnat_add
  rw [← hT₁_eq, hW_eq, hmin_eq]
  linarith

/-- Component boundary double counting at Kruskal level `l`:
`∑ Z ∈ comps(lightEdges w l), cutDeg Z ≤ 2 * (heavyEdges w l).card`. -/
lemma sum_cutDeg_comps_le_two_heavy (D : Digraph V E) (w : E → ℕ) (l : ℕ) :
    ∑ Z ∈ D.comps (lightEdges w l), D.cutDeg Z ≤ 2 * (heavyEdges w l).card := by
  let L := lightEdges w l
  let H := heavyEdges w l
  have hsub : ∀ Z ∈ D.comps L, D.cut Z ⊆ H := by
    intro Z hZ e he
    have hdisj := D.cut_inter_empty_of_mem_comps hZ
    have hnl : e ∉ L := fun h => by
      have : e ∈ D.cut Z ∩ L := Finset.mem_inter.mpr ⟨he, h⟩
      rw [hdisj] at this; exact Finset.notMem_empty e this
    have hge : l ≤ w e := by
      by_contra hlt
      exact hnl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
  have hlhs : ∑ Z ∈ D.comps L, D.cutDeg Z =
      ∑ e ∈ H, ((D.comps L).filter fun Z => e ∈ D.cut Z).card := by
    have h1 : ∀ Z ∈ D.comps L, D.cutDeg Z = ∑ e ∈ H, if e ∈ D.cut Z then 1 else 0 := by
      intro Z hZ
      rw [Digraph.cutDeg, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      have hflt : H.filter (fun e => e ∈ D.cut Z) = D.cut Z := by
        ext e; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub Z hZ h, h⟩⟩
      rw [hflt]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hlhs]
  calc ∑ e ∈ H, ((D.comps L).filter fun Z => e ∈ D.cut Z).card
      ≤ ∑ _e ∈ H, 2 := by
        refine Finset.sum_le_sum fun e _ => ?_
        have hsub2 : ((D.comps L).filter fun Z => e ∈ D.cut Z) ⊆
            {D.compOf L (D.tail e), D.compOf L (D.head e)} := by
          intro Z hZ
          rcases Finset.mem_filter.mp hZ with ⟨hZcomp, hecut⟩
          rw [Digraph.mem_cut] at hecut
          rcases hecut with ⟨htZ, _⟩ | ⟨_, hhZ⟩
          · exact Finset.mem_insert_self _ _ |> fun h => by
              have hEq : Z = D.compOf L (D.tail e) := by
                rcases Finset.mem_image.mp hZcomp with ⟨u, _, rfl⟩
                exact compOf_eq_iff.mpr (mem_compOf_iff.mp htZ)
              rwa [hEq]
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _) |> fun h => by
              have hEq : Z = D.compOf L (D.head e) := by
                rcases Finset.mem_image.mp hZcomp with ⟨u, _, rfl⟩
                exact compOf_eq_iff.mpr (mem_compOf_iff.mp hhZ)
              rwa [hEq]
        calc ((D.comps L).filter fun Z => e ∈ D.cut Z).card
            ≤ ({D.compOf L (D.tail e), D.compOf L (D.head e)} : Finset (Finset V)).card :=
              Finset.card_le_card hsub2
          _ ≤ 2 := Finset.card_le_two
    _ = 2 * H.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Minimum incident edge weight `h_v = min_{e ∈ cut {v}} w_e` (`0` if `v` has no incident non-loops). -/
def minIncWeight (D : Digraph V E) (w : E → ℕ) (v : V) : ℕ :=
  if h : (D.cut {v}).Nonempty then (D.cut {v}).inf' h w else 0

omit [Fintype V] in
lemma minIncWeight_le_of_mem_cut {D : Digraph V E} (w : E → ℕ) {v : V} {e : E}
    (he : e ∈ D.cut {v}) : minIncWeight D w v ≤ w e := by
  unfold minIncWeight
  have hne : (D.cut {v}).Nonempty := ⟨e, he⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le w he

lemma singleton_mem_comps_light_iff {D : Digraph V E} (hL : D.IsLoopless) (w : E → ℕ)
    {v : V} (hne : (D.cut {v}).Nonempty) {l : ℕ} :
    ({v} : Finset V) ∈ D.comps (lightEdges w l) ↔ l ≤ minIncWeight D w v := by
  have hmin_iff : l ≤ minIncWeight D w v ↔ ∀ e ∈ D.cut {v}, l ≤ w e := by
    unfold minIncWeight
    simp only [hne, ↓reduceDIte, Finset.le_inf'_iff]
  rw [hmin_iff]
  constructor
  · intro hmem e he
    have hdisj := D.cut_inter_empty_of_mem_comps hmem
    by_contra hlt
    have heL : e ∈ lightEdges w l := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have : e ∈ D.cut {v} ∩ lightEdges w l := Finset.mem_inter.mpr ⟨he, heL⟩
    rw [hdisj] at this; exact Finset.notMem_empty e this
  · intro hall
    have hcomp : D.compOf (lightEdges w l) v = {v} := by
      ext u
      rw [mem_compOf_iff, Finset.mem_singleton]
      constructor
      · intro hr
        induction hr with
        | refl => rfl
        | @tail a b _ hab ih =>
          rw [ih] at hab
          rcases hab with ⟨e, heL, hdir⟩
          have he_cut : e ∈ D.cut {v} := by
            rw [Digraph.mem_cut]
            rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
            · exact Or.inl ⟨Finset.mem_singleton.mpr ht, fun h => hL e (ht.trans (Finset.mem_singleton.mp h).symm)⟩
            · exact Or.inr ⟨fun h => hL e ((Finset.mem_singleton.mp h).trans hh.symm), Finset.mem_singleton.mpr hh⟩
          have hge := hall e he_cut
          have hlt := (Finset.mem_filter.mp heL).2
          omega
      · rintro rfl; exact weakReach_refl _ _ _
    rw [← hcomp]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ v)

/-- Counting singleton components from a vertex subset `S` across disconnected Kruskal levels
`1 ≤ l ≤ M` equals `∑ v ∈ S, minIncWeight D w v`. -/
lemma sum_singleton_comps_eq_sum_minIncWeight {D : Digraph V E} (hL : D.IsLoopless)
    (hV2 : 2 ≤ Fintype.card V) (w : E → ℕ) (M : ℕ) (hM : ∀ e : E, w e ≤ M)
    (S : Finset V) (hcut_ne : ∀ v ∈ S, (D.cut {v}).Nonempty) :
    ∑ l ∈ (Finset.Icc 1 M).filter (fun l => 2 ≤ D.numComps (lightEdges w l)),
      (S.filter fun v => ({v} : Finset V) ∈ D.comps (lightEdges w l)).card =
    ∑ v ∈ S, minIncWeight D w v := by
  have h1 : ∀ l ∈ (Finset.Icc 1 M).filter (fun l => 2 ≤ D.numComps (lightEdges w l)),
      (S.filter fun v => ({v} : Finset V) ∈ D.comps (lightEdges w l)).card =
      ∑ v ∈ S, if ({v} : Finset V) ∈ D.comps (lightEdges w l) then 1 else 0 := by
    intro l _; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hne := hcut_ne v hv
  have hsing_ge2 : ∀ l : ℕ, ({v} : Finset V) ∈ D.comps (lightEdges w l) →
      2 ≤ D.numComps (lightEdges w l) := by
    intro l hmem
    have hcard_gt1 : 1 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
    rcases Finset.exists_mem_ne hcard_gt1 v with ⟨u, _, huv⟩
    have hu_mem : D.compOf (lightEdges w l) u ∈ D.comps (lightEdges w l) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ u)
    have hne_c : ({v} : Finset V) ≠ D.compOf (lightEdges w l) u := by
      intro hEq
      have : u ∈ ({v} : Finset V) := hEq ▸ D.self_mem_compOf (lightEdges w l) u
      exact huv (Finset.mem_singleton.mp this)
    have hsub : ({({v} : Finset V), D.compOf (lightEdges w l) u} : Finset (Finset V)) ⊆
        D.comps (lightEdges w l) := by
      intro Z hZ
      rcases Finset.mem_insert.mp hZ with rfl | hZ'
      · exact hmem
      · rw [Finset.mem_singleton.mp hZ']; exact hu_mem
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hne_c] at this
    exact this
  have hmin_le_M : minIncWeight D w v ≤ M := by
    rcases hne with ⟨e₀, he₀⟩
    exact le_trans (minIncWeight_le_of_mem_cut w he₀) (hM e₀)
  rw [← Finset.sum_filter]
  have hflt : ((Finset.Icc 1 M).filter (fun l => 2 ≤ D.numComps (lightEdges w l))).filter
      (fun l => ({v} : Finset V) ∈ D.comps (lightEdges w l)) =
      Finset.Icc 1 (minIncWeight D w v) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_Icc, singleton_mem_comps_light_iff hL w hne]
    constructor
    · rintro ⟨⟨⟨h1l, _⟩, _⟩, hlmin⟩; exact ⟨h1l, hlmin⟩
    · rintro ⟨h1l, hlmin⟩
      refine ⟨⟨⟨h1l, le_trans hlmin hmin_le_M⟩, ?_⟩, hlmin⟩
      exact hsing_ge2 l ((singleton_mem_comps_light_iff hL w hne).mpr hlmin)
  rw [hflt, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
  omega

end HomogAndKruskal

/-! ### Section 5.1: Simultaneous cubic removals (Lemma 5.1) and Chain/Slot Budget (Lemma 5.2) -/

section RemovalsAndBudget

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Red nonterminal cubic vertices: `v ∉ T`, `inDeg {v} = 1`, `outDeg {v} = 2`. -/
def redCubic (D : Digraph V E) (T : Finset V) : Finset V :=
  Finset.univ.filter fun v => v ∉ T ∧ D.inDeg {v} = 1 ∧ D.outDeg {v} = 2

/-- Blue nonterminal cubic vertices: `v ∉ T`, `inDeg {v} = 2`, `outDeg {v} = 1`. -/
def blueCubic (D : Digraph V E) (T : Finset V) : Finset V :=
  Finset.univ.filter fun v => v ∉ T ∧ D.inDeg {v} = 2 ∧ D.outDeg {v} = 1

/-- Simultaneous red removal set `K_R(U)`: red nonterminal cubic vertices in `U` whose outgoing
pair both leave `U`. -/
def redRem (D : Digraph V E) (T : Finset V) (U : Finset V) : Finset V :=
  (redCubic D T).filter fun v => v ∈ U ∧ ∀ e ∈ D.outArcs {v}, D.head e ∉ U

/-- Simultaneous blue removal set `K_B(F)`: blue nonterminal cubic vertices in `F` whose incoming
pair both enter `F` from outside `F`. -/
def blueRem (D : Digraph V E) (T : Finset V) (F : Finset V) : Finset V :=
  (blueCubic D T).filter fun v => v ∈ F ∧ ∀ e ∈ D.inArcs {v}, D.tail e ∉ F

omit [DecidableEq E] in
lemma disjoint_redCubic_blueCubic (D : Digraph V E) (T : Finset V) :
    Disjoint (redCubic D T) (blueCubic D T) := by
  rw [Finset.disjoint_left]
  intro v hr hb
  have h1 := (Finset.mem_filter.mp hr).2.2.1
  have h2 := (Finset.mem_filter.mp hb).2.2.1
  omega

/-- Lemma 5.1 (Red simultaneous cubic removals): removing `K_R(U)` from an ideal shore `U`
of a loopless digraph leaves a nonempty ideal shore `U' = U \ K_R(U)` with identical terminal
bits on `T` and boundary size `outDeg U' + |K_R(U)| = outDeg U`. -/
theorem lem_red_simultaneous_removal {D : Digraph V E} (hL : D.IsLoopless) (T : Finset V)
    {U : Finset V} (hU : D.IsIdealShore U) :
    let K := redRem D T U
    let U' := U \ K
    D.IsIdealShore U' ∧ (∀ t ∈ T, t ∈ U' ↔ t ∈ U) ∧ D.outDeg U' + K.card = D.outDeg U := by
  intro K U'
  have hK_sub : K ⊆ U := fun v hv => (Finset.mem_filter.mp hv).2.1
  have hK_disj_T : ∀ v ∈ K, v ∉ T := fun v hv =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1
  have hK_in1 : ∀ v ∈ K, D.inDeg {v} = 1 := fun v hv =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2.1
  have hK_out2 : ∀ v ∈ K, D.outDeg {v} = 2 := fun v hv =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2.2
  have hK_all_out : ∀ v ∈ K, ∀ e ∈ D.outArcs {v}, D.head e ∉ U := fun v hv =>
    (Finset.mem_filter.mp hv).2.2
  -- For every `v ∈ K`, its unique incoming arc has tail in `U'`.
  have hpred_in_U' : ∀ v ∈ K, ∀ e ∈ D.inArcs {v}, D.tail e ∈ U' := by
    intro v hv e he
    rw [Digraph.mem_inArcs] at he
    have hhv : D.head e = v := Finset.mem_singleton.mp he.2
    have htv_ne : D.tail e ≠ v := fun h => he.1 (Finset.mem_singleton.mpr h)
    have htU : D.tail e ∈ U := by
      by_contra hnt
      have : e ∈ D.inArcs U := Digraph.mem_inArcs.mpr ⟨hnt, hhv ▸ hK_sub hv⟩
      have hpos : 0 < D.inDeg U := Finset.card_pos.mpr ⟨e, this⟩
      have := hU.2; omega
    have ht_notK : D.tail e ∉ K := by
      intro htK
      have he_out : e ∈ D.outArcs {D.tail e} :=
        Digraph.mem_outArcs.mpr ⟨Finset.mem_singleton_self _, fun h => htv_ne (hhv.symm.trans (Finset.mem_singleton.mp h)).symm⟩
      exact hK_all_out (D.tail e) htK e he_out (hhv ▸ hK_sub hv)
    exact Finset.mem_sdiff.mpr ⟨htU, ht_notK⟩
  have hU'_ne : U'.Nonempty := by
    by_cases hKemp : K = ∅
    · rcases hU.1.1 with ⟨u, hu⟩
      exact ⟨u, Finset.mem_sdiff.mpr ⟨hu, by rw [hKemp]; exact Finset.notMem_empty u⟩⟩
    · rcases Finset.ne_empty_iff_nonempty.mp hKemp with ⟨v, hv⟩
      have hin_pos : 0 < (D.inArcs {v}).card := by
        change 0 < D.inDeg {v}; rw [hK_in1 v hv]; omega
      rcases Finset.card_pos.mp hin_pos with ⟨e, he⟩
      exact ⟨D.tail e, hpred_in_U' v hv e he⟩
  have hU'_ne_univ : U' ≠ Finset.univ := fun h =>
    hU.1.2 (Finset.eq_univ_iff_forall.mpr fun v => (Finset.mem_sdiff.mp (h ▸ Finset.mem_univ v)).1)
  have hU'_in0 : D.inDeg U' = 0 := by
    rw [Digraph.inDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [Digraph.mem_inArcs] at he
    have hhU : D.head e ∈ U := (Finset.mem_sdiff.mp he.2).1
    have hh_notK : D.head e ∉ K := (Finset.mem_sdiff.mp he.2).2
    by_cases htU : D.tail e ∈ U
    · have htK : D.tail e ∈ K := by
        by_contra hntK; exact he.1 (Finset.mem_sdiff.mpr ⟨htU, hntK⟩)
      have he_out : e ∈ D.outArcs {D.tail e} :=
        Digraph.mem_outArcs.mpr ⟨Finset.mem_singleton_self _,
          fun h => hL e (Finset.mem_singleton.mp h).symm⟩
      exact hK_all_out (D.tail e) htK e he_out hhU
    · have : e ∈ D.inArcs U := Digraph.mem_inArcs.mpr ⟨htU, hhU⟩
      have hpos : 0 < D.inDeg U := Finset.card_pos.mpr ⟨e, this⟩
      have := hU.2; omega
  have hterm : ∀ t ∈ T, t ∈ U' ↔ t ∈ U := by
    intro t ht
    simp only [U', Finset.mem_sdiff]
    exact ⟨fun h => h.1, fun h => ⟨h, fun hK => hK_disj_T t hK ht⟩⟩
  -- Exact arc decomposition of `D.outArcs U` and `D.outArcs U'`.
  let A₁ : Finset E := (D.outArcs U).filter fun e => D.tail e ∉ K
  let A₂ : Finset E := (D.outArcs U).filter fun e => D.tail e ∈ K
  let A₃ : Finset E := (D.outArcs U').filter fun e => D.head e ∈ K
  have houtU_split : D.outArcs U = A₁ ∪ A₂ := by
    ext e; simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj12 : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have houtU'_split : D.outArcs U' = A₁ ∪ A₃ := by
    ext e
    simp only [A₁, A₃, Finset.mem_union, Finset.mem_filter, Digraph.mem_outArcs, U',
      Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨htU, ht_nK⟩, hnh⟩
      by_cases hhU : D.head e ∈ U
      · right
        have hhK : D.head e ∈ K := by by_contra h; exact hnh ⟨hhU, h⟩
        exact ⟨⟨⟨htU, ht_nK⟩, hnh⟩, hhK⟩
      · left; exact ⟨⟨htU, hhU⟩, ht_nK⟩
    · rintro (⟨⟨htU, hhU⟩, ht_nK⟩ | ⟨h1, _⟩)
      · exact ⟨⟨htU, ht_nK⟩, fun h => hhU h.1⟩
      · exact h1
  have hdisj13 : Disjoint A₁ A₃ := by
    rw [Finset.disjoint_left]; intro e h1 h3
    have hh_notU : D.head e ∉ U := (Digraph.mem_outArcs.mp (Finset.mem_filter.mp h1).1).2
    have hhK : D.head e ∈ K := (Finset.mem_filter.mp h3).2
    exact hh_notU (hK_sub hhK)
  have hA₂_eq : A₂ = K.biUnion (fun v => D.outArcs {v}) := by
    ext e
    simp only [A₂, Finset.mem_filter, Finset.mem_biUnion, Digraph.mem_outArcs, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hh_notU⟩, htK⟩
      exact ⟨D.tail e, htK, rfl, fun h => hL e h.symm⟩
    · rintro ⟨v, hvK, rfl, hne⟩
      have he_out : e ∈ D.outArcs {D.tail e} :=
        Digraph.mem_outArcs.mpr ⟨Finset.mem_singleton_self _, fun h => hne (Finset.mem_singleton.mp h)⟩
      exact ⟨⟨hK_sub hvK, hK_all_out (D.tail e) hvK e he_out⟩, hvK⟩
  have hA₂_card : A₂.card = 2 * K.card := by
    rw [hA₂_eq, Finset.card_biUnion]
    · calc ∑ v ∈ K, (D.outArcs {v}).card = ∑ _v ∈ K, 2 :=
            Finset.sum_congr rfl fun v hv => hK_out2 v hv
        _ = 2 * K.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · intro u _ v _ huv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro e heu hev
      have h1 : D.tail e = u := Finset.mem_singleton.mp (Digraph.mem_outArcs.mp heu).1
      have h2 : D.tail e = v := Finset.mem_singleton.mp (Digraph.mem_outArcs.mp hev).1
      exact huv (h1.symm.trans h2)
  have hA₃_eq : A₃ = K.biUnion (fun v => D.inArcs {v}) := by
    ext e
    simp only [A₃, Finset.mem_filter, Finset.mem_biUnion, Digraph.mem_outArcs, Digraph.mem_inArcs,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, _⟩, hhK⟩
      exact ⟨D.head e, hhK, fun h => hL e h, rfl⟩
    · rintro ⟨v, hvK, hne, rfl⟩
      have he_in : e ∈ D.inArcs {D.head e} :=
        Digraph.mem_inArcs.mpr ⟨fun h => hne (Finset.mem_singleton.mp h), Finset.mem_singleton_self _⟩
      have htU' := hpred_in_U' (D.head e) hvK e he_in
      exact ⟨⟨htU', fun hm => (Finset.mem_sdiff.mp hm).2 hvK⟩, hvK⟩
  have hA₃_card : A₃.card = K.card := by
    rw [hA₃_eq, Finset.card_biUnion]
    · calc ∑ v ∈ K, (D.inArcs {v}).card = ∑ _v ∈ K, 1 :=
            Finset.sum_congr rfl fun v hv => hK_in1 v hv
        _ = K.card := by simp
    · intro u _ v _ huv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro e heu hev
      have h1 : D.head e = u := Finset.mem_singleton.mp (Digraph.mem_inArcs.mp heu).2
      have h2 : D.head e = v := Finset.mem_singleton.mp (Digraph.mem_inArcs.mp hev).2
      exact huv (h1.symm.trans h2)
  refine ⟨⟨⟨hU'_ne, hU'_ne_univ⟩, hU'_in0⟩, hterm, ?_⟩
  have hcU : D.outDeg U = A₁.card + 2 * K.card := by
    unfold Digraph.outDeg; rw [houtU_split, Finset.card_union_of_disjoint hdisj12, hA₂_card]
  have hcU' : D.outDeg U' = A₁.card + K.card := by
    unfold Digraph.outDeg; rw [houtU'_split, Finset.card_union_of_disjoint hdisj13, hA₃_card]
  omega

/-- Lemma 5.1 (Blue simultaneous cubic removals): symmetric statement for filter shores. -/
theorem lem_blue_simultaneous_removal {D : Digraph V E} (hL : D.IsLoopless) (T : Finset V)
    {F : Finset V} (hF : D.IsFilterShore F) :
    let K := blueRem D T F
    let F' := F \ K
    D.IsFilterShore F' ∧ (∀ t ∈ T, t ∈ F' ↔ t ∈ F) ∧ D.inDeg F' + K.card = D.inDeg F := by
  have hLrev : D.reverse.IsLoopless := fun e h => hL e h.symm
  have hFrev : D.reverse.IsIdealShore F := Digraph.isIdealShore_reverse_iff.mpr hF
  have hKeq : redRem D.reverse T F = blueRem D T F := by
    ext v
    simp only [redRem, blueRem, redCubic, blueCubic, Finset.mem_filter, Finset.mem_univ, true_and,
      Digraph.inDeg_reverse, Digraph.outDeg_reverse, Digraph.outArcs_reverse]
    simp only [Digraph.reverse]
    tauto
  have hres := lem_red_simultaneous_removal hLrev T hFrev
  rw [hKeq] at hres
  refine ⟨Digraph.isIdealShore_reverse_iff.mp hres.1, hres.2.1, ?_⟩
  simpa [Digraph.outDeg_reverse] using hres.2.2

/-- Total mass of red rows removing `v`. -/
def natRedP (D : Digraph V E) (T : Finset V) (kR : Finset V → ℕ) (v : V) : ℕ :=
  ∑ I : Finset V, if v ∈ redRem D T I then kR I else 0

/-- Total mass of blue rows removing `v`. -/
def natBlueP (D : Digraph V E) (T : Finset V) (kB : Finset V → ℕ) (v : V) : ℕ :=
  ∑ F : Finset V, if v ∈ blueRem D T F then kB F else 0

/-- Lemma 5.2(a) (Red chain identity): on a laminar red support, every red nonterminal cubic
vertex `v` with outgoing pair `{e, f}` satisfies `P_v = min(r_e, r_f)`. -/
lemma lem_chain_identity_red {D : Digraph V E} (T : Finset V) {kR : Finset V → ℕ}
    (hlam : IsLaminar (Finset.univ.filter fun I => 0 < kR I))
    {v : V} (hv : v ∈ redCubic D T) {e f : E} (hout : D.outArcs {v} = {e, f}) :
    natRedP D T kR v = min (natRedLoad D kR e) (natRedLoad D kR f) := by
  let SR : Finset (Finset V) := Finset.univ.filter fun I => 0 < kR I
  let Se : Finset (Finset V) := SR.filter fun I => e ∈ D.outArcs I
  let Sf : Finset (Finset V) := SR.filter fun I => f ∈ D.outArcs I
  have he_t : D.tail e = v := Finset.mem_singleton.mp
    (Digraph.mem_outArcs.mp (hout ▸ Finset.mem_insert_self e {f})).1
  have hf_t : D.tail f = v := Finset.mem_singleton.mp
    (Digraph.mem_outArcs.mp (hout ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self f))).1
  have hcomp : Se ⊆ Sf ∨ Sf ⊆ Se := by
    by_contra hnot
    push Not at hnot
    rcases Finset.not_subset.mp hnot.1 with ⟨I₁, hI₁e, hI₁nf⟩
    rcases Finset.not_subset.mp hnot.2 with ⟨I₂, hI₂f, hI₂ne⟩
    have hI₁SR : I₁ ∈ SR := (Finset.mem_filter.mp hI₁e).1
    have hI₂SR : I₂ ∈ SR := (Finset.mem_filter.mp hI₂f).1
    have he₁ : e ∈ D.outArcs I₁ := (Finset.mem_filter.mp hI₁e).2
    have hf₂ : f ∈ D.outArcs I₂ := (Finset.mem_filter.mp hI₂f).2
    have hv₁ : v ∈ I₁ := he_t ▸ (Digraph.mem_outArcs.mp he₁).1
    have hv₂ : v ∈ I₂ := hf_t ▸ (Digraph.mem_outArcs.mp hf₂).1
    have hinter : (I₁ ∩ I₂).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hv₁, hv₂⟩⟩
    rcases hlam I₁ hI₁SR I₂ hI₂SR hinter with hsub | hsub
    · have hh₁ : D.head f ∈ I₁ := by
        by_contra hnh
        exact hI₁nf (Finset.mem_filter.mpr ⟨hI₁SR, Digraph.mem_outArcs.mpr ⟨hf_t.symm ▸ hv₁, hnh⟩⟩)
      exact (Digraph.mem_outArcs.mp hf₂).2 (hsub hh₁)
    · have hh₂ : D.head e ∈ I₂ := by
        by_contra hnh
        exact hI₂ne (Finset.mem_filter.mpr ⟨hI₂SR, Digraph.mem_outArcs.mpr ⟨he_t.symm ▸ hv₂, hnh⟩⟩)
      exact (Digraph.mem_outArcs.mp he₁).2 (hsub hh₂)
  have hre_eq : natRedLoad D kR e = ∑ I ∈ Se, kR I := by
    unfold natRedLoad
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_subset (fun I hI => ?_) (fun I hI hnot => ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hI).2⟩
    · have h0 : ¬ 0 < kR I := fun hpos =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩,
          (Finset.mem_filter.mp hI).2⟩)
      omega
  have hrf_eq : natRedLoad D kR f = ∑ I ∈ Sf, kR I := by
    unfold natRedLoad
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_subset (fun I hI => ?_) (fun I hI hnot => ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hI).2⟩
    · have h0 : ¬ 0 < kR I := fun hpos =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩,
          (Finset.mem_filter.mp hI).2⟩)
      omega
  have hP_eq : natRedP D T kR v = ∑ I ∈ Se ∩ Sf, kR I := by
    unfold natRedP
    rw [← Finset.sum_filter]
    have hrem_iff : ∀ I : Finset V, v ∈ redRem D T I ↔ e ∈ D.outArcs I ∧ f ∈ D.outArcs I := by
      intro I
      simp only [redRem, Finset.mem_filter, hv, true_and]
      rw [hout]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        Digraph.mem_outArcs, he_t, hf_t]
      tauto
    symm
    refine Finset.sum_subset (fun I hI => ?_) (fun I hI hnot => ?_)
    · rcases Finset.mem_inter.mp hI with ⟨hIe, hIf⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hrem_iff I).mpr ⟨(Finset.mem_filter.mp hIe).2, (Finset.mem_filter.mp hIf).2⟩⟩
    · have hrem := (hrem_iff I).mp (Finset.mem_filter.mp hI).2
      have h0 : ¬ 0 < kR I := fun hpos => by
        have hISR : I ∈ SR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        exact hnot (Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨hISR, hrem.1⟩, Finset.mem_filter.mpr ⟨hISR, hrem.2⟩⟩)
      omega
  rw [hP_eq, hre_eq, hrf_eq]
  rcases hcomp with hsub | hsub
  · rw [Finset.inter_eq_left.mpr hsub, min_eq_left (Finset.sum_le_sum_of_subset hsub)]
  · rw [Finset.inter_eq_right.mpr hsub, min_eq_right (Finset.sum_le_sum_of_subset hsub)]

/-- Lemma 5.2(a) (Blue chain identity): symmetric identity `P_v = min(s_e, s_f)`. -/
lemma lem_chain_identity_blue {D : Digraph V E} (T : Finset V) {kB : Finset V → ℕ}
    (hlam : IsLaminar (Finset.univ.filter fun F => 0 < kB F))
    {v : V} (hv : v ∈ blueCubic D T) {e f : E} (hin : D.inArcs {v} = {e, f}) :
    natBlueP D T kB v = min (natBlueLoad D kB e) (natBlueLoad D kB f) := by
  have hv_rev : v ∈ redCubic D.reverse T := by
    rcases (Finset.mem_filter.mp hv).2 with ⟨hnt, hin2, hout1⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt,
      by simpa [Digraph.inDeg_reverse] using hout1,
      by simpa [Digraph.outDeg_reverse] using hin2⟩
  have hout_rev : D.reverse.outArcs {v} = {e, f} := by simpa [Digraph.outArcs_reverse] using hin
  have h := lem_chain_identity_red (D := D.reverse) T hlam hv_rev hout_rev
  have hPeq : natRedP D.reverse T kB v = natBlueP D T kB v := by
    unfold natRedP natBlueP
    refine Finset.sum_congr rfl fun F _ => ?_
    have hKeq : redRem D.reverse T F = blueRem D T F := by
      ext u
      simp only [redRem, blueRem, redCubic, blueCubic, Finset.mem_filter, Finset.mem_univ, true_and,
        Digraph.inDeg_reverse, Digraph.outDeg_reverse, Digraph.outArcs_reverse]
      simp only [Digraph.reverse]
      tauto
    rw [hKeq]
  have hLeq : ∀ a : E, natRedLoad D.reverse kB a = natBlueLoad D kB a := fun a => by
    unfold natRedLoad natBlueLoad
    refine Finset.sum_congr rfl fun F _ => by simp [Digraph.outArcs_reverse]
  rwa [hPeq, hLeq e, hLeq f] at h

/-- Lemma 5.2(b) (Disjoint slot budget, unified for both local and global charging):
given a loopless digraph `D`, terminal set `T`, laminar integer masses `(kR, kB)`,
a set `S2_src` of degree-2 sources with zero outgoing red load, and a set `S2_snk` of degree-2
sinks with zero incoming blue load, we have
`P_priv + F_* ≤ D_0` and `H_* ≤ P_* + P_priv`. -/
lemma lem_disjoint_slot_budget {D : Digraph V E} (hL : D.IsLoopless) (T : Finset V)
    {kR kB : Finset V → ℕ}
    (hlamR : IsLaminar (Finset.univ.filter fun I => 0 < kR I))
    (hlamB : IsLaminar (Finset.univ.filter fun F => 0 < kB F))
    (S2_src S2_snk : Finset V)
    (hsrc_deg : ∀ v ∈ S2_src, D.cutDeg {v} = 2 ∧ D.inDeg {v} = 0)
    (hsnk_deg : ∀ v ∈ S2_snk, D.cutDeg {v} = 2 ∧ D.outDeg {v} = 0)
    (hsrc_r0 : ∀ v ∈ S2_src, ∀ e ∈ D.outArcs {v}, natRedLoad D kR e = 0)
    (hsnk_s0 : ∀ v ∈ S2_snk, ∀ e ∈ D.inArcs {v}, natBlueLoad D kB e = 0) :
    let w := natWeight D kR kB
    let r := natRedLoad D kR
    let s := natBlueLoad D kB
    let Hstar := ∑ v ∈ redCubic D T, minIncWeight D w v + ∑ v ∈ blueCubic D T, minIncWeight D w v
    let Pstar := ∑ v ∈ redCubic D T, natRedP D T kR v + ∑ v ∈ blueCubic D T, natBlueP D T kB v
    let Ppriv := ∑ v ∈ redCubic D T, (minIncWeight D w v - natRedP D T kR v) +
                 ∑ v ∈ blueCubic D T, (minIncWeight D w v - natBlueP D T kB v)
    let Fstar := ∑ v ∈ S2_src, (∑ e ∈ D.cut {v}, w e) + ∑ v ∈ S2_snk, (∑ e ∈ D.cut {v}, w e)
    let D0 := ∑ e : E, ((w e - r e) + (w e - s e))
    Hstar ≤ Pstar + Ppriv ∧ Ppriv + Fstar ≤ D0 := by
  intro w r s Hstar Pstar Ppriv Fstar D0
  constructor
  · -- `h_v ≤ P_v + (h_v - P_v)` termwise.
    have h1 : ∑ v ∈ redCubic D T, minIncWeight D w v ≤
        ∑ v ∈ redCubic D T, natRedP D T kR v +
        ∑ v ∈ redCubic D T, (minIncWeight D w v - natRedP D T kR v) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => by omega
    have h2 : ∑ v ∈ blueCubic D T, minIncWeight D w v ≤
        ∑ v ∈ blueCubic D T, natBlueP D T kB v +
        ∑ v ∈ blueCubic D T, (minIncWeight D w v - natBlueP D T kB v) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => by omega
    dsimp only [Hstar, Pstar, Ppriv]; omega
  · -- Group `D0` by tails (red slots) and heads (blue slots)!
    have hred_slots : ∑ v : V, ∑ e ∈ D.outArcs {v}, (w e - r e) = ∑ e : E, (w e - r e) := by
      have h1 : ∀ e : E, (∑ v : V, if e ∈ D.outArcs {v} then (w e - r e) else 0) = w e - r e := by
        intro e
        have hEq : ∀ v : V, (if e ∈ D.outArcs {v} then (w e - r e) else 0) =
            if v = D.tail e then (w e - r e) else 0 := by
          intro v
          refine if_congr ?_ rfl rfl
          simp only [Digraph.mem_outArcs, Finset.mem_singleton]
          exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, fun h' => hL e (h'.trans h).symm⟩⟩
        rw [Finset.sum_congr rfl fun v _ => hEq v]
        simp
      calc ∑ v : V, ∑ e ∈ D.outArcs {v}, (w e - r e)
          = ∑ v : V, ∑ e : E, if e ∈ D.outArcs {v} then (w e - r e) else 0 :=
            Finset.sum_congr rfl fun v _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ e : E, ∑ v : V, if e ∈ D.outArcs {v} then (w e - r e) else 0 := Finset.sum_comm
        _ = ∑ e : E, (w e - r e) := Finset.sum_congr rfl fun e _ => h1 e
    have hblue_slots : ∑ v : V, ∑ e ∈ D.inArcs {v}, (w e - s e) = ∑ e : E, (w e - s e) := by
      have h1 : ∀ e : E, (∑ v : V, if e ∈ D.inArcs {v} then (w e - s e) else 0) = w e - s e := by
        intro e
        have hEq : ∀ v : V, (if e ∈ D.inArcs {v} then (w e - s e) else 0) =
            if v = D.head e then (w e - s e) else 0 := by
          intro v
          refine if_congr ?_ rfl rfl
          simp only [Digraph.mem_inArcs, Finset.mem_singleton]
          exact ⟨fun h => h.2.symm, fun h => ⟨fun h' => hL e (h'.trans h), h.symm⟩⟩
        rw [Finset.sum_congr rfl fun v _ => hEq v]
        simp
      calc ∑ v : V, ∑ e ∈ D.inArcs {v}, (w e - s e)
          = ∑ v : V, ∑ e : E, if e ∈ D.inArcs {v} then (w e - s e) else 0 :=
            Finset.sum_congr rfl fun v _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ e : E, ∑ v : V, if e ∈ D.inArcs {v} then (w e - s e) else 0 := Finset.sum_comm
        _ = ∑ e : E, (w e - s e) := Finset.sum_congr rfl fun e _ => h1 e
    have hD0_eq : D0 = (∑ v : V, ∑ e ∈ D.outArcs {v}, (w e - r e)) +
        (∑ v : V, ∑ e ∈ D.inArcs {v}, (w e - s e)) := by
      dsimp only [D0]; rw [Finset.sum_add_distrib, hred_slots, hblue_slots]
    -- Bound red cubic `P_priv` termwise by red slots.
    have hrc_le : ∀ v ∈ redCubic D T,
        minIncWeight D w v - natRedP D T kR v ≤ ∑ e ∈ D.outArcs {v}, (w e - r e) := by
      intro v hv
      have hout2 : (D.outArcs {v}).card = 2 := (Finset.mem_filter.mp hv).2.2.2
      rcases Finset.card_eq_two.mp hout2 with ⟨e, f, _, hout⟩
      have hP := lem_chain_identity_red T hlamR hv hout
      have he_mem : e ∈ D.outArcs {v} := hout ▸ Finset.mem_insert_self e {f}
      have hf_mem : f ∈ D.outArcs {v} := hout ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self f)
      by_cases hrf : r e ≤ r f
      · have hPe : natRedP D T kR v = r e := hP.trans (min_eq_left hrf)
        have hle1 : minIncWeight D w v ≤ w e := minIncWeight_le_of_mem_cut w (Finset.mem_union_left _ he_mem)
        have hle2 : w e - r e ≤ ∑ a ∈ D.outArcs {v}, (w a - r a) :=
          Finset.single_le_sum (f := fun a => w a - r a) (fun _ _ => Nat.zero_le _) he_mem
        omega
      · have hPf : natRedP D T kR v = r f := hP.trans (min_eq_right (le_of_not_ge hrf))
        have hle1 : minIncWeight D w v ≤ w f := minIncWeight_le_of_mem_cut w (Finset.mem_union_left _ hf_mem)
        have hle2 : w f - r f ≤ ∑ a ∈ D.outArcs {v}, (w a - r a) :=
          Finset.single_le_sum (f := fun a => w a - r a) (fun _ _ => Nat.zero_le _) hf_mem
        omega
    -- Bound blue cubic `P_priv` termwise by blue slots.
    have hbc_le : ∀ v ∈ blueCubic D T,
        minIncWeight D w v - natBlueP D T kB v ≤ ∑ e ∈ D.inArcs {v}, (w e - s e) := by
      intro v hv
      have hin2 : (D.inArcs {v}).card = 2 := (Finset.mem_filter.mp hv).2.2.1
      rcases Finset.card_eq_two.mp hin2 with ⟨e, f, _, hin⟩
      have hP := lem_chain_identity_blue T hlamB hv hin
      have he_mem : e ∈ D.inArcs {v} := hin ▸ Finset.mem_insert_self e {f}
      have hf_mem : f ∈ D.inArcs {v} := hin ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self f)
      by_cases hsf : s e ≤ s f
      · have hPe : natBlueP D T kB v = s e := hP.trans (min_eq_left hsf)
        have hle1 : minIncWeight D w v ≤ w e := minIncWeight_le_of_mem_cut w (Finset.mem_union_right _ he_mem)
        have hle2 : w e - s e ≤ ∑ a ∈ D.inArcs {v}, (w a - s a) :=
          Finset.single_le_sum (f := fun a => w a - s a) (fun _ _ => Nat.zero_le _) he_mem
        omega
      · have hPf : natBlueP D T kB v = s f := hP.trans (min_eq_right (le_of_not_ge hsf))
        have hle1 : minIncWeight D w v ≤ w f := minIncWeight_le_of_mem_cut w (Finset.mem_union_right _ hf_mem)
        have hle2 : w f - s f ≤ ∑ a ∈ D.inArcs {v}, (w a - s a) :=
          Finset.single_le_sum (f := fun a => w a - s a) (fun _ _ => Nat.zero_le _) hf_mem
        omega
    -- Degree-2 sources equal red slots; degree-2 sinks equal blue slots.
    have hsrc_eq : ∀ v ∈ S2_src, ∑ e ∈ D.cut {v}, w e = ∑ e ∈ D.outArcs {v}, (w e - r e) := by
      intro v hv
      rw [D.cut_eq_outArcs_of_inDeg_zero (hsrc_deg v hv).2]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [show r e = 0 from hsrc_r0 v hv e he, Nat.sub_zero]
    have hsnk_eq : ∀ v ∈ S2_snk, ∑ e ∈ D.cut {v}, w e = ∑ e ∈ D.inArcs {v}, (w e - s e) := by
      intro v hv
      rw [D.cut_eq_inArcs_of_outDeg_zero (hsnk_deg v hv).2]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [show s e = 0 from hsnk_s0 v hv e he, Nat.sub_zero]
    have hdisj_r : Disjoint (redCubic D T) S2_src := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have hin1 := (Finset.mem_filter.mp h1).2.2.1
      have hin0 := (hsrc_deg v h2).2
      omega
    have hdisj_b : Disjoint (blueCubic D T) S2_snk := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have hout1 := (Finset.mem_filter.mp h1).2.2.2
      have hout0 := (hsnk_deg v h2).2
      omega
    have hred_tot : (∑ v ∈ redCubic D T, (minIncWeight D w v - natRedP D T kR v)) +
        (∑ v ∈ S2_src, ∑ e ∈ D.cut {v}, w e) ≤ ∑ v : V, ∑ e ∈ D.outArcs {v}, (w e - r e) := by
      calc (∑ v ∈ redCubic D T, (minIncWeight D w v - natRedP D T kR v)) +
            (∑ v ∈ S2_src, ∑ e ∈ D.cut {v}, w e)
          ≤ (∑ v ∈ redCubic D T, ∑ e ∈ D.outArcs {v}, (w e - r e)) +
            (∑ v ∈ S2_src, ∑ e ∈ D.outArcs {v}, (w e - r e)) :=
            Nat.add_le_add (Finset.sum_le_sum hrc_le) (le_of_eq (Finset.sum_congr rfl hsrc_eq))
        _ = ∑ v ∈ redCubic D T ∪ S2_src, ∑ e ∈ D.outArcs {v}, (w e - r e) :=
            (Finset.sum_union hdisj_r).symm
        _ ≤ ∑ v : V, ∑ e ∈ D.outArcs {v}, (w e - r e) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hblue_tot : (∑ v ∈ blueCubic D T, (minIncWeight D w v - natBlueP D T kB v)) +
        (∑ v ∈ S2_snk, ∑ e ∈ D.cut {v}, w e) ≤ ∑ v : V, ∑ e ∈ D.inArcs {v}, (w e - s e) := by
      calc (∑ v ∈ blueCubic D T, (minIncWeight D w v - natBlueP D T kB v)) +
            (∑ v ∈ S2_snk, ∑ e ∈ D.cut {v}, w e)
          ≤ (∑ v ∈ blueCubic D T, ∑ e ∈ D.inArcs {v}, (w e - s e)) +
            (∑ v ∈ S2_snk, ∑ e ∈ D.inArcs {v}, (w e - s e)) :=
            Nat.add_le_add (Finset.sum_le_sum hbc_le) (le_of_eq (Finset.sum_congr rfl hsnk_eq))
        _ = ∑ v ∈ blueCubic D T ∪ S2_snk, ∑ e ∈ D.inArcs {v}, (w e - s e) :=
            (Finset.sum_union hdisj_b).symm
        _ ≤ ∑ v : V, ∑ e ∈ D.inArcs {v}, (w e - s e) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [hD0_eq]
    dsimp only [Ppriv, Fstar]
    omega

/-- Basic load-imbalance identity `2 * W = ∑ (r_e + s_e) + D_0`. -/
lemma two_total_weight_eq_loads_add_imbalance (D : Digraph V E) (kR kB : Finset V → ℕ) :
    let w := natWeight D kR kB
    let r := natRedLoad D kR
    let s := natBlueLoad D kB
    2 * (∑ e : E, w e) = (∑ e : E, (r e + s e)) + ∑ e : E, ((w e - r e) + (w e - s e)) := by
  intro w r s
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hr : r e ≤ w e := le_max_left _ _
  have hs : s e ≤ w e := le_max_right _ _
  omega

end RemovalsAndBudget

/-! ### Section 5.2: Local Kruskal Charging and Existence of `IsAsymColoring` -/

section LocalCharging

variable {Q E : Type*} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E]

/-- Helper: every reduced local shore is 2-edge-connected. -/
lemma IsReducedLocalShore.isEdgeConnected_two {L : Digraph Q E} {h x y : Q} {t : ℕ}
    (hred : IsReducedLocalShore L h x y t) : L.IsEdgeConnected 2 :=
  fun Z hZ => (hred.localShore.conn Z hZ).1

/-- Local charging inequality `(5.4)` on integer masses:
`4 * C_* + M ≤ 4 * B` for every nonnegative integer mass pair supported on positive-cost rows
of a reduced local shore `(L, h, x, y)` with `k ≥ 3` and `t = 4 * (k - 1)` having separately
laminar supports. -/
theorem lem_local_charging_nat {L : Digraph Q E} {h x y : Q} {k : ℕ} (hk : 3 ≤ k)
    (hred : IsReducedLocalShore L h x y (4 * (k - 1)))
    {kR kB : Finset Q → ℕ}
    (hRsupp : ∀ I, 0 < kR I → L.IsIdealShore I ∧ 2 ≤ localJR h x y k I)
    (hBsupp : ∀ F, 0 < kB F → L.IsFilterShore F ∧ 2 ≤ localJB h x y k F)
    (hlamR : IsLaminar (Finset.univ.filter fun I => 0 < kR I))
    (hlamB : IsLaminar (Finset.univ.filter fun F => 0 < kB F)) :
    4 * dualCost (localJR h x y k) (localJB h x y k) (fun U => (kR U : ℝ)) (fun U => (kB U : ℝ)) +
      maxWeight L (fun U => (kR U : ℝ)) (fun U => (kB U : ℝ)) ≤
    4 * treeReserve L (fun U => (kR U : ℝ)) (fun U => (kB U : ℝ)) := by
  classical
  have : Nonempty Q := ⟨h⟩
  have h2ec : L.IsEdgeConnected 2 := hred.isEdgeConnected_two
  have hconn : L.IsWeaklyConnectedGraph := isWeaklyConnected_of_edgeConnected (by omega) h2ec
  have hfacts := prop_row_facts hk hred
  let T : Finset Q := {h, x, y}
  let w := natWeight L kR kB
  let r := natRedLoad L kR
  let s := natBlueLoad L kB
  let M := natMaxWeight L kR kB
  have hM : ∀ e : E, w e ≤ M := fun e => natWeight_le_natMaxWeight L kR kB e
  have hKruskal := treeReserve_nat_eq_kruskal hconn kR kB
  rw [← natDualCost_cast, ← natMaxWeight_cast, hKruskal.2]
  suffices hnat : 4 * natDualCost (localJR h x y k) (localJB h x y k) kR kB + M ≤
      4 * ∑ l ∈ Finset.Icc 1 M, ((heavyEdges w l).card - (L.numComps (lightEdges w l) - 1)) by
    exact_mod_cast hnat
  -- Step 1: Simultaneous cubic removals give `(5.1)`: `4 * C_* + P_* ≤ ∑ (r_e + s_e)`.
  let Pstar := ∑ v ∈ redCubic L T, natRedP L T kR v + ∑ v ∈ blueCubic L T, natBlueP L T kB v
  have hcharge_row : 4 * natDualCost (localJR h x y k) (localJB h x y k) kR kB + Pstar ≤
      ∑ e : E, (r e + s e) := by
    have hred_row : ∀ I : Finset Q, 4 * (localJR h x y k I - 1) * kR I +
        (redRem L T I).card * kR I ≤ L.outDeg I * kR I := by
      intro I
      by_cases hpos : 0 < kR I
      · rcases hRsupp I hpos with ⟨hI, hj⟩
        have hrem := lem_red_simultaneous_removal hred.loopless T hI
        have hj_eq : localJR h x y k (I \ redRem L T I) = localJR h x y k I := by
          rw [localJR_eq h x y (by omega), localJR_eq h x y (by omega)]
          have hh := hrem.2.1 h (by simp [T])
          have hx := hrem.2.1 x (by simp [T])
          have hy := hrem.2.1 y (by simp [T])
          simp only [hh, hx, hy]
        have hbound := (hfacts.1 (I \ redRem L T I) hrem.1 (hj_eq ▸ hj)).1
        rw [hj_eq] at hbound
        have hle : 4 * (localJR h x y k I - 1) + (redRem L T I).card ≤ L.outDeg I := by omega
        calc 4 * (localJR h x y k I - 1) * kR I + (redRem L T I).card * kR I
            = (4 * (localJR h x y k I - 1) + (redRem L T I).card) * kR I := by ring
          _ ≤ L.outDeg I * kR I := Nat.mul_le_mul_right _ hle
      · have h0 : kR I = 0 := by omega
        simp [h0]
    have hblue_row : ∀ F : Finset Q, 4 * (localJB h x y k F - 1) * kB F +
        (blueRem L T F).card * kB F ≤ L.inDeg F * kB F := by
      intro F
      by_cases hpos : 0 < kB F
      · rcases hBsupp F hpos with ⟨hF, hj⟩
        have hrem := lem_blue_simultaneous_removal hred.loopless T hF
        have hj_eq : localJB h x y k (F \ blueRem L T F) = localJB h x y k F := by
          rw [localJB_eq h x y (by omega), localJB_eq h x y (by omega)]
          have hh := hrem.2.1 h (by simp [T])
          have hx := hrem.2.1 x (by simp [T])
          have hy := hrem.2.1 y (by simp [T])
          simp only [hh, hx, hy]
        have hbound := (hfacts.2.1 (F \ blueRem L T F) hrem.1 (hj_eq ▸ hj)).1
        rw [hj_eq] at hbound
        have hle : 4 * (localJB h x y k F - 1) + (blueRem L T F).card ≤ L.inDeg F := by omega
        calc 4 * (localJB h x y k F - 1) * kB F + (blueRem L T F).card * kB F
            = (4 * (localJB h x y k F - 1) + (blueRem L T F).card) * kB F := by ring
          _ ≤ L.inDeg F * kB F := Nat.mul_le_mul_right _ hle
      · have h0 : kB F = 0 := by omega
        simp [h0]
    have hsum_r : ∑ I : Finset Q, L.outDeg I * kR I = ∑ e : E, r e := by
      have h1 : ∀ I : Finset Q, L.outDeg I * kR I = ∑ e : E, if e ∈ L.outArcs I then kR I else 0 := by
        intro I; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul]; rfl
      rw [Finset.sum_congr rfl fun I _ => h1 I, Finset.sum_comm]
      rfl
    have hsum_s : ∑ F : Finset Q, L.inDeg F * kB F = ∑ e : E, s e := by
      have h1 : ∀ F : Finset Q, L.inDeg F * kB F = ∑ e : E, if e ∈ L.inArcs F then kB F else 0 := by
        intro F; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul]; rfl
      rw [Finset.sum_congr rfl fun F _ => h1 F, Finset.sum_comm]
      rfl
    have hsum_Pr : ∑ I : Finset Q, (redRem L T I).card * kR I =
        ∑ v ∈ redCubic L T, natRedP L T kR v := by
      have h1 : ∀ I : Finset Q, (redRem L T I).card * kR I =
          ∑ v ∈ redCubic L T, if v ∈ redRem L T I then kR I else 0 := by
        intro I
        rw [← Finset.sum_filter]
        have hflt : (redCubic L T).filter (fun v => v ∈ redRem L T I) = redRem L T I := by
          ext v; simp [redRem]
        rw [hflt, Finset.sum_const, smul_eq_mul]
      rw [Finset.sum_congr rfl fun I _ => h1 I, Finset.sum_comm]
      rfl
    have hsum_Pb : ∑ F : Finset Q, (blueRem L T F).card * kB F =
        ∑ v ∈ blueCubic L T, natBlueP L T kB v := by
      have h1 : ∀ F : Finset Q, (blueRem L T F).card * kB F =
          ∑ v ∈ blueCubic L T, if v ∈ blueRem L T F then kB F else 0 := by
        intro F
        rw [← Finset.sum_filter]
        have hflt : (blueCubic L T).filter (fun v => v ∈ blueRem L T F) = blueRem L T F := by
          ext v; simp [blueRem]
        rw [hflt, Finset.sum_const, smul_eq_mul]
      rw [Finset.sum_congr rfl fun F _ => h1 F, Finset.sum_comm]
      rfl
    have hRtot := Finset.sum_le_sum fun I (_ : I ∈ Finset.univ) => hred_row I
    have hBtot := Finset.sum_le_sum fun F (_ : F ∈ Finset.univ) => hblue_row F
    rw [Finset.sum_add_distrib, hsum_Pr, hsum_r] at hRtot
    rw [Finset.sum_add_distrib, hsum_Pb, hsum_s] at hBtot
    have hmul4R : ∑ I : Finset Q, 4 * (localJR h x y k I - 1) * kR I =
        4 * ∑ I : Finset Q, (localJR h x y k I - 1) * kR I := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun I _ => by ring
    have hmul4B : ∑ F : Finset Q, 4 * (localJB h x y k F - 1) * kB F =
        4 * ∑ F : Finset Q, (localJB h x y k F - 1) * kB F := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun F _ => by ring
    rw [hmul4R] at hRtot; rw [hmul4B] at hBtot
    rw [Finset.sum_add_distrib]
    unfold natDualCost; dsimp only [Pstar]
    omega
  -- Step 2: Disjoint slot budget (`H_* ≤ P_* + P_priv` and `P_priv + F_* ≤ D_0`).
  let S2_src : Finset Q := Finset.univ.filter fun v => L.cutDeg {v} = 2 ∧ L.inDeg {v} = 0
  let S2_snk : Finset Q := Finset.univ.filter fun v => L.cutDeg {v} = 2 ∧ L.outDeg {v} = 0
  have hsrc_r0 : ∀ v ∈ S2_src, ∀ e ∈ L.outArcs {v}, r e = 0 := by
    intro v hv e he
    have hvh : v = h := by
      rcases hfacts.2.2 v (Finset.mem_filter.mp hv).2.1 with ⟨_, hvh⟩ | ⟨hout0, _⟩
      · exact hvh
      · have hsum := L.cutDeg_eq_outDeg_add_inDeg {v}
        have := (Finset.mem_filter.mp hv).2.1; have := (Finset.mem_filter.mp hv).2.2; omega
    have hte : L.tail e = h := hvh ▸ Finset.mem_singleton.mp (Digraph.mem_outArcs.mp he).1
    refine Finset.sum_eq_zero fun I _ => ?_
    split_ifs with heI
    · by_contra hne0
      have hpos : 0 < kR I := Nat.pos_of_ne_zero hne0
      rcases hRsupp I hpos with ⟨hI, hj⟩
      have hnh := (hfacts.1 I hI hj).2
      exact hnh (hte ▸ (Digraph.mem_outArcs.mp heI).1)
    · rfl
  have hsnk_s0 : ∀ v ∈ S2_snk, ∀ e ∈ L.inArcs {v}, s e = 0 := by
    intro v hv e he
    have hvxy : v = x ∨ v = y := by
      rcases hfacts.2.2 v (Finset.mem_filter.mp hv).2.1 with ⟨hin0, _⟩ | ⟨_, hvxy⟩
      · have hsum := L.cutDeg_eq_outDeg_add_inDeg {v}
        have := (Finset.mem_filter.mp hv).2.1; have := (Finset.mem_filter.mp hv).2.2; omega
      · exact hvxy
    have hhe : L.head e = x ∨ L.head e = y := by
      have h1 := Finset.mem_singleton.mp (Digraph.mem_inArcs.mp he).2
      exact hvxy.imp (h1.trans ·) (h1.trans ·)
    refine Finset.sum_eq_zero fun F _ => ?_
    split_ifs with heF
    · by_contra hne0
      have hpos : 0 < kB F := Nat.pos_of_ne_zero hne0
      rcases hBsupp F hpos with ⟨hF, hj⟩
      have hxy := (hfacts.2.1 F hF hj).2
      rcases hhe with hxF | hyF
      · exact hxy.1 (hxF ▸ (Digraph.mem_inArcs.mp heF).2)
      · exact hxy.2 (hyF ▸ (Digraph.mem_inArcs.mp heF).2)
    · rfl
  have hbudget := lem_disjoint_slot_budget hred.loopless T hlamR hlamB S2_src S2_snk
    (fun v hv => (Finset.mem_filter.mp hv).2) (fun v hv => (Finset.mem_filter.mp hv).2)
    hsrc_r0 hsnk_s0
  -- Step 3: Kruskal level accounting (Lemma 5.3).
  -- Every nonterminal cubic vertex belongs to `redCubic L T ∪ blueCubic L T`.
  let cubicNT : Finset Q := redCubic L T ∪ blueCubic L T
  have hcubicNT_eq : cubicNT = Finset.univ.filter fun v => v ∉ T ∧ L.cutDeg {v} = 3 := by
    ext v
    simp only [cubicNT, redCubic, blueCubic, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (⟨hnt, hin1, hout2⟩ | ⟨hnt, hin2, hout1⟩)
      · exact ⟨hnt, by rw [L.cutDeg_eq_outDeg_add_inDeg {v}]; omega⟩
      · exact ⟨hnt, by rw [L.cutDeg_eq_outDeg_add_inDeg {v}]; omega⟩
    · rintro ⟨hnt, hd3⟩
      have hsum := L.cutDeg_eq_outDeg_add_inDeg {v}
      have hv_shore : IsShore ({v} : Finset Q) := by
        refine isShore_iff.mpr ⟨Finset.singleton_nonempty v, ?_⟩
        have hgt1 : 1 < (Finset.univ : Finset Q).card := by
          rw [Finset.card_univ]; have := hred.card_ge_two; omega
        rcases Finset.exists_mem_ne hgt1 v with ⟨u, _, huv⟩
        exact ⟨u, Finset.mem_compl.mpr (by simp [huv])⟩
      have hni0 : L.inDeg {v} ≠ 0 := by
        intro hin0
        have hnh : h ∉ ({v} : Finset Q) := by simp; intro hEq; exact hnt (hEq ▸ by simp [T])
        have hd := (hred.localShore.dicut {v} ⟨hv_shore, hin0⟩).1 hnh
        have hout3 : L.outDeg {v} = 3 := by omega
        split_ifs at hd <;> omega
      have hno0 : L.outDeg {v} ≠ 0 := by
        intro hout0
        have hI : L.IsIdealShore ({v}ᶜ) :=
          Digraph.isFilterShore_iff_isIdealShore_compl.mp ⟨hv_shore, hout0⟩
        have hout3 : L.outDeg ({v}ᶜ) = 3 := by
          rw [← L.cutDeg_eq_outDeg_of_inDeg_zero hI.2, Digraph.cutDeg_compl, hd3]
        have hhI : h ∈ ({v}ᶜ : Finset Q) := Finset.mem_compl.mpr (by simp; intro hEq; exact hnt (hEq ▸ by simp [T]))
        have hxI : x ∈ ({v}ᶜ : Finset Q) := Finset.mem_compl.mpr (by simp; intro hEq; exact hnt (hEq ▸ by simp [T]))
        have hyI : y ∈ ({v}ᶜ : Finset Q) := Finset.mem_compl.mpr (by simp; intro hEq; exact hnt (hEq ▸ by simp [T]))
        have hd := (hred.localShore.dicut ({v}ᶜ) hI).2 ⟨hhI, hxI, hyI⟩
        omega
      by_cases hin1 : L.inDeg {v} = 1
      · exact Or.inl ⟨hnt, hin1, by omega⟩
      · exact Or.inr ⟨hnt, by omega, by omega⟩
  -- Every degree-2 vertex belongs to `S2_src ∪ S2_snk` (disjoint union).
  let deg2V : Finset Q := S2_src ∪ S2_snk
  have hdeg2V_eq : deg2V = Finset.univ.filter fun v => L.cutDeg {v} = 2 := by
    ext v
    simp only [deg2V, S2_src, S2_snk, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h2, _⟩ | ⟨h2, _⟩) <;> exact h2
    · intro h2
      rcases hfacts.2.2 v h2 with ⟨hin0, _⟩ | ⟨hout0, _⟩
      · exact Or.inl ⟨h2, hin0⟩
      · exact Or.inr ⟨h2, hout0⟩
  have hdisj_deg2 : Disjoint S2_src S2_snk := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have hsum := L.cutDeg_eq_outDeg_add_inDeg {v}
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h1).2.2
    have := (Finset.mem_filter.mp h2).2.2; omega
  have hcut_ne_all : ∀ v : Q, (L.cut {v}).Nonempty := by
    intro v
    have hv_shore : IsShore ({v} : Finset Q) := by
      refine isShore_iff.mpr ⟨Finset.singleton_nonempty v, ?_⟩
      have hgt1 : 1 < (Finset.univ : Finset Q).card := by
        rw [Finset.card_univ]; have := hred.card_ge_two; omega
      rcases Finset.exists_mem_ne hgt1 v with ⟨u, _, huv⟩
      exact ⟨u, Finset.mem_compl.mpr (by simp [huv])⟩
    have := h2ec {v} hv_shore
    exact Finset.card_pos.mp (by change 0 < L.cutDeg {v}; omega)
  let discLevels : Finset ℕ := (Finset.Icc 1 M).filter fun l => 2 ≤ L.numComps (lightEdges w l)
  let hl (l : ℕ) : ℕ := (cubicNT.filter fun v => ({v} : Finset Q) ∈ L.comps (lightEdges w l)).card
  let ql (l : ℕ) : ℕ := (deg2V.filter fun v => ({v} : Finset Q) ∈ L.comps (lightEdges w l)).card
  have hsum_hl : ∑ l ∈ discLevels, hl l =
      ∑ v ∈ redCubic L T, minIncWeight L w v + ∑ v ∈ blueCubic L T, minIncWeight L w v := by
    have h1 := sum_singleton_comps_eq_sum_minIncWeight hred.loopless hred.card_ge_two w M hM
      cubicNT (fun v _ => hcut_ne_all v)
    rw [Finset.sum_union (disjoint_redCubic_blueCubic L T)] at h1
    exact h1
  have hsum_ql : 2 * ∑ l ∈ discLevels, ql l ≤
      ∑ v ∈ S2_src, (∑ e ∈ L.cut {v}, w e) + ∑ v ∈ S2_snk, (∑ e ∈ L.cut {v}, w e) := by
    have h1 := sum_singleton_comps_eq_sum_minIncWeight hred.loopless hred.card_ge_two w M hM
      deg2V (fun v _ => hcut_ne_all v)
    rw [h1, ← Finset.sum_union hdisj_deg2, Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have hv2 : (L.cut {v}).card = 2 := by
      rw [hdeg2V_eq] at hv; exact (Finset.mem_filter.mp hv).2
    rcases Finset.card_eq_two.mp hv2 with ⟨e₁, e₂, hne12, hcut2⟩
    have hle1 : minIncWeight L w v ≤ w e₁ :=
      minIncWeight_le_of_mem_cut w (hcut2 ▸ Finset.mem_insert_self e₁ {e₂})
    have hle2 : minIncWeight L w v ≤ w e₂ :=
      minIncWeight_le_of_mem_cut w (hcut2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂))
    rw [hcut2, Finset.sum_pair hne12]
    omega
  -- Per-level inequality for every `l ∈ Finset.Icc 1 M`:
  -- `2 * m_l + 1 ≤ 4 * (m_l - (n_l - 1)) + (if 2 ≤ n_l then hl l + ql l else 0)`.
  have hlevel_ineq : ∀ l ∈ Finset.Icc 1 M,
      2 * (heavyEdges w l).card + 1 ≤
        4 * ((heavyEdges w l).card - (L.numComps (lightEdges w l) - 1)) +
        (if 2 ≤ L.numComps (lightEdges w l) then hl l + ql l else 0) := by
    intro l hl_mem
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl_mem).1
    have hlM : l ≤ M := (Finset.mem_Icc.mp hl_mem).2
    have hnc_pos : 1 ≤ L.numComps (lightEdges w l) := L.numComps_pos _
    have hml_ge : L.numComps (lightEdges w l) - 1 ≤ (heavyEdges w l).card := hKruskal.1 l hl_mem
    by_cases hdisc : 2 ≤ L.numComps (lightEdges w l)
    · simp only [hdisc, ↓reduceIte]
      have h2m := sum_cutDeg_comps_le_two_heavy L w l
      let comps := L.comps (lightEdges w l)
      have hcomp_shore : ∀ Z ∈ comps, IsShore Z := by
        intro Z hZ
        rcases Finset.mem_image.mp hZ with ⟨u, _, rfl⟩
        refine isShore_iff.mpr ⟨⟨u, L.self_mem_compOf _ u⟩, ?_⟩
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hemp
        have h1 : comps = {Finset.univ} := by
          ext W; simp only [comps, Digraph.comps, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · rintro ⟨a, rfl⟩
            have ha : a ∈ L.compOf (lightEdges w l) u := hemp.symm ▸ Finset.mem_univ a
            exact (compOf_eq_iff.mpr (weakReach_symm (mem_compOf_iff.mp ha))).trans hemp
          · rintro rfl; exact ⟨u, hemp⟩
        have hnc1 : L.numComps (lightEdges w l) = 1 := by unfold Digraph.numComps; change comps.card = 1; rw [h1]; simp
        omega
      -- Componentwise bound: `4 ≤ cutDeg Z + extInc h x y Z + (if Z ∈ {singleton cubicNT}) + (if Z ∈ {singleton deg2V})`.
      have hcomp_bound : ∀ Z ∈ comps,
          4 ≤ L.cutDeg Z + extInc h x y Z +
            (if ∃ v ∈ cubicNT, Z = {v} then 1 else 0) +
            (if ∃ v ∈ deg2V, Z = {v} then 1 else 0) := by
        intro Z hZ
        have hconnZ := hred.localShore.conn Z (hcomp_shore Z hZ)
        by_cases hcard1 : 1 < Z.card
        · have h4 := hconnZ.2
          simp only [hcard1, ↓reduceIte] at h4
          omega
        · have hcard_eq1 : Z.card = 1 := by
            have := (hcomp_shore Z hZ).1.card_pos; omega
          rcases Finset.card_eq_one.mp hcard_eq1 with ⟨v, rfl⟩
          have hd2 := hconnZ.1
          by_cases hd_ge4 : 4 ≤ L.cutDeg {v}
          · omega
          · by_cases hd3 : L.cutDeg {v} = 3
            · by_cases hvT : v ∈ T
              · have hext : 1 ≤ extInc h x y {v} := by
                  simp only [T, Finset.mem_insert, Finset.mem_singleton] at hvT
                  unfold extInc
                  rcases hvT with rfl | rfl | rfl <;> (simp only [Finset.mem_singleton, ↓reduceIte]; omega)
                omega
              · have hvC : v ∈ cubicNT := by
                  rw [hcubicNT_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvT, hd3⟩
                have hex : ∃ u ∈ cubicNT, ({v} : Finset Q) = {u} := ⟨v, hvC, rfl⟩
                simp only [hex, ↓reduceIte]; omega
            · have hd2eq : L.cutDeg {v} = 2 := by omega
              have hvD : v ∈ deg2V := by
                rw [hdeg2V_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd2eq⟩
              have hex : ∃ u ∈ deg2V, ({v} : Finset Q) = {u} := ⟨v, hvD, rfl⟩
              have hext : 1 ≤ extInc h x y {v} := (hred.deg_two_ext v hd2eq).2
              simp only [hex, ↓reduceIte]; omega
      have hsum_comp := Finset.sum_le_sum hcomp_bound
      rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib] at hsum_comp
      -- `∑ Z ∈ comps, extInc h x y Z = 3` (since `comps` partitions `Finset.univ`).
      have hsum_ext : ∑ Z ∈ comps, extInc h x y Z = 3 := by
        have huniq : ∀ q : Q, (∑ Z ∈ comps, if q ∈ Z then 1 else 0) = 1 := by
          intro q
          have hmem : L.compOf (lightEdges w l) q ∈ comps :=
            Finset.mem_image_of_mem _ (Finset.mem_univ q)
          have hterm : ∀ Z ∈ comps, (if q ∈ Z then 1 else 0) =
              if Z = L.compOf (lightEdges w l) q then 1 else 0 := by
            intro Z hZ
            refine if_congr ?_ rfl rfl
            rcases Finset.mem_image.mp hZ with ⟨u, _, rfl⟩
            exact ⟨fun hq => compOf_eq_iff.mpr (mem_compOf_iff.mp hq),
              fun hEq => hEq ▸ L.self_mem_compOf _ q⟩
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' comps _ (fun _ => 1)]
          simp [hmem]
        unfold extInc
        simp_rw [Finset.sum_add_distrib]
        rw [huniq h, huniq x, huniq y]
      have hsum_h : (∑ Z ∈ comps, if ∃ v ∈ cubicNT, Z = {v} then 1 else 0) = hl l := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        dsimp only [hl]
        symm
        refine Finset.card_bij (fun v _ => ({v} : Finset Q)) ?_ ?_ ?_
        · intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvC, hvmem⟩
          exact Finset.mem_filter.mpr ⟨hvmem, v, hvC, rfl⟩
        · intro v₁ _ v₂ _ hEq; exact Finset.singleton_injective hEq
        · intro Z hZ
          rcases Finset.mem_filter.mp hZ with ⟨hZmem, v, hvC, rfl⟩
          exact ⟨v, Finset.mem_filter.mpr ⟨hvC, hZmem⟩, rfl⟩
      have hsum_q : (∑ Z ∈ comps, if ∃ v ∈ deg2V, Z = {v} then 1 else 0) = ql l := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        dsimp only [ql]
        symm
        refine Finset.card_bij (fun v _ => ({v} : Finset Q)) ?_ ?_ ?_
        · intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvD, hvmem⟩
          exact Finset.mem_filter.mpr ⟨hvmem, v, hvD, rfl⟩
        · intro v₁ _ v₂ _ hEq; exact Finset.singleton_injective hEq
        · intro Z hZ
          rcases Finset.mem_filter.mp hZ with ⟨hZmem, v, hvD, rfl⟩
          exact ⟨v, Finset.mem_filter.mpr ⟨hvD, hZmem⟩, rfl⟩
      rw [hsum_ext, hsum_h, hsum_q] at hsum_comp
      have hnc_eq : comps.card = L.numComps (lightEdges w l) := rfl
      rw [hnc_eq] at hsum_comp
      change ∑ Z ∈ comps, L.cutDeg Z ≤ 2 * (heavyEdges w l).card at h2m
      omega
    · simp only [hdisc, ↓reduceIte, add_zero]
      have hnc1 : L.numComps (lightEdges w l) = 1 := by omega
      -- Since `1 ≤ l ≤ M`, `M ≥ 1` so there exists an edge with weight `M ≥ l`, hence `m_l ≥ 1`.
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
      rw [hnc1]; omega
  -- Step 4: Sum per-level inequalities over `l ∈ Finset.Icc 1 M` and close `(5.4)`!
  have htot := Finset.sum_le_sum hlevel_ineq
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at htot
  have hW_eq : ∑ l ∈ Finset.Icc 1 M, (heavyEdges w l).card = ∑ e : E, w e :=
    (sum_eq_sum_heavy Finset.univ w M (fun e _ => hM e)).symm
  have hhq_eq : ∑ l ∈ Finset.Icc 1 M, (if 2 ≤ L.numComps (lightEdges w l) then hl l + ql l else 0) =
      (∑ l ∈ discLevels, hl l) + (∑ l ∈ discLevels, ql l) := by
    rw [← Finset.sum_filter, Finset.sum_add_distrib]
  rw [hW_eq, hhq_eq, hsum_hl] at htot
  have h2W := two_total_weight_eq_loads_add_imbalance L kR kB
  have hMsub : M + 1 - 1 = M := by omega
  rw [hMsub] at htot
  dsimp only [w, r, s, M, Pstar] at htot hcharge_row hbudget hsum_ql h2W ⊢
  omega

/-- Local charging + uncrossing + separation + rounding produces `IsAsymColoring` on every
reduced local shore `(L, h, x, y)` with `k ≥ 3` and `t = 4 * (k - 1)`. -/
theorem thm_local_asymColoring {L : Digraph Q E} {h x y : Q} {k : ℕ} (hk : 3 ≤ k)
    (hred : IsReducedLocalShore L h x y (4 * (k - 1))) :
    ∃ col : E → Fin k, IsAsymColoring L h x y k (by omega) col := by
  classical
  have : Nonempty Q := ⟨h⟩
  have h2ec : L.IsEdgeConnected 2 := hred.isEdgeConnected_two
  have hconn : L.IsWeaklyConnectedGraph := isWeaklyConnected_of_edgeConnected (by omega) h2ec
  -- Step 1: Real laminar strict inequality `dualCost < treeReserve` via homogeneous lift!
  have hlaminar : ∀ mR mB : Finset Q → ℝ,
      (∀ U, 0 ≤ mR U) → (∀ U, 0 < mR U → L.IsIdealShore U ∧ 2 ≤ localJR h x y k U) →
      (∀ U, 0 ≤ mB U) → (∀ U, 0 < mB U → L.IsFilterShore U ∧ 2 ≤ localJB h x y k U) →
      IsLaminar (Finset.univ.filter fun U => 0 < mR U) →
      IsLaminar (Finset.univ.filter fun U => 0 < mB U) →
      (∃ U, 0 < mR U) ∨ (∃ U, 0 < mB U) →
      dualCost (localJR h x y k) (localJB h x y k) mR mB < treeReserve L mR mB := by
    intro mR mB hRnn hRsupp hBnn hBsupp hlamR hlamB hnz
    let SR : Finset (Finset Q) := Finset.univ.filter fun U => 0 < mR U
    let SB : Finset (Finset Q) := Finset.univ.filter fun U => 0 < mB U
    let f : ((Finset Q → ℝ) × (Finset Q → ℝ)) → ℝ :=
      fun m => 4 * dualCost (localJR h x y k) (localJB h x y k) m.1 m.2 + maxWeight L m.1 m.2
    let g : ((Finset Q → ℝ) × (Finset Q → ℝ)) → ℝ := fun m => 4 * treeReserve L m.1 m.2
    have h4B : f (mR, mB) ≤ g (mR, mB) := by
      refine lift_nat_to_real_support SR SB f g ?_ ?_ ?_ ?_ ?_ mR mB hRnn ?_ hBnn ?_
      · exact (continuous_const.mul (continuous_dualCost _ _)).add (continuous_maxWeight L)
      · exact continuous_const.mul (continuous_treeReserve L)
      · intro c pR pB hc
        dsimp only [f]
        rw [dualCost_smul, maxWeight_smul L hc]; ring
      · intro c pR pB hc
        dsimp only [g]
        rw [treeReserve_smul hconn hc]; ring
      · intro kR kB hkR hkB
        have hkR_supp : ∀ I, 0 < kR I → L.IsIdealShore I ∧ 2 ≤ localJR h x y k I := by
          intro I hpos
          have hI : I ∈ SR := by by_contra hni; have := hkR I hni; omega
          exact hRsupp I (Finset.mem_filter.mp hI).2
        have hkB_supp : ∀ F, 0 < kB F → L.IsFilterShore F ∧ 2 ≤ localJB h x y k F := by
          intro F hpos
          have hF : F ∈ SB := by by_contra hnf; have := hkB F hnf; omega
          exact hBsupp F (Finset.mem_filter.mp hF).2
        have hkR_lam : IsLaminar (Finset.univ.filter fun I => 0 < kR I) := by
          intro A hA B hB hinter
          have hA' : A ∈ SR := by
            by_contra hni; have := hkR A hni; have := (Finset.mem_filter.mp hA).2; omega
          have hB' : B ∈ SR := by
            by_contra hni; have := hkR B hni; have := (Finset.mem_filter.mp hB).2; omega
          exact hlamR A hA' B hB' hinter
        have hkB_lam : IsLaminar (Finset.univ.filter fun F => 0 < kB F) := by
          intro A hA B hB hinter
          have hA' : A ∈ SB := by
            by_contra hni; have := hkB A hni; have := (Finset.mem_filter.mp hA).2; omega
          have hB' : B ∈ SB := by
            by_contra hni; have := hkB B hni; have := (Finset.mem_filter.mp hB).2; omega
          exact hlamB A hA' B hB' hinter
        exact lem_local_charging_nat hk hred hkR_supp hkB_supp hkR_lam hkB_lam
      · intro U hU; by_contra hne0
        have hpos : 0 < mR U := lt_of_le_of_ne (hRnn U) (Ne.symm hne0)
        exact hU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
      · intro U hU; by_contra hne0
        have hpos : 0 < mB U := lt_of_le_of_ne (hBnn U) (Ne.symm hne0)
        exact hU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
    -- Show `maxWeight L mR mB > 0` because some nonzero row has a nonempty cut!
    have hM_pos : 0 < maxWeight L mR mB := by
      rcases hnz with ⟨I, hIpos⟩ | ⟨F, hFpos⟩
      · have hI := (hRsupp I hIpos).1
        have hcut_pos : 0 < (L.outArcs I).card := by
          change 0 < L.outDeg I
          rw [← L.cutDeg_eq_outDeg_of_inDeg_zero hI.2]
          exact lt_of_lt_of_le (by omega) (h2ec I hI.1)
        rcases Finset.card_pos.mp hcut_pos with ⟨e₀, he₀⟩
        have hre : mR I ≤ redLoad L mR e₀ := by
          unfold redLoad
          have h1 : (if e₀ ∈ L.outArcs I then mR I else 0) ≤
              ∑ U : Finset Q, if e₀ ∈ L.outArcs U then mR U else 0 :=
            Finset.single_le_sum (f := fun U => if e₀ ∈ L.outArcs U then mR U else 0)
              (fun U _ => by split_ifs; exact hRnn U; exact le_refl 0)
              (Finset.mem_univ I)
          simpa [he₀] using h1
        have hwe : mR I ≤ edgeWeight L mR mB e₀ := le_trans hre (le_max_left _ _)
        unfold maxWeight
        have hEne : (Finset.univ : Finset E).Nonempty := ⟨e₀, Finset.mem_univ e₀⟩
        simp only [hEne, ↓reduceDIte]
        exact lt_of_lt_of_le hIpos (le_trans hwe (Finset.le_sup' _ (Finset.mem_univ e₀)))
      · have hF := (hBsupp F hFpos).1
        have hcut_pos : 0 < (L.inArcs F).card := by
          change 0 < L.inDeg F
          rw [← L.cutDeg_eq_inDeg_of_outDeg_zero hF.2]
          exact lt_of_lt_of_le (by omega) (h2ec F hF.1)
        rcases Finset.card_pos.mp hcut_pos with ⟨e₀, he₀⟩
        have hse : mB F ≤ blueLoad L mB e₀ := by
          unfold blueLoad
          have h1 : (if e₀ ∈ L.inArcs F then mB F else 0) ≤
              ∑ U : Finset Q, if e₀ ∈ L.inArcs U then mB U else 0 :=
            Finset.single_le_sum (f := fun U => if e₀ ∈ L.inArcs U then mB U else 0)
              (fun U _ => by split_ifs; exact hBnn U; exact le_refl 0)
              (Finset.mem_univ F)
          simpa [he₀] using h1
        have hwe : mB F ≤ edgeWeight L mR mB e₀ := le_trans hse (le_max_right _ _)
        unfold maxWeight
        have hEne : (Finset.univ : Finset E).Nonempty := ⟨e₀, Finset.mem_univ e₀⟩
        simp only [hEne, ↓reduceDIte]
        exact lt_of_lt_of_le hFpos (le_trans hwe (Finset.le_sup' _ (Finset.mem_univ e₀)))
    dsimp only [f, g] at h4B
    linarith
  -- Step 2: Uncrossing (Lemma 4.2) → Separation (Lemma 4.1) → Rounding (Lemma 4.3) → Coloring (Lemma 3.2)!
  have hstrict_all := lem_truncated_uncrossing h2ec (localJR h x y k) (localJB h x y k)
    (localJR_decreasingSupermodular h x y k) (localJB_decreasingSupermodular h x y k) hlaminar
  let Rrows : Finset (Finset Q) := Finset.univ.filter fun I => L.IsIdealShore I ∧ 1 ≤ localJR h x y k I
  let Brows : Finset (Finset Q) := Finset.univ.filter fun F => L.IsFilterShore F ∧ 1 ≤ localJB h x y k F
  have hsep_hyp : ∀ mR mB : Finset Q → ℝ,
      (∀ U, 0 ≤ mR U) → (∀ U, U ∉ Rrows → mR U = 0) →
      (∀ U, 0 ≤ mB U) → (∀ U, U ∉ Brows → mB U = 0) →
      (∃ U, 0 < mR U) ∨ (∃ U, 0 < mB U) →
      dualCost (localJR h x y k) (localJB h x y k) mR mB < treeReserve L mR mB := by
    intro mR mB hRnn hRs hBnn hBs hnz
    refine hstrict_all mR mB hRnn (fun U hpos => ?_) hBnn (fun U hpos => ?_) hnz
    · have hU : U ∈ Rrows := by by_contra h; have := hRs U h; linarith
      exact (Finset.mem_filter.mp hU).2
    · have hU : U ∈ Brows := by by_contra h; have := hBs U h; linarith
      exact (Finset.mem_filter.mp hU).2
  rcases lem_strict_separation hconn Rrows Brows (localJR h x y k) (localJB h x y k) hsep_hyp with
    ⟨p, a, b, hp, hab, ha_gt, hb_gt⟩
  rcases lem_rounding hconn Rrows Brows (localJR h x y k) (localJB h x y k)
      (fun I hI => (Finset.mem_filter.mp hI).2.1.2)
      (fun F hF => (Finset.mem_filter.mp hF).2.1.2)
      hp hab ha_gt hb_gt with ⟨R, hR, hB⟩
  refine lem_local_split_to_asymColoring L h x y k (by omega) R ?_ ?_
  · intro I hI
    by_cases hj : 1 ≤ localJR h x y k I
    · exact hR I (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI, hj⟩)
    · omega
  · intro F hF
    by_cases hj : 1 ≤ localJB h x y k F
    · exact hB F (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF, hj⟩)
    · omega

end LocalCharging

/-! ### Section 5.3: Global Completion Without Nontrivial Three-Edge Cuts -/

section GlobalCompletion

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Single-root demand `j(U) = k` if `o ∉ U` else `0`. -/
def singleRootJ (o : V) (k : ℕ) (U : Finset V) : ℕ :=
  countMissing (fun _ : Fin k => ({o} : Finset V)) U

omit [Fintype V] in
lemma singleRootJ_eq (o : V) (k : ℕ) (U : Finset V) :
    singleRootJ o k U = if o ∉ U then k else 0 := by
  unfold singleRootJ countMissing
  by_cases ho : o ∈ U <;> simp [ho]

lemma singleRootJ_decreasingSupermodular (o : V) (k : ℕ) :
    IsDecreasingSupermodular (singleRootJ o k) :=
  countMissing_isDecreasingSupermodular (fun _ : Fin k => {o}) (fun _ => Finset.singleton_nonempty o)

/-- Section 5.3 integer charging inequality: on a 3-edge-connected loopless digraph with
`|V| ≥ 2`, all dicuts `≥ 4 * (k - 1)` (`k ≥ 3`), and NO nontrivial 3-edge cut, every nonnegative
integer mass pair supported on single-root rows avoiding `o` with separately laminar supports
satisfies `4 * C_* + 2 * M ≤ 4 * B` (in fact `4 * C_* + 3a + 2b ≤ 4 * B`). -/
theorem lem_global_charging_nat {D : Digraph V E} (o : V) {k : ℕ} (hk : 3 ≤ k)
    (hL : D.IsLoopless) (hV2 : 2 ≤ Fintype.card V)
    (h3ec : D.IsEdgeConnected 3)
    (hno3 : ∀ Z : Finset V, IsNontrivialShore Z → 4 ≤ D.cutDeg Z)
    (htau : ∀ U : Finset V, D.IsDicutShore U → 4 * (k - 1) ≤ D.cutDeg U)
    {kR kB : Finset V → ℕ}
    (hRsupp : ∀ I, 0 < kR I → D.IsIdealShore I ∧ 2 ≤ singleRootJ o k I)
    (hBsupp : ∀ F, 0 < kB F → D.IsFilterShore F ∧ 2 ≤ singleRootJ o k F)
    (hlamR : IsLaminar (Finset.univ.filter fun I => 0 < kR I))
    (hlamB : IsLaminar (Finset.univ.filter fun F => 0 < kB F)) :
    4 * dualCost (singleRootJ o k) (singleRootJ o k) (fun U => (kR U : ℝ)) (fun U => (kB U : ℝ)) +
      2 * maxWeight D (fun U => (kR U : ℝ)) (fun U => (kB U : ℝ)) ≤
    4 * treeReserve D (fun U => (kR U : ℝ)) (fun U => (kB U : ℝ)) := by
  classical
  have : Nonempty V := ⟨o⟩
  have hconn : D.IsWeaklyConnectedGraph := isWeaklyConnected_of_edgeConnected (by omega) h3ec
  let w := natWeight D kR kB
  let r := natRedLoad D kR
  let s := natBlueLoad D kB
  let M := natMaxWeight D kR kB
  have hM : ∀ e : E, w e ≤ M := fun e => natWeight_le_natMaxWeight D kR kB e
  have hKruskal := treeReserve_nat_eq_kruskal hconn kR kB
  rw [← natDualCost_cast, ← natMaxWeight_cast, hKruskal.2]
  suffices hnat : 4 * natDualCost (singleRootJ o k) (singleRootJ o k) kR kB + 2 * M ≤
      4 * ∑ l ∈ Finset.Icc 1 M, ((heavyEdges w l).card - (D.numComps (lightEdges w l) - 1)) by
    exact_mod_cast hnat
  -- Step 1: Simultaneous cubic removals with `T = ∅` give `4 * C_* + P_* ≤ ∑ (r_e + s_e)`.
  let Pstar := ∑ v ∈ redCubic D ∅, natRedP D ∅ kR v + ∑ v ∈ blueCubic D ∅, natBlueP D ∅ kB v
  have hcharge_row : 4 * natDualCost (singleRootJ o k) (singleRootJ o k) kR kB + Pstar ≤
      ∑ e : E, (r e + s e) := by
    have hred_row : ∀ I : Finset V, 4 * (singleRootJ o k I - 1) * kR I +
        (redRem D ∅ I).card * kR I ≤ D.outDeg I * kR I := by
      intro I
      by_cases hpos : 0 < kR I
      · rcases hRsupp I hpos with ⟨hI, hj⟩
        have hrem := lem_red_simultaneous_removal hL ∅ hI
        have hI'_dicut : D.IsDicutShore (I \ redRem D ∅ I) := by
          refine ⟨hrem.1, ?_⟩
          rw [← D.cutDeg_eq_outDeg_of_inDeg_zero hrem.1.2]
          exact lt_of_lt_of_le (by omega) (h3ec _ hrem.1.1)
        have hbound := htau _ hI'_dicut
        rw [D.cutDeg_eq_outDeg_of_inDeg_zero hrem.1.2] at hbound
        have hj_le : singleRootJ o k I ≤ k := by rw [singleRootJ_eq]; split_ifs <;> omega
        have hle : 4 * (singleRootJ o k I - 1) + (redRem D ∅ I).card ≤ D.outDeg I := by omega
        calc 4 * (singleRootJ o k I - 1) * kR I + (redRem D ∅ I).card * kR I
            = (4 * (singleRootJ o k I - 1) + (redRem D ∅ I).card) * kR I := by ring
          _ ≤ D.outDeg I * kR I := Nat.mul_le_mul_right _ hle
      · have h0 : kR I = 0 := by omega
        simp [h0]
    have hblue_row : ∀ F : Finset V, 4 * (singleRootJ o k F - 1) * kB F +
        (blueRem D ∅ F).card * kB F ≤ D.inDeg F * kB F := by
      intro F
      by_cases hpos : 0 < kB F
      · rcases hBsupp F hpos with ⟨hF, hj⟩
        have hrem := lem_blue_simultaneous_removal hL ∅ hF
        have hF'c : D.IsIdealShore (F \ blueRem D ∅ F)ᶜ :=
          Digraph.isFilterShore_iff_isIdealShore_compl.mp hrem.1
        have hF'_dicut : D.IsDicutShore (F \ blueRem D ∅ F)ᶜ := by
          refine ⟨hF'c, ?_⟩
          rw [← D.cutDeg_eq_outDeg_of_inDeg_zero hF'c.2]
          exact lt_of_lt_of_le (by omega) (h3ec _ hF'c.1)
        have hbound := htau _ hF'_dicut
        rw [Digraph.cutDeg_compl, D.cutDeg_eq_inDeg_of_outDeg_zero hrem.1.2] at hbound
        have hj_le : singleRootJ o k F ≤ k := by rw [singleRootJ_eq]; split_ifs <;> omega
        have hle : 4 * (singleRootJ o k F - 1) + (blueRem D ∅ F).card ≤ D.inDeg F := by omega
        calc 4 * (singleRootJ o k F - 1) * kB F + (blueRem D ∅ F).card * kB F
            = (4 * (singleRootJ o k F - 1) + (blueRem D ∅ F).card) * kB F := by ring
          _ ≤ D.inDeg F * kB F := Nat.mul_le_mul_right _ hle
      · have h0 : kB F = 0 := by omega
        simp [h0]
    have hsum_r : ∑ I : Finset V, D.outDeg I * kR I = ∑ e : E, r e := by
      have h1 : ∀ I : Finset V, D.outDeg I * kR I = ∑ e : E, if e ∈ D.outArcs I then kR I else 0 := by
        intro I; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul]; rfl
      rw [Finset.sum_congr rfl fun I _ => h1 I, Finset.sum_comm]; rfl
    have hsum_s : ∑ F : Finset V, D.inDeg F * kB F = ∑ e : E, s e := by
      have h1 : ∀ F : Finset V, D.inDeg F * kB F = ∑ e : E, if e ∈ D.inArcs F then kB F else 0 := by
        intro F; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul]; rfl
      rw [Finset.sum_congr rfl fun F _ => h1 F, Finset.sum_comm]; rfl
    have hsum_Pr : ∑ I : Finset V, (redRem D ∅ I).card * kR I =
        ∑ v ∈ redCubic D ∅, natRedP D ∅ kR v := by
      have h1 : ∀ I : Finset V, (redRem D ∅ I).card * kR I =
          ∑ v ∈ redCubic D ∅, if v ∈ redRem D ∅ I then kR I else 0 := by
        intro I; rw [← Finset.sum_filter]
        have hflt : (redCubic D ∅).filter (fun v => v ∈ redRem D ∅ I) = redRem D ∅ I := by
          ext v; simp [redRem]
        rw [hflt, Finset.sum_const, smul_eq_mul]
      rw [Finset.sum_congr rfl fun I _ => h1 I, Finset.sum_comm]; rfl
    have hsum_Pb : ∑ F : Finset V, (blueRem D ∅ F).card * kB F =
        ∑ v ∈ blueCubic D ∅, natBlueP D ∅ kB v := by
      have h1 : ∀ F : Finset V, (blueRem D ∅ F).card * kB F =
          ∑ v ∈ blueCubic D ∅, if v ∈ blueRem D ∅ F then kB F else 0 := by
        intro F; rw [← Finset.sum_filter]
        have hflt : (blueCubic D ∅).filter (fun v => v ∈ blueRem D ∅ F) = blueRem D ∅ F := by
          ext v; simp [blueRem]
        rw [hflt, Finset.sum_const, smul_eq_mul]
      rw [Finset.sum_congr rfl fun F _ => h1 F, Finset.sum_comm]; rfl
    have hRtot := Finset.sum_le_sum fun I (_ : I ∈ Finset.univ) => hred_row I
    have hBtot := Finset.sum_le_sum fun F (_ : F ∈ Finset.univ) => hblue_row F
    rw [Finset.sum_add_distrib, hsum_Pr, hsum_r] at hRtot
    rw [Finset.sum_add_distrib, hsum_Pb, hsum_s] at hBtot
    have hmul4R : ∑ I : Finset V, 4 * (singleRootJ o k I - 1) * kR I =
        4 * ∑ I : Finset V, (singleRootJ o k I - 1) * kR I := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun I _ => by ring
    have hmul4B : ∑ F : Finset V, 4 * (singleRootJ o k F - 1) * kB F =
        4 * ∑ F : Finset V, (singleRootJ o k F - 1) * kB F := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun F _ => by ring
    rw [hmul4R] at hRtot; rw [hmul4B] at hBtot
    rw [Finset.sum_add_distrib]
    unfold natDualCost; dsimp only [Pstar]; omega
  -- Step 2: Disjoint slot budget with `T = ∅, S2_src = S2_snk = ∅`.
  have hbudget := lem_disjoint_slot_budget hL ∅ hlamR hlamB ∅ ∅
    (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim)
  -- Step 3: Every cubic vertex is mixed (since `t ≥ 8 > 3`), so `cubicAll = redCubic ∅ ∪ blueCubic ∅`.
  let cubicAll : Finset V := redCubic D ∅ ∪ blueCubic D ∅
  have hcubicAll_eq : cubicAll = Finset.univ.filter fun v => D.cutDeg {v} = 3 := by
    ext v
    simp only [cubicAll, redCubic, blueCubic, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      Finset.notMem_empty, not_false_eq_true, true_and]
    constructor
    · rintro (⟨hin1, hout2⟩ | ⟨hin2, hout1⟩) <;>
        (rw [D.cutDeg_eq_outDeg_add_inDeg {v}]; omega)
    · intro hd3
      have hsum := D.cutDeg_eq_outDeg_add_inDeg {v}
      have hv_shore : IsShore ({v} : Finset V) := by
        refine isShore_iff.mpr ⟨Finset.singleton_nonempty v, ?_⟩
        have hgt1 : 1 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
        rcases Finset.exists_mem_ne hgt1 v with ⟨u, _, huv⟩
        exact ⟨u, Finset.mem_compl.mpr (by simp [huv])⟩
      have hni0 : D.inDeg {v} ≠ 0 := by
        intro hin0
        have hd := htau {v} ⟨⟨hv_shore, hin0⟩, by rw [← D.cutDeg_eq_outDeg_of_inDeg_zero hin0, hd3]; omega⟩
        omega
      have hno0 : D.outDeg {v} ≠ 0 := by
        intro hout0
        have hI : D.IsIdealShore ({v}ᶜ) :=
          Digraph.isFilterShore_iff_isIdealShore_compl.mp ⟨hv_shore, hout0⟩
        have hd := htau ({v}ᶜ) ⟨hI, by
          rw [← D.cutDeg_eq_outDeg_of_inDeg_zero hI.2, Digraph.cutDeg_compl, hd3]; omega⟩
        rw [Digraph.cutDeg_compl] at hd; omega
      by_cases hin1 : D.inDeg {v} = 1
      · exact Or.inl ⟨hin1, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  have hcut_ne_all : ∀ v : V, (D.cut {v}).Nonempty := by
    intro v
    have hv_shore : IsShore ({v} : Finset V) := by
      refine isShore_iff.mpr ⟨Finset.singleton_nonempty v, ?_⟩
      have hgt1 : 1 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
      rcases Finset.exists_mem_ne hgt1 v with ⟨u, _, huv⟩
      exact ⟨u, Finset.mem_compl.mpr (by simp [huv])⟩
    exact Finset.card_pos.mp (by change 0 < D.cutDeg {v}; have := h3ec {v} hv_shore; omega)
  let discLevels : Finset ℕ := (Finset.Icc 1 M).filter fun l => 2 ≤ D.numComps (lightEdges w l)
  let hl (l : ℕ) : ℕ := (cubicAll.filter fun v => ({v} : Finset V) ∈ D.comps (lightEdges w l)).card
  have hsum_hl : ∑ l ∈ discLevels, hl l =
      ∑ v ∈ redCubic D ∅, minIncWeight D w v + ∑ v ∈ blueCubic D ∅, minIncWeight D w v := by
    have h1 := sum_singleton_comps_eq_sum_minIncWeight hL hV2 w M hM cubicAll (fun v _ => hcut_ne_all v)
    rw [Finset.sum_union (disjoint_redCubic_blueCubic D ∅)] at h1
    exact h1
  -- Per-level inequality: `2 * m_l + 2 ≤ 4 * (m_l - (n_l - 1)) + (if 2 ≤ n_l then hl l else 0)`!
  -- (In fact `+ 3` at disconnected levels and `+ 2` at connected levels, so `4B ≥ 4C_* + 3a + 2b ≥ 4C_* + 2M`.)
  have hlevel_ineq : ∀ l ∈ Finset.Icc 1 M,
      2 * (heavyEdges w l).card + 2 ≤
        4 * ((heavyEdges w l).card - (D.numComps (lightEdges w l) - 1)) +
        (if 2 ≤ D.numComps (lightEdges w l) then hl l else 0) := by
    intro l hl_mem
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl_mem).1
    have hlM : l ≤ M := (Finset.mem_Icc.mp hl_mem).2
    have hnc_pos : 1 ≤ D.numComps (lightEdges w l) := D.numComps_pos _
    have hml_ge : D.numComps (lightEdges w l) - 1 ≤ (heavyEdges w l).card := hKruskal.1 l hl_mem
    by_cases hdisc : 2 ≤ D.numComps (lightEdges w l)
    · simp only [hdisc, ↓reduceIte]
      have h2m := sum_cutDeg_comps_le_two_heavy D w l
      let comps := D.comps (lightEdges w l)
      have hcomp_shore : ∀ Z ∈ comps, IsShore Z := by
        intro Z hZ
        rcases Finset.mem_image.mp hZ with ⟨u, _, rfl⟩
        refine isShore_iff.mpr ⟨⟨u, D.self_mem_compOf _ u⟩, ?_⟩
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hemp
        have h1 : comps = {Finset.univ} := by
          ext W; simp only [comps, Digraph.comps, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · rintro ⟨a, rfl⟩
            have ha : a ∈ D.compOf (lightEdges w l) u := hemp.symm ▸ Finset.mem_univ a
            exact (compOf_eq_iff.mpr (weakReach_symm (mem_compOf_iff.mp ha))).trans hemp
          · rintro rfl; exact ⟨u, hemp⟩
        have hnc1 : D.numComps (lightEdges w l) = 1 := by unfold Digraph.numComps; change comps.card = 1; rw [h1]; simp
        omega
      -- At most one component `Z` can satisfy `2 ≤ Z.card ∧ Zᶜ.card ≤ 1`!
      have hbig_le1 : (comps.filter fun Z => 2 ≤ Z.card ∧ Zᶜ.card ≤ 1).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun Z₁ hZ₁ Z₂ hZ₂ => ?_
        by_contra hne
        have hZ₁c := (Finset.mem_filter.mp hZ₁).1
        have hZ₂c := (Finset.mem_filter.mp hZ₂).1
        have hdisj : Disjoint Z₁ Z₂ := by
          rcases Finset.mem_image.mp hZ₁c with ⟨u₁, _, rfl⟩
          rcases Finset.mem_image.mp hZ₂c with ⟨u₂, _, rfl⟩
          rw [Finset.disjoint_left]; intro a ha1 ha2
          have hEq : D.compOf (lightEdges w l) u₁ = D.compOf (lightEdges w l) u₂ :=
            (compOf_eq_iff.mpr (weakReach_symm (mem_compOf_iff.mp ha1))).symm.trans
              (compOf_eq_iff.mpr (weakReach_symm (mem_compOf_iff.mp ha2)))
          exact hne hEq
        have hsub : Z₂ ⊆ Z₁ᶜ := Finset.subset_compl_iff_disjoint_left.mpr hdisj
        have hcard := Finset.card_le_card hsub
        have := (Finset.mem_filter.mp hZ₁).2.2
        have := (Finset.mem_filter.mp hZ₂).2.1
        omega
      have hcomp_bound : ∀ Z ∈ comps,
          4 ≤ D.cutDeg Z + (if ∃ v ∈ cubicAll, Z = {v} then 1 else 0) +
            (if 2 ≤ Z.card ∧ Zᶜ.card ≤ 1 then 1 else 0) := by
        intro Z hZ
        have h3 := h3ec Z (hcomp_shore Z hZ)
        by_cases hcard2 : 2 ≤ Z.card
        · by_cases hcompl2 : 2 ≤ Zᶜ.card
          · have h4 := hno3 Z ⟨hcard2, hcompl2⟩; omega
          · have hcond1 : 2 ≤ Z.card := hcard2
            have hcond2 : Zᶜ.card ≤ 1 := by omega
            simp only [hcond1, hcond2, and_self, ↓reduceIte]; omega
        · have hcard1 : Z.card = 1 := by have := (hcomp_shore Z hZ).1.card_pos; omega
          rcases Finset.card_eq_one.mp hcard1 with ⟨v, rfl⟩
          by_cases hd4 : 4 ≤ D.cutDeg {v}
          · omega
          · have hd3 : D.cutDeg {v} = 3 := by omega
            have hvC : v ∈ cubicAll := by
              rw [hcubicAll_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd3⟩
            have hex : ∃ u ∈ cubicAll, ({v} : Finset V) = {u} := ⟨v, hvC, rfl⟩
            simp only [hex, ↓reduceIte]; omega
      have hsum_comp := Finset.sum_le_sum hcomp_bound
      rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_comp
      have hsum_h : (∑ Z ∈ comps, if ∃ v ∈ cubicAll, Z = {v} then 1 else 0) = hl l := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        dsimp only [hl]
        symm
        refine Finset.card_bij (fun v _ => ({v} : Finset V)) ?_ ?_ ?_
        · intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvC, hvmem⟩
          exact Finset.mem_filter.mpr ⟨hvmem, v, hvC, rfl⟩
        · intro v₁ _ v₂ _ hEq; exact Finset.singleton_injective hEq
        · intro Z hZ
          rcases Finset.mem_filter.mp hZ with ⟨hZmem, v, hvC, rfl⟩
          exact ⟨v, Finset.mem_filter.mpr ⟨hvC, hZmem⟩, rfl⟩
      have hsum_big : (∑ Z ∈ comps, if 2 ≤ Z.card ∧ Zᶜ.card ≤ 1 then 1 else 0) ≤ 1 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        exact hbig_le1
      rw [hsum_h] at hsum_comp
      have hnc_eq : comps.card = D.numComps (lightEdges w l) := rfl
      rw [hnc_eq] at hsum_comp
      change ∑ Z ∈ comps, D.cutDeg Z ≤ 2 * (heavyEdges w l).card at h2m
      omega
    · simp only [hdisc, ↓reduceIte, add_zero]
      have hnc1 : D.numComps (lightEdges w l) = 1 := by omega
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
      rw [hnc1]; omega
  -- Step 4: Sum over `l ∈ Finset.Icc 1 M` and close `4B ≥ 4C_* + 2M`!
  have htot := Finset.sum_le_sum hlevel_ineq
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul, Nat.card_Icc] at htot
  have hW_eq : ∑ l ∈ Finset.Icc 1 M, (heavyEdges w l).card = ∑ e : E, w e :=
    (sum_eq_sum_heavy Finset.univ w M (fun e _ => hM e)).symm
  have hh_eq : ∑ l ∈ Finset.Icc 1 M, (if 2 ≤ D.numComps (lightEdges w l) then hl l else 0) =
      ∑ l ∈ discLevels, hl l := by
    rw [← Finset.sum_filter]
  rw [hW_eq, hh_eq, hsum_hl] at htot
  have h2W := two_total_weight_eq_loads_add_imbalance D kR kB
  have hMsub : M + 1 - 1 = M := by omega
  rw [hMsub] at htot
  simp only [Finset.sum_empty, add_zero] at hbudget
  dsimp only [w, r, s, M, Pstar] at htot hcharge_row hbudget h2W ⊢
  omega

/-- Section 5.3 global completion: any 3-edge-connected loopless digraph with `|V| ≥ 2`,
all dicuts `≥ 4 * (k - 1)` (`k ≥ 3`), and NO nontrivial 3-edge cut packs `k` disjoint dijoins. -/
theorem lem_global_no_nontriv_3cut {D : Digraph V E} {k : ℕ} (hk : 3 ≤ k)
    (hL : D.IsLoopless) (hV2 : 2 ≤ Fintype.card V)
    (h3ec : D.IsEdgeConnected 3)
    (hno3 : ∀ Z : Finset V, IsNontrivialShore Z → 4 ≤ D.cutDeg Z)
    (htau : ∀ U : Finset V, D.IsDicutShore U → 4 * (k - 1) ≤ D.cutDeg U) :
    D.PacksDijoins k := by
  classical
  have hVpos : 0 < Fintype.card V := by omega
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp hVpos
  have : Nonempty V := ⟨o⟩
  have h2ec : D.IsEdgeConnected 2 := fun Z hZ => le_trans (by omega) (h3ec Z hZ)
  have hconn : D.IsWeaklyConnectedGraph := isWeaklyConnected_of_edgeConnected (by omega) h3ec
  have hlaminar : ∀ mR mB : Finset V → ℝ,
      (∀ U, 0 ≤ mR U) → (∀ U, 0 < mR U → D.IsIdealShore U ∧ 2 ≤ singleRootJ o k U) →
      (∀ U, 0 ≤ mB U) → (∀ U, 0 < mB U → D.IsFilterShore U ∧ 2 ≤ singleRootJ o k U) →
      IsLaminar (Finset.univ.filter fun U => 0 < mR U) →
      IsLaminar (Finset.univ.filter fun U => 0 < mB U) →
      (∃ U, 0 < mR U) ∨ (∃ U, 0 < mB U) →
      dualCost (singleRootJ o k) (singleRootJ o k) mR mB < treeReserve D mR mB := by
    intro mR mB hRnn hRsupp hBnn hBsupp hlamR hlamB hnz
    let SR : Finset (Finset V) := Finset.univ.filter fun U => 0 < mR U
    let SB : Finset (Finset V) := Finset.univ.filter fun U => 0 < mB U
    let f : ((Finset V → ℝ) × (Finset V → ℝ)) → ℝ :=
      fun m => 4 * dualCost (singleRootJ o k) (singleRootJ o k) m.1 m.2 + 2 * maxWeight D m.1 m.2
    let g : ((Finset V → ℝ) × (Finset V → ℝ)) → ℝ := fun m => 4 * treeReserve D m.1 m.2
    have h4B : f (mR, mB) ≤ g (mR, mB) := by
      refine lift_nat_to_real_support SR SB f g ?_ ?_ ?_ ?_ ?_ mR mB hRnn ?_ hBnn ?_
      · exact (continuous_const.mul (continuous_dualCost _ _)).add
          (continuous_const.mul (continuous_maxWeight D))
      · exact continuous_const.mul (continuous_treeReserve D)
      · intro c pR pB hc
        dsimp only [f]
        rw [dualCost_smul, maxWeight_smul D hc]; ring
      · intro c pR pB hc
        dsimp only [g]
        rw [treeReserve_smul hconn hc]; ring
      · intro kR kB hkR hkB
        have hkR_supp : ∀ I, 0 < kR I → D.IsIdealShore I ∧ 2 ≤ singleRootJ o k I := by
          intro I hpos
          have hI : I ∈ SR := by by_contra hni; have := hkR I hni; omega
          exact hRsupp I (Finset.mem_filter.mp hI).2
        have hkB_supp : ∀ F, 0 < kB F → D.IsFilterShore F ∧ 2 ≤ singleRootJ o k F := by
          intro F hpos
          have hF : F ∈ SB := by by_contra hnf; have := hkB F hnf; omega
          exact hBsupp F (Finset.mem_filter.mp hF).2
        have hkR_lam : IsLaminar (Finset.univ.filter fun I => 0 < kR I) := by
          intro A hA B hB hinter
          have hA' : A ∈ SR := by
            by_contra hni; have := hkR A hni; have := (Finset.mem_filter.mp hA).2; omega
          have hB' : B ∈ SR := by
            by_contra hni; have := hkR B hni; have := (Finset.mem_filter.mp hB).2; omega
          exact hlamR A hA' B hB' hinter
        have hkB_lam : IsLaminar (Finset.univ.filter fun F => 0 < kB F) := by
          intro A hA B hB hinter
          have hA' : A ∈ SB := by
            by_contra hni; have := hkB A hni; have := (Finset.mem_filter.mp hA).2; omega
          have hB' : B ∈ SB := by
            by_contra hni; have := hkB B hni; have := (Finset.mem_filter.mp hB).2; omega
          exact hlamB A hA' B hB' hinter
        exact lem_global_charging_nat o hk hL hV2 h3ec hno3 htau hkR_supp hkB_supp hkR_lam hkB_lam
      · intro U hU; by_contra hne0
        have hpos : 0 < mR U := lt_of_le_of_ne (hRnn U) (Ne.symm hne0)
        exact hU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
      · intro U hU; by_contra hne0
        have hpos : 0 < mB U := lt_of_le_of_ne (hBnn U) (Ne.symm hne0)
        exact hU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
    have hM_pos : 0 < maxWeight D mR mB := by
      rcases hnz with ⟨I, hIpos⟩ | ⟨F, hFpos⟩
      · have hI := (hRsupp I hIpos).1
        have hcut_pos : 0 < (D.outArcs I).card := by
          change 0 < D.outDeg I
          rw [← D.cutDeg_eq_outDeg_of_inDeg_zero hI.2]
          exact lt_of_lt_of_le (by omega) (h3ec I hI.1)
        rcases Finset.card_pos.mp hcut_pos with ⟨e₀, he₀⟩
        have hre : mR I ≤ redLoad D mR e₀ := by
          unfold redLoad
          have h1 : (if e₀ ∈ D.outArcs I then mR I else 0) ≤
              ∑ U : Finset V, if e₀ ∈ D.outArcs U then mR U else 0 :=
            Finset.single_le_sum (f := fun U => if e₀ ∈ D.outArcs U then mR U else 0)
              (fun U _ => by split_ifs; exact hRnn U; exact le_refl 0)
              (Finset.mem_univ I)
          simpa [he₀] using h1
        have hwe : mR I ≤ edgeWeight D mR mB e₀ := le_trans hre (le_max_left _ _)
        unfold maxWeight
        have hEne : (Finset.univ : Finset E).Nonempty := ⟨e₀, Finset.mem_univ e₀⟩
        simp only [hEne, ↓reduceDIte]
        exact lt_of_lt_of_le hIpos (le_trans hwe (Finset.le_sup' _ (Finset.mem_univ e₀)))
      · have hF := (hBsupp F hFpos).1
        have hcut_pos : 0 < (D.inArcs F).card := by
          change 0 < D.inDeg F
          rw [← D.cutDeg_eq_inDeg_of_outDeg_zero hF.2]
          exact lt_of_lt_of_le (by omega) (h3ec F hF.1)
        rcases Finset.card_pos.mp hcut_pos with ⟨e₀, he₀⟩
        have hse : mB F ≤ blueLoad D mB e₀ := by
          unfold blueLoad
          have h1 : (if e₀ ∈ D.inArcs F then mB F else 0) ≤
              ∑ U : Finset V, if e₀ ∈ D.inArcs U then mB U else 0 :=
            Finset.single_le_sum (f := fun U => if e₀ ∈ D.inArcs U then mB U else 0)
              (fun U _ => by split_ifs; exact hBnn U; exact le_refl 0)
              (Finset.mem_univ F)
          simpa [he₀] using h1
        have hwe : mB F ≤ edgeWeight D mR mB e₀ := le_trans hse (le_max_right _ _)
        unfold maxWeight
        have hEne : (Finset.univ : Finset E).Nonempty := ⟨e₀, Finset.mem_univ e₀⟩
        simp only [hEne, ↓reduceDIte]
        exact lt_of_lt_of_le hFpos (le_trans hwe (Finset.le_sup' _ (Finset.mem_univ e₀)))
    dsimp only [f, g] at h4B
    linarith
  have hstrict_all := lem_truncated_uncrossing h2ec (singleRootJ o k) (singleRootJ o k)
    (singleRootJ_decreasingSupermodular o k) (singleRootJ_decreasingSupermodular o k) hlaminar
  let Rrows : Finset (Finset V) := Finset.univ.filter fun I => D.IsIdealShore I ∧ 1 ≤ singleRootJ o k I
  let Brows : Finset (Finset V) := Finset.univ.filter fun F => D.IsFilterShore F ∧ 1 ≤ singleRootJ o k F
  have hsep_hyp : ∀ mR mB : Finset V → ℝ,
      (∀ U, 0 ≤ mR U) → (∀ U, U ∉ Rrows → mR U = 0) →
      (∀ U, 0 ≤ mB U) → (∀ U, U ∉ Brows → mB U = 0) →
      (∃ U, 0 < mR U) ∨ (∃ U, 0 < mB U) →
      dualCost (singleRootJ o k) (singleRootJ o k) mR mB < treeReserve D mR mB := by
    intro mR mB hRnn hRs hBnn hBs hnz
    refine hstrict_all mR mB hRnn (fun U hpos => ?_) hBnn (fun U hpos => ?_) hnz
    · have hU : U ∈ Rrows := by by_contra h; have := hRs U h; linarith
      exact (Finset.mem_filter.mp hU).2
    · have hU : U ∈ Brows := by by_contra h; have := hBs U h; linarith
      exact (Finset.mem_filter.mp hU).2
  rcases lem_strict_separation hconn Rrows Brows (singleRootJ o k) (singleRootJ o k) hsep_hyp with
    ⟨p, a, b, hp, hab, ha_gt, hb_gt⟩
  rcases lem_rounding hconn Rrows Brows (singleRootJ o k) (singleRootJ o k)
      (fun I hI => (Finset.mem_filter.mp hI).2.1.2)
      (fun F hF => (Finset.mem_filter.mp hF).2.1.2)
      hp hab ha_gt hb_gt with ⟨R, hR, hB⟩
  refine packsDijoins_of_single_root_split D (by omega) o R ?_ ?_
  · intro I hI ho
    have hj : singleRootJ o k I = k := by rw [singleRootJ_eq]; simp [ho]
    have hmem : I ∈ Rrows := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI, by omega⟩
    rw [D.cut_eq_outArcs_of_inDeg_zero hI.2]
    exact hj ▸ hR I hmem
  · intro F hF ho
    have hj : singleRootJ o k F = k := by rw [singleRootJ_eq]; simp [ho]
    have hmem : F ∈ Brows := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF, by omega⟩
    rw [D.cut_eq_inArcs_of_outDeg_zero hF.2, Finset.compl_eq_univ_sdiff]
    exact hj ▸ hB F hmem

end GlobalCompletion

/-! ### Main Induction and Theorem 1 (Strict Quarter Bound) -/

section MainTheorem

/-- Helper for the induction step: extend a `k`-dijoin coloring of `D / Q` (`k ≥ 3`) across an
inclusion-minimal nontrivial `(1, 2)` 3-edge shore `Q` using Lemmas 2.3, 2.4, and `thm_local_asymColoring`. -/
lemma lem_extend_from_minimal_12_shore {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    {D : Digraph V E} {k : ℕ} (hk : 3 ≤ k)
    (h3ec : D.IsEdgeConnected 3)
    (htau : ∀ U : Finset V, D.IsDicutShore U → 4 * (k - 1) ≤ D.cutDeg U)
    {Q : Finset V} (hQ : IsNontrivialShore Q)
    (hQ_min : ∀ Z : Finset V, IsNontrivialShore Z → Z ⊂ Q → 4 ≤ D.cutDeg Z)
    (hin1 : D.inDeg Q = 1) (hout2 : D.outDeg Q = 2)
    (hpack_quot : ((D.contractMap (contractShoreMap Q)).delLoops).PacksDijoins k) :
    D.PacksDijoins k := by
  classical
  rcases Finset.card_eq_one.mp hin1 with ⟨e_h, hinQ⟩
  rcases Finset.card_eq_two.mp hout2 with ⟨e_x, e_y, hne_xy, houtQ⟩
  rw [D.packsDijoins_iff_exists_coloring (by omega)]
  rw [Digraph.packsDijoins_iff_exists_coloring (by omega)] at hpack_quot
  rcases hpack_quot with ⟨colOut, hcolOut⟩
  rcases lem_asymmetric_extension hQ hne_xy hinQ houtQ (by omega : 2 ≤ k) colOut hcolOut with
    ⟨ex', ey', hx', hy', hpair_eq, hne', hlift⟩
  have houtQ' : D.outArcs Q = {ex', ey'} := houtQ.trans hpair_eq.symm
  have hloc := lem_minimal_three_shore h3ec htau hQ hQ_min hne' hinQ houtQ'
  have hL_asym : ∃ colL : {e : E // D.tail e ∈ Q ∧ D.head e ∈ Q} → Fin k,
      IsAsymColoring (D.induce Q)
        ⟨D.head e_h, (Finset.mem_filter.mp (hinQ ▸ Finset.mem_singleton_self e_h)).2.2⟩
        ⟨D.tail ex', hx'⟩ ⟨D.tail ey', hy'⟩ k (by omega) colL := by
    have hcon := lem_local_contract (Fintype.card ↥Q) (D.induce Q)
      ⟨D.head e_h, (Finset.mem_filter.mp (hinQ ▸ Finset.mem_singleton_self e_h)).2.2⟩
      ⟨D.tail ex', hx'⟩ ⟨D.tail ey', hy'⟩ (4 * (k - 1)) k (by omega) (le_refl _) hloc
    rcases hcon with hdirect | ⟨Q', E', _, _, _, _, L', h', x', y', hred', hlift'⟩
    · exact hdirect
    · rcases thm_local_asymColoring hk hred' with ⟨col', hcol'⟩
      exact hlift' col' hcol'
  rcases hL_asym with ⟨colL, hcolL⟩
  exact hlift colL hcolL

/-- Core induction for Theorem 1 (`k ≥ 3`): every finite digraph whose dicuts all have size at
least `4 * (k - 1)` packs `k` pairwise arc-disjoint dijoins. -/
theorem thm_packs_of_dicut_ge_four_pred.{u, v} :
    ∀ n : ℕ, ∀ {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (D : Digraph V E) {k : ℕ}, 3 ≤ k →
      Fintype.card V ≤ n →
      (∀ U : Finset V, D.IsDicutShore U → 4 * (k - 1) ≤ D.cutDeg U) →
      D.PacksDijoins k := by
  intro n
  induction n with
  | zero =>
    intro V E _ _ _ _ D k hk hcard _
    rw [D.packsDijoins_iff_exists_coloring (by omega)]
    refine ⟨fun _ => ⟨0, by omega⟩, fun U hU => ?_⟩
    exfalso
    rcases hU.1.1.1 with ⟨u, _⟩
    have := Fintype.card_pos_iff.mpr ⟨u⟩; omega
  | succ m ih =>
    intro V E _ _ _ _ D k hk hcard htau
    classical
    -- Base case `|V| ≤ 1`: vacuously no dicuts.
    by_cases hV1 : Fintype.card V ≤ 1
    · rw [D.packsDijoins_iff_exists_coloring (by omega)]
      refine ⟨fun _ => ⟨0, by omega⟩, fun U hU => ?_⟩
      exfalso
      rcases hU.1.1.1 with ⟨a, ha⟩
      rcases (isShore_iff.mp hU.1.1).2 with ⟨b, hb⟩
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV1
      exact (Finset.mem_compl.mp hb) (Subsingleton.elim b a ▸ ha)
    have hV2 : 2 ≤ Fintype.card V := by omega
    -- Step 1: Pass to weak components if disconnected.
    by_cases hconn : D.IsWeaklyConnectedGraph
    · -- Step 2: Delete loops (`D₀ = D.delLoops`).
      rw [← D.delLoops_packsDijoins_iff k]
      let D₀ := D.delLoops
      have hL₀ : D₀.IsLoopless := D.delLoops_isLoopless
      have htau₀ : ∀ U : Finset V, D₀.IsDicutShore U → 4 * (k - 1) ≤ D₀.cutDeg U := by
        intro U hU
        rw [Digraph.delLoops_cutDeg]
        exact htau U ((D.delLoops_isDicutShore_iff U).mp hU)
      have hconn₀ : D₀.IsWeaklyConnectedGraph := by
        unfold Digraph.IsWeaklyConnectedGraph
        rw [D₀.isWeaklyConnected_iff_cut_inter_nonempty]
        intro S hS
        have hne := (D.isWeaklyConnected_iff_cut_inter_nonempty Finset.univ).mp hconn S hS
        rcases hne with ⟨e, he⟩
        have hecut := (Finset.mem_inter.mp he).1
        have hne_e : D.tail e ≠ D.head e := by
          intro hth
          rw [Digraph.mem_cut] at hecut
          rcases hecut with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · exact hh (hth ▸ ht)
          · exact ht (hth.symm ▸ hh)
        refine ⟨⟨e, hne_e⟩, Finset.mem_inter.mpr ⟨?_, Finset.mem_univ _⟩⟩
        rw [Digraph.mem_cut] at hecut ⊢
        exact hecut
      -- Step 3: Check 3-edge-connectivity of `D₀`.
      by_cases h3ec : D₀.IsEdgeConnected 3
      · -- Step 4: Check whether `D₀` has a nontrivial 3-edge shore!
        let cand : Finset (Finset V) := Finset.univ.filter fun Z => IsNontrivialShore Z ∧ D₀.cutDeg Z = 3
        by_cases hcand : cand.Nonempty
        · -- Choose a minimum-cardinality nontrivial 3-edge shore `Q`.
          rcases Finset.exists_min_image cand Finset.card hcand with ⟨Q, hQmem, hQmin_card⟩
          rcases (Finset.mem_filter.mp hQmem).2 with ⟨hQ_nt, hQ_deg3⟩
          have hQ_min : ∀ Z : Finset V, IsNontrivialShore Z → Z ⊂ Q → 4 ≤ D₀.cutDeg Z := by
            intro Z hZ_nt hZssub
            have hZ_shore : IsShore Z := isShore_iff.mpr
              ⟨Finset.card_pos.mp (by have := hZ_nt.1; omega),
               Finset.card_pos.mp (by have := hZ_nt.2; omega)⟩
            have h3 := h3ec Z hZ_shore
            by_contra hlt
            have hd3 : D₀.cutDeg Z = 3 := by omega
            have hZmem : Z ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ_nt, hd3⟩
            have hle := hQmin_card Z hZmem
            have hlt_card := Finset.card_lt_card hZssub
            omega
          -- Every nontrivial 3-edge shore is mixed `(1, 2)` or `(2, 1)` since `3 < 4*(k-1)`.
          have hQ_shore : IsShore Q := isShore_iff.mpr
            ⟨Finset.card_pos.mp (by have := hQ_nt.1; omega),
             Finset.card_pos.mp (by have := hQ_nt.2; omega)⟩
          have hQ_in_ne0 : D₀.inDeg Q ≠ 0 := by
            intro hin0
            have hd := htau₀ Q ⟨⟨hQ_shore, hin0⟩, by
              rw [← D₀.cutDeg_eq_outDeg_of_inDeg_zero hin0, hQ_deg3]; omega⟩
            omega
          have hQ_out_ne0 : D₀.outDeg Q ≠ 0 := by
            intro hout0
            have hI : D₀.IsIdealShore Qᶜ :=
              Digraph.isFilterShore_iff_isIdealShore_compl.mp ⟨hQ_shore, hout0⟩
            have hd := htau₀ Qᶜ ⟨hI, by
              rw [← D₀.cutDeg_eq_outDeg_of_inDeg_zero hI.2, Digraph.cutDeg_compl, hQ_deg3]; omega⟩
            rw [Digraph.cutDeg_compl] at hd; omega
          have hsum_Q := D₀.cutDeg_eq_outDeg_add_inDeg Q
          have hcard_quot : Fintype.card (Option {w : V // w ∉ Q}) ≤ m := by
            rw [Fintype.card_option, Fintype.card_subtype_compl]
            have hQ2 := hQ_nt.1
            have hQle : Fintype.card {w : V // w ∈ Q} = Q.card := Fintype.card_coe Q
            rw [hQle]
            have hleV : Q.card ≤ Fintype.card V := Finset.card_le_univ Q
            omega
          have hsurj_Q : Function.Surjective (contractShoreMap Q) :=
            contractShoreMap_surjective Q hQ_shore.1
          -- Helper: `D₀ / Q` inherits all dicut lower bounds `≥ 4*(k-1)`.
          have htau_quot : ∀ {G : Digraph V {e : E // D.tail e ≠ D.head e}},
              (∀ U : Finset V, G.IsDicutShore U → 4 * (k - 1) ≤ G.cutDeg U) →
              ∀ W : Finset (Option {w : V // w ∉ Q}),
                ((G.contractMap (contractShoreMap Q)).delLoops).IsDicutShore W →
                4 * (k - 1) ≤ ((G.contractMap (contractShoreMap Q)).delLoops).cutDeg W := by
            intro G hGtau W hW
            have hW' : (G.contractMap (contractShoreMap Q)).IsDicutShore W :=
              ((G.contractMap (contractShoreMap Q)).delLoops_isDicutShore_iff W).mp hW
            have hpre := isDicutShore_preimageFinset_of_surjective hsurj_Q hW'
            rw [Digraph.delLoops_cutDeg, Digraph.cutDeg_contractMap]
            exact hGtau _ hpre
          by_cases hin1 : D₀.inDeg Q = 1
          · have hout2 : D₀.outDeg Q = 2 := by omega
            have hpack_q := ih ((D₀.contractMap (contractShoreMap Q)).delLoops) hk hcard_quot
              (htau_quot htau₀)
            exact lem_extend_from_minimal_12_shore hk h3ec htau₀ hQ_nt hQ_min hin1 hout2 hpack_q
          · -- `(inDeg Q, outDeg Q) = (2, 1)`: reverse `D₀`!
            have hin2 : D₀.inDeg Q = 2 := by omega
            have hout1 : D₀.outDeg Q = 1 := by omega
            rw [← Digraph.packsDijoins_reverse_iff]
            have h3ec_rev : D₀.reverse.IsEdgeConnected 3 :=
              Digraph.isEdgeConnected_reverse_iff.mpr h3ec
            have htau_rev : ∀ U : Finset V, D₀.reverse.IsDicutShore U →
                4 * (k - 1) ≤ D₀.reverse.cutDeg U := by
              intro U hU
              have hUc := Digraph.isDicutShore_reverse_iff.mp hU
              simpa [Digraph.cutDeg_reverse, Digraph.cutDeg_compl] using htau₀ Uᶜ hUc
            have hQ_min_rev : ∀ Z : Finset V, IsNontrivialShore Z → Z ⊂ Q →
                4 ≤ D₀.reverse.cutDeg Z := by
              intro Z hZ hssub; simpa [Digraph.cutDeg_reverse] using hQ_min Z hZ hssub
            have hin1_rev : D₀.reverse.inDeg Q = 1 := by simpa [Digraph.inDeg_reverse] using hout1
            have hout2_rev : D₀.reverse.outDeg Q = 2 := by simpa [Digraph.outDeg_reverse] using hin2
            have hpack_q := ih ((D₀.reverse.contractMap (contractShoreMap Q)).delLoops) hk hcard_quot
              (htau_quot htau_rev)
            exact lem_extend_from_minimal_12_shore hk h3ec_rev htau_rev hQ_nt hQ_min_rev
              hin1_rev hout2_rev hpack_q
        · -- No nontrivial 3-edge cut exists: apply Section 5.3 directly!
          have hno3 : ∀ Z : Finset V, IsNontrivialShore Z → 4 ≤ D₀.cutDeg Z := by
            intro Z hZ
            have hZ_shore : IsShore Z := isShore_iff.mpr
              ⟨Finset.card_pos.mp (by have := hZ.1; omega),
               Finset.card_pos.mp (by have := hZ.2; omega)⟩
            have h3 := h3ec Z hZ_shore
            by_contra hlt
            have hd3 : D₀.cutDeg Z = 3 := by omega
            exact hcand ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ, hd3⟩⟩
          exact lem_global_no_nontriv_3cut hk hL₀ hV2 h3ec hno3 htau₀
      · -- Not 3-edge-connected: there is a mixed 2-edge cut `S`, contract via Lemma 2.2!
        unfold Digraph.IsEdgeConnected at h3ec
        push Not at h3ec
        rcases h3ec with ⟨S, hS_shore, hS_lt3⟩
        have hS_pos : 1 ≤ D₀.cutDeg S := by
          have hne := (D₀.isWeaklyConnected_iff_cut_inter_nonempty Finset.univ).mp hconn₀ S hS_shore
          rcases hne with ⟨e, he⟩
          exact Finset.card_pos.mpr ⟨e, (Finset.mem_inter.mp he).1⟩
        have hS_in_ne0 : D₀.inDeg S ≠ 0 := by
          intro hin0
          have hd := htau₀ S ⟨⟨hS_shore, hin0⟩, by
            rw [← D₀.cutDeg_eq_outDeg_of_inDeg_zero hin0]; omega⟩
          omega
        have hS_out_ne0 : D₀.outDeg S ≠ 0 := by
          intro hout0
          have hI : D₀.IsIdealShore Sᶜ :=
            Digraph.isFilterShore_iff_isIdealShore_compl.mp ⟨hS_shore, hout0⟩
          have hd := htau₀ Sᶜ ⟨hI, by
            rw [← D₀.cutDeg_eq_outDeg_of_inDeg_zero hI.2, Digraph.cutDeg_compl]; omega⟩
          rw [Digraph.cutDeg_compl] at hd; omega
        have hsum_S := D₀.cutDeg_eq_outDeg_add_inDeg S
        have hin1 : D₀.inDeg S = 1 := by omega
        have hout1 : D₀.outDeg S = 1 := by omega
        rcases Finset.card_eq_one.mp hin1 with ⟨e, hinS⟩
        rcases Finset.card_eq_one.mp hout1 with ⟨f, houtS⟩
        have hne_e : D₀.tail e ≠ D₀.head e := hL₀ e
        let q := contractEdgeMap (D := D₀) hne_e
        let D₁ := (D₀.contractMap q).delLoops
        have hcard₁ : Fintype.card {w : V // w ≠ D₀.head e} ≤ m := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
        have htau₁ : ∀ W : Finset {w : V // w ≠ D₀.head e}, D₁.IsDicutShore W →
            4 * (k - 1) ≤ D₁.cutDeg W := by
          intro W hW
          have hW' : (D₀.contractMap q).IsDicutShore W :=
            ((D₀.contractMap q).delLoops_isDicutShore_iff W).mp hW
          have hpre := isDicutShore_preimageFinset_of_surjective
            (contractEdgeMap_surjective (D := D₀) hne_e) hW'
          rw [Digraph.delLoops_cutDeg, Digraph.cutDeg_contractMap]
          exact htau₀ _ hpre
        have hpack₁ := ih D₁ hk hcard₁ htau₁
        rw [D₁.packsDijoins_iff_exists_coloring (by omega)] at hpack₁
        rcases hpack₁ with ⟨col₁, hcol₁⟩
        rw [D₀.packsDijoins_iff_exists_coloring (by omega)]
        exact lem_mixed2_contraction hinS houtS (by omega : 1 ≤ k) hne_e col₁ hcol₁
    · -- Disconnected: apply IH to each weak component `C` (strictly smaller than `V`)!
      rw [D.packsDijoins_iff_exists_coloring (by omega)]
      refine exists_dijoinColoring_of_comps (by omega) fun C hC => ?_
      have hC_lt : C.card < Fintype.card V := by
        by_contra hge
        have hCuniv : C = Finset.univ := Finset.eq_univ_of_card C (by have := Finset.card_le_univ C; omega)
        apply hconn
        rcases Finset.mem_image.mp hC with ⟨u, _, hCu⟩
        intro a b
        have ha : D.WeakReach Finset.univ u a :=
          mem_compOf_iff.mp (hCu.symm ▸ hCuniv.symm ▸ Finset.mem_univ a)
        have hb : D.WeakReach Finset.univ u b :=
          mem_compOf_iff.mp (hCu.symm ▸ hCuniv.symm ▸ Finset.mem_univ b)
        exact weakReach_trans (weakReach_symm ha) hb
      have hcardC : Fintype.card ↥C ≤ m := by rw [Fintype.card_coe]; omega
      have htauC : ∀ I : Finset ↥C, (D.induce C).IsDicutShore I →
          4 * (k - 1) ≤ (D.induce C).cutDeg I := by
        intro I hI
        have hlift := induce_dicut_lift hC hI
        rw [← hlift.2]
        exact htau _ hlift.1
      have hpackC := ih (D.induce C) hk hcardC htauC
      exact (Digraph.packsDijoins_iff_exists_coloring (by omega)).mp hpackC

/-- **Theorem 1 (Strict Quarter Bound for Packing Dijoins):**
Every finite unweighted digraph `D` (parallel arcs allowed) having a dicut with `τ(D) ≥ 4`
packs at least `⌊τ(D)/4⌋ + 1` pairwise arc-disjoint dijoins (`τ(D) / 4 + 1 ≤ ν(D)`). -/
theorem thm_strict_quarter {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : Digraph V E) (hD : D.HasDicut) (htau : 4 ≤ D.tau) :
    D.tau / 4 + 1 ≤ D.nu := by
  let k : ℕ := D.tau / 4 + 1
  by_cases hk2 : k = 2
  · rw [show D.tau / 4 + 1 = 2 from hk2]
    exact lem_base_two hD (by omega)
  · have hk3 : 3 ≤ k := by dsimp only [k]; omega
    have h4k : 4 * (k - 1) ≤ D.tau := by dsimp only [k]; omega
    have hpack : D.PacksDijoins k :=
      thm_packs_of_dicut_ge_four_pred (Fintype.card V) D hk3 (le_refl _) fun U hU =>
        le_trans h4k (D.tau_le_cutDeg hU)
    exact (D.le_nu_iff hD).mpr hpack

/-- Headline corollary of Theorem 1: `τ(D) ≥ 8 → ν(D) ≥ 3`. -/
theorem cor_tau8_nu3 {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : Digraph V E) (hD : D.HasDicut) (htau : 8 ≤ D.tau) :
    3 ≤ D.nu :=
  le_trans (by omega) (thm_strict_quarter D hD (by omega))

/-- Headline corollary of Theorem 1: `τ(D) ≥ 12 → ν(D) ≥ 4`. -/
theorem cor_tau12_nu4 {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : Digraph V E) (hD : D.HasDicut) (htau : 12 ≤ D.tau) :
    4 ≤ D.nu :=
  le_trans (by omega) (thm_strict_quarter D hD (by omega))

/-- Headline corollary of Theorem 1: `τ(D) ≥ 16 → ν(D) ≥ 5`. -/
theorem cor_tau16_nu5 {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : Digraph V E) (hD : D.HasDicut) (htau : 16 ≤ D.tau) :
    5 ≤ D.nu :=
  le_trans (by omega) (thm_strict_quarter D hD (by omega))

end MainTheorem

end WoodallStrictQuarter
