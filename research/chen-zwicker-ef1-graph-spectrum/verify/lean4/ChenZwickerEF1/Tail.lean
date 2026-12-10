import ChenZwickerEF1.N5AM

/-!
# Tail Regime `n ≥ 6` (`yes`, `AM`, `EF1_outer`) on `G_8^+`

This module formalizes Section 6 (Proposition 6.1 and Remark 6.2) of the manuscript:
for every `n ≥ 6` and every profile `prof : Fin n → MonotoneVal G8` of arbitrary monotone
valuations on `G_8^+`, there exists a connected `EF1_outer` allocation:

* `n = 6`: Self-contained two-phase meta-item serial dictatorship via `hall_n6_dichotomy`,
  `meta_item_dominance`, and `sd_attach_allocation` (Remark 6.2).
* `n = 7`: One-phase singleton serial dictatorship attaching the unique unpicked vertex `z`
  to its neighbor `neighborG8 z` (Chen and Zwicker, Observation 2).
* `n ≥ 8`: Direct assignment of the 8 singletons to agents `0..7` and `∅` to agents `8..n-1`.
-/

namespace ChenZwickerEF1

section TailProofs

/-- Phase 2 assembly for `n = 6` on `pool2 h₁` (7 items, 1 unpicked). -/
private theorem n6_phase2 (prof : Fin 6 → MonotoneVal G8)
    (key : Finset V8 → ℕ) (hkey : Function.Injective key)
    (h₁ : Fin 3) (hcard2 : 6 ≤ (pool2 h₁).card)
    (hdom2_leaf1 : ∀ i : Fin 6,
      (prof i).val {leaf h₁} ≤
        (prof i).val (sdPick (fun j => (prof j).val) key hkey (pool2 h₁) hcard2 i)) :
    ∃ A : ConnectedAllocation G8 6, IsEF1Outer prof A := by
  let v : Fin 6 → Finset V8 → ℝ := fun i => (prof i).val
  let S2 : Fin 6 → Finset V8 := sdPick v key hkey (pool2 h₁) hcard2
  let Rem2 : Finset (Finset V8) := sdUnpicked v key hkey (pool2 h₁)
  have hRem2_card : Rem2.card = 1 := by
    have h := sdUnpicked_card v key hkey (pool2 h₁) hcard2
    rw [pool2_card h₁] at h
    exact h
  obtain ⟨Zstar, hRem2_eq⟩ := Finset.card_eq_one.mp hRem2_card
  have hZstar_rem : Zstar ∈ Rem2 := by rw [hRem2_eq]; simp
  have hZstar_pool : Zstar ∈ pool2 h₁ := sdUnpicked_mem_pool hZstar_rem
  have hinj : ∀ att : Finset V8 → Fin 6, Set.InjOn att (Rem2 : Set (Finset V8)) := by
    intro att A hA B hB _
    rw [hRem2_eq] at hA hB
    rw [Finset.mem_singleton.mp hA, Finset.mem_singleton.mp hB]
  have hpicked2_outer : ∀ j : Fin 6,
      ∃ x, IsOuter G8 (S2 j) x ∧
        ∀ i : Fin 6, (prof i).val ((S2 j).erase x) ≤ (prof i).val (S2 i) := by
    intro j
    rcases (mem_pool2_iff h₁ (S2 j)).mp (sdPick_mem_pool v key hkey (pool2 h₁) hcard2 j) with
      heq | ⟨w, _, hw⟩
    · rw [heq]; exact arm_outer_bound prof S2 h₁ hdom2_leaf1
    · rw [hw]
      exact singleton_outer_bound prof
        (fun i => pool2_conn h₁ _ (sdPick_mem_pool _ _ _ _ _ i)) w
  rcases (mem_pool2_iff h₁ Zstar).mp hZstar_pool with rfl | ⟨x, hx_not, rfl⟩
  · -- Subbranch 2A: `Zstar = arm h₁`; attach `arm h₁` to `{.u}`.
    have hu_not : V8.u ∉ arm h₁ := by
      intro h
      rcases (by simpa [arm] using h : V8.u = hub h₁ ∨ V8.u = leaf h₁) with h' | h'
      · exact hub_ne_u h₁ h'.symm
      · exact leaf_ne_u h₁ h'.symm
    have hu_picked : ∃ j : Fin 6, S2 j = {.u} := by
      have hpool : ({V8.u} : Finset V8) ∈ pool2 h₁ :=
        (mem_pool2_iff h₁ _).mpr (Or.inr ⟨.u, hu_not, rfl⟩)
      have hnotRem : ({V8.u} : Finset V8) ∉ Rem2 := by
        rw [hRem2_eq, Finset.mem_singleton]
        intro h; have hc := congrArg Finset.card h
        rw [arm_card, Finset.card_singleton] at hc; omega
      exact exists_sdPick_of_not_mem_unpicked hcard2 hpool hnotRem
    let att : Finset V8 → Fin 6 := fun _ => findOwner S2 {.u}
    refine sd_attach_allocation prof key hkey (pool2 h₁) hcard2 (pool2_conn h₁) (pool2_disj h₁)
      (pool2_cover h₁) att (hinj att) ?_ (fun j _ => hpicked2_outer j)
    intro Z hZ
    change Z ∈ Rem2 at hZ
    rw [hRem2_eq, Finset.mem_singleton] at hZ
    subst hZ
    exact ⟨.u, findOwner_spec hu_picked, isConnected_insert_arm (adj_u_hub h₁)⟩
  · -- Subbranch 2B: `Zstar = {x}` (`x ∉ arm h₁`); attach `{x}` to a neighbor `y ∈ V8 \ arm h₁`.
    obtain ⟨y, hy_not, hy_ne_x, hadj_xy⟩ := exists_neighbor_outside_arm h₁ x hx_not
    have hy_picked : ∃ j : Fin 6, S2 j = {y} := by
      have hpool : ({y} : Finset V8) ∈ pool2 h₁ :=
        (mem_pool2_iff h₁ _).mpr (Or.inr ⟨y, hy_not, rfl⟩)
      have hnotRem : ({y} : Finset V8) ∉ Rem2 := by
        rw [hRem2_eq, Finset.mem_singleton]
        exact fun h => hy_ne_x (Finset.singleton_injective h)
      exact exists_sdPick_of_not_mem_unpicked hcard2 hpool hnotRem
    let att : Finset V8 → Fin 6 := fun _ => findOwner S2 {y}
    refine sd_attach_allocation prof key hkey (pool2 h₁) hcard2 (pool2_conn h₁) (pool2_disj h₁)
      (pool2_cover h₁) att (hinj att) ?_ (fun j _ => hpicked2_outer j)
    intro Z hZ
    change Z ∈ Rem2 at hZ
    rw [hRem2_eq, Finset.mem_singleton] at hZ
    subst hZ
    exact ⟨y, findOwner_spec hy_picked, isConnected_pair_of_adj hadj_xy.symm⟩

/-- Phase 1 assembly for `n = 6` on `pool1` (8 singletons, 2 unpicked). -/
private theorem n6_phase1 (prof : Fin 6 → MonotoneVal G8)
    (key : Finset V8 → ℕ) (hkey : Function.Injective key) :
    ∃ A : ConnectedAllocation G8 6, IsEF1Outer prof A := by
  let v : Fin 6 → Finset V8 → ℝ := fun i => (prof i).val
  have hcard1 : 6 ≤ pool1.card := by rw [pool1_card]; omega
  let S1 : Fin 6 → Finset V8 := sdPick v key hkey pool1 hcard1
  let Rem1 : Finset (Finset V8) := sdUnpicked v key hkey pool1
  have hRem1_card : Rem1.card = 2 := by
    have h := sdUnpicked_card v key hkey pool1 hcard1
    rw [pool1_card] at h
    exact h
  let R1 : Finset V8 := Finset.univ.filter fun x => ({x} : Finset V8) ∈ Rem1
  have hRem1_eq : Rem1 = R1.image fun x => ({x} : Finset V8) := by
    ext X
    simp only [Finset.mem_image, R1, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hX
      rcases (mem_pool1_iff X).mp (sdUnpicked_mem_pool hX) with ⟨x, rfl⟩
      exact ⟨x, hX, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  have hR1_card : R1.card = 2 := by
    have hc := congrArg Finset.card hRem1_eq
    rw [hRem1_card, Finset.card_image_of_injective _ (fun x y h => Finset.singleton_injective h)] at hc
    exact hc.symm
  rcases hall_n6_dichotomy R1 hR1_card with ⟨f, hf, hf_inj⟩ | ⟨h₁, hR1_arm⟩
  · -- Matching saturating `R1`
    have hmatch : ∀ r ∈ R1, ∃ j : Fin 6, S1 j = {f r} := by
      intro r hr
      have hpool : ({f r} : Finset V8) ∈ pool1 := (mem_pool1_iff _).mpr ⟨f r, rfl⟩
      have hnotRem : ({f r} : Finset V8) ∉ Rem1 := fun hmem =>
        (hf r hr).1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
      exact exists_sdPick_of_not_mem_unpicked hcard1 hpool hnotRem
    let att : Finset V8 → Fin 6 := fun Z =>
      if h : ∃ r : V8, Z = {r} then findOwner S1 {f (Classical.choose h)} else 0
    have hatt_spec : ∀ r ∈ R1, S1 (att {r}) = {f r} := by
      intro r hr
      have hex : ∃ r' : V8, ({r} : Finset V8) = {r'} := ⟨r, rfl⟩
      have hch : Classical.choose hex = r :=
        Finset.singleton_injective (Classical.choose_spec hex).symm
      simp only [att, hex, ↓reduceDIte, hch]
      exact findOwner_spec (hmatch r hr)
    refine sd_attach_allocation prof key hkey pool1 hcard1 pool1_conn pool1_disj pool1_cover
      att ?_ ?_ ?_
    · intro Z₁ hZ₁ Z₂ hZ₂ heq
      change Z₁ ∈ Rem1 at hZ₁
      change Z₂ ∈ Rem1 at hZ₂
      rw [hRem1_eq] at hZ₁ hZ₂
      rcases Finset.mem_image.mp hZ₁ with ⟨r₁, hr₁, rfl⟩
      rcases Finset.mem_image.mp hZ₂ with ⟨r₂, hr₂, rfl⟩
      have hS := congrArg S1 heq
      rw [hatt_spec r₁ hr₁, hatt_spec r₂ hr₂] at hS
      exact congrArg (fun x => ({x} : Finset V8))
        (hf_inj hr₁ hr₂ (Finset.singleton_injective hS))
    · intro Z hZ
      change Z ∈ Rem1 at hZ
      rw [hRem1_eq] at hZ
      rcases Finset.mem_image.mp hZ with ⟨r, hr, rfl⟩
      exact ⟨f r, hatt_spec r hr, isConnected_pair_of_adj (hf r hr).2.symm⟩
    · intro j _
      change ∃ x, IsOuter G8 (S1 j) x ∧
        ∀ i : Fin 6, (prof i).val ((S1 j).erase x) ≤ (prof i).val (S1 i)
      rcases (mem_pool1_iff (S1 j)).mp (sdPick_mem_pool v key hkey pool1 hcard1 j) with ⟨x, hx⟩
      rw [hx]
      exact singleton_outer_bound prof (fun i => pool1_conn _ (sdPick_mem_pool _ _ _ _ _ i)) x
  · -- Merge `arm h₁` and invoke Phase 2
    have hH1_rem : ({hub h₁} : Finset V8) ∈ Rem1 := by
      have : hub h₁ ∈ R1 := by rw [hR1_arm]; simp [arm]
      exact (Finset.mem_filter.mp this).2
    have hL1_rem : ({leaf h₁} : Finset V8) ∈ Rem1 := by
      have : leaf h₁ ∈ R1 := by rw [hR1_arm]; simp [arm]
      exact (Finset.mem_filter.mp this).2
    have hHL1_ne : ({hub h₁} : Finset V8) ≠ {leaf h₁} :=
      fun h => hub_ne_leaf h₁ h₁ (Finset.singleton_injective h)
    obtain ⟨hcard2, _, hdom2_raw⟩ :=
      meta_item_dominance v key hkey pool1 (by rw [pool1_card]; omega)
        hH1_rem hL1_rem hHL1_ne (arm_not_mem_pool1_erase h₁)
    exact n6_phase2 prof key hkey h₁ hcard2 (fun i => (hdom2_raw i).2.2.2)

/-- Assembly for `n = 7` on `pool1` (8 singletons, 1 unpicked). -/
private theorem n7_aux (prof : Fin 7 → MonotoneVal G8)
    (key : Finset V8 → ℕ) (hkey : Function.Injective key) :
    ∃ A : ConnectedAllocation G8 7, IsEF1Outer prof A := by
  let v : Fin 7 → Finset V8 → ℝ := fun i => (prof i).val
  have hcard1 : 7 ≤ pool1.card := by rw [pool1_card]; omega
  let S1 : Fin 7 → Finset V8 := sdPick v key hkey pool1 hcard1
  let Rem1 : Finset (Finset V8) := sdUnpicked v key hkey pool1
  have hRem1_card : Rem1.card = 1 := by
    have h := sdUnpicked_card v key hkey pool1 hcard1
    rw [pool1_card] at h
    exact h
  obtain ⟨Zstar, hRem1_eq⟩ := Finset.card_eq_one.mp hRem1_card
  have hZstar_rem : Zstar ∈ Rem1 := by rw [hRem1_eq]; simp
  rcases (mem_pool1_iff Zstar).mp (sdUnpicked_mem_pool hZstar_rem) with ⟨z, rfl⟩
  let y : V8 := neighborG8 z
  have hy_picked : ∃ j : Fin 7, S1 j = {y} := by
    have hpool : ({y} : Finset V8) ∈ pool1 := (mem_pool1_iff _).mpr ⟨y, rfl⟩
    have hnotRem : ({y} : Finset V8) ∉ Rem1 := by
      rw [hRem1_eq, Finset.mem_singleton]
      exact fun h => neighborG8_ne z (Finset.singleton_injective h)
    exact exists_sdPick_of_not_mem_unpicked hcard1 hpool hnotRem
  let att : Finset V8 → Fin 7 := fun _ => findOwner S1 {y}
  refine sd_attach_allocation prof key hkey pool1 hcard1 pool1_conn pool1_disj pool1_cover
    att ?_ ?_ ?_
  · intro A hA B hB _
    change A ∈ Rem1 at hA
    change B ∈ Rem1 at hB
    rw [hRem1_eq] at hA hB
    rw [Finset.mem_singleton.mp hA, Finset.mem_singleton.mp hB]
  · intro Z hZ
    change Z ∈ Rem1 at hZ
    rw [hRem1_eq, Finset.mem_singleton] at hZ
    subst hZ
    exact ⟨y, findOwner_spec hy_picked, isConnected_pair_of_adj (adj_neighborG8 z).symm⟩
  · intro j _
    change ∃ x, IsOuter G8 (S1 j) x ∧
      ∀ i : Fin 7, (prof i).val ((S1 j).erase x) ≤ (prof i).val (S1 i)
    rcases (mem_pool1_iff (S1 j)).mp (sdPick_mem_pool v key hkey pool1 hcard1 j) with ⟨x, hx⟩
    rw [hx]
    exact singleton_outer_bound prof (fun i => pool1_conn _ (sdPick_mem_pool _ _ _ _ _ i)) x

end TailProofs

/-- Regime `n = 6` (`yes`, `AM`, `EF1_outer`). -/
theorem G8_n6_yes_AM : YesEF1Outer G8 (AMClass G8) 6 :=
  fun prof _ => n6_phase1 prof canonicalKey canonicalKey_injective

/-- Regime `n = 7` (`yes`, `AM`, `EF1_outer`). -/
theorem G8_n7_yes_AM : YesEF1Outer G8 (AMClass G8) 7 :=
  fun prof _ => n7_aux prof canonicalKey canonicalKey_injective

/-- Regime `n ≥ 8` (`yes`, `AM`, `EF1_outer`): every vertex goes to a distinct agent as a
singleton, and any remaining agents receive `∅`. -/
theorem G8_nge8_yes_AM {n : ℕ} (hn : 8 ≤ n) : YesEF1Outer G8 (AMClass G8) n := by
  intro prof _
  let B : Fin n → Finset V8 := fun i =>
    if h : i.val < 8 then {v8EquivFin8.symm ⟨i.val, h⟩} else ∅
  have hconn : ∀ i : Fin n, IsConnected G8 (B i) := by
    intro i
    simp only [B]
    split_ifs
    · exact isConnected_singleton G8 _
    · exact isConnected_empty G8
  have hdisj : Pairwise fun i j : Fin n => Disjoint (B i) (B j) := by
    intro i j hij
    simp only [B]
    split_ifs with hi hj
    · refine Finset.disjoint_singleton.mpr fun heq => hij ?_
      have hfin : (⟨i.val, hi⟩ : Fin 8) = ⟨j.val, hj⟩ := v8EquivFin8.symm.injective heq
      exact Fin.ext (Fin.mk.inj hfin)
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  have hcov : Finset.univ.biUnion B = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    let k : Fin 8 := v8EquivFin8 x
    refine ⟨⟨k.val, by omega⟩, ?_⟩
    simp only [B, k.isLt, ↓reduceDIte, Finset.mem_singleton]
    exact (v8EquivFin8.symm_apply_apply x).symm
  let A : ConnectedAllocation G8 n :=
    { bundle := B
      connected := hconn
      disjoint := hdisj
      cover := hcov }
  refine ⟨A, ?_⟩
  intro i j
  change (prof i).val (B j) ≤ (prof i).val (B i) ∨
    ∃ x, IsOuter G8 (B j) x ∧ (prof i).val ((B j).erase x) ≤ (prof i).val (B i)
  by_cases hj : j.val < 8
  · right
    let x := v8EquivFin8.symm ⟨j.val, hj⟩
    have hBj : B j = {x} := by simp [B, hj, x]
    rw [hBj]
    refine ⟨x, isOuter_singleton G8 x, ?_⟩
    rw [Finset.erase_singleton, (prof i).val_empty]
    exact (prof i).val_nonneg _ (hconn i)
  · left
    have hBj : B j = ∅ := by simp [B, hj]
    rw [hBj, (prof i).val_empty]
    exact (prof i).val_nonneg _ (hconn i)

/-- Complete tail guarantee `n ≥ 6` (`yes`, `AM`, `EF1_outer`, paper Proposition 6.1). -/
theorem G8_tail_yes_AM : ∀ n : ℕ, 6 ≤ n → YesEF1Outer G8 (AMClass G8) n := by
  intro n hn
  by_cases h6 : n = 6
  · subst h6; exact G8_n6_yes_AM
  · by_cases h7 : n = 7
    · subst h7; exact G8_n7_yes_AM
    · exact G8_nge8_yes_AM (by omega)

end ChenZwickerEF1
