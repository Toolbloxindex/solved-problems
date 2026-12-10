import ChenZwickerEF1.GraphG8
import ChenZwickerEF1.MetaItemDominance

/-!
# Regime `n = 5` (`yes`, `AM`, `EF1_outer`) on `G_8^+`

This module formalizes Section 5.3 (Theorem 5.4) of the manuscript:
for every profile `prof : Fin 5 → MonotoneVal G8` of arbitrary monotone valuations on `G_8^+`,
there exists a connected `EF1_outer` allocation, constructed via the three-phase meta-item
serial dictatorship using `meta_item_dominance`, `sd_attach_allocation`, and the Hall
dichotomies (`hall1_dichotomy`, `hall2_adj_pair`, `hall2_dichotomy`).
-/

namespace ChenZwickerEF1

section PoolInfrastructure

/-- Helper: adding any neighbor of `hub h` to `arm h` produces a connected subset of `G_8^+`. -/
lemma isConnected_insert_arm {h : Fin 3} {y : V8} (hadj : G8.Adj y (hub h)) :
    IsConnected G8 (insert y (arm h)) := by
  have hnotleaf : ∀ i : Fin 3, y = leaf i → i = h := by
    intro i hy
    rw [hy] at hadj
    exact hub_injective ((adj_leaf_iff i (hub h)).mp hadj).symm
  apply isConnected_G8_of_hub (i := h) (by simp [arm])
  · intro hla
    rcases Finset.mem_insert.mp hla with hy | harm
    · have hi : (0 : Fin 3) = h := hnotleaf 0 hy.symm
      subst hi; simp [arm, hub]
    · fin_cases h <;> simp [arm, hub, leaf] at harm ⊢
  · intro hlb
    rcases Finset.mem_insert.mp hlb with hy | harm
    · have hi : (1 : Fin 3) = h := hnotleaf 1 hy.symm
      subst hi; simp [arm, hub]
    · fin_cases h <;> simp [arm, hub, leaf] at harm ⊢
  · intro hlc
    rcases Finset.mem_insert.mp hlc with hy | harm
    · have hi : (2 : Fin 3) = h := hnotleaf 2 hy.symm
      subst hi; simp [arm, hub]
    · fin_cases h <;> simp [arm, hub, leaf] at harm ⊢

/-- Total owner lookup for an item `X` in the range of `S : Fin n → Finset V8`. -/
noncomputable def findOwner {n : ℕ} [NeZero n] (S : Fin n → Finset V8) (X : Finset V8) : Fin n :=
  if h : ∃ i : Fin n, S i = X then Classical.choose h else ⟨0, NeZero.pos n⟩

lemma findOwner_spec {n : ℕ} [NeZero n] {S : Fin n → Finset V8} {X : Finset V8}
    (h : ∃ i : Fin n, S i = X) : S (findOwner S X) = X := by
  simp only [findOwner, h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- Phase 1 item pool: all 8 singletons `{x}` (`x ∈ V8`). -/
def pool1 : Finset (Finset V8) :=
  Finset.univ.image fun x : V8 => ({x} : Finset V8)

lemma mem_pool1_iff (X : Finset V8) : X ∈ pool1 ↔ ∃ x : V8, X = {x} := by
  simp [pool1, eq_comm]

lemma pool1_card : pool1.card = 8 := by
  unfold pool1
  rw [Finset.card_image_of_injective _ (fun x y h => Finset.singleton_injective h),
    Finset.card_univ, card_V8]

lemma pool1_conn : ∀ X ∈ pool1, IsConnected G8 X := by
  intro X hX
  rcases (mem_pool1_iff X).mp hX with ⟨x, rfl⟩
  exact isConnected_singleton G8 x

lemma pool1_disj : Set.PairwiseDisjoint (pool1 : Set (Finset V8)) id := by
  intro X hX Y hY hne
  rcases (mem_pool1_iff X).mp hX with ⟨x, rfl⟩
  rcases (mem_pool1_iff Y).mp hY with ⟨y, rfl⟩
  have hxy : x ≠ y := fun h => hne (congrArg _ h)
  exact Finset.disjoint_singleton.mpr hxy

lemma pool1_cover : pool1.biUnion id = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨{x}, (mem_pool1_iff _).mpr ⟨x, rfl⟩, Finset.mem_singleton_self x⟩

lemma arm_not_mem_pool1_erase (h₁ : Fin 3) :
    arm h₁ ∉ (pool1.erase {hub h₁}).erase {leaf h₁} := by
  intro hmem
  have hp : arm h₁ ∈ pool1 :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).2
  rcases (mem_pool1_iff _).mp hp with ⟨x, hx⟩
  have hc := congrArg Finset.card hx
  rw [arm_card, Finset.card_singleton] at hc
  omega

/-- Phase 2 item pool: `arm h₁` plus the 6 singletons outside `arm h₁`. -/
def pool2 (h₁ : Fin 3) : Finset (Finset V8) :=
  insert (arm h₁) ((pool1.erase {hub h₁}).erase {leaf h₁})

lemma mem_pool2_iff (h₁ : Fin 3) (X : Finset V8) :
    X ∈ pool2 h₁ ↔ X = arm h₁ ∨ ∃ x : V8, x ∉ arm h₁ ∧ X = {x} := by
  simp only [pool2, Finset.mem_insert, Finset.mem_erase, mem_pool1_iff]
  constructor
  · rintro (rfl | ⟨hneL, hneH, x, rfl⟩)
    · exact Or.inl rfl
    · right
      refine ⟨x, ?_, rfl⟩
      intro hmem
      rcases (by simpa [arm] using hmem : x = hub h₁ ∨ x = leaf h₁) with rfl | rfl
      · exact hneH rfl
      · exact hneL rfl
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact Or.inl rfl
    · right
      refine ⟨fun h => hx ?_, fun h => hx ?_, x, rfl⟩
      · rw [Finset.singleton_injective h]; simp [arm]
      · rw [Finset.singleton_injective h]; simp [arm]

lemma pool2_card (h₁ : Fin 3) : (pool2 h₁).card = 7 := by
  unfold pool2
  rw [Finset.card_insert_of_notMem (arm_not_mem_pool1_erase h₁)]
  have hH : ({hub h₁} : Finset V8) ∈ pool1 := (mem_pool1_iff _).mpr ⟨hub h₁, rfl⟩
  have hL : ({leaf h₁} : Finset V8) ∈ pool1.erase {hub h₁} :=
    Finset.mem_erase.mpr ⟨fun h => hub_ne_leaf h₁ h₁ (Finset.singleton_injective h).symm,
      (mem_pool1_iff _).mpr ⟨leaf h₁, rfl⟩⟩
  rw [Finset.card_erase_of_mem hL, Finset.card_erase_of_mem hH, pool1_card]

lemma pool2_conn (h₁ : Fin 3) : ∀ X ∈ pool2 h₁, IsConnected G8 X := by
  intro X hX
  rcases (mem_pool2_iff h₁ X).mp hX with rfl | ⟨x, _, rfl⟩
  · exact isConnected_arm h₁
  · exact isConnected_singleton G8 x

lemma pool2_disj (h₁ : Fin 3) : Set.PairwiseDisjoint (pool2 h₁ : Set (Finset V8)) id := by
  intro X hX Y hY hne
  rcases (mem_pool2_iff h₁ X).mp hX with rfl | ⟨x, hx, rfl⟩ <;>
  rcases (mem_pool2_iff h₁ Y).mp hY with rfl | ⟨y, hy, rfl⟩
  · exact absurd rfl hne
  · exact Finset.disjoint_singleton_right.mpr hy
  · exact Finset.disjoint_singleton_left.mpr hx
  · exact Finset.disjoint_singleton.mpr fun h => hne (congrArg _ h)

lemma pool2_cover (h₁ : Fin 3) : (pool2 h₁).biUnion id = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  by_cases hx : x ∈ arm h₁
  · exact ⟨arm h₁, (mem_pool2_iff h₁ _).mpr (Or.inl rfl), hx⟩
  · exact ⟨{x}, (mem_pool2_iff h₁ _).mpr (Or.inr ⟨x, hx, rfl⟩), Finset.mem_singleton_self x⟩

lemma arm_not_mem_pool2_erase {h₁ h₂ : Fin 3} (hne : h₂ ≠ h₁) :
    arm h₂ ∉ ((pool2 h₁).erase {hub h₂}).erase {leaf h₂} := by
  intro hmem
  have hp : arm h₂ ∈ pool2 h₁ :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).2
  rcases (mem_pool2_iff h₁ _).mp hp with heq | ⟨x, _, hx⟩
  · have hmem1 : hub h₂ ∈ arm h₁ := heq ▸ (by simp [arm])
    exact Finset.disjoint_left.mp (arm_disjoint hne) (by simp [arm]) hmem1
  · have hc := congrArg Finset.card hx
    rw [arm_card, Finset.card_singleton] at hc
    omega

/-- Phase 3 item pool: `arm h₁`, `arm h₂`, and the 4 singletons outside `arm h₁ ∪ arm h₂`. -/
def pool3 (h₁ h₂ : Fin 3) : Finset (Finset V8) :=
  insert (arm h₂) (((pool2 h₁).erase {hub h₂}).erase {leaf h₂})

lemma mem_pool3_iff (h₁ h₂ : Fin 3) (X : Finset V8) :
    X ∈ pool3 h₁ h₂ ↔
      X = arm h₂ ∨ X = arm h₁ ∨ ∃ x : V8, x ∉ arm h₁ ∧ x ∉ arm h₂ ∧ X = {x} := by
  simp only [pool3, Finset.mem_insert, Finset.mem_erase, mem_pool2_iff]
  constructor
  · rintro (rfl | ⟨hneL, hneH, rfl | ⟨x, hx1, rfl⟩⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right
      refine ⟨x, hx1, ?_, rfl⟩
      intro hx2
      rcases (by simpa [arm] using hx2 : x = hub h₂ ∨ x = leaf h₂) with rfl | rfl
      · exact hneH rfl
      · exact hneL rfl
  · rintro (rfl | rfl | ⟨x, hx1, hx2, rfl⟩)
    · exact Or.inl rfl
    · right
      refine ⟨?_, ?_, Or.inl rfl⟩
      · intro h; have hc := congrArg Finset.card h; rw [arm_card, Finset.card_singleton] at hc; omega
      · intro h; have hc := congrArg Finset.card h; rw [arm_card, Finset.card_singleton] at hc; omega
    · right
      refine ⟨fun h => hx2 ?_, fun h => hx2 ?_, Or.inr ⟨x, hx1, rfl⟩⟩
      · rw [Finset.singleton_injective h]; simp [arm]
      · rw [Finset.singleton_injective h]; simp [arm]

lemma pool3_card {h₁ h₂ : Fin 3} (hne : h₂ ≠ h₁) : (pool3 h₁ h₂).card = 6 := by
  unfold pool3
  rw [Finset.card_insert_of_notMem (arm_not_mem_pool2_erase hne)]
  have hH_not1 : hub h₂ ∉ arm h₁ :=
    Finset.disjoint_left.mp (arm_disjoint hne) (by simp [arm])
  have hL_not1 : leaf h₂ ∉ arm h₁ :=
    Finset.disjoint_left.mp (arm_disjoint hne) (by simp [arm])
  have hH : ({hub h₂} : Finset V8) ∈ pool2 h₁ :=
    (mem_pool2_iff h₁ _).mpr (Or.inr ⟨hub h₂, hH_not1, rfl⟩)
  have hL : ({leaf h₂} : Finset V8) ∈ (pool2 h₁).erase {hub h₂} :=
    Finset.mem_erase.mpr ⟨fun h => hub_ne_leaf h₂ h₂ (Finset.singleton_injective h).symm,
      (mem_pool2_iff h₁ _).mpr (Or.inr ⟨leaf h₂, hL_not1, rfl⟩)⟩
  rw [Finset.card_erase_of_mem hL, Finset.card_erase_of_mem hH, pool2_card h₁]

lemma pool3_conn (h₁ h₂ : Fin 3) : ∀ X ∈ pool3 h₁ h₂, IsConnected G8 X := by
  intro X hX
  rcases (mem_pool3_iff h₁ h₂ X).mp hX with rfl | rfl | ⟨x, _, _, rfl⟩
  · exact isConnected_arm h₂
  · exact isConnected_arm h₁
  · exact isConnected_singleton G8 x

lemma pool3_disj {h₁ h₂ : Fin 3} (hne : h₂ ≠ h₁) :
    Set.PairwiseDisjoint (pool3 h₁ h₂ : Set (Finset V8)) id := by
  intro X hX Y hY hneXY
  rcases (mem_pool3_iff h₁ h₂ X).mp hX with rfl | rfl | ⟨x, hx1, hx2, rfl⟩ <;>
  rcases (mem_pool3_iff h₁ h₂ Y).mp hY with rfl | rfl | ⟨y, hy1, hy2, rfl⟩
  · exact absurd rfl hneXY
  · exact arm_disjoint hne
  · exact Finset.disjoint_singleton_right.mpr hy2
  · exact (arm_disjoint hne).symm
  · exact absurd rfl hneXY
  · exact Finset.disjoint_singleton_right.mpr hy1
  · exact Finset.disjoint_singleton_left.mpr hx2
  · exact Finset.disjoint_singleton_left.mpr hx1
  · exact Finset.disjoint_singleton.mpr fun h => hneXY (congrArg _ h)

lemma pool3_cover (h₁ h₂ : Fin 3) : (pool3 h₁ h₂).biUnion id = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  by_cases hx2 : x ∈ arm h₂
  · exact ⟨arm h₂, (mem_pool3_iff h₁ h₂ _).mpr (Or.inl rfl), hx2⟩
  · by_cases hx1 : x ∈ arm h₁
    · exact ⟨arm h₁, (mem_pool3_iff h₁ h₂ _).mpr (Or.inr (Or.inl rfl)), hx1⟩
    · exact ⟨{x}, (mem_pool3_iff h₁ h₂ _).mpr (Or.inr (Or.inr ⟨x, hx1, hx2, rfl⟩)),
        Finset.mem_singleton_self x⟩

/-- Helper: certifying an arm bundle `arm h` as an unattached picked item using a dominance bound
`∀ i, (prof i).val {leaf h} ≤ (prof i).val (S i)`. -/
lemma arm_outer_bound {n : ℕ} (prof : Fin n → MonotoneVal G8) (S : Fin n → Finset V8)
    (h : Fin 3) (hdom : ∀ i : Fin n, (prof i).val {leaf h} ≤ (prof i).val (S i)) :
    ∃ x, IsOuter G8 (arm h) x ∧
      ∀ i : Fin n, (prof i).val ((arm h).erase x) ≤ (prof i).val (S i) := by
  refine ⟨hub h, isOuter_arm_hub h, fun i => ?_⟩
  have herase : (arm h).erase (hub h) = {leaf h} := by fin_cases h <;> decide
  rw [herase]
  exact hdom i

end PoolInfrastructure

section N5Phases

/-- Phase 3 assembly for `n = 5` (Terminal Branches 3A and 3B). -/
private theorem n5_phase3 (prof : Fin 5 → MonotoneVal G8)
    (key : Finset V8 → ℕ) (hkey : Function.Injective key)
    (h₁ h₂ : Fin 3) (hne21 : h₂ ≠ h₁)
    (hcard3 : 5 ≤ (pool3 h₁ h₂).card)
    (hdom3_leaf1 : ∀ i : Fin 5,
      (prof i).val {leaf h₁} ≤
        (prof i).val (sdPick (fun j => (prof j).val) key hkey (pool3 h₁ h₂) hcard3 i))
    (hdom3_leaf2 : ∀ i : Fin 5,
      (prof i).val {leaf h₂} ≤
        (prof i).val (sdPick (fun j => (prof j).val) key hkey (pool3 h₁ h₂) hcard3 i)) :
    ∃ A : ConnectedAllocation G8 5, IsEF1Outer prof A := by
  let v : Fin 5 → Finset V8 → ℝ := fun i => (prof i).val
  let S3 : Fin 5 → Finset V8 := sdPick v key hkey (pool3 h₁ h₂) hcard3
  let Rem3 : Finset (Finset V8) := sdUnpicked v key hkey (pool3 h₁ h₂)
  have hRem3_card : Rem3.card = 1 := by
    have h := sdUnpicked_card v key hkey (pool3 h₁ h₂) hcard3
    rw [pool3_card hne21] at h
    exact h
  obtain ⟨Zstar, hRem3_eq⟩ := Finset.card_eq_one.mp hRem3_card
  have hZstar_rem : Zstar ∈ Rem3 := by rw [hRem3_eq]; simp
  have hZstar_pool : Zstar ∈ pool3 h₁ h₂ := sdUnpicked_mem_pool hZstar_rem
  have hpicked3_outer : ∀ j : Fin 5,
      ∃ x, IsOuter G8 (S3 j) x ∧
        ∀ i : Fin 5, (prof i).val ((S3 j).erase x) ≤ (prof i).val (S3 i) := by
    intro j
    rcases (mem_pool3_iff h₁ h₂ (S3 j)).mp (sdPick_mem_pool v key hkey (pool3 h₁ h₂) hcard3 j) with
      heq2 | heq1 | ⟨w, _, _, hw⟩
    · rw [heq2]; exact arm_outer_bound prof S3 h₂ hdom3_leaf2
    · rw [heq1]; exact arm_outer_bound prof S3 h₁ hdom3_leaf1
    · rw [hw]
      exact singleton_outer_bound prof
        (fun i => pool3_conn h₁ h₂ _ (sdPick_mem_pool _ _ _ _ _ i)) w
  have hinj3 : ∀ att : Finset V8 → Fin 5, Set.InjOn att (Rem3 : Set (Finset V8)) := by
    intro att A hA B hB _
    rw [hRem3_eq] at hA hB
    rw [Finset.mem_singleton.mp hA, Finset.mem_singleton.mp hB]
  let h₃ : Fin 3 := thirdArm h₁ h₂
  have hh3_ne1 : h₃ ≠ h₁ := thirdArm_ne_left hne21.symm
  have hh3_ne2 : h₃ ≠ h₂ := thirdArm_ne_right hne21.symm
  have hhub3_not1 : hub h₃ ∉ arm h₁ :=
    Finset.disjoint_left.mp (arm_disjoint hh3_ne1) (by simp [arm])
  have hhub3_not2 : hub h₃ ∉ arm h₂ :=
    Finset.disjoint_left.mp (arm_disjoint hh3_ne2) (by simp [arm])
  rcases (mem_pool3_iff h₁ h₂ Zstar).mp hZstar_pool with
    rfl | rfl | ⟨x, hx1, hx2, rfl⟩
  · -- Terminal Branch 3A (subcase `Zstar = arm h₂`): attach `arm h₂` to `{hub h₃}`.
    have hhub3_picked : ∃ j : Fin 5, S3 j = {hub h₃} := by
      have hpool : ({hub h₃} : Finset V8) ∈ pool3 h₁ h₂ :=
        (mem_pool3_iff h₁ h₂ _).mpr (Or.inr (Or.inr ⟨hub h₃, hhub3_not1, hhub3_not2, rfl⟩))
      have hnotRem : ({hub h₃} : Finset V8) ∉ Rem3 := by
        rw [hRem3_eq, Finset.mem_singleton]
        intro h; have hc := congrArg Finset.card h
        rw [arm_card, Finset.card_singleton] at hc; omega
      exact exists_sdPick_of_not_mem_unpicked hcard3 hpool hnotRem
    let att3A : Finset V8 → Fin 5 := fun _ => findOwner S3 {hub h₃}
    refine sd_attach_allocation prof key hkey (pool3 h₁ h₂) hcard3 (pool3_conn h₁ h₂)
      (pool3_disj hne21) (pool3_cover h₁ h₂) att3A (hinj3 att3A) ?_ (fun j _ => hpicked3_outer j)
    intro Z hZ
    change Z ∈ Rem3 at hZ
    rw [hRem3_eq, Finset.mem_singleton] at hZ
    subst hZ
    exact ⟨hub h₃, findOwner_spec hhub3_picked, isConnected_insert_arm (adj_hub_hub hh3_ne2)⟩
  · -- Terminal Branch 3A (subcase `Zstar = arm h₁`): attach `arm h₁` to `{hub h₃}`.
    have hhub3_picked : ∃ j : Fin 5, S3 j = {hub h₃} := by
      have hpool : ({hub h₃} : Finset V8) ∈ pool3 h₁ h₂ :=
        (mem_pool3_iff h₁ h₂ _).mpr (Or.inr (Or.inr ⟨hub h₃, hhub3_not1, hhub3_not2, rfl⟩))
      have hnotRem : ({hub h₃} : Finset V8) ∉ Rem3 := by
        rw [hRem3_eq, Finset.mem_singleton]
        intro h; have hc := congrArg Finset.card h
        rw [arm_card, Finset.card_singleton] at hc; omega
      exact exists_sdPick_of_not_mem_unpicked hcard3 hpool hnotRem
    let att3A : Finset V8 → Fin 5 := fun _ => findOwner S3 {hub h₃}
    refine sd_attach_allocation prof key hkey (pool3 h₁ h₂) hcard3 (pool3_conn h₁ h₂)
      (pool3_disj hne21) (pool3_cover h₁ h₂) att3A (hinj3 att3A) ?_ (fun j _ => hpicked3_outer j)
    intro Z hZ
    change Z ∈ Rem3 at hZ
    rw [hRem3_eq, Finset.mem_singleton] at hZ
    subst hZ
    exact ⟨hub h₃, findOwner_spec hhub3_picked, isConnected_insert_arm (adj_hub_hub hh3_ne1)⟩
  · -- Terminal Branch 3B (`Zstar = {x}`, `x ∈ Q = {hub h₃, leaf h₃, u, v}`).
    let y : V8 := if x = hub h₃ then .u else hub h₃
    have hy_not1 : y ∉ arm h₁ := by
      by_cases hx : x = hub h₃
      · simp only [y, hx, ↓reduceIte]
        intro h; rcases (by simpa [arm] using h : V8.u = hub h₁ ∨ V8.u = leaf h₁) with h' | h'
        · exact hub_ne_u h₁ h'.symm
        · exact leaf_ne_u h₁ h'.symm
      · simp only [y, hx, ↓reduceIte]; exact hhub3_not1
    have hy_not2 : y ∉ arm h₂ := by
      by_cases hx : x = hub h₃
      · simp only [y, hx, ↓reduceIte]
        intro h; rcases (by simpa [arm] using h : V8.u = hub h₂ ∨ V8.u = leaf h₂) with h' | h'
        · exact hub_ne_u h₂ h'.symm
        · exact leaf_ne_u h₂ h'.symm
      · simp only [y, hx, ↓reduceIte]; exact hhub3_not2
    have hy_ne_x : y ≠ x := by
      by_cases hx : x = hub h₃
      · simp only [y, hx, ↓reduceIte]; exact (hub_ne_u h₃).symm
      · simp only [y, hx, ↓reduceIte]; exact Ne.symm hx
    have hadj_yx : G8.Adj y x := by
      by_cases hx : x = hub h₃
      · simp only [y, hx, ↓reduceIte]; exact adj_u_hub h₃
      · simp only [y, hx, ↓reduceIte]
        have hxQ : x = leaf h₃ ∨ x = .u ∨ x = .v := by
          cases x with
          | u => exact Or.inr (Or.inl rfl)
          | v => exact Or.inr (Or.inr rfl)
          | a =>
            rcases eq_or_eq_or_eq_thirdArm (k := 0) hne21.symm with h0 | h0 | h0
            · exfalso; exact hx1 (by rw [← h0]; simp [arm, hub])
            · exfalso; exact hx2 (by rw [← h0]; simp [arm, hub])
            · exfalso; exact hx (by change hub 0 = hub h₃; rw [h0])
          | b =>
            rcases eq_or_eq_or_eq_thirdArm (k := 1) hne21.symm with h1 | h1 | h1
            · exfalso; exact hx1 (by rw [← h1]; simp [arm, hub])
            · exfalso; exact hx2 (by rw [← h1]; simp [arm, hub])
            · exfalso; exact hx (by change hub 1 = hub h₃; rw [h1])
          | c =>
            rcases eq_or_eq_or_eq_thirdArm (k := 2) hne21.symm with h2 | h2 | h2
            · exfalso; exact hx1 (by rw [← h2]; simp [arm, hub])
            · exfalso; exact hx2 (by rw [← h2]; simp [arm, hub])
            · exfalso; exact hx (by change hub 2 = hub h₃; rw [h2])
          | la =>
            rcases eq_or_eq_or_eq_thirdArm (k := 0) hne21.symm with h0 | h0 | h0
            · exfalso; exact hx1 (by rw [← h0]; simp [arm, leaf])
            · exfalso; exact hx2 (by rw [← h0]; simp [arm, leaf])
            · exact Or.inl (by change leaf 0 = leaf h₃; rw [h0])
          | lb =>
            rcases eq_or_eq_or_eq_thirdArm (k := 1) hne21.symm with h1 | h1 | h1
            · exfalso; exact hx1 (by rw [← h1]; simp [arm, leaf])
            · exfalso; exact hx2 (by rw [← h1]; simp [arm, leaf])
            · exact Or.inl (by change leaf 1 = leaf h₃; rw [h1])
          | lc =>
            rcases eq_or_eq_or_eq_thirdArm (k := 2) hne21.symm with h2 | h2 | h2
            · exfalso; exact hx1 (by rw [← h2]; simp [arm, leaf])
            · exfalso; exact hx2 (by rw [← h2]; simp [arm, leaf])
            · exact Or.inl (by change leaf 2 = leaf h₃; rw [h2])
        rcases hxQ with rfl | rfl | rfl
        · exact adj_hub_leaf h₃
        · exact adj_hub_u h₃
        · exact adj_hub_v h₃
    have hy_picked : ∃ j : Fin 5, S3 j = {y} := by
      have hpool : ({y} : Finset V8) ∈ pool3 h₁ h₂ :=
        (mem_pool3_iff h₁ h₂ _).mpr (Or.inr (Or.inr ⟨y, hy_not1, hy_not2, rfl⟩))
      have hnotRem : ({y} : Finset V8) ∉ Rem3 := by
        rw [hRem3_eq, Finset.mem_singleton]
        exact fun h => hy_ne_x (Finset.singleton_injective h)
      exact exists_sdPick_of_not_mem_unpicked hcard3 hpool hnotRem
    let att3B : Finset V8 → Fin 5 := fun _ => findOwner S3 {y}
    refine sd_attach_allocation prof key hkey (pool3 h₁ h₂) hcard3 (pool3_conn h₁ h₂)
      (pool3_disj hne21) (pool3_cover h₁ h₂) att3B (hinj3 att3B) ?_ (fun j _ => hpicked3_outer j)
    intro Z hZ
    change Z ∈ Rem3 at hZ
    rw [hRem3_eq, Finset.mem_singleton] at hZ
    subst hZ
    exact ⟨y, findOwner_spec hy_picked, isConnected_pair_of_adj hadj_yx⟩

/-- Phase 2 assembly for `n = 5` (Terminal Branches 2A, 2B, or transition to Phase 3). -/
private theorem n5_phase2 (prof : Fin 5 → MonotoneVal G8)
    (key : Finset V8 → ℕ) (hkey : Function.Injective key)
    (h₁ : Fin 3) (hcard2 : 5 ≤ (pool2 h₁).card)
    (hdom2_leaf1 : ∀ i : Fin 5,
      (prof i).val {leaf h₁} ≤
        (prof i).val (sdPick (fun j => (prof j).val) key hkey (pool2 h₁) hcard2 i)) :
    ∃ A : ConnectedAllocation G8 5, IsEF1Outer prof A := by
  let v : Fin 5 → Finset V8 → ℝ := fun i => (prof i).val
  let S2 : Fin 5 → Finset V8 := sdPick v key hkey (pool2 h₁) hcard2
  let Rem2 : Finset (Finset V8) := sdUnpicked v key hkey (pool2 h₁)
  have hRem2_card : Rem2.card = 2 := by
    have h := sdUnpicked_card v key hkey (pool2 h₁) hcard2
    rw [pool2_card h₁] at h
    exact h
  by_cases harm1_rem : arm h₁ ∈ Rem2
  · -- Terminal Branch 2A: `arm h₁ ∈ Rem2`, leaving one singleton `{z₂} ∈ Rem2`.
    have herase_card : (Rem2.erase (arm h₁)).card = 1 := by
      rw [Finset.card_erase_of_mem harm1_rem, hRem2_card]
    obtain ⟨Z₂, hZ₂_eq⟩ := Finset.card_eq_one.mp herase_card
    have hZ₂_mem_erase : Z₂ ∈ Rem2.erase (arm h₁) := by rw [hZ₂_eq]; simp
    have hZ₂_ne : Z₂ ≠ arm h₁ := (Finset.mem_erase.mp hZ₂_mem_erase).1
    have hZ₂_rem : Z₂ ∈ Rem2 := (Finset.mem_erase.mp hZ₂_mem_erase).2
    have hZ₂_pool : Z₂ ∈ pool2 h₁ := sdUnpicked_mem_pool hZ₂_rem
    rcases (mem_pool2_iff h₁ Z₂).mp hZ₂_pool with hcontra | ⟨z₂, hz₂_not, rfl⟩
    · exact absurd hcontra hZ₂_ne
    have hRem2_pair : Rem2 = {arm h₁, {z₂}} := by
      ext W
      constructor
      · intro hW
        by_cases hWa : W = arm h₁
        · simp [hWa]
        · have : W ∈ Rem2.erase (arm h₁) := Finset.mem_erase.mpr ⟨hWa, hW⟩
          rw [hZ₂_eq] at this
          simp [Finset.mem_singleton.mp this]
      · intro hW
        rcases Finset.mem_insert.mp hW with rfl | hWz
        · exact harm1_rem
        · rw [Finset.mem_singleton.mp hWz]; exact hZ₂_rem
    obtain ⟨x, y, hx_not, hy_not, hxz, hyz, hxy, hadj_xz, hadj_yh⟩ :=
      hall2_adj_pair h₁ z₂ hz₂_not
    have hx_picked : ∃ j : Fin 5, S2 j = {x} := by
      have hpool : ({x} : Finset V8) ∈ pool2 h₁ :=
        (mem_pool2_iff h₁ _).mpr (Or.inr ⟨x, hx_not, rfl⟩)
      have hnotRem : ({x} : Finset V8) ∉ Rem2 := by
        rw [hRem2_pair]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, fun h => hxz (Finset.singleton_injective h)⟩
        intro h; have hc := congrArg Finset.card h; rw [arm_card, Finset.card_singleton] at hc; omega
      exact exists_sdPick_of_not_mem_unpicked hcard2 hpool hnotRem
    have hy_picked : ∃ j : Fin 5, S2 j = {y} := by
      have hpool : ({y} : Finset V8) ∈ pool2 h₁ :=
        (mem_pool2_iff h₁ _).mpr (Or.inr ⟨y, hy_not, rfl⟩)
      have hnotRem : ({y} : Finset V8) ∉ Rem2 := by
        rw [hRem2_pair]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, fun h => hyz (Finset.singleton_injective h)⟩
        intro h; have hc := congrArg Finset.card h; rw [arm_card, Finset.card_singleton] at hc; omega
      exact exists_sdPick_of_not_mem_unpicked hcard2 hpool hnotRem
    let att2A : Finset V8 → Fin 5 := fun Z =>
      if Z = arm h₁ then findOwner S2 {y} else findOwner S2 {x}
    refine sd_attach_allocation prof key hkey (pool2 h₁) hcard2 (pool2_conn h₁) (pool2_disj h₁)
      (pool2_cover h₁) att2A ?_ ?_ ?_
    · intro W₁ hW₁ W₂ hW₂ heq
      change W₁ ∈ Rem2 at hW₁
      change W₂ ∈ Rem2 at hW₂
      rw [hRem2_pair] at hW₁ hW₂
      rcases Finset.mem_insert.mp hW₁ with rfl | h1 <;>
      rcases Finset.mem_insert.mp hW₂ with rfl | h2
      · rfl
      · rw [Finset.mem_singleton.mp h2] at heq ⊢
        exfalso
        have hS := congrArg S2 heq
        simp only [att2A, ↓reduceIte, hZ₂_ne] at hS
        rw [findOwner_spec hy_picked, findOwner_spec hx_picked] at hS
        exact hxy (Finset.singleton_injective hS).symm
      · rw [Finset.mem_singleton.mp h1] at heq ⊢
        exfalso
        have hS := congrArg S2 heq
        simp only [att2A, ↓reduceIte, hZ₂_ne] at hS
        rw [findOwner_spec hx_picked, findOwner_spec hy_picked] at hS
        exact hxy (Finset.singleton_injective hS)
      · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
    · intro Z hZ
      change Z ∈ Rem2 at hZ
      rw [hRem2_pair] at hZ
      rcases Finset.mem_insert.mp hZ with rfl | hZz
      · refine ⟨y, ?_, isConnected_insert_arm hadj_yh⟩
        simp only [att2A, ↓reduceIte]
        exact findOwner_spec hy_picked
      · rw [Finset.mem_singleton.mp hZz]
        refine ⟨x, ?_, isConnected_pair_of_adj hadj_xz⟩
        simp only [att2A, hZ₂_ne, ↓reduceIte]
        exact findOwner_spec hx_picked
    · intro j _
      change ∃ x, IsOuter G8 (S2 j) x ∧
        ∀ i : Fin 5, (prof i).val ((S2 j).erase x) ≤ (prof i).val (S2 i)
      rcases (mem_pool2_iff h₁ (S2 j)).mp (sdPick_mem_pool v key hkey (pool2 h₁) hcard2 j) with
        hcontra | ⟨w, _, hw⟩
      · exfalso
        exact sdUnpicked_not_mem_sdPicked harm1_rem
          (hcontra ▸ sdPick_mem_sdPicked v key hkey (pool2 h₁) hcard2 j)
      · rw [hw]
        exact singleton_outer_bound prof (fun i => pool2_conn h₁ _ (sdPick_mem_pool _ _ _ _ _ i)) w
  · -- Case 2B: `arm h₁` picked in Phase 2, leaving 2 unpicked singletons `R2 ⊆ V8 \ arm h₁`.
    let R2 : Finset V8 := Finset.univ.filter fun x => ({x} : Finset V8) ∈ Rem2
    have hRem2_eq : Rem2 = R2.image fun x => ({x} : Finset V8) := by
      ext X
      simp only [Finset.mem_image, R2, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hX
        rcases (mem_pool2_iff h₁ X).mp (sdUnpicked_mem_pool hX) with rfl | ⟨x, _, rfl⟩
        · exact absurd hX harm1_rem
        · exact ⟨x, hX, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    have hR2_card : R2.card = 2 := by
      have hc := congrArg Finset.card hRem2_eq
      rw [hRem2_card, Finset.card_image_of_injective _ (fun x y h => Finset.singleton_injective h)] at hc
      exact hc.symm
    have hR2_disj : Disjoint R2 (arm h₁) := by
      rw [Finset.disjoint_left]
      intro x hxR
      have hxRem : ({x} : Finset V8) ∈ Rem2 := (Finset.mem_filter.mp hxR).2
      rcases (mem_pool2_iff h₁ {x}).mp (sdUnpicked_mem_pool hxRem) with hcontra | ⟨y, hy, hxy⟩
      · have hc := congrArg Finset.card hcontra
        rw [arm_card, Finset.card_singleton] at hc
        omega
      · rw [Finset.singleton_injective hxy]; exact hy
    rcases hall2_dichotomy h₁ R2 hR2_disj hR2_card with ⟨f2, hf2, hf2_inj⟩ | ⟨h₂, hne21, hR2_arm⟩
    · -- Terminal Branch 2B: Phase 2 matching saturating `R2`.
      have hmatch2 : ∀ r ∈ R2, ∃ j : Fin 5, S2 j = {f2 r} := by
        intro r hr
        have hpool : ({f2 r} : Finset V8) ∈ pool2 h₁ :=
          (mem_pool2_iff h₁ _).mpr (Or.inr ⟨f2 r, (hf2 r hr).1, rfl⟩)
        have hnotRem : ({f2 r} : Finset V8) ∉ Rem2 := fun hmem =>
          (hf2 r hr).2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        exact exists_sdPick_of_not_mem_unpicked hcard2 hpool hnotRem
      let att2B : Finset V8 → Fin 5 := fun Z =>
        if h : ∃ r : V8, Z = {r} then findOwner S2 {f2 (Classical.choose h)} else 0
      have hatt2B_spec : ∀ r ∈ R2, S2 (att2B {r}) = {f2 r} := by
        intro r hr
        have hex : ∃ r' : V8, ({r} : Finset V8) = {r'} := ⟨r, rfl⟩
        have hch : Classical.choose hex = r :=
          Finset.singleton_injective (Classical.choose_spec hex).symm
        simp only [att2B, hex, ↓reduceDIte, hch]
        exact findOwner_spec (hmatch2 r hr)
      refine sd_attach_allocation prof key hkey (pool2 h₁) hcard2 (pool2_conn h₁) (pool2_disj h₁)
        (pool2_cover h₁) att2B ?_ ?_ ?_
      · intro Z₁ hZ₁ Z₂ hZ₂ heq
        change Z₁ ∈ Rem2 at hZ₁
        change Z₂ ∈ Rem2 at hZ₂
        rw [hRem2_eq] at hZ₁ hZ₂
        rcases Finset.mem_image.mp hZ₁ with ⟨r₁, hr₁, rfl⟩
        rcases Finset.mem_image.mp hZ₂ with ⟨r₂, hr₂, rfl⟩
        have hS := congrArg S2 heq
        rw [hatt2B_spec r₁ hr₁, hatt2B_spec r₂ hr₂] at hS
        exact congrArg (fun x => ({x} : Finset V8))
          (hf2_inj hr₁ hr₂ (Finset.singleton_injective hS))
      · intro Z hZ
        change Z ∈ Rem2 at hZ
        rw [hRem2_eq] at hZ
        rcases Finset.mem_image.mp hZ with ⟨r, hr, rfl⟩
        refine ⟨f2 r, hatt2B_spec r hr, ?_⟩
        exact isConnected_pair_of_adj (hf2 r hr).2.2.symm
      · intro j _
        change ∃ x, IsOuter G8 (S2 j) x ∧
          ∀ i : Fin 5, (prof i).val ((S2 j).erase x) ≤ (prof i).val (S2 i)
        rcases (mem_pool2_iff h₁ (S2 j)).mp (sdPick_mem_pool v key hkey (pool2 h₁) hcard2 j) with
          harm | ⟨w, _, hw⟩
        · rw [harm]
          exact arm_outer_bound prof S2 h₁ hdom2_leaf1
        · rw [hw]
          exact singleton_outer_bound prof
            (fun i => pool2_conn h₁ _ (sdPick_mem_pool _ _ _ _ _ i)) w
    · -- Transition to Phase 3 via `meta_item_dominance`
      have hH2_rem : ({hub h₂} : Finset V8) ∈ Rem2 := by
        have : hub h₂ ∈ R2 := by rw [hR2_arm]; simp [arm]
        exact (Finset.mem_filter.mp this).2
      have hL2_rem : ({leaf h₂} : Finset V8) ∈ Rem2 := by
        have : leaf h₂ ∈ R2 := by rw [hR2_arm]; simp [arm]
        exact (Finset.mem_filter.mp this).2
      have hHL2_ne : ({hub h₂} : Finset V8) ≠ {leaf h₂} :=
        fun h => hub_ne_leaf h₂ h₂ (Finset.singleton_injective h)
      obtain ⟨hcard3, _, hdom3_raw⟩ :=
        meta_item_dominance v key hkey (pool2 h₁) (by rw [pool2_card h₁]; omega)
          hH2_rem hL2_rem hHL2_ne (arm_not_mem_pool2_erase hne21)
      exact n5_phase3 prof key hkey h₁ h₂ hne21 hcard3
        (fun i => (hdom2_leaf1 i).trans (hdom3_raw i).2.1)
        (fun i => (hdom3_raw i).2.2.2)

/-- Phase 1 assembly for `n = 5` (Terminal Branch 1 or transition to Phase 2). -/
private theorem n5_phase1 (prof : Fin 5 → MonotoneVal G8)
    (key : Finset V8 → ℕ) (hkey : Function.Injective key) :
    ∃ A : ConnectedAllocation G8 5, IsEF1Outer prof A := by
  let v : Fin 5 → Finset V8 → ℝ := fun i => (prof i).val
  have hcard1 : 5 ≤ pool1.card := by rw [pool1_card]; omega
  let S1 : Fin 5 → Finset V8 := sdPick v key hkey pool1 hcard1
  let Rem1 : Finset (Finset V8) := sdUnpicked v key hkey pool1
  have hRem1_card : Rem1.card = 3 := by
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
  have hR1_card : R1.card = 3 := by
    have hc := congrArg Finset.card hRem1_eq
    rw [hRem1_card, Finset.card_image_of_injective _ (fun x y h => Finset.singleton_injective h)] at hc
    exact hc.symm
  rcases hall1_dichotomy R1 hR1_card with ⟨f, hf, hf_inj⟩ | ⟨h₁, hh₁_sub⟩
  · -- Terminal Branch 1: Phase 1 matching saturating `R1`.
    have hmatch_picked : ∀ r ∈ R1, ∃ j : Fin 5, S1 j = {f r} := by
      intro r hr
      have hpool : ({f r} : Finset V8) ∈ pool1 := (mem_pool1_iff _).mpr ⟨f r, rfl⟩
      have hnotRem : ({f r} : Finset V8) ∉ Rem1 := fun hmem =>
        (hf r hr).1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
      exact exists_sdPick_of_not_mem_unpicked hcard1 hpool hnotRem
    let att1 : Finset V8 → Fin 5 := fun Z =>
      if h : ∃ r : V8, Z = {r} then findOwner S1 {f (Classical.choose h)} else 0
    have hatt1_spec : ∀ r ∈ R1, S1 (att1 {r}) = {f r} := by
      intro r hr
      have hex : ∃ r' : V8, ({r} : Finset V8) = {r'} := ⟨r, rfl⟩
      have hch : Classical.choose hex = r :=
        Finset.singleton_injective (Classical.choose_spec hex).symm
      simp only [att1, hex, ↓reduceDIte, hch]
      exact findOwner_spec (hmatch_picked r hr)
    refine sd_attach_allocation prof key hkey pool1 hcard1 pool1_conn pool1_disj pool1_cover
      att1 ?_ ?_ ?_
    · intro Z₁ hZ₁ Z₂ hZ₂ heq
      change Z₁ ∈ Rem1 at hZ₁
      change Z₂ ∈ Rem1 at hZ₂
      rw [hRem1_eq] at hZ₁ hZ₂
      rcases Finset.mem_image.mp hZ₁ with ⟨r₁, hr₁, rfl⟩
      rcases Finset.mem_image.mp hZ₂ with ⟨r₂, hr₂, rfl⟩
      have hS := congrArg S1 heq
      rw [hatt1_spec r₁ hr₁, hatt1_spec r₂ hr₂] at hS
      exact congrArg (fun x => ({x} : Finset V8))
        (hf_inj hr₁ hr₂ (Finset.singleton_injective hS))
    · intro Z hZ
      change Z ∈ Rem1 at hZ
      rw [hRem1_eq] at hZ
      rcases Finset.mem_image.mp hZ with ⟨r, hr, rfl⟩
      refine ⟨f r, hatt1_spec r hr, ?_⟩
      exact isConnected_pair_of_adj (hf r hr).2.symm
    · intro j _
      change ∃ x, IsOuter G8 (S1 j) x ∧
        ∀ i : Fin 5, (prof i).val ((S1 j).erase x) ≤ (prof i).val (S1 i)
      rcases (mem_pool1_iff (S1 j)).mp (sdPick_mem_pool v key hkey pool1 hcard1 j) with ⟨x, hx⟩
      rw [hx]
      exact singleton_outer_bound prof (fun i => pool1_conn _ (sdPick_mem_pool _ _ _ _ _ i)) x
  · -- Transition to Phase 2 via `meta_item_dominance`
    have hH1_rem : ({hub h₁} : Finset V8) ∈ Rem1 :=
      (Finset.mem_filter.mp (hh₁_sub (by simp [arm]))).2
    have hL1_rem : ({leaf h₁} : Finset V8) ∈ Rem1 :=
      (Finset.mem_filter.mp (hh₁_sub (by simp [arm]))).2
    have hHL1_ne : ({hub h₁} : Finset V8) ≠ {leaf h₁} :=
      fun h => hub_ne_leaf h₁ h₁ (Finset.singleton_injective h)
    obtain ⟨hcard2, _, hdom2_raw⟩ :=
      meta_item_dominance v key hkey pool1 (by rw [pool1_card]; omega)
        hH1_rem hL1_rem hHL1_ne (arm_not_mem_pool1_erase h₁)
    exact n5_phase2 prof key hkey h₁ hcard2 (fun i => (hdom2_raw i).2.2.2)

end N5Phases

/-- Regime `n = 5` (`yes` under all arbitrary monotone `AM` valuations and `EF1_outer`,
paper Theorem 5.4). -/
theorem G8_n5_yes_AM : YesEF1Outer G8 (AMClass G8) 5 :=
  fun prof _ => n5_phase1 prof canonicalKey canonicalKey_injective

end ChenZwickerEF1
