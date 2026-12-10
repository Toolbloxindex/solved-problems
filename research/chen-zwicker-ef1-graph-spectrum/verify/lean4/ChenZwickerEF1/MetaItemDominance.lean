import ChenZwickerEF1.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Tie-Broken Serial Dictatorship and the Meta-Item Replacement Dominance Lemma

This module formalizes Section 5.1 (Lemma 5.1) of the manuscript for an arbitrary finite
connected graph (and in fact any item type `α` with decidable equality):

* `prefers`, `pickBest`, and the core comparison lemma `pickBest_eq_of_mem`.
* Non-dependent serial dictatorship (`sdPicked`, `sdPick`, `sdUnpicked`) with a fixed
  injective tie-breaking key `key : α → ℕ`.
* `meta_item_dominance` (paper Lemma 5.1): replacing two distinct unpicked items `X, Y` by
  a fresh meta-item `P ∉ (pool.erase X).erase Y` satisfies:
  - (a) Strong prefix inclusion invariant: `D'_k ∩ K ⊆ D_k` for all `0 ≤ k ≤ n`.
  - (b) Availability and weak dominance: every agent `i`'s previous pick `S_i` remains
    available at turn `i`, so `v_i(S'_i) ≥ v_i(S_i) ≥ max(v_i(X), v_i(Y))`.
  - (c) Unpicked-item bound: `v_i(S'_i) ≥ v_i(Z)` for every `Z ∈ Rem(pool')`.
* Canonical injective tie-breaker `canonicalKey : Finset V → ℕ`.
-/

namespace ChenZwickerEF1

section TieBrokenMax

variable {α : Type*}

/-- Strict lexicographic preference comparing `(f x, key x)` over `(f y, key y)`. -/
def prefers (f : α → ℝ) (key : α → ℕ) (x y : α) : Prop :=
  f y < f x ∨ (f x = f y ∧ key y < key x)

lemma prefers_irrefl (f : α → ℝ) (key : α → ℕ) (x : α) : ¬ prefers f key x x := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

lemma prefers_asymm {f : α → ℝ} {key : α → ℕ} {x y : α}
    (h : prefers f key x y) : ¬ prefers f key y x := by
  rintro (h' | ⟨heq', hk'⟩)
  · rcases h with h1 | ⟨heq, _⟩
    · exact lt_asymm h1 h'
    · linarith
  · rcases h with h1 | ⟨_, hk⟩
    · linarith
    · exact lt_asymm hk hk'

lemma prefers_trans {f : α → ℝ} {key : α → ℕ} {x y z : α}
    (hxy : prefers f key x y) (hyz : prefers f key y z) : prefers f key x z := by
  rcases hxy with h1 | ⟨heq1, hk1⟩ <;> rcases hyz with h2 | ⟨heq2, hk2⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨heq1.trans heq2, lt_trans hk2 hk1⟩

lemma prefers_trichotomy {f : α → ℝ} {key : α → ℕ} (hkey : Function.Injective key)
    {x y : α} (hne : x ≠ y) : prefers f key x y ∨ prefers f key y x := by
  rcases lt_trichotomy (f x) (f y) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases lt_trichotomy (key x) (key y) with hklt | hkeq | hkgt
    · exact Or.inr (Or.inr ⟨heq.symm, hklt⟩)
    · exact absurd (hkey hkeq) hne
    · exact Or.inl (Or.inr ⟨heq, hkgt⟩)
  · exact Or.inl (Or.inl hgt)

lemma prefers_le {f : α → ℝ} {key : α → ℕ} {x y : α} (h : prefers f key x y) : f y ≤ f x := by
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq.symm

lemma exists_best [DecidableEq α] (f : α → ℝ) (key : α → ℕ) (hkey : Function.Injective key)
    {R : Finset α} (hR : R.Nonempty) :
    ∃ x ∈ R, ∀ y ∈ R, y ≠ x → prefers f key x y := by
  induction R using Finset.induction_on with
  | empty => exact absurd hR Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨b, hb_mem, hb_best⟩ := ih hs
      have hab : a ≠ b := fun h => ha (h ▸ hb_mem)
      rcases prefers_trichotomy (f := f) hkey hab with hab_pref | hba_pref
      · refine ⟨a, Finset.mem_insert_self a s, fun y hy hya => ?_⟩
        have hys : y ∈ s := (Finset.mem_insert.mp hy).resolve_left hya
        by_cases hyb : y = b
        · exact hyb ▸ hab_pref
        · exact prefers_trans hab_pref (hb_best y hys hyb)
      · refine ⟨b, Finset.mem_insert_of_mem hb_mem, fun y hy hyb => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact hba_pref
        · exact hb_best y hys hyb
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      refine ⟨a, Finset.mem_singleton_self a, fun y hy hya => ?_⟩
      exact absurd (Finset.mem_singleton.mp hy) hya

/-- The unique lexicographically best element of a nonempty finite set `R`. -/
noncomputable def pickBest [DecidableEq α] (f : α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (R : Finset α) (hR : R.Nonempty) : α :=
  Classical.choose (exists_best f key hkey hR)

lemma pickBest_mem [DecidableEq α] (f : α → ℝ) (key : α → ℕ) (hkey : Function.Injective key)
    {R : Finset α} (hR : R.Nonempty) : pickBest f key hkey R hR ∈ R :=
  (Classical.choose_spec (exists_best f key hkey hR)).1

lemma pickBest_prefers [DecidableEq α] (f : α → ℝ) (key : α → ℕ) (hkey : Function.Injective key)
    {R : Finset α} (hR : R.Nonempty) {y : α} (hy : y ∈ R)
    (hne : y ≠ pickBest f key hkey R hR) :
    prefers f key (pickBest f key hkey R hR) y :=
  (Classical.choose_spec (exists_best f key hkey hR)).2 y hy hne

lemma pickBest_ge [DecidableEq α] (f : α → ℝ) (key : α → ℕ) (hkey : Function.Injective key)
    {R : Finset α} (hR : R.Nonempty) {y : α} (hy : y ∈ R) :
    f y ≤ f (pickBest f key hkey R hR) := by
  by_cases hne : y = pickBest f key hkey R hR
  · exact le_of_eq (congrArg f hne)
  · exact prefers_le (pickBest_prefers f key hkey hR hy hne)

/-- Core comparison lemma: if the best elements of `R₁` and `R₂` each belong to the other
set, then they are equal. -/
lemma pickBest_eq_of_mem [DecidableEq α] {f : α → ℝ} {key : α → ℕ} (hkey : Function.Injective key)
    {R₁ R₂ : Finset α} (h₁ : R₁.Nonempty) (h₂ : R₂.Nonempty)
    (h12 : pickBest f key hkey R₁ h₁ ∈ R₂)
    (h21 : pickBest f key hkey R₂ h₂ ∈ R₁) :
    pickBest f key hkey R₁ h₁ = pickBest f key hkey R₂ h₂ := by
  by_contra hne
  have p12 := pickBest_prefers f key hkey h₁ h21 (Ne.symm hne)
  have p21 := pickBest_prefers f key hkey h₂ h12 hne
  exact prefers_asymm p12 p21

end TieBrokenMax

section SerialDictatorship

variable {α : Type*} [DecidableEq α]

/-- Non-dependent prefix of items picked during the first `k` turns of serial dictatorship. -/
noncomputable def sdPicked {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) : ℕ → Finset α
  | 0 => ∅
  | k + 1 =>
      let prev := sdPicked v key hkey pool k
      if hk : k < n then
        if hne : (pool \ prev).Nonempty then
          insert (pickBest (v ⟨k, hk⟩) key hkey (pool \ prev) hne) prev
        else prev
      else prev

/-- The set of unpicked items after all `n` agents have picked. -/
noncomputable def sdUnpicked {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) : Finset α :=
  pool \ sdPicked v key hkey pool n

lemma sdPicked_subset {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) (k : ℕ) :
    sdPicked v key hkey pool k ⊆ pool := by
  induction k with
  | zero => exact Finset.empty_subset pool
  | succ k ih =>
    simp only [sdPicked]
    split_ifs with hk hne
    · refine Finset.insert_subset ?_ ih
      exact (Finset.mem_sdiff.mp (pickBest_mem _ _ _ hne)).1
    · exact ih
    · exact ih

lemma sdPicked_mono {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) {j k : ℕ} (hjk : j ≤ k) :
    sdPicked v key hkey pool j ⊆ sdPicked v key hkey pool k := by
  induction hjk with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih =>
    refine ih.trans ?_
    simp only [sdPicked]
    split_ifs
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _
    · exact Finset.Subset.refl _

lemma sdPicked_card {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) (hcard : n ≤ pool.card)
    {k : ℕ} (hk : k ≤ n) :
    (sdPicked v key hkey pool k).card = k := by
  induction k with
  | zero => simp [sdPicked]
  | succ k ih =>
    have hklt : k < n := by omega
    have hprev_card : (sdPicked v key hkey pool k).card = k := ih (by omega)
    have hprev_sub : sdPicked v key hkey pool k ⊆ pool := sdPicked_subset v key hkey pool k
    have hsdiff_card : (pool \ sdPicked v key hkey pool k).card = pool.card - k := by
      rw [Finset.card_sdiff_of_subset hprev_sub, hprev_card]
    have hne : (pool \ sdPicked v key hkey pool k).Nonempty := by
      rw [← Finset.card_pos]
      omega
    have hnotmem : pickBest (v ⟨k, hklt⟩) key hkey (pool \ sdPicked v key hkey pool k) hne ∉
        sdPicked v key hkey pool k :=
      (Finset.mem_sdiff.mp (pickBest_mem _ _ _ hne)).2
    simp only [sdPicked, hklt, ↓reduceDIte, hne]
    rw [Finset.card_insert_of_notMem hnotmem, hprev_card]

lemma sdAvail_nonempty {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) (hcard : n ≤ pool.card)
    (i : Fin n) :
    (pool \ sdPicked v key hkey pool i.val).Nonempty := by
  have hsub := sdPicked_subset v key hkey pool i.val
  have hpc := sdPicked_card v key hkey pool hcard (Nat.le_of_lt i.isLt)
  rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub, hpc]
  omega

/-- The item picked by agent `i : Fin n` during serial dictatorship on `pool`. -/
noncomputable def sdPick {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) (hcard : n ≤ pool.card)
    (i : Fin n) : α :=
  pickBest (v i) key hkey (pool \ sdPicked v key hkey pool i.val)
    (sdAvail_nonempty v key hkey pool hcard i)

lemma sdPicked_succ {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) (hcard : n ≤ pool.card)
    {k : ℕ} (hk : k < n) :
    sdPicked v key hkey pool (k + 1) =
      insert (sdPick v key hkey pool hcard ⟨k, hk⟩) (sdPicked v key hkey pool k) := by
  have hne := sdAvail_nonempty v key hkey pool hcard ⟨k, hk⟩
  simp only [sdPicked, hk, ↓reduceDIte, hne, sdPick]

lemma sdPick_mem_avail {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) (hcard : n ≤ pool.card) (i : Fin n) :
    sdPick v key hkey pool hcard i ∈ pool \ sdPicked v key hkey pool i.val :=
  pickBest_mem _ _ _ _

lemma sdPick_mem_pool {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) (hcard : n ≤ pool.card) (i : Fin n) :
    sdPick v key hkey pool hcard i ∈ pool :=
  (Finset.mem_sdiff.mp (sdPick_mem_avail v key hkey pool hcard i)).1

lemma sdPick_not_mem_prev {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) (hcard : n ≤ pool.card) (i : Fin n) :
    sdPick v key hkey pool hcard i ∉ sdPicked v key hkey pool i.val :=
  (Finset.mem_sdiff.mp (sdPick_mem_avail v key hkey pool hcard i)).2

lemma sdPick_mem_sdPicked_of_lt {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) (hcard : n ≤ pool.card)
    {i : Fin n} {k : ℕ} (hik : i.val < k) :
    sdPick v key hkey pool hcard i ∈ sdPicked v key hkey pool k := by
  have hstep : sdPick v key hkey pool hcard i ∈ sdPicked v key hkey pool (i.val + 1) := by
    rw [sdPicked_succ v key hkey pool hcard i.isLt]
    exact Finset.mem_insert_self _ _
  exact sdPicked_mono v key hkey pool hik hstep

lemma sdPick_mem_sdPicked {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) (hcard : n ≤ pool.card) (i : Fin n) :
    sdPick v key hkey pool hcard i ∈ sdPicked v key hkey pool n :=
  sdPick_mem_sdPicked_of_lt v key hkey pool hcard i.isLt

lemma sdPick_injective {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) (hcard : n ≤ pool.card) :
    Function.Injective (sdPick v key hkey pool hcard) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hmem : sdPick v key hkey pool hcard i ∈ sdPicked v key hkey pool j.val :=
      sdPick_mem_sdPicked_of_lt v key hkey pool hcard hlt
    rw [hij] at hmem
    exact sdPick_not_mem_prev v key hkey pool hcard j hmem
  · have hmem : sdPick v key hkey pool hcard j ∈ sdPicked v key hkey pool i.val :=
      sdPick_mem_sdPicked_of_lt v key hkey pool hcard hgt
    rw [← hij] at hmem
    exact sdPick_not_mem_prev v key hkey pool hcard i hmem

lemma sdPicked_eq_image {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) (hcard : n ≤ pool.card) :
    sdPicked v key hkey pool n = Finset.univ.image (sdPick v key hkey pool hcard) := by
  apply Finset.eq_of_subset_of_card_le
  · -- Show `sdPicked n ⊆ image` via card equality from the reverse inclusion
    have hrev : Finset.univ.image (sdPick v key hkey pool hcard) ⊆ sdPicked v key hkey pool n := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact sdPick_mem_sdPicked v key hkey pool hcard i
    have hcard_eq : (Finset.univ.image (sdPick v key hkey pool hcard)).card =
        (sdPicked v key hkey pool n).card := by
      rw [Finset.card_image_of_injective _ (sdPick_injective v key hkey pool hcard),
        Finset.card_fin, sdPicked_card v key hkey pool hcard le_rfl]
    exact (Finset.eq_of_subset_of_card_le hrev (le_of_eq hcard_eq.symm)).symm.subset
  · rw [sdPicked_card v key hkey pool hcard le_rfl,
      Finset.card_image_of_injective _ (sdPick_injective v key hkey pool hcard), Finset.card_fin]

lemma mem_sdPicked_iff_exists_sdPick {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) (hcard : n ≤ pool.card) (x : α) :
    x ∈ sdPicked v key hkey pool n ↔ ∃ i : Fin n, sdPick v key hkey pool hcard i = x := by
  rw [sdPicked_eq_image v key hkey pool hcard]
  simp

lemma sdUnpicked_card {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) (hcard : n ≤ pool.card) :
    (sdUnpicked v key hkey pool).card = pool.card - n := by
  unfold sdUnpicked
  rw [Finset.card_sdiff_of_subset (sdPicked_subset v key hkey pool n),
    sdPicked_card v key hkey pool hcard le_rfl]

lemma mem_sdUnpicked_iff {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) (z : α) :
    z ∈ sdUnpicked v key hkey pool ↔ z ∈ pool ∧ z ∉ sdPicked v key hkey pool n := by
  unfold sdUnpicked
  exact Finset.mem_sdiff

lemma sdUnpicked_mem_pool {n : ℕ} {v : Fin n → α → ℝ} {key : α → ℕ}
    {hkey : Function.Injective key} {pool : Finset α} {z : α}
    (hz : z ∈ sdUnpicked v key hkey pool) : z ∈ pool :=
  ((mem_sdUnpicked_iff v key hkey pool z).mp hz).1

lemma sdUnpicked_not_mem_sdPicked {n : ℕ} {v : Fin n → α → ℝ} {key : α → ℕ}
    {hkey : Function.Injective key} {pool : Finset α} {z : α}
    (hz : z ∈ sdUnpicked v key hkey pool) : z ∉ sdPicked v key hkey pool n :=
  ((mem_sdUnpicked_iff v key hkey pool z).mp hz).2

lemma exists_sdPick_of_not_mem_unpicked {n : ℕ} {v : Fin n → α → ℝ} {key : α → ℕ}
    {hkey : Function.Injective key} {pool : Finset α} (hcard : n ≤ pool.card) {z : α}
    (hpool : z ∈ pool) (hnot : z ∉ sdUnpicked v key hkey pool) :
    ∃ i : Fin n, sdPick v key hkey pool hcard i = z := by
  apply (mem_sdPicked_iff_exists_sdPick v key hkey pool hcard z).mp
  by_contra hnp
  exact hnot ((mem_sdUnpicked_iff v key hkey pool z).mpr ⟨hpool, hnp⟩)

lemma sdPick_ge_of_mem_avail {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) (hcard : n ≤ pool.card)
    (i : Fin n) {z : α} (hz : z ∈ pool \ sdPicked v key hkey pool i.val) :
    v i z ≤ v i (sdPick v key hkey pool hcard i) :=
  pickBest_ge (v i) key hkey (sdAvail_nonempty v key hkey pool hcard i) hz

lemma sdPick_ge_unpicked {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) (hcard : n ≤ pool.card)
    (i : Fin n) {z : α} (hz : z ∈ sdUnpicked v key hkey pool) :
    v i z ≤ v i (sdPick v key hkey pool hcard i) := by
  unfold sdUnpicked at hz
  apply sdPick_ge_of_mem_avail
  rw [Finset.mem_sdiff] at hz ⊢
  exact ⟨hz.1, fun h => hz.2 (sdPicked_mono v key hkey pool (Nat.le_of_lt i.isLt) h)⟩

/-- **Meta-Item Replacement Dominance Lemma (paper Lemma 5.1)**.
Replacing two distinct unpicked items `X, Y ∈ sdUnpicked pool` with a fresh meta-item
`P ∉ (pool.erase X).erase Y` preserves the strong prefix inclusion invariant and makes
every agent weakly better off under the same agent order and tie-breaking key. -/
theorem meta_item_dominance {n : ℕ} (v : Fin n → α → ℝ) (key : α → ℕ)
    (hkey : Function.Injective key) (pool : Finset α) (hcard : n + 1 ≤ pool.card)
    {X Y P : α}
    (hX : X ∈ sdUnpicked v key hkey pool)
    (hY : Y ∈ sdUnpicked v key hkey pool)
    (hXY : X ≠ Y)
    (hP : P ∉ (pool.erase X).erase Y) :
    let K := (pool.erase X).erase Y
    let pool' := insert P K
    ∃ hcard' : n ≤ pool'.card,
      (∀ k ≤ n, sdPicked v key hkey pool' k ∩ K ⊆ sdPicked v key hkey pool k) ∧
      (∀ i : Fin n,
        sdPick v key hkey pool (by omega) i ∈ pool' \ sdPicked v key hkey pool' i.val ∧
        v i (sdPick v key hkey pool (by omega) i) ≤ v i (sdPick v key hkey pool' hcard' i) ∧
        v i X ≤ v i (sdPick v key hkey pool' hcard' i) ∧
        v i Y ≤ v i (sdPick v key hkey pool' hcard' i)) := by
  intro K pool'
  have hXpool : X ∈ pool := (Finset.mem_sdiff.mp hX).1
  have hYpool : Y ∈ pool := (Finset.mem_sdiff.mp hY).1
  have hXnot : X ∉ sdPicked v key hkey pool n := (Finset.mem_sdiff.mp hX).2
  have hYnot : Y ∉ sdPicked v key hkey pool n := (Finset.mem_sdiff.mp hY).2
  have hYerase : Y ∈ pool.erase X := Finset.mem_erase.mpr ⟨hXY.symm, hYpool⟩
  have hKcard : K.card = pool.card - 2 := by
    simp only [K]
    rw [Finset.card_erase_of_mem hYerase, Finset.card_erase_of_mem hXpool]
    omega
  have hpool'_card : pool'.card = pool.card - 1 := by
    simp only [pool']
    rw [Finset.card_insert_of_notMem hP, hKcard]
    have hge2 : 2 ≤ pool.card := by
      have : ({X, Y} : Finset α) ⊆ pool := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hXpool
        · exact (Finset.mem_singleton.mp hz') ▸ hYpool
      have hc := Finset.card_le_card this
      rw [Finset.card_pair hXY] at hc
      exact hc
    omega
  have hcard' : n ≤ pool'.card := by omega
  have hcard_old : n ≤ pool.card := by omega
  have hS_in_K : ∀ i : Fin n, sdPick v key hkey pool hcard_old i ∈ K := by
    intro i
    have hmem_n := sdPick_mem_sdPicked v key hkey pool hcard_old i
    have hmem_p := sdPick_mem_pool v key hkey pool hcard_old i
    have hneX : sdPick v key hkey pool hcard_old i ≠ X := fun h => hXnot (h ▸ hmem_n)
    have hneY : sdPick v key hkey pool hcard_old i ≠ Y := fun h => hYnot (h ▸ hmem_n)
    exact Finset.mem_erase.mpr ⟨hneY, Finset.mem_erase.mpr ⟨hneX, hmem_p⟩⟩
  have hK_sub_pool : K ⊆ pool := fun z hz =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
  have hK_sub_pool' : K ⊆ pool' := Finset.subset_insert P K
  -- Part (a): Strong prefix inclusion invariant by induction on `k ≤ n`.
  have hprefix : ∀ k ≤ n, sdPicked v key hkey pool' k ∩ K ⊆ sdPicked v key hkey pool k := by
    intro k hk
    induction k with
    | zero => simp [sdPicked]
    | succ k ih =>
      have hklt : k < n := by omega
      have hIH : sdPicked v key hkey pool' k ∩ K ⊆ sdPicked v key hkey pool k := ih (by omega)
      let i : Fin n := ⟨k, hklt⟩
      let S := sdPick v key hkey pool hcard_old i
      let S' := sdPick v key hkey pool' hcard' i
      have hS_avail' : S ∈ pool' \ sdPicked v key hkey pool' k := by
        refine Finset.mem_sdiff.mpr ⟨hK_sub_pool' (hS_in_K i), fun hmem => ?_⟩
        exact sdPick_not_mem_prev v key hkey pool hcard_old i
          (hIH (Finset.mem_inter.mpr ⟨hmem, hS_in_K i⟩))
      rw [sdPicked_succ v key hkey pool' hcard' hklt,
          sdPicked_succ v key hkey pool hcard_old hklt]
      intro z hz
      rw [Finset.mem_inter] at hz
      rcases Finset.mem_insert.mp hz.1 with rfl | hz_prev
      · -- `z = S'` and `S' ∈ K`
        by_cases hS'_prev : S' ∈ sdPicked v key hkey pool k
        · exact Finset.mem_insert_of_mem hS'_prev
        · have hS'_avail : S' ∈ pool \ sdPicked v key hkey pool k :=
            Finset.mem_sdiff.mpr ⟨hK_sub_pool hz.2, hS'_prev⟩
          have heq : S = S' :=
            pickBest_eq_of_mem hkey
              (sdAvail_nonempty v key hkey pool hcard_old i)
              (sdAvail_nonempty v key hkey pool' hcard' i)
              hS_avail' hS'_avail
          change S' ∈ insert S (sdPicked v key hkey pool k)
          rw [← heq]
          exact Finset.mem_insert_self S _
      · exact Finset.mem_insert_of_mem (hIH (Finset.mem_inter.mpr ⟨hz_prev, hz.2⟩))
  -- Part (b): Availability and dominance for every agent `i`.
  refine ⟨hcard', hprefix, fun i => ?_⟩
  have hS_avail' : sdPick v key hkey pool hcard_old i ∈ pool' \ sdPicked v key hkey pool' i.val := by
    refine Finset.mem_sdiff.mpr ⟨hK_sub_pool' (hS_in_K i), fun hmem => ?_⟩
    exact sdPick_not_mem_prev v key hkey pool hcard_old i
      (hprefix i.val (Nat.le_of_lt i.isLt) (Finset.mem_inter.mpr ⟨hmem, hS_in_K i⟩))
  have hdom : v i (sdPick v key hkey pool hcard_old i) ≤ v i (sdPick v key hkey pool' hcard' i) :=
    sdPick_ge_of_mem_avail v key hkey pool' hcard' i hS_avail'
  have hXle : v i X ≤ v i (sdPick v key hkey pool' hcard' i) :=
    (sdPick_ge_unpicked v key hkey pool hcard_old i hX).trans hdom
  have hYle : v i Y ≤ v i (sdPick v key hkey pool' hcard' i) :=
    (sdPick_ge_unpicked v key hkey pool hcard_old i hY).trans hdom
  exact ⟨hS_avail', hdom, hXle, hYle⟩

end SerialDictatorship

section CanonicalKey

variable {V : Type*} [Fintype V]

/-- Canonical injective tie-breaking key on `Finset V` via `Fintype.equivFin`. -/
noncomputable def canonicalKey : Finset V → ℕ :=
  fun S => (Fintype.equivFin (Finset V) S).val

lemma canonicalKey_injective : Function.Injective (canonicalKey (V := V)) := by
  intro S T h
  apply (Fintype.equivFin (Finset V)).injective
  exact Fin.ext h

end CanonicalKey

section AttachmentAllocation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Generic serial-dictatorship attachment constructor and `EF1_outer` certifier.
Given a partition `pool` of `V` into pairwise disjoint connected pieces with `n ≤ pool.card`
and an injective assignment `att` mapping each unpicked item `Z ∈ Rem` to a picked singleton
`S (att Z) = {y}` whose union `insert y Z` is connected, merging each unpicked `Z` onto its
target agent produces a `ConnectedAllocation G n` that is `IsEF1Outer` whenever every
unattached picked bundle satisfies the outer-vertex baseline bound. -/
theorem sd_attach_allocation {G : SimpleGraph V} {n : ℕ}
    (prof : Fin n → MonotoneVal G) (key : Finset V → ℕ) (hkey : Function.Injective key)
    (pool : Finset (Finset V)) (hcard : n ≤ pool.card)
    (hpool_conn : ∀ X ∈ pool, IsConnected G X)
    (hpool_disj : Set.PairwiseDisjoint (pool : Set (Finset V)) id)
    (hpool_cover : pool.biUnion id = Finset.univ)
    (att : Finset V → Fin n)
    (hatt_inj : Set.InjOn att
      ((sdUnpicked (fun i => (prof i).val) key hkey pool : Finset (Finset V)) : Set (Finset V)))
    (hatt_conn : ∀ Z ∈ sdUnpicked (fun i => (prof i).val) key hkey pool,
      ∃ y : V, sdPick (fun i => (prof i).val) key hkey pool hcard (att Z) = {y} ∧
        IsConnected G (insert y Z))
    (hpicked_outer : ∀ j : Fin n,
      (∀ Z ∈ sdUnpicked (fun i => (prof i).val) key hkey pool, att Z ≠ j) →
      ∃ x, IsOuter G (sdPick (fun i => (prof i).val) key hkey pool hcard j) x ∧
        ∀ i : Fin n,
          (prof i).val ((sdPick (fun i => (prof i).val) key hkey pool hcard j).erase x) ≤
          (prof i).val (sdPick (fun i => (prof i).val) key hkey pool hcard i)) :
    ∃ A : ConnectedAllocation G n, IsEF1Outer prof A := by
  let v : Fin n → Finset V → ℝ := fun i => (prof i).val
  let S : Fin n → Finset V := sdPick v key hkey pool hcard
  let Rem : Finset (Finset V) := sdUnpicked v key hkey pool
  let extra : Fin n → Finset V := fun j => (Rem.filter (fun Z => att Z = j)).biUnion id
  let B : Fin n → Finset V := fun j => S j ∪ extra j
  have hS_pool : ∀ j, S j ∈ pool := sdPick_mem_pool v key hkey pool hcard
  have hS_inj : Function.Injective S := sdPick_injective v key hkey pool hcard
  have hRem_pool : ∀ Z ∈ Rem, Z ∈ pool := fun Z hZ => (Finset.mem_sdiff.mp hZ).1
  have hRem_ne_S : ∀ Z ∈ Rem, ∀ j : Fin n, Z ≠ S j := by
    intro Z hZ j heq
    have hnot : Z ∉ sdPicked v key hkey pool n := (Finset.mem_sdiff.mp hZ).2
    exact hnot (heq ▸ sdPick_mem_sdPicked v key hkey pool hcard j)
  have hextra_eq_of_mem : ∀ {Z : Finset V}, Z ∈ Rem → extra (att Z) = Z := by
    intro Z hZ
    have hfilt : Rem.filter (fun W => att W = att Z) = {Z} := by
      ext W
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hW, hEq⟩
        exact hatt_inj hW hZ hEq
      · rintro rfl
        exact ⟨hZ, rfl⟩
    simp [extra, hfilt]
  have hextra_empty : ∀ {j : Fin n}, (∀ Z ∈ Rem, att Z ≠ j) → extra j = ∅ := by
    intro j hj
    have hfilt : Rem.filter (fun W => att W = j) = ∅ := by
      ext W
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun hW => hj W hW
    simp [extra, hfilt]
  have hB_conn : ∀ j : Fin n, IsConnected G (B j) := by
    intro j
    by_cases hex : ∃ Z ∈ Rem, att Z = j
    · rcases hex with ⟨Z, hZ, rfl⟩
      obtain ⟨y, hyS, hyconn⟩ := hatt_conn Z hZ
      have hyS' : S (att Z) = {y} := hyS
      have hBeq : B (att Z) = insert y Z := by
        simp only [B, hextra_eq_of_mem hZ, hyS']
        ext w; simp
      rw [hBeq]
      exact hyconn
    · push Not at hex
      have hBeq : B j = S j := by simp [B, hextra_empty hex]
      rw [hBeq]
      exact hpool_conn (S j) (hS_pool j)
  have hB_disj : Pairwise fun i j => Disjoint (B i) (B j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hmem_piece : ∀ k : Fin n, x ∈ B k →
        x ∈ S k ∨ ∃ Z ∈ Rem, att Z = k ∧ x ∈ Z := by
      intro k hxk
      rcases Finset.mem_union.mp hxk with hSk | hEk
      · exact Or.inl hSk
      · rcases Finset.mem_biUnion.mp hEk with ⟨Z, hZf, hxZ⟩
        rcases Finset.mem_filter.mp hZf with ⟨hZ, hattZ⟩
        exact Or.inr ⟨Z, hZ, hattZ, hxZ⟩
    rcases hmem_piece i hxi with hSi | ⟨Zi, hZi, hatti, hxZi⟩ <;>
    rcases hmem_piece j hxj with hSj | ⟨Zj, hZj, hattj, hxZj⟩
    · exact Finset.disjoint_left.mp
        (hpool_disj (hS_pool i) (hS_pool j) (fun h => hij (hS_inj h))) hSi hSj
    · exact Finset.disjoint_left.mp
        (hpool_disj (hS_pool i) (hRem_pool Zj hZj) (hRem_ne_S Zj hZj i).symm) hSi hxZj
    · exact Finset.disjoint_left.mp
        (hpool_disj (hRem_pool Zi hZi) (hS_pool j) (hRem_ne_S Zi hZi j)) hxZi hSj
    · have hneZ : Zi ≠ Zj := fun h => hij (hatti.symm.trans (h ▸ hattj))
      exact Finset.disjoint_left.mp
        (hpool_disj (hRem_pool Zi hZi) (hRem_pool Zj hZj) hneZ) hxZi hxZj
  have hB_cover : Finset.univ.biUnion B = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have hxU : x ∈ pool.biUnion id := by rw [hpool_cover]; exact Finset.mem_univ x
    rcases Finset.mem_biUnion.mp hxU with ⟨X, hXpool, hxX⟩
    by_cases hXp : X ∈ sdPicked v key hkey pool n
    · obtain ⟨j, hj⟩ := (mem_sdPicked_iff_exists_sdPick v key hkey pool hcard X).mp hXp
      have hj' : S j = X := hj
      exact ⟨j, Finset.mem_union_left _ (hj'.symm ▸ hxX)⟩
    · have hXrem : X ∈ Rem := Finset.mem_sdiff.mpr ⟨hXpool, hXp⟩
      refine ⟨att X, Finset.mem_union_right _ ?_⟩
      rw [hextra_eq_of_mem hXrem]
      exact hxX
  let A : ConnectedAllocation G n :=
    { bundle := B
      connected := hB_conn
      disjoint := hB_disj
      cover := hB_cover }
  refine ⟨A, ?_⟩
  apply isEF1Outer_of_baseline prof A S (fun i => hpool_conn (S i) (hS_pool i))
    (fun i => Finset.subset_union_left)
  intro j
  right
  by_cases hex : ∃ Z ∈ Rem, att Z = j
  · rcases hex with ⟨Z, hZ, rfl⟩
    obtain ⟨y, hyS, _⟩ := hatt_conn Z hZ
    have hyS' : S (att Z) = {y} := hyS
    have hBeq : B (att Z) = insert y Z := by
      simp only [B, hextra_eq_of_mem hZ, hyS']
      ext w; simp
    have hy_not_Z : y ∉ Z := by
      have hdisj : Disjoint (S (att Z)) Z :=
        hpool_disj (hS_pool (att Z)) (hRem_pool Z hZ) (hRem_ne_S Z hZ (att Z)).symm
      rw [hyS'] at hdisj
      exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self y)
    have herase : (B (att Z)).erase y = Z := by
      rw [hBeq, Finset.erase_insert hy_not_Z]
    refine ⟨y, ⟨by change y ∈ B (att Z); rw [hBeq]; exact Finset.mem_insert_self y Z, ?_⟩, fun i => ?_⟩
    · change IsConnected G ((B (att Z)).erase y)
      rw [herase]
      exact hpool_conn Z (hRem_pool Z hZ)
    · change (prof i).val ((B (att Z)).erase y) ≤ (prof i).val (S i)
      rw [herase]
      exact sdPick_ge_unpicked v key hkey pool hcard i hZ
  · push Not at hex
    have hBeq : B j = S j := by simp [B, hextra_empty hex]
    simpa only [A, hBeq] using hpicked_outer j hex

end AttachmentAllocation

-- Seal serial dictatorship operators so downstream `isDefEq`/`whnf` never unfolds `sdPicked`
-- recursively on concrete numerals (such as `n = 5, 6, 7`).
attribute [irreducible] sdPicked sdUnpicked sdPick

end ChenZwickerEF1
