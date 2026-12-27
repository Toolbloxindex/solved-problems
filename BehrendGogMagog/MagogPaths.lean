module

public import BehrendGogMagog.Basic
public import BehrendGogMagog.PolynomialCore
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Magog Lattice Paths, Reflection Principle, and Lindstrom-Gessel-Viennot Lemma

This file formalizes the lattice-path bijection and determinant identity on the Magog side
(Section 2.2 of `paper.tex`):
1. `StepPath dx dy`, prefix step counts `easts`/`norths`, `HeightSeq dx dy`, column-interval
   characterization `[colLo, colHi]`, and the reflection principle (`card_goodPath`).
2. Single-variable power series generating function for `GoodPath` counts matching the entries
   of `matrixDf k f` (`coeff_singleDf_eq_card_goodPath`).
3. Lindstrom-Gessel-Viennot lemma (`lgv_goodPaths`) via a sign-reversing tail-swapping
   involution at the lexicographically smallest collision triple plus source-ordering
   uniqueness (`π = 1`).
4. Exact bijection `filledMagogEquivNonIntersecting` between `FilledMagogTrapezoid n k l`
   and vertex-disjoint good path tuples from shifted sources `S_i = (i + 1 + f_i, 1 - i)`
   to strictly descending endpoints on `u = n`, yielding `card_magogPentagon_eq_sum_det`.
-/

open scoped BigOperators
open MvPolynomial

namespace BehrendGogMagog

/-! ## Part 1: Step Paths, Prefix Coordinates, and Height Sequences -/

/-- A north-east lattice path with `dx` East steps (`false`) and `dy` North steps (`true`). -/
abbrev StepPath (dx dy : ℕ) :=
  { s : Fin (dx + dy) → Bool // (Finset.univ.filter (fun t : Fin (dx + dy) => s t = false)).card = dx }

/-- Number of East steps (`false`) strictly before index `r`. -/
def easts {N : ℕ} (s : Fin N → Bool) (r : ℕ) : ℕ :=
  (Finset.univ.filter (fun t : Fin N => t.val < r ∧ s t = false)).card

/-- Number of North steps (`true`) strictly before index `r`. -/
def norths {N : ℕ} (s : Fin N → Bool) (r : ℕ) : ℕ :=
  (Finset.univ.filter (fun t : Fin N => t.val < r ∧ s t = true)).card

lemma easts_zero {N : ℕ} (s : Fin N → Bool) : easts s 0 = 0 := by
  simp [easts]

lemma norths_zero {N : ℕ} (s : Fin N → Bool) : norths s 0 = 0 := by
  simp [norths]

lemma easts_add_norths {N : ℕ} (s : Fin N → Bool) {r : ℕ} (hr : r ≤ N) :
    easts s r + norths s r = r := by
  unfold easts norths
  have hdisj : Disjoint
      (Finset.univ.filter (fun t : Fin N => t.val < r ∧ s t = false))
      (Finset.univ.filter (fun t : Fin N => t.val < r ∧ s t = true)) := by
    rw [Finset.disjoint_filter]
    intro t _ h1 h2; rw [h1.2] at h2; cases h2.2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion :
      (Finset.univ.filter (fun t : Fin N => t.val < r ∧ s t = false)) ∪
      (Finset.univ.filter (fun t : Fin N => t.val < r ∧ s t = true)) =
      Finset.univ.filter (fun t : Fin N => t.val < r) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases s t <;> simp
  rw [hunion]
  have hcard : (Finset.univ.filter (fun t : Fin N => t.val < r)).card =
      (Finset.univ : Finset (Fin r)).card := by
    refine Finset.card_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
    · intro b _; exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩
  rw [hcard, Finset.card_univ, Fintype.card_fin]

lemma easts_full {dx dy : ℕ} (s : StepPath dx dy) : easts s.1 (dx + dy) = dx := by
  unfold easts
  have heq : Finset.univ.filter (fun t : Fin (dx + dy) => t.val < dx + dy ∧ s.1 t = false) =
      Finset.univ.filter (fun t : Fin (dx + dy) => s.1 t = false) := by
    ext t; simp
  rw [heq, s.2]

lemma norths_full {dx dy : ℕ} (s : StepPath dx dy) : norths s.1 (dx + dy) = dy := by
  have hsum := easts_add_norths s.1 (le_refl (dx + dy))
  rw [easts_full s] at hsum; omega

lemma easts_succ {N : ℕ} (s : Fin N → Bool) {r : ℕ} (hr : r < N) :
    easts s (r + 1) = easts s r + if s ⟨r, hr⟩ = false then 1 else 0 := by
  unfold easts
  by_cases h : s ⟨r, hr⟩ = false
  · simp only [h, ↓reduceIte]
    have hins : Finset.univ.filter (fun t : Fin N => t.val < r + 1 ∧ s t = false) =
        insert ⟨r, hr⟩ (Finset.univ.filter (fun t : Fin N => t.val < r ∧ s t = false)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨hlt, hsf⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact Or.inr ⟨hlt', hsf⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hlt', hsf⟩)
        · exact ⟨Nat.lt_succ_self r, h⟩
        · exact ⟨Nat.lt_succ_of_lt hlt', hsf⟩
    have hnot : (⟨r, hr⟩ : Fin N) ∉ Finset.univ.filter (fun t : Fin N => t.val < r ∧ s t = false) := by
      simp
    rw [hins, Finset.card_insert_of_notMem hnot]
  · rw [ite_eq_right h, add_zero]
    congr 1; ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hlt, hsf⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · exact ⟨hlt', hsf⟩
      · exfalso; apply h; have : t = ⟨r, hr⟩ := Fin.ext heq; rwa [← this]
    · intro ⟨hlt', hsf⟩; exact ⟨Nat.lt_succ_of_lt hlt', hsf⟩

lemma norths_succ {N : ℕ} (s : Fin N → Bool) {r : ℕ} (hr : r < N) :
    norths s (r + 1) = norths s r + if s ⟨r, hr⟩ = true then 1 else 0 := by
  have h1 := easts_add_norths s (le_of_lt hr)
  have h2 := easts_add_norths s (Nat.succ_le_of_lt hr)
  rw [Nat.succ_eq_add_one] at h2
  have h3 := easts_succ s hr
  cases hs : s ⟨r, hr⟩ <;> simp [hs] at h3 ⊢ <;> omega

lemma easts_mono {N : ℕ} (s : Fin N → Bool) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    easts s r₁ ≤ easts s r₂ := by
  refine Finset.card_le_card fun t ht => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ⟨lt_of_lt_of_le ht.1 h, ht.2⟩

lemma norths_mono {N : ℕ} (s : Fin N → Bool) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    norths s r₁ ≤ norths s r₂ := by
  refine Finset.card_le_card fun t ht => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ⟨lt_of_lt_of_le ht.1 h, ht.2⟩

lemma easts_le_full {dx dy : ℕ} (s : StepPath dx dy) {r : ℕ} (hr : r ≤ dx + dy) :
    easts s.1 r ≤ dx :=
  le_trans (easts_mono s.1 hr) (le_of_eq (easts_full s))

lemma norths_le_full {dx dy : ℕ} (s : StepPath dx dy) {r : ℕ} (hr : r ≤ dx + dy) :
    norths s.1 r ≤ dy :=
  le_trans (norths_mono s.1 hr) (le_of_eq (norths_full s))

/-- Counting `StepPath dx dy`: cardinality equals `Nat.choose (dx + dy) dx`. -/
lemma card_stepPath (dx dy : ℕ) : Fintype.card (StepPath dx dy) = Nat.choose (dx + dy) dx := by
  have h1 : Fintype.card (StepPath dx dy) =
      ((Finset.univ : Finset (Fin (dx + dy))).powersetCard dx).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun s =>
          ⟨Finset.univ.filter (fun t => s.1 t = false),
           Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
        invFun := fun A =>
          ⟨fun t => decide (t ∉ A.1), by
            have hfilt : Finset.univ.filter (fun t : Fin (dx + dy) => decide (t ∉ A.1) = false) = A.1 := by
              ext t; simp
            rw [hfilt]; exact (Finset.mem_powersetCard.mp A.2).2⟩
        left_inv := fun s => by
          apply Subtype.ext; ext t
          cases hs : s.1 t <;> simp [hs]
        right_inv := fun A => by
          apply Subtype.ext; ext t; simp }
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Flipping the prefix `< r₀` swaps `easts` and `norths` on `[0, r₀]`. -/
lemma easts_flip_prefix_le {N : ℕ} (s : Fin N → Bool) (r₀ r : ℕ) (hr : r ≤ r₀) :
    easts (fun t : Fin N => if t.val < r₀ then !s t else s t) r = norths s r := by
  unfold easts norths
  congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ⟨hlt, hst⟩
    have hlt0 : t.val < r₀ := lt_of_lt_of_le hlt hr
    cases hs : s t <;> simp [hlt0, hs] at hst ⊢
    exact hlt
  · intro ⟨hlt, hst⟩
    have hlt0 : t.val < r₀ := lt_of_lt_of_le hlt hr
    simp [hlt, hlt0, hst]

lemma norths_flip_prefix_le {N : ℕ} (s : Fin N → Bool) (r₀ r : ℕ) (hr : r ≤ r₀) :
    norths (fun t : Fin N => if t.val < r₀ then !s t else s t) r = easts s r := by
  unfold easts norths
  congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ⟨hlt, hst⟩
    have hlt0 : t.val < r₀ := lt_of_lt_of_le hlt hr
    cases hs : s t <;> simp [hlt0, hs] at hst ⊢
    exact hlt
  · intro ⟨hlt, hst⟩
    have hlt0 : t.val < r₀ := lt_of_lt_of_le hlt hr
    simp [hlt, hlt0, hst]

lemma easts_flip_prefix_ge {N : ℕ} (s : Fin N → Bool) (r₀ r : ℕ) (hr : r₀ ≤ r) :
    easts (fun t : Fin N => if t.val < r₀ then !s t else s t) r + easts s r₀ =
      norths s r₀ + easts s r := by
  let s' : Fin N → Bool := fun t => if t.val < r₀ then !s t else s t
  have hsplit : ∀ f : Fin N → Bool,
      easts f r = easts f r₀ + (Finset.univ.filter (fun t : Fin N => r₀ ≤ t.val ∧ t.val < r ∧ f t = false)).card := by
    intro f
    unfold easts
    have hdisj : Disjoint
        (Finset.univ.filter (fun t : Fin N => t.val < r₀ ∧ f t = false))
        (Finset.univ.filter (fun t : Fin N => r₀ ≤ t.val ∧ t.val < r ∧ f t = false)) := by
      rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro ⟨hlt, hf⟩
      by_cases h0 : t.val < r₀
      · exact Or.inl ⟨h0, hf⟩
      · exact Or.inr ⟨not_lt.mp h0, hlt, hf⟩
    · rintro (⟨h0, hf⟩ | ⟨_, hlt, hf⟩)
      · exact ⟨lt_of_lt_of_le h0 hr, hf⟩
      · exact ⟨hlt, hf⟩
  have htail :
      Finset.univ.filter (fun t : Fin N => r₀ ≤ t.val ∧ t.val < r ∧ s' t = false) =
      Finset.univ.filter (fun t : Fin N => r₀ ≤ t.val ∧ t.val < r ∧ s t = false) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s']
    constructor <;> intro ⟨hge, hlt, hf⟩
    · have hnot : ¬ (t.val < r₀) := by omega
      simp only [hnot, ↓reduceIte] at hf; exact ⟨hge, hlt, hf⟩
    · have hnot : ¬ (t.val < r₀) := by omega
      simp only [hnot, ↓reduceIte]; exact ⟨hge, hlt, hf⟩
  have h1 := hsplit s'
  have h2 := hsplit s
  have h3 := easts_flip_prefix_le s r₀ r₀ le_rfl
  change easts s' r + easts s r₀ = norths s r₀ + easts s r
  rw [h1, h2, htail, h3]; omega

/-- Vertex visited by a step path starting at `(u₀, v₀)` after `r` steps. -/
def pathVertex (u₀ v₀ : ℤ) {dx dy : ℕ} (s : StepPath dx dy) (r : Fin (dx + dy + 1)) : ℤ × ℤ :=
  (u₀ + (easts s.1 r.val : ℤ), v₀ + (norths s.1 r.val : ℤ))

/-- Predicate that a step path starting at `(u₀, v₀)` stays weakly below `v = u`. -/
def IsGoodPath (u₀ v₀ : ℤ) {dx dy : ℕ} (s : StepPath dx dy) : Prop :=
  ∀ r : Fin (dx + dy + 1), v₀ + (norths s.1 r.val : ℤ) ≤ u₀ + (easts s.1 r.val : ℤ)

instance (u₀ v₀ : ℤ) (dx dy : ℕ) : DecidablePred (IsGoodPath u₀ v₀ (dx := dx) (dy := dy)) :=
  fun _ => inferInstanceAs (Decidable (∀ _ : Fin (dx + dy + 1), _))

/-- Good north-east lattice paths from `(u₀, v₀)` to `(u₁, v₁)` staying weakly below `v = u`. -/
abbrev GoodPath (u₀ v₀ u₁ v₁ : ℤ) :=
  { s : StepPath (u₁ - u₀).toNat (v₁ - v₀).toNat // u₀ ≤ u₁ ∧ v₀ ≤ v₁ ∧ IsGoodPath u₀ v₀ s }

lemma pathVertex_zero (u₀ v₀ : ℤ) {dx dy : ℕ} (s : StepPath dx dy) :
    pathVertex u₀ v₀ s 0 = (u₀, v₀) := by
  simp [pathVertex, easts_zero, norths_zero]

lemma pathVertex_last {u₀ v₀ u₁ v₁ : ℤ} (P : GoodPath u₀ v₀ u₁ v₁) :
    pathVertex u₀ v₀ P.1 (Fin.last _) = (u₁, v₁) := by
  have hu : u₀ ≤ u₁ := P.2.1
  have hv : v₀ ≤ v₁ := P.2.2.1
  simp only [pathVertex, Fin.val_last, easts_full, norths_full]
  ext <;> dsimp only <;> omega

/-- **Reflection Principle (`card_goodPath`)**: for `v₀ ≤ u₀`, `u₀ ≤ u₁`, `v₁ ≤ u₁`,
the number of good north-east paths from `(u₀, v₀)` to `(u₁, v₁)` equals
`choose(dx + dy, dx) - choose(dx' + dy', dx')` (with the subtracted term `0` if `v₁ < u₀ + 1`). -/
theorem card_goodPath (u₀ v₀ u₁ v₁ : ℤ) (h0 : v₀ ≤ u₀) (hu : u₀ ≤ u₁) (h1 : v₁ ≤ u₁) :
    (Fintype.card (GoodPath u₀ v₀ u₁ v₁) : ℚ) =
      (if v₀ ≤ v₁ then ((Nat.choose ((u₁ - u₀).toNat + (v₁ - v₀).toNat) (u₁ - u₀).toNat : ℕ) : ℚ) else 0) -
      (if u₀ + 1 ≤ v₁ then
        ((Nat.choose ((u₁ - (v₀ - 1)).toNat + (v₁ - (u₀ + 1)).toNat) (u₁ - (v₀ - 1)).toNat : ℕ) : ℚ)
       else 0) := by
  by_cases hv : v₀ ≤ v₁
  · simp only [hv, ↓reduceIte]
    set dx : ℕ := (u₁ - u₀).toNat
    set dy : ℕ := (v₁ - v₀).toNat
    have hdx_z : (dx : ℤ) = u₁ - u₀ := Int.toNat_of_nonneg (by omega)
    have hdy_z : (dy : ℤ) = v₁ - v₀ := Int.toNat_of_nonneg (by omega)
    by_cases hhit : u₀ + 1 ≤ v₁
    · simp only [hhit, ↓reduceIte]
      set dx' : ℕ := (u₁ - (v₀ - 1)).toNat
      set dy' : ℕ := (v₁ - (u₀ + 1)).toNat
      have hdx'_z : (dx' : ℤ) = u₁ - (v₀ - 1) := Int.toNat_of_nonneg (by omega)
      have hdy'_z : (dy' : ℤ) = v₁ - (u₀ + 1) := Int.toNat_of_nonneg (by omega)
      have hN : dx' + dy' = dx + dy := by omega
      -- Split `StepPath dx dy` into `GoodPath` and `BadPath`
      let BadPath := { s : StepPath dx dy // ¬ IsGoodPath u₀ v₀ s }
      have hgood_eq : Fintype.card (GoodPath u₀ v₀ u₁ v₁) =
          Fintype.card { s : StepPath dx dy // IsGoodPath u₀ v₀ s } :=
        Fintype.card_congr
          { toFun := fun P => ⟨P.1, P.2.2.2⟩
            invFun := fun P => ⟨P.1, hu, hv, P.2⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext rfl }
      have hsplit : Fintype.card { s : StepPath dx dy // IsGoodPath u₀ v₀ s } +
          Fintype.card BadPath = Fintype.card (StepPath dx dy) := by
        have h1 := Fintype.card_subtype_compl (IsGoodPath u₀ v₀ (dx := dx) (dy := dy))
        have h2 := Fintype.card_subtype_le (IsGoodPath u₀ v₀ (dx := dx) (dy := dy))
        dsimp only [BadPath]; omega
      -- Reflection bijection `BadPath ≃ StepPath dx' dy'`
      have hbad_eq : Fintype.card BadPath = Fintype.card (StepPath dx' dy') := by
        -- Transport `StepPath dx' dy'` to length `dx + dy` via `hN`
        let RefPath := { s : Fin (dx + dy) → Bool //
          (Finset.univ.filter (fun t : Fin (dx + dy) => s t = false)).card = dx' }
        have href_card : Fintype.card RefPath = Fintype.card (StepPath dx' dy') := by
          refine Fintype.card_congr
            { toFun := fun s =>
                ⟨fun t => s.1 ⟨t.val, by omega⟩, Eq.trans (by
                  refine Finset.card_bij (fun t _ => ⟨t.val, by omega⟩) ?_ ?_ ?_
                  · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht
                  · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
                  · intro b hb
                    refine ⟨⟨b.val, by omega⟩, ?_, Fin.ext rfl⟩
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb) s.2⟩
              invFun := fun s =>
                ⟨fun t => s.1 ⟨t.val, by omega⟩, Eq.trans (by
                  refine Finset.card_bij (fun t _ => ⟨t.val, by omega⟩) ?_ ?_ ?_
                  · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht
                  · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
                  · intro b hb
                    refine ⟨⟨b.val, by omega⟩, ?_, Fin.ext rfl⟩
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb) s.2⟩
              left_inv := fun _ => Subtype.ext (funext fun _ => rfl)
              right_inv := fun _ => Subtype.ext (funext fun _ => rfl) }
        rw [← href_card]
        -- Helper: first hit of `v > u` for `BadPath`
        let badHits (s : Fin (dx + dy) → Bool) : Finset (Fin (dx + dy + 1)) :=
          Finset.univ.filter (fun r => u₀ + (easts s r.val : ℤ) < v₀ + (norths s r.val : ℤ))
        have hbad_ne : ∀ s : BadPath, (badHits s.1.1).Nonempty := fun s => by
          have hnot := s.2
          unfold IsGoodPath at hnot
          push Not at hnot
          rcases hnot with ⟨r, hr⟩
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
        have hbad_min_eq : ∀ s : BadPath,
            let r₀ := (badHits s.1.1).min' (hbad_ne s)
            v₀ + (norths s.1.1 r₀.val : ℤ) = u₀ + (easts s.1.1 r₀.val : ℤ) + 1 := by
          intro s r₀
          have hmem := Finset.min'_mem (badHits s.1.1) (hbad_ne s)
          have hgt : u₀ + (easts s.1.1 r₀.val : ℤ) < v₀ + (norths s.1.1 r₀.val : ℤ) :=
            (Finset.mem_filter.mp hmem).2
          have hr0_pos : 0 < r₀.val := by
            by_contra hzero
            have hz : r₀.val = 0 := by omega
            rw [hz, easts_zero, norths_zero] at hgt; omega
          let r_prev : Fin (dx + dy + 1) := ⟨r₀.val - 1, by omega⟩
          have hprev_not : r_prev ∉ badHits s.1.1 := by
            intro hm
            have hle := Finset.min'_le (badHits s.1.1) r_prev hm
            have : r₀.val ≤ r_prev.val := hle
            dsimp only [r_prev] at this; omega
          have hprev_le : v₀ + (norths s.1.1 r_prev.val : ℤ) ≤ u₀ + (easts s.1.1 r_prev.val : ℤ) := by
            simp only [badHits, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hprev_not
            exact hprev_not
          have hr0_succ : r₀.val = r_prev.val + 1 := by dsimp only [r_prev]; omega
          have he := easts_succ s.1.1 (r := r_prev.val) (by dsimp only [r_prev]; omega)
          have hn := norths_succ s.1.1 (r := r_prev.val) (by dsimp only [r_prev]; omega)
          rw [← hr0_succ] at he hn
          cases hs : s.1.1 ⟨r_prev.val, by dsimp only [r_prev]; omega⟩ <;>
            simp [hs] at he hn <;> omega
        -- Helper: first hit of `v' ≤ u' + 1` for `RefPath` (starting from `(v₀ - 1, u₀ + 1)`)
        let refHits (s' : Fin (dx + dy) → Bool) : Finset (Fin (dx + dy + 1)) :=
          Finset.univ.filter (fun r => (u₀ + 1) + (norths s' r.val : ℤ) ≤ (v₀ - 1) + (easts s' r.val : ℤ) + 1)
        have href_ne : ∀ s' : RefPath, (refHits s'.1).Nonempty := fun s' => by
          refine ⟨Fin.last (dx + dy), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have he_full : easts s'.1 (dx + dy) = dx' := by
            unfold easts
            have heq : Finset.univ.filter (fun t : Fin (dx + dy) => t.val < dx + dy ∧ s'.1 t = false) =
                Finset.univ.filter (fun t : Fin (dx + dy) => s'.1 t = false) := by
              ext t; simp
            rw [heq, s'.2]
          have hn_full : norths s'.1 (dx + dy) = dy' := by
            have := easts_add_norths s'.1 (le_refl (dx + dy)); omega
          simp only [Fin.val_last, he_full, hn_full]; omega
        have href_min_eq : ∀ s' : RefPath,
            let r₀ := (refHits s'.1).min' (href_ne s')
            (u₀ + 1) + (norths s'.1 r₀.val : ℤ) = (v₀ - 1) + (easts s'.1 r₀.val : ℤ) + 1 := by
          intro s' r₀
          have hmem := Finset.min'_mem (refHits s'.1) (href_ne s')
          have hle : (u₀ + 1) + (norths s'.1 r₀.val : ℤ) ≤ (v₀ - 1) + (easts s'.1 r₀.val : ℤ) + 1 :=
            (Finset.mem_filter.mp hmem).2
          have hr0_pos : 0 < r₀.val := by
            by_contra hzero
            have hz : r₀.val = 0 := by omega
            rw [hz, easts_zero, norths_zero] at hle; omega
          let r_prev : Fin (dx + dy + 1) := ⟨r₀.val - 1, by omega⟩
          have hprev_not : r_prev ∉ refHits s'.1 := by
            intro hm
            have hle' := Finset.min'_le (refHits s'.1) r_prev hm
            have : r₀.val ≤ r_prev.val := hle'
            dsimp only [r_prev] at this; omega
          have hprev_gt : (v₀ - 1) + (easts s'.1 r_prev.val : ℤ) + 1 < (u₀ + 1) + (norths s'.1 r_prev.val : ℤ) := by
            simp only [refHits, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hprev_not
            exact hprev_not
          have hr0_succ : r₀.val = r_prev.val + 1 := by dsimp only [r_prev]; omega
          have he := easts_succ s'.1 (r := r_prev.val) (by dsimp only [r_prev]; omega)
          have hn := norths_succ s'.1 (r := r_prev.val) (by dsimp only [r_prev]; omega)
          rw [← hr0_succ] at he hn
          cases hs : s'.1 ⟨r_prev.val, by dsimp only [r_prev]; omega⟩ <;>
            simp [hs] at he hn <;> omega
        -- Explicit reflection equivalence `BadPath ≃ RefPath`
        refine Fintype.card_congr
          { toFun := fun s =>
              let r₀ := (badHits s.1.1).min' (hbad_ne s)
              ⟨fun t => if t.val < r₀.val then !s.1.1 t else s.1.1 t, by
                have hge := easts_flip_prefix_ge s.1.1 r₀.val (dx + dy) (Nat.le_of_lt_succ r₀.isLt)
                have hmin : v₀ + (norths s.1.1 r₀.val : ℤ) = u₀ + (easts s.1.1 r₀.val : ℤ) + 1 := hbad_min_eq s
                have he_full := easts_full s.1
                have heq : (Finset.univ.filter (fun t : Fin (dx + dy) =>
                    (if t.val < r₀.val then !s.1.1 t else s.1.1 t) = false)).card =
                    easts (fun t : Fin (dx + dy) => if t.val < r₀.val then !s.1.1 t else s.1.1 t) (dx + dy) := by
                  unfold easts; congr 1; ext t; simp
                rw [heq]; omega⟩
            invFun := fun s' =>
              let r₀ := (refHits s'.1).min' (href_ne s')
              ⟨⟨fun t => if t.val < r₀.val then !s'.1 t else s'.1 t, by
                have hge := easts_flip_prefix_ge s'.1 r₀.val (dx + dy) (Nat.le_of_lt_succ r₀.isLt)
                have hmin : (u₀ + 1) + (norths s'.1 r₀.val : ℤ) = (v₀ - 1) + (easts s'.1 r₀.val : ℤ) + 1 := href_min_eq s'
                have he_full : easts s'.1 (dx + dy) = dx' := by
                  unfold easts
                  have heq : Finset.univ.filter (fun t : Fin (dx + dy) => t.val < dx + dy ∧ s'.1 t = false) =
                      Finset.univ.filter (fun t : Fin (dx + dy) => s'.1 t = false) := by
                    ext t; simp
                  rw [heq, s'.2]
                have heq : (Finset.univ.filter (fun t : Fin (dx + dy) =>
                    (if t.val < r₀.val then !s'.1 t else s'.1 t) = false)).card =
                    easts (fun t : Fin (dx + dy) => if t.val < r₀.val then !s'.1 t else s'.1 t) (dx + dy) := by
                  unfold easts; congr 1; ext t; simp
                rw [heq]; omega⟩, by
                intro hgood
                have h1 := hgood r₀
                have hmin : (u₀ + 1) + (norths s'.1 r₀.val : ℤ) = (v₀ - 1) + (easts s'.1 r₀.val : ℤ) + 1 := href_min_eq s'
                rw [easts_flip_prefix_le s'.1 r₀.val r₀.val le_rfl,
                    norths_flip_prefix_le s'.1 r₀.val r₀.val le_rfl] at h1
                omega⟩
            left_inv := fun s => by
              apply Subtype.ext; apply Subtype.ext; ext t
              set r₀ := (badHits s.1.1).min' (hbad_ne s)
              let s' : RefPath :=
                ⟨fun u => if u.val < r₀.val then !s.1.1 u else s.1.1 u, by
                  have hge := easts_flip_prefix_ge s.1.1 r₀.val (dx + dy) (Nat.le_of_lt_succ r₀.isLt)
                  have hmin : v₀ + (norths s.1.1 r₀.val : ℤ) = u₀ + (easts s.1.1 r₀.val : ℤ) + 1 := hbad_min_eq s
                  have he_full := easts_full s.1
                  have heq : (Finset.univ.filter (fun u : Fin (dx + dy) =>
                      (if u.val < r₀.val then !s.1.1 u else s.1.1 u) = false)).card =
                      easts (fun u : Fin (dx + dy) => if u.val < r₀.val then !s.1.1 u else s.1.1 u) (dx + dy) := by
                    unfold easts; congr 1; ext u; simp
                  rw [heq]; omega⟩
              have hr_eq : (refHits s'.1).min' (href_ne s') = r₀ := by
                apply le_antisymm
                · apply Finset.min'_le
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  have hmin : v₀ + (norths s.1.1 r₀.val : ℤ) = u₀ + (easts s.1.1 r₀.val : ℤ) + 1 := hbad_min_eq s
                  change (u₀ + 1) + (norths (fun u => if u.val < r₀.val then !s.1.1 u else s.1.1 u) r₀.val : ℤ) ≤
                    (v₀ - 1) + (easts (fun u => if u.val < r₀.val then !s.1.1 u else s.1.1 u) r₀.val : ℤ) + 1
                  rw [easts_flip_prefix_le s.1.1 r₀.val r₀.val le_rfl,
                      norths_flip_prefix_le s.1.1 r₀.val r₀.val le_rfl]
                  omega
                · by_contra hlt
                  have hlt' : (refHits s'.1).min' (href_ne s') < r₀ := not_le.mp hlt
                  let r₁ := (refHits s'.1).min' (href_ne s')
                  have hm1 := (Finset.mem_filter.mp (Finset.min'_mem (refHits s'.1) (href_ne s'))).2
                  have h1_not : r₁ ∉ badHits s.1.1 := fun hm =>
                    not_le.mpr hlt' (Finset.min'_le (badHits s.1.1) r₁ hm)
                  have h1_le : v₀ + (norths s.1.1 r₁.val : ℤ) ≤ u₀ + (easts s.1.1 r₁.val : ℤ) := by
                    simp only [badHits, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h1_not
                    exact h1_not
                  change (u₀ + 1) + (norths (fun u => if u.val < r₀.val then !s.1.1 u else s.1.1 u) r₁.val : ℤ) ≤
                    (v₀ - 1) + (easts (fun u => if u.val < r₀.val then !s.1.1 u else s.1.1 u) r₁.val : ℤ) + 1 at hm1
                  rw [easts_flip_prefix_le s.1.1 r₀.val r₁.val (le_of_lt hlt'),
                      norths_flip_prefix_le s.1.1 r₀.val r₁.val (le_of_lt hlt')] at hm1
                  omega
              change (if t.val < ((refHits s'.1).min' (href_ne s')).val then !s'.1 t else s'.1 t) = s.1.1 t
              rw [hr_eq]
              dsimp only [s']
              split_ifs <;> simp
            right_inv := fun s' => by
              apply Subtype.ext; ext t
              set r₀ := (refHits s'.1).min' (href_ne s')
              let s : BadPath :=
                ⟨⟨fun u => if u.val < r₀.val then !s'.1 u else s'.1 u, by
                  have hge := easts_flip_prefix_ge s'.1 r₀.val (dx + dy) (Nat.le_of_lt_succ r₀.isLt)
                  have hmin : (u₀ + 1) + (norths s'.1 r₀.val : ℤ) = (v₀ - 1) + (easts s'.1 r₀.val : ℤ) + 1 := href_min_eq s'
                  have he_full : easts s'.1 (dx + dy) = dx' := by
                    unfold easts
                    have heq : Finset.univ.filter (fun u : Fin (dx + dy) => u.val < dx + dy ∧ s'.1 u = false) =
                        Finset.univ.filter (fun u : Fin (dx + dy) => s'.1 u = false) := by
                      ext u; simp
                    rw [heq, s'.2]
                  have heq : (Finset.univ.filter (fun u : Fin (dx + dy) =>
                      (if u.val < r₀.val then !s'.1 u else s'.1 u) = false)).card =
                      easts (fun u : Fin (dx + dy) => if u.val < r₀.val then !s'.1 u else s'.1 u) (dx + dy) := by
                    unfold easts; congr 1; ext u; simp
                  rw [heq]; omega⟩, by
                  intro hgood
                  have h1 := hgood r₀
                  have hmin : (u₀ + 1) + (norths s'.1 r₀.val : ℤ) = (v₀ - 1) + (easts s'.1 r₀.val : ℤ) + 1 := href_min_eq s'
                  rw [easts_flip_prefix_le s'.1 r₀.val r₀.val le_rfl,
                      norths_flip_prefix_le s'.1 r₀.val r₀.val le_rfl] at h1
                  omega⟩
              have hr_eq : (badHits s.1.1).min' (hbad_ne s) = r₀ := by
                apply le_antisymm
                · apply Finset.min'_le
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  have hmin : (u₀ + 1) + (norths s'.1 r₀.val : ℤ) = (v₀ - 1) + (easts s'.1 r₀.val : ℤ) + 1 := href_min_eq s'
                  change u₀ + (easts (fun u => if u.val < r₀.val then !s'.1 u else s'.1 u) r₀.val : ℤ) <
                    v₀ + (norths (fun u => if u.val < r₀.val then !s'.1 u else s'.1 u) r₀.val : ℤ)
                  rw [easts_flip_prefix_le s'.1 r₀.val r₀.val le_rfl,
                      norths_flip_prefix_le s'.1 r₀.val r₀.val le_rfl]
                  omega
                · by_contra hlt
                  have hlt' : (badHits s.1.1).min' (hbad_ne s) < r₀ := not_le.mp hlt
                  let r₁ := (badHits s.1.1).min' (hbad_ne s)
                  have hm1 := (Finset.mem_filter.mp (Finset.min'_mem (badHits s.1.1) (hbad_ne s))).2
                  have h1_not : r₁ ∉ refHits s'.1 := fun hm =>
                    not_le.mpr hlt' (Finset.min'_le (refHits s'.1) r₁ hm)
                  have h1_gt : (v₀ - 1) + (easts s'.1 r₁.val : ℤ) + 1 < (u₀ + 1) + (norths s'.1 r₁.val : ℤ) := by
                    simp only [refHits, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h1_not
                    exact h1_not
                  change u₀ + (easts (fun u => if u.val < r₀.val then !s'.1 u else s'.1 u) r₁.val : ℤ) <
                    v₀ + (norths (fun u => if u.val < r₀.val then !s'.1 u else s'.1 u) r₁.val : ℤ) at hm1
                  rw [easts_flip_prefix_le s'.1 r₀.val r₁.val (le_of_lt hlt'),
                      norths_flip_prefix_le s'.1 r₀.val r₁.val (le_of_lt hlt')] at hm1
                  omega
              change (if t.val < ((badHits s.1.1).min' (hbad_ne s)).val then !s.1.1 t else s.1.1 t) = s'.1 t
              rw [hr_eq]
              dsimp only [s]
              split_ifs <;> simp }
      have hnat : Fintype.card (GoodPath u₀ v₀ u₁ v₁) + Nat.choose (dx' + dy') dx' =
          Nat.choose (dx + dy) dx := by
        rw [hgood_eq, ← card_stepPath dx' dy', ← hbad_eq, hsplit, card_stepPath dx dy]
      have hq : (Fintype.card (GoodPath u₀ v₀ u₁ v₁) : ℚ) + (Nat.choose (dx' + dy') dx' : ℚ) =
          (Nat.choose (dx + dy) dx : ℚ) := by exact_mod_cast hnat
      linarith
    · -- `v₁ ≤ u₀`: every path is automatically good!
      simp only [hhit, ↓reduceIte, sub_zero]
      have hall : ∀ s : StepPath dx dy, IsGoodPath u₀ v₀ s := fun s r => by
        have hle := norths_le_full s (Nat.le_of_lt_succ r.isLt)
        omega
      have hcard : Fintype.card (GoodPath u₀ v₀ u₁ v₁) = Fintype.card (StepPath dx dy) :=
        Fintype.card_congr
          { toFun := fun P => P.1
            invFun := fun s => ⟨s, hu, hv, hall s⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => rfl }
      rw [hcard, card_stepPath dx dy]
  · -- `v₁ < v₀`: impossible to reach, both sides are `0`!
    have hnot : ¬ (u₀ + 1 ≤ v₁) := by omega
    simp only [hv, hnot, ↓reduceIte, sub_zero]
    have hemp : IsEmpty (GoodPath u₀ v₀ u₁ v₁) := ⟨fun P => hv P.2.2.1⟩
    simp [Fintype.card_eq_zero]

/-! ## Part 2: Height-Sequence Encoding and Column-Interval Geometry -/

/-- Weakly increasing North-step heights `0 ≤ h 0 ≤ ... ≤ h (dx - 1) ≤ dy` of the `dx` East steps. -/
abbrev HeightSeq (dx dy : ℕ) :=
  { h : Fin dx → ℕ // (∀ t₁ t₂ : Fin dx, t₁ ≤ t₂ → h t₁ ≤ h t₂) ∧ ∀ t : Fin dx, h t ≤ dy }

/-- Convert a `HeightSeq dx dy` into a `StepPath dx dy` by placing East steps at `t + h t`. -/
def heightToStep {dx dy : ℕ} (h : HeightSeq dx dy) : StepPath dx dy :=
  ⟨fun r => if ∃ t : Fin dx, t.val + h.1 t = r.val then false else true, by
    let emb : Fin dx ↪ Fin (dx + dy) :=
      ⟨fun t => ⟨t.val + h.1 t, by have := t.isLt; have := h.2.2 t; omega⟩,
       fun t₁ t₂ heq => by
         have hv : t₁.val + h.1 t₁ = t₂.val + h.1 t₂ := congrArg Fin.val heq
         by_contra hne
         rcases lt_or_gt_of_ne hne with hlt | hgt
         · have := h.2.1 t₁ t₂ (le_of_lt hlt); have : t₁.val < t₂.val := hlt; omega
         · have := h.2.1 t₂ t₁ (le_of_lt hgt); have : t₂.val < t₁.val := hgt; omega⟩
    have hfilt : Finset.univ.filter (fun r : Fin (dx + dy) =>
        (if ∃ t : Fin dx, t.val + h.1 t = r.val then false else true) = false) =
        Finset.univ.map emb := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · intro hif
        split_ifs at hif with hex
        rcases hex with ⟨t, ht⟩; exact ⟨t, Fin.ext ht⟩
      · rintro ⟨t, ht⟩
        have hex : ∃ u : Fin dx, u.val + h.1 u = r.val := ⟨t, congrArg Fin.val ht⟩
        rw [ite_eq_left hex]
    rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩

/-- Extract the East-step height sequence `h t = (orderEmbOfFin t).val - t.val` from a `StepPath dx dy`. -/
def stepToHeight {dx dy : ℕ} (s : StepPath dx dy) : HeightSeq dx dy :=
  let E : Finset (Fin (dx + dy)) := Finset.univ.filter (fun r => s.1 r = false)
  let e : Fin dx ↪o Fin (dx + dy) := E.orderEmbOfFin s.2
  have hmono_diff : ∀ t₁ t₂ : Fin dx, t₁ ≤ t₂ → t₂.val - t₁.val ≤ (e t₂).val - (e t₁).val := by
    intro t₁ t₂ hle
    induction hd : t₂.val - t₁.val generalizing t₂ with
    | zero => omega
    | succ d ih =>
      let t' : Fin dx := ⟨t₂.val - 1, by omega⟩
      have ht'_val : t'.val = t₂.val - 1 := rfl
      have ht' : t' < t₂ := show t'.val < t₂.val by omega
      have hstep : (e t').val < (e t₂).val := e.strictMono ht'
      have h12 : t₁.val ≤ t₂.val := hle
      have hle1 : (e t₁).val ≤ (e t').val := e.monotone (show t₁.val ≤ t'.val by omega)
      have hprev := ih t' (show t₁.val ≤ t'.val by omega) (by omega)
      omega
  have hge_idx : ∀ t : Fin dx, t.val ≤ (e t).val := fun t => by
    have h0 : (⟨0, by have := t.isLt; omega⟩ : Fin dx) ≤ t := Nat.zero_le t.val
    have := hmono_diff ⟨0, by have := t.isLt; omega⟩ t h0
    dsimp only at this; omega
  ⟨fun t => (e t).val - t.val,
   fun t₁ t₂ hle => by
     dsimp only
     have h1 := hmono_diff t₁ t₂ hle
     have h2 := hge_idx t₁
     have h3 := hge_idx t₂
     have hle12 : (e t₁).val ≤ (e t₂).val := e.monotone hle
     have : t₁.val ≤ t₂.val := hle
     omega,
   fun t => by
     dsimp only
     let tlast : Fin dx := ⟨dx - 1, by have := t.isLt; omega⟩
     have hle : t ≤ tlast := show t.val ≤ dx - 1 by have := t.isLt; omega
     have h1 := hmono_diff t tlast hle
     have h2 := hge_idx t
     have h3 := (e tlast).isLt
     have htlast : tlast.val = dx - 1 := rfl
     have := t.isLt; omega⟩

/-- Exact bijection `StepPath dx dy ≃ HeightSeq dx dy`. -/
def stepPathEquivHeightSeq (dx dy : ℕ) : StepPath dx dy ≃ HeightSeq dx dy where
  toFun := stepToHeight
  invFun := heightToStep
  left_inv s := by
    apply Subtype.ext; ext r
    let E : Finset (Fin (dx + dy)) := Finset.univ.filter (fun u => s.1 u = false)
    let e : Fin dx ↪o Fin (dx + dy) := E.orderEmbOfFin s.2
    have hge_idx : ∀ t : Fin dx, t.val ≤ (e t).val := by
      intro t
      induction hv : t.val generalizing t with
      | zero => omega
      | succ m ih =>
        let t' : Fin dx := ⟨m, by omega⟩
        have hlt : t' < t := show m < t.val by omega
        have hstep : (e t').val < (e t).val := e.strictMono hlt
        have hprev := ih t' rfl
        omega
    have hr_iff : (∃ t : Fin dx, t.val + ((e t).val - t.val) = r.val) ↔ s.1 r = false := by
      constructor
      · rintro ⟨t, ht⟩
        have hge := hge_idx t
        have heq : e t = r := Fin.ext (by omega)
        have hmem : e t ∈ E := Finset.orderEmbOfFin_mem E s.2 t
        rw [heq] at hmem
        exact (Finset.mem_filter.mp hmem).2
      · intro hsf
        have hmem : r ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsf⟩
        have hrange : r ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hmem
        rcases hrange with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have hge := hge_idx t
        have := congrArg Fin.val ht
        omega
    change (if ∃ t : Fin dx, t.val + ((e t).val - t.val) = r.val then false else true) = s.1 r
    by_cases hsf : s.1 r = false
    · rw [ite_eq_left (hr_iff.mpr hsf), hsf]
    · rw [ite_eq_right (fun h => hsf (hr_iff.mp h))]
      cases hs : s.1 r
      · exact absurd hs hsf
      · rfl
  right_inv h := by
    apply Subtype.ext; ext t
    let s := heightToStep h
    let E : Finset (Fin (dx + dy)) := Finset.univ.filter (fun u => s.1 u = false)
    let emb : Fin dx ↪o Fin (dx + dy) :=
      OrderEmbedding.ofStrictMono
        (fun u : Fin dx => (⟨u.val + h.1 u, by have := u.isLt; have := h.2.2 u; omega⟩ : Fin (dx + dy)))
        (fun u₁ u₂ hlt => by
          have h1 := h.2.1 u₁ u₂ (le_of_lt hlt)
          show u₁.val + h.1 u₁ < u₂.val + h.1 u₂
          have : u₁.val < u₂.val := hlt; omega)
    have hrange : Set.range emb = (E : Set (Fin (dx + dy))) := by
      ext r
      simp only [Set.mem_range, Finset.mem_coe, E, Finset.mem_filter, Finset.mem_univ, true_and,
        s, heightToStep, emb]
      constructor
      · rintro ⟨u, hu⟩
        have hex : ∃ v : Fin dx, v.val + h.1 v = r.val := ⟨u, congrArg Fin.val hu⟩
        rw [ite_eq_left hex]
      · intro hif
        split_ifs at hif with hex
        rcases hex with ⟨u, hu⟩; exact ⟨u, Fin.ext hu⟩
    have hemb_eq : E.orderEmbOfFin s.2 = emb :=
      (Finset.orderEmbOfFin_unique' s.2 (fun u => by
        have : emb u ∈ (E : Set (Fin (dx + dy))) := by rw [← hrange]; exact Set.mem_range_self u
        exact Finset.mem_coe.mp this)).symm
    change (E.orderEmbOfFin s.2 t).val - t.val = h.1 t
    rw [hemb_eq]
    change (t.val + h.1 t) - t.val = h.1 t; omega

lemma stepToHeight_heightToStep {dx dy : ℕ} (h : HeightSeq dx dy) :
    stepToHeight (heightToStep h) = h :=
  (stepPathEquivHeightSeq dx dy).right_inv h

/-- Lower endpoint of the vertical segment of `s` at relative abscissa `t ≤ dx`. -/
def colLo (v₀ : ℤ) {dx dy : ℕ} (s : StepPath dx dy) (t : ℕ) : ℤ :=
  if t = 0 then v₀
  else if ht' : t - 1 < dx then v₀ + ((stepToHeight s).1 ⟨t - 1, ht'⟩ : ℤ)
  else v₀ + (dy : ℤ)

/-- Upper endpoint of the vertical segment of `s` at relative abscissa `t ≤ dx`. -/
def colHi (v₀ : ℤ) {dx dy : ℕ} (s : StepPath dx dy) (t : ℕ) : ℤ :=
  if ht : t < dx then v₀ + ((stepToHeight s).1 ⟨t, ht⟩ : ℤ)
  else v₀ + (dy : ℤ)

lemma colLo_zero (v₀ : ℤ) {dx dy : ℕ} (s : StepPath dx dy) : colLo v₀ s 0 = v₀ := by
  simp [colLo]

lemma colHi_last (v₀ : ℤ) {dx dy : ℕ} (s : StepPath dx dy) : colHi v₀ s dx = v₀ + (dy : ℤ) := by
  simp [colHi]

lemma colLo_succ (v₀ : ℤ) {dx dy : ℕ} (s : StepPath dx dy) {t : ℕ} (ht : t < dx) :
    colLo v₀ s (t + 1) = colHi v₀ s t := by
  simp [colLo, colHi, ht]

lemma colLo_le_colHi (v₀ : ℤ) {dx dy : ℕ} (s : StepPath dx dy) {t : ℕ} (ht : t ≤ dx) :
    colLo v₀ s t ≤ colHi v₀ s t := by
  unfold colLo colHi
  by_cases h0 : t = 0
  · rw [ite_eq_left h0]; split_ifs <;> omega
  · rw [ite_eq_right h0]
    have h1 : t - 1 < dx := by omega
    rw [dite_eq_left h1]
    by_cases h2 : t < dx
    · rw [dite_eq_left h2]
      have := (stepToHeight s).2.1 ⟨t - 1, h1⟩ ⟨t, h2⟩ (show t - 1 ≤ t by omega); omega
    · rw [dite_eq_right h2]
      have := (stepToHeight s).2.2 ⟨t - 1, h1⟩; omega

lemma colHi_mono (v₀ : ℤ) {dx dy : ℕ} (s : StepPath dx dy) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    colHi v₀ s t₁ ≤ colHi v₀ s t₂ := by
  unfold colHi
  split_ifs with h1 h2
  · have := (stepToHeight s).2.1 ⟨t₁, h1⟩ ⟨t₂, h2⟩ hle; omega
  · have := (stepToHeight s).2.2 ⟨t₁, h1⟩; omega
  · omega
  · exact le_rfl

/-- Exact vertex characterization in terms of column intervals `[colLo, colHi]`. -/
theorem mem_pathVertex_iff (u₀ v₀ : ℤ) {dx dy : ℕ} (s : StepPath dx dy) (u v : ℤ) :
    (∃ r : Fin (dx + dy + 1), pathVertex u₀ v₀ s r = (u, v)) ↔
      u₀ ≤ u ∧ u ≤ u₀ + (dx : ℤ) ∧
      colLo v₀ s (u - u₀).toNat ≤ v ∧ v ≤ colHi v₀ s (u - u₀).toNat := by
  let h : HeightSeq dx dy := stepToHeight s
  have hs_eq : s = heightToStep h := ((stepPathEquivHeightSeq dx dy).left_inv s).symm
  -- Compute `easts` directly via `h`!
  have heasts_eq : ∀ r : ℕ, r ≤ dx + dy →
      easts s.1 r = (Finset.univ.filter (fun t : Fin dx => t.val + h.1 t < r)).card := by
    intro r _
    rw [hs_eq]
    unfold easts heightToStep
    dsimp only
    have hex_of : ∀ w : Fin (dx + dy),
        (if ∃ t : Fin dx, t.val + h.1 t = w.val then false else true) = false →
        ∃ t : Fin dx, t.val + h.1 t = w.val := by
      intro w hif; split_ifs at hif with hex; exact hex
    refine Finset.card_bij
      (fun w hw => Classical.choose (hex_of w (Finset.mem_filter.mp hw).2.2))
      ?_ ?_ ?_
    · intro w hw
      have hspec := Classical.choose_spec (hex_of w (Finset.mem_filter.mp hw).2.2)
      have hwlt := (Finset.mem_filter.mp hw).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 := Classical.choose_spec (hex_of w₁ (Finset.mem_filter.mp hw₁).2.2)
      have h2 := Classical.choose_spec (hex_of w₂ (Finset.mem_filter.mp hw₂).2.2)
      rw [heq] at h1
      exact Fin.ext (by omega)
    · intro t ht
      have hlt : t.val + h.1 t < r := (Finset.mem_filter.mp ht).2
      have hltN : t.val + h.1 t < dx + dy := by have := t.isLt; have := h.2.2 t; omega
      let w : Fin (dx + dy) := ⟨t.val + h.1 t, hltN⟩
      have hw_mem : w ∈ Finset.univ.filter (fun w : Fin (dx + dy) =>
          w.val < r ∧ (if ∃ t' : Fin dx, t'.val + h.1 t' = w.val then false else true) = false) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩
        rw [ite_eq_left ⟨t, rfl⟩]
      refine ⟨w, hw_mem, ?_⟩
      have hspec := Classical.choose_spec (hex_of w (Finset.mem_filter.mp hw_mem).2.2)
      set t' := Classical.choose (hex_of w (Finset.mem_filter.mp hw_mem).2.2)
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have := h.2.1 t' t (le_of_lt h1); have : t'.val < t.val := h1; dsimp only [w] at hspec; omega
      · have := h.2.1 t t' (le_of_lt h2); have : t.val < t'.val := h2; dsimp only [w] at hspec; omega
  have heasts_iff : ∀ (r : ℕ) (hr : r ≤ dx + dy) (t : ℕ) (ht : t ≤ dx),
      easts s.1 r = t ↔
        (∀ ht1 : 0 < t, (t - 1) + h.1 ⟨t - 1, by omega⟩ < r) ∧
        (∀ ht2 : t < dx, r ≤ t + h.1 ⟨t, ht2⟩) := by
    intro r hr t ht
    rw [heasts_eq r hr]
    let A := Finset.univ.filter (fun q : Fin dx => q.val + h.1 q < r)
    have hdown : ∀ q₁ q₂ : Fin dx, q₁ ≤ q₂ → q₂ ∈ A → q₁ ∈ A := by
      intro q₁ q₂ hle hq2
      have h1 := h.2.1 q₁ q₂ hle
      have h2 := (Finset.mem_filter.mp hq2).2
      have : q₁.val ≤ q₂.val := hle
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hcard_lt : ∀ m : ℕ, m ≤ dx → (Finset.univ.filter (fun q : Fin dx => q.val < m)).card = m := by
      intro m hm
      have h1 : (Finset.univ.filter (fun q : Fin dx => q.val < m)).card = (Finset.univ : Finset (Fin m)).card := by
        refine Finset.card_bij (fun q hq => ⟨q.val, (Finset.mem_filter.mp hq).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
        · intro b _; exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩
      rw [h1, Finset.card_univ, Fintype.card_fin]
    constructor
    · intro hcard
      constructor
      · intro ht1
        by_contra hnot
        have hsub : A ⊆ Finset.univ.filter (fun q : Fin dx => q.val < t - 1) := by
          intro q hq
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hge
          have hle : (⟨t - 1, by omega⟩ : Fin dx) ≤ q := show t - 1 ≤ q.val by omega
          have hm := hdown ⟨t - 1, by omega⟩ q hle hq
          exact hnot (Finset.mem_filter.mp hm).2
        have := Finset.card_le_card hsub
        rw [hcard, hcard_lt (t - 1) (by omega)] at this; omega
      · intro ht2
        by_contra hnot
        have hmem : (⟨t, ht2⟩ : Fin dx) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
        have hsub : Finset.univ.filter (fun q : Fin dx => q.val < t + 1) ⊆ A := by
          intro q hq
          have hqlt := (Finset.mem_filter.mp hq).2
          exact hdown q ⟨t, ht2⟩ (show q.val ≤ t by omega) hmem
        have := Finset.card_le_card hsub
        rw [hcard, hcard_lt (t + 1) (by omega)] at this; omega
    · rintro ⟨hprev, hnext⟩
      have hA_eq : A = Finset.univ.filter (fun q : Fin dx => q.val < t) := by
        ext q
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hq
          by_contra hge
          have hlt2 : t < dx := by have := q.isLt; omega
          have hle : (⟨t, hlt2⟩ : Fin dx) ≤ q := show t ≤ q.val by omega
          have h1 := h.2.1 ⟨t, hlt2⟩ q hle
          have h2 := hnext hlt2
          omega
        · intro hq
          have ht1 : 0 < t := by omega
          have hle : q ≤ ⟨t - 1, by omega⟩ := show q.val ≤ t - 1 by omega
          have h1 := h.2.1 q ⟨t - 1, by omega⟩ hle
          have h2 := hprev ht1
          omega
      change A.card = t
      rw [hA_eq, hcard_lt t ht]
  constructor
  · rintro ⟨r, hr⟩
    have hu_eq : u₀ + (easts s.1 r.val : ℤ) = u := congrArg Prod.fst hr
    have hv_eq : v₀ + (norths s.1 r.val : ℤ) = v := congrArg Prod.snd hr
    have he_le := easts_le_full s (Nat.le_of_lt_succ r.isLt)
    have hn_le := norths_le_full s (Nat.le_of_lt_succ r.isLt)
    have hsum := easts_add_norths s.1 (Nat.le_of_lt_succ r.isLt)
    have ht_eq : (u - u₀).toNat = easts s.1 r.val := by omega
    have hiff := (heasts_iff r.val (Nat.le_of_lt_succ r.isLt) (easts s.1 r.val) he_le).mp rfl
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [ht_eq]; unfold colLo
      split_ifs with h0 h1
      · omega
      · have hp := hiff.1 (by omega); dsimp only [h] at hp; omega
      · omega
    · rw [ht_eq]; unfold colHi
      split_ifs with h1
      · have hn := hiff.2 h1; dsimp only [h] at hn; omega
      · omega
  · rintro ⟨hu1, hu2, hlo, hhi⟩
    set t : ℕ := (u - u₀).toNat
    have ht_le : t ≤ dx := by omega
    have hv_ge : v₀ ≤ v := by
      have : v₀ ≤ colLo v₀ s t := by
        unfold colLo; split_ifs <;> omega
      omega
    have hv_le : v ≤ v₀ + (dy : ℤ) := by
      have : colHi v₀ s t ≤ v₀ + (dy : ℤ) := by
        unfold colHi; split_ifs with h1
        · have := (stepToHeight s).2.2 ⟨t, h1⟩; omega
        · exact le_rfl
      omega
    set y : ℕ := (v - v₀).toNat
    have hy_le : y ≤ dy := by omega
    have hr_le : t + y ≤ dx + dy := by omega
    refine ⟨⟨t + y, Nat.lt_succ_of_le hr_le⟩, ?_⟩
    have he_t : easts s.1 (t + y) = t := by
      rw [heasts_iff (t + y) hr_le t ht_le]
      constructor
      · intro ht1
        have h1 : t - 1 < dx := by omega
        have hlo' : colLo v₀ s t = v₀ + (h.1 ⟨t - 1, h1⟩ : ℤ) := by
          unfold colLo; rw [ite_eq_right (by omega), dite_eq_left h1]
        rw [hlo'] at hlo; omega
      · intro ht2
        have hhi' : colHi v₀ s t = v₀ + (h.1 ⟨t, ht2⟩ : ℤ) := by
          unfold colHi; rw [dite_eq_left ht2]
        rw [hhi'] at hhi; omega
    have hsum := easts_add_norths s.1 hr_le
    simp only [pathVertex, he_t]
    ext <;> dsimp only <;> omega

lemma isGoodPath_iff_colHi (u₀ v₀ : ℤ) {dx dy : ℕ} (s : StepPath dx dy) :
    IsGoodPath u₀ v₀ s ↔ ∀ t : ℕ, t ≤ dx → colHi v₀ s t ≤ u₀ + (t : ℤ) := by
  constructor
  · intro hgood t ht
    have hmem : ∃ r : Fin (dx + dy + 1), pathVertex u₀ v₀ s r = (u₀ + (t : ℤ), colHi v₀ s t) := by
      rw [mem_pathVertex_iff]
      have htn : (u₀ + (t : ℤ) - u₀).toNat = t := by omega
      rw [htn]
      exact ⟨by omega, by omega, colLo_le_colHi v₀ s ht, le_rfl⟩
    rcases hmem with ⟨r, hr⟩
    have h1 := hgood r
    have hfst : u₀ + (easts s.1 r.val : ℤ) = u₀ + (t : ℤ) := congrArg Prod.fst hr
    have hsnd : v₀ + (norths s.1 r.val : ℤ) = colHi v₀ s t := congrArg Prod.snd hr
    omega
  · intro hhi r
    have hmem : ∃ r' : Fin (dx + dy + 1), pathVertex u₀ v₀ s r' = pathVertex u₀ v₀ s r := ⟨r, rfl⟩
    rw [mem_pathVertex_iff] at hmem
    have htn : (u₀ + (easts s.1 r.val : ℤ) - u₀).toNat = easts s.1 r.val := by omega
    have hle := easts_le_full s (Nat.le_of_lt_succ r.isLt)
    have h1 := hhi (easts s.1 r.val) hle
    simp only [pathVertex, htn] at hmem
    omega

/-! ## Part 3: Univariate Power Series for Single-Path Counts -/

/-- `(1 - X)⁻¹` in `PowerSeries ℚ` has every coefficient equal to `1`. -/
lemma powerSeries_coeff_inv_one_sub_X (r : ℕ) :
    PowerSeries.coeff r ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) = 1 := by
  have hcc : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℚ) ≠ 0 := by simp
  have hmul : (1 - PowerSeries.X : PowerSeries ℚ) * (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hcc
  induction r with
  | zero =>
    have h0 := congrArg (PowerSeries.coeff 0) hmul
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero,
      PowerSeries.coeff_zero_one] at h0
    exact h0
  | succ r ih =>
    have hs := congrArg (PowerSeries.coeff (r + 1)) hmul
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
      Nat.succ_ne_zero, ↓reduceIte] at hs
    linarith

/-- Binomial power series: `[X^r] ((1 - X)⁻¹)^(m + 1) = (m + r).choose m`. -/
lemma powerSeries_coeff_inv_one_sub_X_pow (m r : ℕ) :
    PowerSeries.coeff r (((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ (m + 1)) =
      ((Nat.choose (m + r) m : ℕ) : ℚ) := by
  induction m generalizing r with
  | zero =>
    rw [pow_one, powerSeries_coeff_inv_one_sub_X]; simp
  | succ m ih =>
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum : (∑ x ∈ Finset.range (r + 1),
        PowerSeries.coeff x ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) *
        PowerSeries.coeff (r - x) (((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ (m + 1))) =
        ∑ y ∈ Finset.range (r + 1), ((Nat.choose (m + y) m : ℕ) : ℚ) := by
      rw [← Finset.sum_range_reflect (fun y => ((Nat.choose (m + y) m : ℕ) : ℚ)) (r + 1)]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxle : x ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [powerSeries_coeff_inv_one_sub_X, one_mul, ih (r - x)]
      have hsub : r + 1 - 1 - x = r - x := by omega
      rw [hsub]
    rw [hsum]
    suffices hnat : ∀ r : ℕ, ∑ y ∈ Finset.range (r + 1), Nat.choose (m + y) m =
        Nat.choose (m + 1 + r) (m + 1) by
      exact_mod_cast hnat r
    intro r'
    induction r' with
    | zero => simp
    | succ r' ihr =>
      rw [Finset.sum_range_succ, ihr]
      have h1 : m + 1 + (r' + 1) = (m + 1 + r') + 1 := by omega
      have h2 : m + (r' + 1) = m + 1 + r' := by omega
      rw [h1, h2, Nat.choose_succ_succ, Nat.succ_eq_add_one]
      omega

/-- Single-variable polynomial corresponding to row `i` of `matrixDf k f`. -/
noncomputable def singleDfPoly (k f_i i : ℕ) : Polynomial ℚ :=
  Polynomial.X ^ (k - 1 - i) * (1 - Polynomial.X) ^ (k + i + f_i) -
  (1 - Polynomial.X) ^ (k - 1 - i) * Polynomial.X ^ (k + i + f_i)

lemma powerSeries_coeff_X_pow_mul (a w : ℕ) (S : PowerSeries ℚ) :
    PowerSeries.coeff w ((PowerSeries.X : PowerSeries ℚ) ^ a * S) =
      if a ≤ w then PowerSeries.coeff (w - a) S else 0 := by
  induction a generalizing w with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    cases w with
    | zero => simp
    | succ w =>
      rw [PowerSeries.coeff_succ_X_mul, ih w]
      by_cases h : a ≤ w
      · have h' : a + 1 ≤ w + 1 := by omega
        have hsub : w + 1 - (a + 1) = w - a := by omega
        simp [h, h', hsub]
      · have h' : ¬ (a + 1 ≤ w + 1) := by omega
        simp [h, h']

/-- **Single-Path Generating Function (`coeff_singleDf_eq_card_goodPath`)**:
The `w`-th coefficient of `singleDfPoly k f_i i * (1 - X)^{-(n + k)}` equals the number of
good lattice paths from `(i + 1 + f_i, 1 - i)` to `(n, w - (k - 2))`. -/
theorem coeff_singleDf_eq_card_goodPath {n k f_i i w : ℕ} (hi : i < k)
    (hfn : i + 1 + f_i ≤ n) (hw : w ≤ n + k - 2) :
    PowerSeries.coeff w
        ((singleDfPoly k f_i i : PowerSeries ℚ) * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ (n + k)) =
      (Fintype.card (GoodPath ((i + 1 + f_i : ℕ) : ℤ) (1 - (i : ℤ))
        (n : ℤ) ((w : ℤ) - ((k : ℤ) - 2))) : ℚ) := by
  have hcc : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℚ) ≠ 0 := by simp
  have hcancel : ∀ a b : ℕ, a ≤ b →
      ((1 - PowerSeries.X : PowerSeries ℚ) ^ a) * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ b =
        ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ (b - a) := by
    intro a b hab
    have hb : b = a + (b - a) := by omega
    conv_lhs => rw [hb, pow_add, ← mul_assoc, ← mul_pow, PowerSeries.mul_inv_cancel _ hcc, one_pow, one_mul]
  have hcoe : (singleDfPoly k f_i i : PowerSeries ℚ) =
      PowerSeries.X ^ (k - 1 - i) * (1 - PowerSeries.X) ^ (k + i + f_i) -
      (1 - PowerSeries.X) ^ (k - 1 - i) * PowerSeries.X ^ (k + i + f_i) := by
    unfold singleDfPoly
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      Polynomial.coe_one]
  rw [hcoe, sub_mul, map_sub]
  have ht1 :
      PowerSeries.X ^ (k - 1 - i) * (1 - PowerSeries.X : PowerSeries ℚ) ^ (k + i + f_i) *
        ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ (n + k) =
      PowerSeries.X ^ (k - 1 - i) * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ ((n - (i + 1 + f_i)) + 1) := by
    rw [mul_assoc, hcancel (k + i + f_i) (n + k) (by omega)]
    congr 2; omega
  have ht2 :
      (1 - PowerSeries.X : PowerSeries ℚ) ^ (k - 1 - i) * PowerSeries.X ^ (k + i + f_i) *
        ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ (n + k) =
      PowerSeries.X ^ (k + i + f_i) * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ ((n + i) + 1) := by
    calc (1 - PowerSeries.X : PowerSeries ℚ) ^ (k - 1 - i) * PowerSeries.X ^ (k + i + f_i) *
          ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ (n + k)
        = PowerSeries.X ^ (k + i + f_i) *
          ((1 - PowerSeries.X : PowerSeries ℚ) ^ (k - 1 - i) * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ (n + k)) := by ring
      _ = PowerSeries.X ^ (k + i + f_i) * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ (n + k - (k - 1 - i)) := by
          rw [hcancel (k - 1 - i) (n + k) (by omega)]
      _ = PowerSeries.X ^ (k + i + f_i) * ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ ((n + i) + 1) := by
          congr 2; omega
  rw [ht1, ht2, powerSeries_coeff_X_pow_mul, powerSeries_coeff_X_pow_mul]
  rw [card_goodPath ((i + 1 + f_i : ℕ) : ℤ) (1 - (i : ℤ)) (n : ℤ) ((w : ℤ) - ((k : ℤ) - 2))
    (by omega) (by omega) (by omega)]
  congr 1
  · by_cases hc : k - 1 - i ≤ w
    · have hcz : 1 - (i : ℤ) ≤ (w : ℤ) - ((k : ℤ) - 2) := by omega
      simp only [hc, hcz, ↓reduceIte, powerSeries_coeff_inv_one_sub_X_pow]
      have he1 : ((n : ℤ) - ((i + 1 + f_i : ℕ) : ℤ)).toNat = n - (i + 1 + f_i) := by omega
      have he2 : ((w : ℤ) - ((k : ℤ) - 2) - (1 - (i : ℤ))).toNat = w - (k - 1 - i) := by omega
      rw [he1, he2]
    · have hcz : ¬ (1 - (i : ℤ) ≤ (w : ℤ) - ((k : ℤ) - 2)) := by omega
      simp [hc, hcz]
  · by_cases hc : k + i + f_i ≤ w
    · have hcz : ((i + 1 + f_i : ℕ) : ℤ) + 1 ≤ (w : ℤ) - ((k : ℤ) - 2) := by omega
      simp only [hc, hcz, ↓reduceIte, powerSeries_coeff_inv_one_sub_X_pow]
      have he1 : ((n : ℤ) - (1 - (i : ℤ) - 1)).toNat = n + i := by omega
      have he2 : ((w : ℤ) - ((k : ℤ) - 2) - (((i + 1 + f_i : ℕ) : ℤ) + 1)).toNat = w - (k + i + f_i) := by omega
      rw [he1, he2]
    · have hcz : ¬ (((i + 1 + f_i : ℕ) : ℤ) + 1 ≤ (w : ℤ) - ((k : ℤ) - 2)) := by omega
      rw [ite_eq_right hc, ite_eq_right hcz]

/-! ## Part 4: Lindstrom-Gessel-Viennot Lemma for Good Lattice Paths -/

/-- Two good paths intersect if they share at least one lattice vertex. -/
def PathsIntersect {u₁ v₁ u₂ v₂ n e₁ e₂ : ℤ}
    (P₁ : GoodPath u₁ v₁ n e₁) (P₂ : GoodPath u₂ v₂ n e₂) : Prop :=
  ∃ (r₁ : Fin ((n - u₁).toNat + (e₁ - v₁).toNat + 1))
    (r₂ : Fin ((n - u₂).toNat + (e₂ - v₂).toNat + 1)),
    pathVertex u₁ v₁ P₁.1 r₁ = pathVertex u₂ v₂ P₂.1 r₂

instance {u₁ v₁ u₂ v₂ n e₁ e₂ : ℤ} (P₁ : GoodPath u₁ v₁ n e₁) (P₂ : GoodPath u₂ v₂ n e₂) :
    Decidable (PathsIntersect P₁ P₂) :=
  inferInstanceAs (Decidable (∃ _ _, _))

/-- A `k`-tuple of good paths is non-intersecting if distinct paths are pairwise vertex-disjoint. -/
def IsNonIntersecting {k : ℕ} {S : Fin k → ℤ × ℤ} {n : ℤ} {e : Fin k → ℤ}
    (P : ∀ i : Fin k, GoodPath (S i).1 (S i).2 n (e i)) : Prop :=
  ∀ i j : Fin k, i < j → ¬ PathsIntersect (P i) (P j)

instance {k : ℕ} {S : Fin k → ℤ × ℤ} {n : ℤ} {e : Fin k → ℤ} :
    DecidablePred (IsNonIntersecting (S := S) (n := n) (e := e)) :=
  fun _ => inferInstanceAs (Decidable (∀ _ _ : Fin k, _))

/-- Swap tails of two good paths `P₁, P₂` that meet at `(u*, v*)` at steps `r₁, r₂`. -/
def swapGoodPath {u₁ v₁ u₂ v₂ n e₁ e₂ : ℤ}
    (P₁ : GoodPath u₁ v₁ n e₁) (P₂ : GoodPath u₂ v₂ n e₂)
    (r₁ : Fin ((n - u₁).toNat + (e₁ - v₁).toNat + 1))
    (r₂ : Fin ((n - u₂).toNat + (e₂ - v₂).toNat + 1))
    (hmeet : pathVertex u₁ v₁ P₁.1 r₁ = pathVertex u₂ v₂ P₂.1 r₂) :
    GoodPath u₁ v₁ n e₂ := by
  have hu₁ : u₁ ≤ n := P₁.2.1
  have hv₁ : v₁ ≤ e₁ := P₁.2.2.1
  have hu₂ : u₂ ≤ n := P₂.2.1
  have hv₂ : v₂ ≤ e₂ := P₂.2.2.1
  have hmu : u₁ + (easts P₁.1.1 r₁.val : ℤ) = u₂ + (easts P₂.1.1 r₂.val : ℤ) := congrArg Prod.fst hmeet
  have hmv : v₁ + (norths P₁.1.1 r₁.val : ℤ) = v₂ + (norths P₂.1.1 r₂.val : ℤ) := congrArg Prod.snd hmeet
  have he₁_le := easts_le_full P₁.1 (Nat.le_of_lt_succ r₁.isLt)
  have hn₁_le := norths_le_full P₁.1 (Nat.le_of_lt_succ r₁.isLt)
  have he₂_le := easts_le_full P₂.1 (Nat.le_of_lt_succ r₂.isLt)
  have hn₂_le := norths_le_full P₂.1 (Nat.le_of_lt_succ r₂.isLt)
  have hsum₁ := easts_add_norths P₁.1.1 (Nat.le_of_lt_succ r₁.isLt)
  have hsum₂ := easts_add_norths P₂.1.1 (Nat.le_of_lt_succ r₂.isLt)
  have hv₁e₂ : v₁ ≤ e₂ := by omega
  let N₁ := (n - u₁).toNat + (e₁ - v₁).toNat
  let N₂ := (n - u₂).toNat + (e₂ - v₂).toNat
  let N := (n - u₁).toNat + (e₂ - v₁).toNat
  have hN₁ : N₁ = (n - u₁).toNat + (e₁ - v₁).toNat := rfl
  have hN₂ : N₂ = (n - u₂).toNat + (e₂ - v₂).toNat := rfl
  have hN : N = (n - u₁).toNat + (e₂ - v₁).toNat := rfl
  have hr₁_le : r₁.val ≤ N₁ := Nat.le_of_lt_succ r₁.isLt
  have hr₂_le : r₂.val ≤ N₂ := Nat.le_of_lt_succ r₂.isLt
  have hN_eq : N = r₁.val + (N₂ - r₂.val) := by omega
  let s : Fin N → Bool := fun t =>
    if ht : t.val < r₁.val then P₁.1.1 ⟨t.val, by omega⟩
    else P₂.1.1 ⟨r₂.val + (t.val - r₁.val), by omega⟩
  have heasts_le : ∀ q : ℕ, q ≤ r₁.val → easts s q = easts P₁.1.1 q := fun q hq => by
    unfold easts
    refine Finset.card_bij (fun t ht => ⟨t.val, by have := (Finset.mem_filter.mp ht).2.1; omega⟩) ?_ ?_ ?_
    · intro t ht
      have ⟨hlt, hsf⟩ := (Finset.mem_filter.mp ht).2
      have htr : t.val < r₁.val := lt_of_lt_of_le hlt hq
      simp only [s, htr, ↓reduceDIte] at hsf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hsf⟩
    · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
    · intro t ht
      have ⟨hlt, hsf⟩ := (Finset.mem_filter.mp ht).2
      have htr : t.val < r₁.val := lt_of_lt_of_le hlt hq
      refine ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩, Fin.ext rfl⟩
      simp only [s, htr, ↓reduceDIte]; exact hsf
  have heasts_ge : ∀ q : ℕ, r₁.val ≤ q → q ≤ N →
      easts s q + easts P₂.1.1 r₂.val = easts P₁.1.1 r₁.val + easts P₂.1.1 (r₂.val + (q - r₁.val)) := by
    intro q hq1 hq2
    have hsplit_s : easts s q = easts s r₁.val +
        (Finset.univ.filter (fun t : Fin N => r₁.val ≤ t.val ∧ t.val < q ∧ s t = false)).card := by
      unfold easts
      have hdisj : Disjoint
          (Finset.univ.filter (fun t : Fin N => t.val < r₁.val ∧ s t = false))
          (Finset.univ.filter (fun t : Fin N => r₁.val ≤ t.val ∧ t.val < q ∧ s t = false)) := by
        rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro ⟨hlt, hsf⟩
        by_cases h0 : t.val < r₁.val
        · exact Or.inl ⟨h0, hsf⟩
        · exact Or.inr ⟨not_lt.mp h0, hlt, hsf⟩
      · rintro (⟨h0, hsf⟩ | ⟨_, hlt, hsf⟩)
        · exact ⟨lt_of_lt_of_le h0 hq1, hsf⟩
        · exact ⟨hlt, hsf⟩
    have hsplit_2 : easts P₂.1.1 (r₂.val + (q - r₁.val)) = easts P₂.1.1 r₂.val +
        (Finset.univ.filter (fun t : Fin N₂ => r₂.val ≤ t.val ∧ t.val < r₂.val + (q - r₁.val) ∧ P₂.1.1 t = false)).card := by
      unfold easts
      have hdisj : Disjoint
          (Finset.univ.filter (fun t : Fin N₂ => t.val < r₂.val ∧ P₂.1.1 t = false))
          (Finset.univ.filter (fun t : Fin N₂ => r₂.val ≤ t.val ∧ t.val < r₂.val + (q - r₁.val) ∧ P₂.1.1 t = false)) := by
        rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro ⟨hlt, hsf⟩
        by_cases h0 : t.val < r₂.val
        · exact Or.inl ⟨h0, hsf⟩
        · exact Or.inr ⟨not_lt.mp h0, hlt, hsf⟩
      · rintro (⟨h0, hsf⟩ | ⟨_, hlt, hsf⟩)
        · exact ⟨by omega, hsf⟩
        · exact ⟨hlt, hsf⟩
    have htail :
        (Finset.univ.filter (fun t : Fin N => r₁.val ≤ t.val ∧ t.val < q ∧ s t = false)).card =
        (Finset.univ.filter (fun t : Fin N₂ => r₂.val ≤ t.val ∧ t.val < r₂.val + (q - r₁.val) ∧ P₂.1.1 t = false)).card := by
      refine Finset.card_bij
        (fun t ht => ⟨r₂.val + (t.val - r₁.val), by have := (Finset.mem_filter.mp ht).2; omega⟩)
        ?_ ?_ ?_
      · intro t ht
        have ⟨hge, hlt, hsf⟩ := (Finset.mem_filter.mp ht).2
        have hnot : ¬ (t.val < r₁.val) := by omega
        simp only [s, hnot, ↓reduceDIte] at hsf
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega, hsf⟩
      · intro a ha b hb heq
        have h1 := (Finset.mem_filter.mp ha).2.1
        have h2 := (Finset.mem_filter.mp hb).2.1
        have hv : r₂.val + (a.val - r₁.val) = r₂.val + (b.val - r₁.val) := Fin.mk.inj heq
        exact Fin.ext (by omega)
      · intro t ht
        have ⟨hge, hlt, hsf⟩ := (Finset.mem_filter.mp ht).2
        let t' : Fin N := ⟨r₁.val + (t.val - r₂.val), by omega⟩
        have ht'_mem : t' ∈ Finset.univ.filter (fun t : Fin N => r₁.val ≤ t.val ∧ t.val < q ∧ s t = false) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [t'], by simp [t']; omega, ?_⟩
          have hnot : ¬ (t'.val < r₁.val) := by simp [t']
          simp only [s, hnot, ↓reduceDIte]
          have hidx : (⟨r₂.val + (t'.val - r₁.val), by simp [t']; omega⟩ : Fin N₂) = t :=
            Fin.ext (by simp [t']; omega)
          rw [hidx]; exact hsf
        exact ⟨t', ht'_mem, Fin.ext (by simp [t']; omega)⟩
    rw [hsplit_s, hsplit_2, heasts_le r₁.val le_rfl, htail]; omega
  have hs_card : (Finset.univ.filter (fun t : Fin N => s t = false)).card = (n - u₁).toNat := by
    have heq : (Finset.univ.filter (fun t : Fin N => s t = false)).card = easts s N := by
      unfold easts; congr 1; ext t; simp
    rw [heq]
    have hge := heasts_ge N (by omega) le_rfl
    have hfull2 : easts P₂.1.1 (r₂.val + (N - r₁.val)) = (n - u₂).toNat := by
      have : r₂.val + (N - r₁.val) = N₂ := by omega
      rw [this]; exact easts_full P₂.1
    rw [hfull2] at hge; omega
  refine ⟨⟨s, hs_card⟩, hu₁, hv₁e₂, fun q => ?_⟩
  by_cases hq : q.val ≤ r₁.val
  · have he := heasts_le q.val hq
    have h1 := easts_add_norths s (Nat.le_of_lt_succ q.isLt)
    have h2 := easts_add_norths P₁.1.1 (by omega : q.val ≤ N₁)
    have hgood := P₁.2.2.2 ⟨q.val, by omega⟩
    dsimp only at hgood ⊢; omega
  · have hge := heasts_ge q.val (by omega) (Nat.le_of_lt_succ q.isLt)
    have h1 := easts_add_norths s (Nat.le_of_lt_succ q.isLt)
    have h2 := easts_add_norths P₂.1.1 (by omega : r₂.val + (q.val - r₁.val) ≤ N₂)
    have hgood := P₂.2.2.2 ⟨r₂.val + (q.val - r₁.val), by omega⟩
    dsimp only at hgood ⊢; omega

/-- Vertices of `swapGoodPath P₁ P₂ r₁ r₂` split cleanly at `r₁` into the prefix of `P₁` and suffix of `P₂`. -/
lemma pathVertex_swapGoodPath {u₁ v₁ u₂ v₂ n e₁ e₂ : ℤ}
    (P₁ : GoodPath u₁ v₁ n e₁) (P₂ : GoodPath u₂ v₂ n e₂)
    (r₁ : Fin ((n - u₁).toNat + (e₁ - v₁).toNat + 1))
    (r₂ : Fin ((n - u₂).toNat + (e₂ - v₂).toNat + 1))
    (hmeet : pathVertex u₁ v₁ P₁.1 r₁ = pathVertex u₂ v₂ P₂.1 r₂)
    (q : Fin ((n - u₁).toNat + (e₂ - v₁).toNat + 1)) :
    if hq : q.val ≤ r₁.val then
      pathVertex u₁ v₁ (swapGoodPath P₁ P₂ r₁ r₂ hmeet).1 q =
        pathVertex u₁ v₁ P₁.1 ⟨q.val, by have := r₁.isLt; omega⟩
    else
      pathVertex u₁ v₁ (swapGoodPath P₁ P₂ r₁ r₂ hmeet).1 q =
        pathVertex u₂ v₂ P₂.1 ⟨r₂.val + (q.val - r₁.val), by
          have _hu₁ := P₁.2.1; have _hv₁ := P₁.2.2.1; have _hu₂ := P₂.2.1; have _hv₂ := P₂.2.2.1
          have hmu : u₁ + (easts P₁.1.1 r₁.val : ℤ) = u₂ + (easts P₂.1.1 r₂.val : ℤ) := congrArg Prod.fst hmeet
          have hmv : v₁ + (norths P₁.1.1 r₁.val : ℤ) = v₂ + (norths P₂.1.1 r₂.val : ℤ) := congrArg Prod.snd hmeet
          have he₂_le := easts_le_full P₂.1 (Nat.le_of_lt_succ r₂.isLt)
          have hn₂_le := norths_le_full P₂.1 (Nat.le_of_lt_succ r₂.isLt)
          have hsum₁ := easts_add_norths P₁.1.1 (Nat.le_of_lt_succ r₁.isLt)
          have hsum₂ := easts_add_norths P₂.1.1 (Nat.le_of_lt_succ r₂.isLt)
          have := q.isLt; omega⟩ := by
  have hu₁ := P₁.2.1; have hv₁ := P₁.2.2.1; have hu₂ := P₂.2.1; have hv₂ := P₂.2.2.1
  have hmu : u₁ + (easts P₁.1.1 r₁.val : ℤ) = u₂ + (easts P₂.1.1 r₂.val : ℤ) := congrArg Prod.fst hmeet
  have hmv : v₁ + (norths P₁.1.1 r₁.val : ℤ) = v₂ + (norths P₂.1.1 r₂.val : ℤ) := congrArg Prod.snd hmeet
  have he₂_le := easts_le_full P₂.1 (Nat.le_of_lt_succ r₂.isLt)
  have hn₂_le := norths_le_full P₂.1 (Nat.le_of_lt_succ r₂.isLt)
  have hsum₁ := easts_add_norths P₁.1.1 (Nat.le_of_lt_succ r₁.isLt)
  have hsum₂ := easts_add_norths P₂.1.1 (Nat.le_of_lt_succ r₂.isLt)
  let N := (n - u₁).toNat + (e₂ - v₁).toNat
  let N₁ := (n - u₁).toNat + (e₁ - v₁).toNat
  let N₂ := (n - u₂).toNat + (e₂ - v₂).toNat
  have hN : N = (n - u₁).toNat + (e₂ - v₁).toNat := rfl
  have hN₁ : N₁ = (n - u₁).toNat + (e₁ - v₁).toNat := rfl
  have hN₂ : N₂ = (n - u₂).toNat + (e₂ - v₂).toNat := rfl
  have hr₁_le : r₁.val ≤ N₁ := Nat.le_of_lt_succ r₁.isLt
  have hr₂_le : r₂.val ≤ N₂ := Nat.le_of_lt_succ r₂.isLt
  have hq_le : q.val ≤ N := Nat.le_of_lt_succ q.isLt
  let s := (swapGoodPath P₁ P₂ r₁ r₂ hmeet).1.1
  have hs_def : ∀ t : Fin N, s t =
      if ht : t.val < r₁.val then P₁.1.1 ⟨t.val, by omega⟩
      else P₂.1.1 ⟨r₂.val + (t.val - r₁.val), by omega⟩ := fun _ => rfl
  split_ifs with hq
  · have he : easts s q.val = easts P₁.1.1 q.val := by
      unfold easts
      refine Finset.card_bij (fun t ht => ⟨t.val, by have := (Finset.mem_filter.mp ht).2.1; omega⟩) ?_ ?_ ?_
      · intro t ht
        have ⟨hlt, hsf⟩ := (Finset.mem_filter.mp ht).2
        have htr : t.val < r₁.val := lt_of_lt_of_le hlt hq
        rw [hs_def, dite_eq_left htr] at hsf
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hsf⟩
      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
      · intro t ht
        have ⟨hlt, hsf⟩ := (Finset.mem_filter.mp ht).2
        have htr : t.val < r₁.val := lt_of_lt_of_le hlt hq
        refine ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩, Fin.ext rfl⟩
        rw [hs_def, dite_eq_left htr]; exact hsf
    have h1 := easts_add_norths s hq_le
    have h2 := easts_add_norths P₁.1.1 (by omega : q.val ≤ N₁)
    simp only [pathVertex]
    change (u₁ + (easts s q.val : ℤ), v₁ + (norths s q.val : ℤ)) =
      (u₁ + (easts P₁.1.1 q.val : ℤ), v₁ + (norths P₁.1.1 q.val : ℤ))
    ext <;> dsimp only <;> omega
  · have he_le : easts s r₁.val = easts P₁.1.1 r₁.val := by
      unfold easts
      refine Finset.card_bij (fun t ht => ⟨t.val, by have := (Finset.mem_filter.mp ht).2.1; omega⟩) ?_ ?_ ?_
      · intro t ht
        have ⟨hlt, hsf⟩ := (Finset.mem_filter.mp ht).2
        rw [hs_def, dite_eq_left hlt] at hsf
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hsf⟩
      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
      · intro t ht
        have ⟨hlt, hsf⟩ := (Finset.mem_filter.mp ht).2
        refine ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩, Fin.ext rfl⟩
        rw [hs_def, dite_eq_left hlt]; exact hsf
    have he_ge : easts s q.val + easts P₂.1.1 r₂.val =
        easts P₁.1.1 r₁.val + easts P₂.1.1 (r₂.val + (q.val - r₁.val)) := by
      have hsplit_s : easts s q.val = easts s r₁.val +
          (Finset.univ.filter (fun t : Fin N => r₁.val ≤ t.val ∧ t.val < q.val ∧ s t = false)).card := by
        unfold easts
        have hdisj : Disjoint
            (Finset.univ.filter (fun t : Fin N => t.val < r₁.val ∧ s t = false))
            (Finset.univ.filter (fun t : Fin N => r₁.val ≤ t.val ∧ t.val < q.val ∧ s t = false)) := by
          rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro ⟨hlt, hsf⟩
          by_cases h0 : t.val < r₁.val
          · exact Or.inl ⟨h0, hsf⟩
          · exact Or.inr ⟨not_lt.mp h0, hlt, hsf⟩
        · rintro (⟨h0, hsf⟩ | ⟨_, hlt, hsf⟩)
          · exact ⟨by omega, hsf⟩
          · exact ⟨hlt, hsf⟩
      have hsplit_2 : easts P₂.1.1 (r₂.val + (q.val - r₁.val)) = easts P₂.1.1 r₂.val +
          (Finset.univ.filter (fun t : Fin N₂ => r₂.val ≤ t.val ∧ t.val < r₂.val + (q.val - r₁.val) ∧ P₂.1.1 t = false)).card := by
        unfold easts
        have hdisj : Disjoint
            (Finset.univ.filter (fun t : Fin N₂ => t.val < r₂.val ∧ P₂.1.1 t = false))
            (Finset.univ.filter (fun t : Fin N₂ => r₂.val ≤ t.val ∧ t.val < r₂.val + (q.val - r₁.val) ∧ P₂.1.1 t = false)) := by
          rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro ⟨hlt, hsf⟩
          by_cases h0 : t.val < r₂.val
          · exact Or.inl ⟨h0, hsf⟩
          · exact Or.inr ⟨not_lt.mp h0, hlt, hsf⟩
        · rintro (⟨h0, hsf⟩ | ⟨_, hlt, hsf⟩)
          · exact ⟨by omega, hsf⟩
          · exact ⟨hlt, hsf⟩
      have htail :
          (Finset.univ.filter (fun t : Fin N => r₁.val ≤ t.val ∧ t.val < q.val ∧ s t = false)).card =
          (Finset.univ.filter (fun t : Fin N₂ => r₂.val ≤ t.val ∧ t.val < r₂.val + (q.val - r₁.val) ∧ P₂.1.1 t = false)).card := by
        refine Finset.card_bij
          (fun t ht => ⟨r₂.val + (t.val - r₁.val), by have := (Finset.mem_filter.mp ht).2; omega⟩)
          ?_ ?_ ?_
        · intro t ht
          have ⟨hge, hlt, hsf⟩ := (Finset.mem_filter.mp ht).2
          have hnot : ¬ (t.val < r₁.val) := by omega
          rw [hs_def, dite_eq_right hnot] at hsf
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega, hsf⟩
        · intro a ha b hb heq
          have h1 := (Finset.mem_filter.mp ha).2.1
          have h2 := (Finset.mem_filter.mp hb).2.1
          have hv : r₂.val + (a.val - r₁.val) = r₂.val + (b.val - r₁.val) := Fin.mk.inj heq
          exact Fin.ext (by omega)
        · intro t ht
          have ⟨hge, hlt, hsf⟩ := (Finset.mem_filter.mp ht).2
          let t' : Fin N := ⟨r₁.val + (t.val - r₂.val), by omega⟩
          refine ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [t'], by simp [t']; omega, ?_⟩,
            Fin.ext (by simp [t']; omega)⟩
          have hnot : ¬ (t'.val < r₁.val) := by simp [t']
          rw [hs_def, dite_eq_right hnot]
          have hidx : (⟨r₂.val + (t'.val - r₁.val), by simp [t']; omega⟩ : Fin N₂) = t :=
            Fin.ext (by simp [t']; omega)
          rw [hidx]; exact hsf
      rw [hsplit_s, hsplit_2, he_le, htail]; omega
    have h1 := easts_add_norths s hq_le
    have h2 := easts_add_norths P₂.1.1 (by omega : r₂.val + (q.val - r₁.val) ≤ N₂)
    simp only [pathVertex]
    change (u₁ + (easts s q.val : ℤ), v₁ + (norths s q.val : ℤ)) =
      (u₂ + (easts P₂.1.1 (r₂.val + (q.val - r₁.val)) : ℤ),
       v₂ + (norths P₂.1.1 (r₂.val + (q.val - r₁.val)) : ℤ))
    ext <;> dsimp only <;> omega

/-- Source-ordering uniqueness: if sources move strictly right and strictly down and endpoints
strictly decrease, then every non-intersecting path family has `π = 1`. -/
lemma nonIntersecting_perm_eq_one {k : ℕ} {S : Fin k → ℤ × ℤ} {n : ℤ} {v : Fin k → ℤ}
    (hSu : ∀ i j : Fin k, i < j → (S i).1 < (S j).1)
    (hSn : ∀ i : Fin k, (S i).1 ≤ n)
    (hSv : ∀ i j : Fin k, i < j → (S j).2 < (S i).2)
    (hv : ∀ i j : Fin k, i < j → v j < v i)
    {π : Equiv.Perm (Fin k)}
    (P : ∀ i : Fin k, GoodPath (S i).1 (S i).2 n (v (π i)))
    (hni : IsNonIntersecting P) :
    π = 1 := by
  -- First show `hi(P j, u) < lo(P i, u)` for all `i < j` and `S_u j ≤ u ≤ n`!
  have hbelow : ∀ i j : Fin k, i < j → ∀ d : ℕ, d ≤ (n - (S j).1).toNat →
      colHi (S j).2 (P j).1 d < colLo (S i).2 (P i).1 (((S j).1 - (S i).1).toNat + d) := by
    intro i j hij d
    have hsu_ij : (S i).1 < (S j).1 := hSu i j hij
    have hsn_j : (S j).1 ≤ n := hSn j
    have hsv_ij : (S j).2 < (S i).2 := hSv i j hij
    have hdisj_col : ∀ t : ℕ, t ≤ (n - (S j).1).toNat →
        colLo (S j).2 (P j).1 t < colLo (S i).2 (P i).1 (((S j).1 - (S i).1).toNat + t) →
        colHi (S j).2 (P j).1 t < colLo (S i).2 (P i).1 (((S j).1 - (S i).1).toNat + t) := by
      intro t ht hlt
      by_contra hge
      push Not at hge
      -- Shared vertex `((S j).1 + t, colLo (S i).2 (P i).1 (((S j).1 - (S i).1).toNat + t))`!
      let u : ℤ := (S j).1 + (t : ℤ)
      let y : ℤ := colLo (S i).2 (P i).1 (((S j).1 - (S i).1).toNat + t)
      have hm1 : ∃ r₁, pathVertex (S i).1 (S i).2 (P i).1 r₁ = (u, y) := by
        rw [mem_pathVertex_iff]
        have hu1 : (u - (S i).1).toNat = ((S j).1 - (S i).1).toNat + t := by dsimp only [u]; omega
        rw [hu1]
        exact ⟨by omega, by omega, le_rfl, colLo_le_colHi _ _ (by omega)⟩
      have hm2 : ∃ r₂, pathVertex (S j).1 (S j).2 (P j).1 r₂ = (u, y) := by
        rw [mem_pathVertex_iff]
        have hu2 : (u - (S j).1).toNat = t := by dsimp only [u]; omega
        rw [hu2]
        exact ⟨by omega, by omega, le_of_lt hlt, hge⟩
      rcases hm1 with ⟨r₁, hr₁⟩
      rcases hm2 with ⟨r₂, hr₂⟩
      exact hni i j hij ⟨r₁, r₂, hr₁.trans hr₂.symm⟩
    induction d with
    | zero =>
      intro _
      refine hdisj_col 0 (Nat.zero_le _) ?_
      rw [colLo_zero]
      have hge_i : (S i).2 ≤ colLo (S i).2 (P i).1 (((S j).1 - (S i).1).toNat + 0) := by
        unfold colLo; split_ifs <;> omega
      omega
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      refine hdisj_col (d + 1) hd ?_
      rw [colLo_succ (S j).2 (P j).1 (by omega)]
      have hstep_i : colLo (S i).2 (P i).1 (((S j).1 - (S i).1).toNat + d) ≤
          colLo (S i).2 (P i).1 (((S j).1 - (S i).1).toNat + (d + 1)) := by
        have heq : ((S j).1 - (S i).1).toNat + (d + 1) = (((S j).1 - (S i).1).toNat + d) + 1 := by omega
        rw [heq, colLo_succ (S i).2 (P i).1 (by omega)]
        exact colLo_le_colHi (S i).2 (P i).1 (by omega)
      exact lt_of_lt_of_le hprev hstep_i
  -- At `u = n`, `v (π j) < v (π i)` for all `i < j`, so `π` is strictly monotone, hence `π = 1`!
  have hmono : StrictMono π := by
    intro i j hij
    have hsn_j := hSn j
    have hsu_ij := hSu i j hij
    have h1 := hbelow i j hij (n - (S j).1).toNat le_rfl
    have heq_i : ((S j).1 - (S i).1).toNat + (n - (S j).1).toNat = (n - (S i).1).toNat := by omega
    rw [heq_i, colHi_last] at h1
    have h2 : colLo (S i).2 (P i).1 (n - (S i).1).toNat ≤ (S i).2 + ((v (π i) - (S i).2).toNat : ℤ) := by
      rw [← colHi_last]; exact colLo_le_colHi _ _ le_rfl
    have hvi := (P i).2.2.1
    have hvj := (P j).2.2.1
    have hlt_v : v (π j) < v (π i) := by omega
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hgt
    · exact ne_of_lt hij (π.injective heq.symm)
    · exact absurd hlt_v (not_lt.mpr (le_of_lt (hv (π j) (π i) hgt)))
  have hperm_eq : ∀ i : Fin k, π i = i := fun i => by
    have hcard : ∀ m : Fin k, m.val ≤ (π m).val := fun m => by
      induction hm : m.val generalizing m with
      | zero => omega
      | succ d ih =>
        let m' : Fin k := ⟨d, by omega⟩
        have hlt : π m' < π m := hmono (show m'.val < m.val by simp [m']; omega)
        have hprev := ih m' rfl
        have : (π m').val < (π m).val := hlt
        omega
    have hcard_inv : ∀ m : Fin k, m.val ≤ (π.symm m).val := fun m => by
      have hsymm_mono : StrictMono π.symm := fun a b hab => by
        by_contra hnot
        rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hgt
        · exact ne_of_lt hab (π.symm.injective heq.symm)
        · exact not_lt.mpr (le_of_lt hab) (by simpa using hmono hgt)
      induction hm : m.val generalizing m with
      | zero => omega
      | succ d ih =>
        let m' : Fin k := ⟨d, by omega⟩
        have hlt : π.symm m' < π.symm m := hsymm_mono (show m'.val < m.val by simp [m']; omega)
        have hprev := ih m' rfl
        have : (π.symm m').val < (π.symm m).val := hlt
        omega
    have h1 := hcard i
    have h2 := hcard_inv (π i)
    rw [Equiv.symm_apply_apply] at h2
    exact Fin.ext (by omega)
  exact Equiv.ext hperm_eq

/-- **Lindstrom-Gessel-Viennot Lemma (`lgv_goodPaths`)**:
For ordered sources `S_0, ..., S_{k-1}` and strictly decreasing endpoints `v_0 > ... > v_{k-1}`,
the determinant of good-path counts equals the number of vertex-disjoint good-path tuples. -/
theorem lgv_goodPaths {k : ℕ} (S : Fin k → ℤ × ℤ) (n : ℤ) (v : Fin k → ℤ)
    (hSu : ∀ i j : Fin k, i < j → (S i).1 < (S j).1)
    (hSn : ∀ i : Fin k, (S i).1 ≤ n)
    (hSv : ∀ i j : Fin k, i < j → (S j).2 < (S i).2)
    (hv : ∀ i j : Fin k, i < j → v j < v i) :
    (Matrix.of fun i j : Fin k => (Fintype.card (GoodPath (S i).1 (S i).2 n (v j)) : ℚ)).det =
      (Fintype.card { P : ∀ i : Fin k, GoodPath (S i).1 (S i).2 n (v i) // IsNonIntersecting P } : ℚ) := by
  classical
  -- Step 1: Expand determinant as signed sum over `Σ π : Perm (Fin k), ∀ i, GoodPath (S i) (n, v (π i))`
  let Fam := Σ π : Equiv.Perm (Fin k), ∀ i : Fin k, GoodPath (S i).1 (S i).2 n (v (π i))
  have hdet_sum :
      (Matrix.of fun i j : Fin k => (Fintype.card (GoodPath (S i).1 (S i).2 n (v j)) : ℚ)).det =
      ∑ x : Fam, ((Equiv.Perm.sign x.1 : ℤ) : ℚ) := by
    rw [Matrix.det_apply]
    have hrow_perm : ∀ π : Equiv.Perm (Fin k),
        (∏ i : Fin k, (Fintype.card (GoodPath (S (π i)).1 (S (π i)).2 n (v i)) : ℚ)) =
        (∏ i : Fin k, (Fintype.card (GoodPath (S i).1 (S i).2 n (v (π.symm i))) : ℚ)) := fun π =>
      Fintype.prod_equiv π _ _ (fun i => by simp)
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    simp_rw [hrow_perm]
    refine Eq.trans
      (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _
        (fun π : Equiv.Perm (Fin k) => ((Equiv.Perm.sign π : ℤ) : ℚ) *
          ∏ i : Fin k, (Fintype.card (GoodPath (S i).1 (S i).2 n (v (π i))) : ℚ))
        (fun π => by simp [Equiv.Perm.sign_inv])) ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun π _ => ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul, Nat.cast_prod, mul_comm]
  rw [hdet_sum]
  -- Step 2: Partition `Fam` into `NonIntersecting` and `Intersecting`
  let GoodF := { x : Fam // IsNonIntersecting x.2 }
  let BadF := { x : Fam // ¬ IsNonIntersecting x.2 }
  have hpart : (∑ x : Fam, ((Equiv.Perm.sign x.1 : ℤ) : ℚ)) =
      (∑ x : GoodF, ((Equiv.Perm.sign x.1.1 : ℤ) : ℚ)) +
      (∑ x : BadF, ((Equiv.Perm.sign x.1.1 : ℤ) : ℚ)) := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Fam)
      (fun x : Fam => IsNonIntersecting x.2) (fun x : Fam => ((Equiv.Perm.sign x.1 : ℤ) : ℚ))
    rw [← h1]
    congr 1
    · exact Finset.sum_subtype (Finset.univ.filter _) (fun _ => by simp) _
    · exact Finset.sum_subtype (Finset.univ.filter _) (fun _ => by simp) _
  rw [hpart]
  -- Step 3: On `GoodF`, every element has `π = 1` (so sign = `1`), giving the target card!
  have hgood_sum : (∑ x : GoodF, ((Equiv.Perm.sign x.1.1 : ℤ) : ℚ)) =
      (Fintype.card { P : ∀ i : Fin k, GoodPath (S i).1 (S i).2 n (v i) // IsNonIntersecting P } : ℚ) := by
    have hsign1 : ∀ x : GoodF, ((Equiv.Perm.sign x.1.1 : ℤ) : ℚ) = 1 := fun x => by
      have h1 := nonIntersecting_perm_eq_one hSu hSn hSv hv x.1.2 x.2
      rw [h1]; simp
    simp_rw [hsign1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    congr 1
    refine Fintype.card_congr
      { toFun := fun x =>
          have h1 : x.1.1 = 1 := nonIntersecting_perm_eq_one hSu hSn hSv hv x.1.2 x.2
          ⟨fun i => cast (by rw [h1]; rfl) (x.1.2 i), by
            rcases x with ⟨⟨π, P⟩, hni⟩
            dsimp only at h1 ⊢
            subst h1
            exact hni⟩
        invFun := fun P => ⟨⟨1, P.1⟩, P.2⟩
        left_inv := fun x => by
          apply Subtype.ext
          have h1 : x.1.1 = 1 := nonIntersecting_perm_eq_one hSu hSn hSv hv x.1.2 x.2
          rcases x with ⟨⟨π, P⟩, hni⟩
          dsimp only at h1 ⊢
          subst h1; rfl
        right_inv := fun P => Subtype.ext rfl }
  -- Step 4: On `BadF`, construct a sign-reversing involution `ι : BadF → BadF`!
  have hbad_sum : (∑ x : BadF, ((Equiv.Perm.sign x.1.1 : ℤ) : ℚ)) = 0 := by
    -- Lexicographic order on collision triples `((u, v), (i, j))` via `Prod.Lex`
    let Tri := (ℤ ×ₗ ℤ) ×ₗ (Fin k ×ₗ Fin k)
    let toTri (w : ℤ × ℤ) (i j : Fin k) : Tri :=
      toLex (toLex (w.1, w.2), toLex (i, j))
    let hitsAt (x : Fam) (w : ℤ × ℤ) (i : Fin k) : Prop :=
      ∃ r : Fin ((n - (S i).1).toNat + (v (x.1 i) - (S i).2).toNat + 1),
        pathVertex (S i).1 (S i).2 (x.2 i).1 r = w
    -- Finite set of all collision triples of `x`
    let colSet (x : Fam) : Finset Tri :=
      (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).biUnion fun p =>
        (Finset.univ : Finset (Fin ((n - (S p.1).1).toNat + (v (x.1 p.1) - (S p.1).2).toNat + 1))).biUnion fun r₁ =>
          let w := pathVertex (S p.1).1 (S p.1).2 (x.2 p.1).1 r₁
          if hitsAt x w p.2 then {toTri w p.1 p.2} else ∅
    have hmem_colSet : ∀ (x : Fam) (w : ℤ × ℤ) (i j : Fin k),
        toTri w i j ∈ colSet x ↔ i < j ∧ hitsAt x w i ∧ hitsAt x w j := by
      intro x w i j
      simp only [colSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, b⟩, hab, r₁, hr⟩
        split_ifs at hr with h2
        · simp only [Finset.mem_singleton] at hr
          have hpair : (pathVertex (S a).1 (S a).2 (x.2 a).1 r₁ = w) ∧ a = i ∧ b = j := by
            have h1 := congrArg (fun t : Tri => (ofLex (ofLex t).1).1) hr
            have h2' := congrArg (fun t : Tri => (ofLex (ofLex t).1).2) hr
            have h3 := congrArg (fun t : Tri => (ofLex (ofLex t).2).1) hr
            have h4 := congrArg (fun t : Tri => (ofLex (ofLex t).2).2) hr
            exact ⟨Prod.ext h1.symm h2'.symm, h3.symm, h4.symm⟩
          rcases hpair with ⟨hw, rfl, rfl⟩
          exact ⟨hab, ⟨r₁, hw⟩, by rwa [hw] at h2⟩
        · exact absurd hr (Finset.notMem_empty _)
      · rintro ⟨hij, ⟨r₁, hr₁⟩, hj⟩
        refine ⟨(i, j), hij, r₁, ?_⟩
        rw [hr₁, ite_eq_left hj]; exact Finset.mem_singleton_self _
    have hcol_ne : ∀ x : BadF, (colSet x.1).Nonempty := fun x => by
      have hnot := x.2
      unfold IsNonIntersecting PathsIntersect at hnot
      push Not at hnot
      rcases hnot with ⟨i, j, hij, r₁, r₂, hmeet⟩
      let w := pathVertex (S i).1 (S i).2 (x.1.2 i).1 r₁
      exact ⟨toTri w i j, (hmem_colSet x.1 w i j).mpr ⟨hij, ⟨r₁, rfl⟩, ⟨r₂, hmeet.symm⟩⟩⟩
    -- Extract components from the minimum collision triple of `x : BadF`
    let minTri (x : BadF) : Tri := (colSet x.1).min' (hcol_ne x)
    let minW (x : BadF) : ℤ × ℤ := ofLex (ofLex (minTri x)).1
    let minI (x : BadF) : Fin k := (ofLex (ofLex (minTri x)).2).1
    let minJ (x : BadF) : Fin k := (ofLex (ofLex (minTri x)).2).2
    have hmin_spec : ∀ x : BadF,
        minI x < minJ x ∧ hitsAt x.1 (minW x) (minI x) ∧ hitsAt x.1 (minW x) (minJ x) := fun x => by
      have hmem := Finset.min'_mem (colSet x.1) (hcol_ne x)
      change toTri (minW x) (minI x) (minJ x) ∈ colSet x.1 at hmem
      exact (hmem_colSet x.1 (minW x) (minI x) (minJ x)).mp hmem
    -- Step-index monotonicity vs lex order on vertices!
    have hlex_step : ∀ {u₀ v₀ e : ℤ} (P : GoodPath u₀ v₀ n e)
        (r₁ r₂ : Fin ((n - u₀).toNat + (e - v₀).toNat + 1)),
        r₁ < r₂ →
        toLex (pathVertex u₀ v₀ P.1 r₁) < toLex (pathVertex u₀ v₀ P.1 r₂) := by
      intro u₀ v₀ e P r₁ r₂ hlt
      have he := easts_mono P.1.1 (le_of_lt hlt)
      have hn := norths_mono P.1.1 (le_of_lt hlt)
      have hs1 := easts_add_norths P.1.1 (Nat.le_of_lt_succ r₁.isLt)
      have hs2 := easts_add_norths P.1.1 (Nat.le_of_lt_succ r₂.isLt)
      have hr : r₁.val < r₂.val := hlt
      rw [Prod.Lex.lt_iff]
      simp only [ofLex_toLex, pathVertex]
      by_cases hstrict : easts P.1.1 r₁.val < easts P.1.1 r₂.val
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩
    -- Define the swapped `Fam` for any `x : BadF`
    let swapFam (x : BadF) : Fam :=
      let i := minI x
      let j := minJ x
      let r₁ := Classical.choose (hmin_spec x).2.1
      let r₂ := Classical.choose (hmin_spec x).2.2
      have hr₁ : pathVertex (S i).1 (S i).2 (x.1.2 i).1 r₁ = minW x :=
        Classical.choose_spec (hmin_spec x).2.1
      have hr₂ : pathVertex (S j).1 (S j).2 (x.1.2 j).1 r₂ = minW x :=
        Classical.choose_spec (hmin_spec x).2.2
      let π' := x.1.1 * Equiv.swap i j
      ⟨π', fun m =>
        if hmi : m = i then
          cast (by subst hmi; simp [π', Equiv.swap_apply_left])
            (swapGoodPath (x.1.2 i) (x.1.2 j) r₁ r₂ (hr₁.trans hr₂.symm))
        else if hmj : m = j then
          cast (by subst hmj; simp [π', Equiv.swap_apply_right])
            (swapGoodPath (x.1.2 j) (x.1.2 i) r₂ r₁ (hr₂.trans hr₁.symm))
        else
          cast (by simp [π', Equiv.swap_apply_of_ne_of_ne hmi hmj]) (x.1.2 m)⟩
    -- Key invariance: for every `w ≤_{lex} minW x` and every `m`, `hitsAt (swapFam x) w m ↔ hitsAt x.1 w m`!
    have hhits_le : ∀ (x : BadF) (w : ℤ × ℤ), toLex w ≤ toLex (minW x) →
        ∀ m : Fin k, hitsAt (swapFam x) w m ↔ hitsAt x.1 w m := by
      intro x w hwle m
      set i := minI x
      set j := minJ x
      set r₁ := Classical.choose (hmin_spec x).2.1
      set r₂ := Classical.choose (hmin_spec x).2.2
      have hr₁ : pathVertex (S i).1 (S i).2 (x.1.2 i).1 r₁ = minW x :=
        Classical.choose_spec (hmin_spec x).2.1
      have hr₂ : pathVertex (S j).1 (S j).2 (x.1.2 j).1 r₂ = minW x :=
        Classical.choose_spec (hmin_spec x).2.2
      have hcast_hits : ∀ (m' : Fin k) {e₁ e₂ : ℤ} (h : e₁ = e₂) (P : GoodPath (S m').1 (S m').2 n e₁),
          (∃ q, pathVertex (S m').1 (S m').2 (cast (by rw [h]) P : GoodPath (S m').1 (S m').2 n e₂).1 q = w) ↔
          (∃ q, pathVertex (S m').1 (S m').2 P.1 q = w) := by
        intro m' e₁ e₂ h P; subst h; rfl
      have hswap_hits_le : ∀ {u₁ v₁ u₂ v₂ e₁ e₂ : ℤ}
          (P₁ : GoodPath u₁ v₁ n e₁) (P₂ : GoodPath u₂ v₂ n e₂)
          (q₁ : Fin ((n - u₁).toNat + (e₁ - v₁).toNat + 1))
          (q₂ : Fin ((n - u₂).toNat + (e₂ - v₂).toNat + 1))
          (hmeet : pathVertex u₁ v₁ P₁.1 q₁ = pathVertex u₂ v₂ P₂.1 q₂)
          (hw1 : pathVertex u₁ v₁ P₁.1 q₁ = minW x),
          (∃ q, pathVertex u₁ v₁ (swapGoodPath P₁ P₂ q₁ q₂ hmeet).1 q = w) ↔
          (∃ q, pathVertex u₁ v₁ P₁.1 q = w) := by
        intro u₁ v₁ u₂ v₂ e₁ e₂ P₁ P₂ q₁ q₂ hmeet hw1
        constructor
        · rintro ⟨q, hq⟩
          have hvq := pathVertex_swapGoodPath P₁ P₂ q₁ q₂ hmeet q
          split_ifs at hvq with hle
          · exact ⟨⟨q.val, by have := q₁.isLt; omega⟩, hvq.symm.trans hq⟩
          · have hgt : q₂ < ⟨q₂.val + (q.val - q₁.val), by
                have := q.isLt; have hu₁ := P₁.2.1; have _hv₁ := P₁.2.2.1; have hu₂ := P₂.2.1; have hv₂ := P₂.2.2.1
                have hmu : u₁ + (easts P₁.1.1 q₁.val : ℤ) = u₂ + (easts P₂.1.1 q₂.val : ℤ) := congrArg Prod.fst hmeet
                have hmv : v₁ + (norths P₁.1.1 q₁.val : ℤ) = v₂ + (norths P₂.1.1 q₂.val : ℤ) := congrArg Prod.snd hmeet
                have he₂_le := easts_le_full P₂.1 (Nat.le_of_lt_succ q₂.isLt)
                have hn₂_le := norths_le_full P₂.1 (Nat.le_of_lt_succ q₂.isLt)
                have hsum₁ := easts_add_norths P₁.1.1 (Nat.le_of_lt_succ q₁.isLt)
                have hsum₂ := easts_add_norths P₂.1.1 (Nat.le_of_lt_succ q₂.isLt)
                omega⟩ := show q₂.val < q₂.val + (q.val - q₁.val) by omega
            have hlex := hlex_step P₂ _ _ hgt
            rw [← hvq, hq, ← hmeet, hw1] at hlex
            exact absurd (lt_of_lt_of_le hlex hwle) (lt_irrefl _)
        · rintro ⟨q, hq⟩
          have hqle : q.val ≤ q₁.val := by
            by_contra hgt
            have hlex := hlex_step P₁ q₁ q (show q₁.val < q.val by omega)
            rw [hw1, hq] at hlex
            exact absurd (lt_of_lt_of_le hlex hwle) (lt_irrefl _)
          have hq_lt : q.val < (n - u₁).toNat + (e₂ - v₁).toNat + 1 := by
            have := q₁.isLt; have hu₁ := P₁.2.1; have _hv₁ := P₁.2.2.1; have hu₂ := P₂.2.1; have hv₂ := P₂.2.2.1
            have hmu : u₁ + (easts P₁.1.1 q₁.val : ℤ) = u₂ + (easts P₂.1.1 q₂.val : ℤ) := congrArg Prod.fst hmeet
            have hmv : v₁ + (norths P₁.1.1 q₁.val : ℤ) = v₂ + (norths P₂.1.1 q₂.val : ℤ) := congrArg Prod.snd hmeet
            have he₂_le := easts_le_full P₂.1 (Nat.le_of_lt_succ q₂.isLt)
            have hn₂_le := norths_le_full P₂.1 (Nat.le_of_lt_succ q₂.isLt)
            have hsum₁ := easts_add_norths P₁.1.1 (Nat.le_of_lt_succ q₁.isLt)
            have hsum₂ := easts_add_norths P₂.1.1 (Nat.le_of_lt_succ q₂.isLt)
            omega
          refine ⟨⟨q.val, hq_lt⟩, ?_⟩
          have hvq := pathVertex_swapGoodPath P₁ P₂ q₁ q₂ hmeet ⟨q.val, hq_lt⟩
          rw [dite_eq_left hqle] at hvq
          exact hvq.trans hq
      by_cases hmi : m = i
      · subst hmi
        change (∃ q, pathVertex (S i).1 (S i).2 (if h : i = i then _ else _ : GoodPath _ _ _ _).1 q = w) ↔ _
        rw [dite_eq_left rfl]
        rw [hcast_hits i (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left])]
        exact hswap_hits_le (x.1.2 i) (x.1.2 j) r₁ r₂ (hr₁.trans hr₂.symm) hr₁
      · by_cases hmj : m = j
        · subst hmj
          change (∃ q, pathVertex (S j).1 (S j).2 (if h : j = i then _ else if h2 : j = j then _ else _ : GoodPath _ _ _ _).1 q = w) ↔ _
          rw [dite_eq_right hmi, dite_eq_left rfl]
          rw [hcast_hits j (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right])]
          exact hswap_hits_le (x.1.2 j) (x.1.2 i) r₂ r₁ (hr₂.trans hr₁.symm) hr₂
        · change (∃ q, pathVertex (S m).1 (S m).2 (if h : m = i then _ else if h2 : m = j then _ else _ : GoodPath _ _ _ _).1 q = w) ↔ _
          rw [dite_eq_right hmi, dite_eq_right hmj]
          exact hcast_hits m (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hmi hmj]) (x.1.2 m)
    -- `swapFam x` is still in `BadF` (shares `minW x` at `(minI x, minJ x)`)!
    have hswap_bad : ∀ x : BadF, ¬ IsNonIntersecting (swapFam x).2 := fun x hni => by
      have h1 := (hhits_le x (minW x) le_rfl (minI x)).mpr (hmin_spec x).2.1
      have h2 := (hhits_le x (minW x) le_rfl (minJ x)).mpr (hmin_spec x).2.2
      rcases h1 with ⟨r₁, hr₁⟩
      rcases h2 with ⟨r₂, hr₂⟩
      exact hni (minI x) (minJ x) (hmin_spec x).1 ⟨r₁, r₂, hr₁.trans hr₂.symm⟩
    let ι : BadF → BadF := fun x => ⟨swapFam x, hswap_bad x⟩
    have hι_perm : ∀ y : BadF, (ι y).1.1 = y.1.1 * Equiv.swap (minI y) (minJ y) := fun _ => rfl
    -- Key lemma: `minTri (ι x) = minTri x`!
    have hmin_inv : ∀ x : BadF, minTri (ι x) = minTri x := fun x => by
      apply le_antisymm
      · apply Finset.min'_le
        have h1 := (hhits_le x (minW x) le_rfl (minI x)).mpr (hmin_spec x).2.1
        have h2 := (hhits_le x (minW x) le_rfl (minJ x)).mpr (hmin_spec x).2.2
        exact (hmem_colSet (swapFam x) (minW x) (minI x) (minJ x)).mpr ⟨(hmin_spec x).1, h1, h2⟩
      · have hle_tri : minTri (ι x) ≤ minTri x := by
          apply Finset.min'_le
          have h1 := (hhits_le x (minW x) le_rfl (minI x)).mpr (hmin_spec x).2.1
          have h2 := (hhits_le x (minW x) le_rfl (minJ x)).mpr (hmin_spec x).2.2
          exact (hmem_colSet (swapFam x) (minW x) (minI x) (minJ x)).mpr ⟨(hmin_spec x).1, h1, h2⟩
        have hwle : toLex (minW (ι x)) ≤ toLex (minW x) := by
          rw [Prod.Lex.le_iff] at hle_tri
          rcases hle_tri with hlt | ⟨heq, _⟩
          · exact le_of_lt hlt
          · exact le_of_eq heq
        have hsp := hmin_spec (ι x)
        have h1 := (hhits_le x (minW (ι x)) hwle (minI (ι x))).mp hsp.2.1
        have h2 := (hhits_le x (minW (ι x)) hwle (minJ (ι x))).mp hsp.2.2
        exact Finset.min'_le (colSet x.1) (minTri (ι x))
          ((hmem_colSet x.1 (minW (ι x)) (minI (ι x)) (minJ (ι x))).mpr ⟨hsp.1, h1, h2⟩)
    -- `ι` is an involution (`ι (ι x) = x`)!
    have hinv : ∀ x : BadF, ι (ι x) = x := fun x => by
      have hmin_eq := hmin_inv x
      have hI_eq : minI (ι x) = minI x := congrArg (fun t : Tri => (ofLex (ofLex t).2).1) hmin_eq
      have hJ_eq : minJ (ι x) = minJ x := congrArg (fun t : Tri => (ofLex (ofLex t).2).2) hmin_eq
      have hW_eq : minW (ι x) = minW x := congrArg (fun t : Tri => ofLex (ofLex t).1) hmin_eq
      have hπ_eq : (ι (ι x)).1.1 = x.1.1 := by
        change (x.1.1 * Equiv.swap (minI x) (minJ x)) * Equiv.swap (minI (ι x)) (minJ (ι x)) = x.1.1
        rw [hI_eq, hJ_eq, mul_assoc, Equiv.swap_mul_self, mul_one]
      apply Subtype.ext
      refine Sigma.ext hπ_eq ?_
      -- Show HEq of path families by showing vertex-set / step-sequence equality at each `m`!
      have hheq_fun : ∀ (π₁ π₂ : Equiv.Perm (Fin k)) (hπ : π₁ = π₂)
          (F₁ : ∀ m, GoodPath (S m).1 (S m).2 n (v (π₁ m)))
          (F₂ : ∀ m, GoodPath (S m).1 (S m).2 n (v (π₂ m))),
          (∀ m, ∀ t : Fin ((n - (S m).1).toNat + (v (π₁ m) - (S m).2).toNat),
            (F₁ m).1.1 t = (F₂ m).1.1 ⟨t.val, by rw [← hπ]; exact t.isLt⟩) →
          HEq F₁ F₂ := by
        intro π₁ π₂ hπ F₁ F₂ hstep
        subst hπ
        apply heq_of_eq; funext m
        apply Subtype.ext; apply Subtype.ext; funext t
        exact hstep m t
      apply hheq_fun _ _ hπ_eq
      intro m t
      -- General one-step evaluation of `((ι y).1.2 m).1.1` for ANY `y : BadF` (avoids nested `ι (ι x)` unfolding!)
      have hstep_cast : ∀ (m' : Fin k) {a b : ℤ} (he : a = b) (P : GoodPath (S m').1 (S m').2 n a)
          (q' : Fin ((n - (S m').1).toNat + (b - (S m').2).toNat)),
          (cast (by rw [he]) P : GoodPath (S m').1 (S m').2 n b).1.1 q' =
            P.1.1 ⟨q'.val, by rw [he]; exact q'.isLt⟩ := by
        intro m' a b he P q'; subst he; rfl
      have hstep_congr : ∀ (y : BadF) {a b : Fin k} (hab : a = b)
          (q₁ : Fin ((n - (S a).1).toNat + (v (y.1.1 a) - (S a).2).toNat)),
          (y.1.2 a).1.1 q₁ = (y.1.2 b).1.1 ⟨q₁.val, by rw [← hab]; exact q₁.isLt⟩ := by
        intro y a b hab q₁; subst hab; rfl
      have hstep_congr_val : ∀ (y : BadF) {a b : Fin k} (hab : a = b)
          (q₁ : Fin ((n - (S a).1).toNat + (v (y.1.1 a) - (S a).2).toNat))
          (q₂ : Fin ((n - (S b).1).toNat + (v (y.1.1 b) - (S b).2).toNat)),
          q₁.val = q₂.val → (y.1.2 a).1.1 q₁ = (y.1.2 b).1.1 q₂ := by
        intro y a b hab q₁ q₂ hq; subst hab; exact congrArg (y.1.2 a).1.1 (Fin.ext hq)
      have hι_i_gen : ∀ (y : BadF)
          (q : Fin ((n - (S (minI y)).1).toNat + (v ((ι y).1.1 (minI y)) - (S (minI y)).2).toNat)),
          ((ι y).1.2 (minI y)).1.1 q =
          if hq : q.val < (Classical.choose (hmin_spec y).2.1).val then
            (y.1.2 (minI y)).1.1 ⟨q.val, by have := (Classical.choose (hmin_spec y).2.1).isLt; omega⟩
          else
            (y.1.2 (minJ y)).1.1 ⟨(Classical.choose (hmin_spec y).2.2).val +
              (q.val - (Classical.choose (hmin_spec y).2.1).val), by
              let r₁y := Classical.choose (hmin_spec y).2.1
              let r₂y := Classical.choose (hmin_spec y).2.2
              have hperm : (ι y).1.1 (minI y) = y.1.1 (minJ y) := by
                rw [hι_perm y, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
              have hqlt : q.val < (n - (S (minI y)).1).toNat + (v (y.1.1 (minJ y)) - (S (minI y)).2).toNat :=
                lt_of_lt_of_eq q.isLt (by rw [hperm])
              have hu₁ := (y.1.2 (minI y)).2.1; have _hv₁ := (y.1.2 (minI y)).2.2.1
              have hu₂ := (y.1.2 (minJ y)).2.1; have hv₂ := (y.1.2 (minJ y)).2.2.1
              have hr₁_y : pathVertex (S (minI y)).1 (S (minI y)).2 (y.1.2 (minI y)).1 r₁y = minW y :=
                Classical.choose_spec (hmin_spec y).2.1
              have hr₂_y : pathVertex (S (minJ y)).1 (S (minJ y)).2 (y.1.2 (minJ y)).1 r₂y = minW y :=
                Classical.choose_spec (hmin_spec y).2.2
              have hmu := congrArg Prod.fst (hr₁_y.trans hr₂_y.symm)
              have hmv := congrArg Prod.snd (hr₁_y.trans hr₂_y.symm)
              simp only [pathVertex] at hmu hmv
              have he₂_le := easts_le_full (y.1.2 (minJ y)).1 (Nat.le_of_lt_succ r₂y.isLt)
              have hn₂_le := norths_le_full (y.1.2 (minJ y)).1 (Nat.le_of_lt_succ r₂y.isLt)
              have hs1 := easts_add_norths (y.1.2 (minI y)).1.1 (Nat.le_of_lt_succ r₁y.isLt)
              have hs2 := easts_add_norths (y.1.2 (minJ y)).1.1 (Nat.le_of_lt_succ r₂y.isLt)
              change r₂y.val + (q.val - r₁y.val) < _
              omega⟩ := by
        intro y q
        change (if h : minI y = minI y then _ else _ : GoodPath _ _ _ _).1.1 q = _
        rw [dite_eq_left rfl]
        have heq_e : v (y.1.1 (minJ y)) = v ((y.1.1 * Equiv.swap (minI y) (minJ y)) (minI y)) := by
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        rw [hstep_cast (minI y) heq_e]
        rfl
      have hι_j_gen : ∀ (y : BadF)
          (q : Fin ((n - (S (minJ y)).1).toNat + (v ((ι y).1.1 (minJ y)) - (S (minJ y)).2).toNat)),
          ((ι y).1.2 (minJ y)).1.1 q =
          if hq : q.val < (Classical.choose (hmin_spec y).2.2).val then
            (y.1.2 (minJ y)).1.1 ⟨q.val, by have := (Classical.choose (hmin_spec y).2.2).isLt; omega⟩
          else
            (y.1.2 (minI y)).1.1 ⟨(Classical.choose (hmin_spec y).2.1).val +
              (q.val - (Classical.choose (hmin_spec y).2.2).val), by
              let r₁y := Classical.choose (hmin_spec y).2.1
              let r₂y := Classical.choose (hmin_spec y).2.2
              have hperm : (ι y).1.1 (minJ y) = y.1.1 (minI y) := by
                rw [hι_perm y, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
              have hqlt : q.val < (n - (S (minJ y)).1).toNat + (v (y.1.1 (minI y)) - (S (minJ y)).2).toNat :=
                lt_of_lt_of_eq q.isLt (by rw [hperm])
              have hu₁ := (y.1.2 (minI y)).2.1; have hv₁ := (y.1.2 (minI y)).2.2.1
              have hu₂ := (y.1.2 (minJ y)).2.1; have _hv₂ := (y.1.2 (minJ y)).2.2.1
              have hr₁_y : pathVertex (S (minI y)).1 (S (minI y)).2 (y.1.2 (minI y)).1 r₁y = minW y :=
                Classical.choose_spec (hmin_spec y).2.1
              have hr₂_y : pathVertex (S (minJ y)).1 (S (minJ y)).2 (y.1.2 (minJ y)).1 r₂y = minW y :=
                Classical.choose_spec (hmin_spec y).2.2
              have hmu := congrArg Prod.fst (hr₁_y.trans hr₂_y.symm)
              have hmv := congrArg Prod.snd (hr₁_y.trans hr₂_y.symm)
              simp only [pathVertex] at hmu hmv
              have he₁_le := easts_le_full (y.1.2 (minI y)).1 (Nat.le_of_lt_succ r₁y.isLt)
              have hn₁_le := norths_le_full (y.1.2 (minI y)).1 (Nat.le_of_lt_succ r₁y.isLt)
              have hs1 := easts_add_norths (y.1.2 (minI y)).1.1 (Nat.le_of_lt_succ r₁y.isLt)
              have hs2 := easts_add_norths (y.1.2 (minJ y)).1.1 (Nat.le_of_lt_succ r₂y.isLt)
              change r₁y.val + (q.val - r₂y.val) < _
              omega⟩ := by
        intro y q
        have hne : minJ y ≠ minI y := (ne_of_lt (hmin_spec y).1).symm
        change (if h : minJ y = minI y then _ else if h2 : minJ y = minJ y then _ else _ : GoodPath _ _ _ _).1.1 q = _
        rw [dite_eq_right hne, dite_eq_left rfl]
        have heq_e : v (y.1.1 (minI y)) = v ((y.1.1 * Equiv.swap (minI y) (minJ y)) (minJ y)) := by
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        rw [hstep_cast (minJ y) heq_e]
        rfl
      have hι_other_gen : ∀ (y : BadF) (m' : Fin k) (hm1 : m' ≠ minI y) (hm2 : m' ≠ minJ y)
          (q : Fin ((n - (S m').1).toNat + (v ((ι y).1.1 m') - (S m').2).toNat)),
          ((ι y).1.2 m').1.1 q =
            (y.1.2 m').1.1 ⟨q.val, by
              have hperm : (ι y).1.1 m' = y.1.1 m' := by
                rw [hι_perm y, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hm1 hm2]
              exact lt_of_lt_of_eq q.isLt (by rw [hperm])⟩ := by
        intro y m' hm1 hm2 q
        change (if h : m' = minI y then _ else if h2 : m' = minJ y then _ else _ : GoodPath _ _ _ _).1.1 q = _
        rw [dite_eq_right hm1, dite_eq_right hm2]
        have heq_e : v (y.1.1 m') = v ((y.1.1 * Equiv.swap (minI y) (minJ y)) m') := by
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hm1 hm2]
        exact hstep_cast m' heq_e (y.1.2 m') q
      have hr₁'_val : (Classical.choose (hmin_spec (ι x)).2.1).val = (Classical.choose (hmin_spec x).2.1).val := by
        let r₁ := Classical.choose (hmin_spec x).2.1
        let r₁' := Classical.choose (hmin_spec (ι x)).2.1
        have hr₁ : pathVertex (S (minI x)).1 (S (minI x)).2 (x.1.2 (minI x)).1 r₁ = minW x :=
          Classical.choose_spec (hmin_spec x).2.1
        have hr₁' : pathVertex (S (minI (ι x))).1 (S (minI (ι x))).2 ((ι x).1.2 (minI (ι x))).1 r₁' = minW (ι x) :=
          Classical.choose_spec (hmin_spec (ι x)).2.1
        have h1 := congrArg Prod.fst (hr₁'.trans (hW_eq.trans hr₁.symm))
        have h2 := congrArg Prod.snd (hr₁'.trans (hW_eq.trans hr₁.symm))
        simp only [pathVertex] at h1 h2
        have hS1 : (S (minI (ι x))).1 = (S (minI x)).1 := congrArg (fun a => (S a).1) hI_eq
        have hS2 : (S (minI (ι x))).2 = (S (minI x)).2 := congrArg (fun a => (S a).2) hI_eq
        have hs1 := easts_add_norths ((ι x).1.2 (minI (ι x))).1.1 (Nat.le_of_lt_succ r₁'.isLt)
        have hs2 := easts_add_norths (x.1.2 (minI x)).1.1 (Nat.le_of_lt_succ r₁.isLt)
        change r₁'.val = r₁.val
        omega
      have hr₂'_val : (Classical.choose (hmin_spec (ι x)).2.2).val = (Classical.choose (hmin_spec x).2.2).val := by
        let r₂ := Classical.choose (hmin_spec x).2.2
        let r₂' := Classical.choose (hmin_spec (ι x)).2.2
        have hr₂ : pathVertex (S (minJ x)).1 (S (minJ x)).2 (x.1.2 (minJ x)).1 r₂ = minW x :=
          Classical.choose_spec (hmin_spec x).2.2
        have hr₂' : pathVertex (S (minJ (ι x))).1 (S (minJ (ι x))).2 ((ι x).1.2 (minJ (ι x))).1 r₂' = minW (ι x) :=
          Classical.choose_spec (hmin_spec (ι x)).2.2
        have h1 := congrArg Prod.fst (hr₂'.trans (hW_eq.trans hr₂.symm))
        have h2 := congrArg Prod.snd (hr₂'.trans (hW_eq.trans hr₂.symm))
        simp only [pathVertex] at h1 h2
        have hS1 : (S (minJ (ι x))).1 = (S (minJ x)).1 := congrArg (fun a => (S a).1) hJ_eq
        have hS2 : (S (minJ (ι x))).2 = (S (minJ x)).2 := congrArg (fun a => (S a).2) hJ_eq
        have hs1 := easts_add_norths ((ι x).1.2 (minJ (ι x))).1.1 (Nat.le_of_lt_succ r₂'.isLt)
        have hs2 := easts_add_norths (x.1.2 (minJ x)).1.1 (Nat.le_of_lt_succ r₂.isLt)
        change r₂'.val = r₂.val
        omega
      by_cases hmi : m = minI x
      · have hmi' : m = minI (ι x) := hmi.trans hI_eq.symm
        rw [hstep_congr (ι (ι x)) hmi' t, hι_i_gen (ι x)]
        by_cases ht : t.val < (Classical.choose (hmin_spec (ι x)).2.1).val
        · rw [dite_eq_left ht, hstep_congr (ι x) hI_eq, hι_i_gen x, dite_eq_left (by dsimp only; omega)]
          exact hstep_congr_val x hmi.symm _ _ rfl
        · rw [dite_eq_right ht, hstep_congr (ι x) hJ_eq, hι_j_gen x, dite_eq_right (by dsimp only; omega)]
          exact hstep_congr_val x hmi.symm _ _ (by dsimp only; omega)
      · by_cases hmj : m = minJ x
        · have hmj' : m = minJ (ι x) := hmj.trans hJ_eq.symm
          rw [hstep_congr (ι (ι x)) hmj' t, hι_j_gen (ι x)]
          by_cases ht : t.val < (Classical.choose (hmin_spec (ι x)).2.2).val
          · rw [dite_eq_left ht, hstep_congr (ι x) hJ_eq, hι_j_gen x, dite_eq_left (by dsimp only; omega)]
            exact hstep_congr_val x hmj.symm _ _ rfl
          · rw [dite_eq_right ht, hstep_congr (ι x) hI_eq, hι_i_gen x, dite_eq_right (by dsimp only; omega)]
            exact hstep_congr_val x hmj.symm _ _ (by dsimp only; omega)
        · have hmi' : m ≠ minI (ι x) := by rw [hI_eq]; exact hmi
          have hmj' : m ≠ minJ (ι x) := by rw [hJ_eq]; exact hmj
          rw [hι_other_gen (ι x) m hmi' hmj' t, hι_other_gen x m hmi hmj]
    -- `ι` reverses the sign of `π`!
    have hsign_neg : ∀ x : BadF, ((Equiv.Perm.sign (ι x).1.1 : ℤ) : ℚ) = -((Equiv.Perm.sign x.1.1 : ℤ) : ℚ) := fun x => by
      change ((Equiv.Perm.sign (x.1.1 * Equiv.swap (minI x) (minJ x)) : ℤ) : ℚ) = _
      rw [map_mul, Equiv.Perm.sign_swap (ne_of_lt (hmin_spec x).1)]
      simp
    -- Involution kills the sum: `2 * S = ∑ (f x + f (ι x)) = 0`!
    let eι : BadF ≃ BadF := ⟨ι, ι, hinv, hinv⟩
    have hsum_eq : (∑ x : BadF, ((Equiv.Perm.sign x.1.1 : ℤ) : ℚ)) =
        ∑ x : BadF, ((Equiv.Perm.sign (ι x).1.1 : ℤ) : ℚ) :=
      (Fintype.sum_equiv eι _ _ (fun _ => rfl)).symm
    have hsum_neg : (∑ x : BadF, ((Equiv.Perm.sign (ι x).1.1 : ℤ) : ℚ)) =
        -(∑ x : BadF, ((Equiv.Perm.sign x.1.1 : ℤ) : ℚ)) := by
      simp_rw [hsign_neg, Finset.sum_neg_distrib]
    linarith
  rw [hgood_sum, hbad_sum, add_zero]

/-! ## Part 5: Bijection Between Filled Magog Trapezoids and Non-Intersecting Good Paths -/

/-- Shifted Magog sources `S_i = (i + 1 + cutoffVec k l i, 1 - i)` in 0-based `i : Fin k`. -/
def magogSource (k l : ℕ) (i : Fin k) : ℤ × ℤ :=
  (((i.val + 1 + cutoffVec k l i : ℕ) : ℤ), 1 - (i.val : ℤ))

/-- Strictly decreasing shifted endpoint coordinates `n + k - 2 ≥ w 0 > ... > w (k - 1) ≥ 0`. -/
abbrev StrictDecrEndpts (n k : ℕ) :=
  { w : Fin k → ℕ // (∀ i : Fin k, w i ≤ n + k - 2) ∧ ∀ i j : Fin k, i < j → w j < w i }

instance instFintypeStrictDecrEndpts (n k : ℕ) : Fintype (StrictDecrEndpts n k) := by
  let P : (Fin k → Fin (n + k - 2 + 1)) → Prop := fun w => ∀ i j : Fin k, i < j → (w j).val < (w i).val
  haveI : DecidablePred P := fun _ => inferInstanceAs (Decidable (∀ _ _ : Fin k, _))
  refine Fintype.ofEquiv { w : Fin k → Fin (n + k - 2 + 1) // P w } ?_
  refine
    { toFun := fun x =>
        ⟨fun i => (x.1 i).val,
         fun i => Nat.le_of_lt_succ (x.1 i).isLt,
         x.2⟩
      invFun := fun w =>
        ⟨fun i => ⟨w.1 i, Nat.lt_succ_of_le (w.2.1 i)⟩, w.2.2⟩
      left_inv := fun _ => Subtype.ext (funext fun _ => Fin.ext rfl)
      right_inv := fun _ => Subtype.ext (funext fun _ => rfl) }

lemma magogSource_u_strictMono {k l : ℕ} (i j : Fin k) (hij : i < j) :
    (magogSource k l i).1 < (magogSource k l j).1 := by
  have h1 : cutoffVec k l i ≤ cutoffVec k l j := by
    unfold cutoffVec
    have : i.val < j.val := hij
    split_ifs <;> omega
  simp only [magogSource]
  have : i.val < j.val := hij; omega

lemma magogSource_u_le_n {n k l : ℕ} (_hlk : l ≤ k) (hn : k + l + 1 ≤ n) (i : Fin k) :
    (magogSource k l i).1 ≤ (n : ℤ) := by
  simp only [magogSource]
  have hi : i.val < k := i.isLt
  unfold cutoffVec; split_ifs <;> omega

lemma magogSource_v_strictAnti {k l : ℕ} (i j : Fin k) (hij : i < j) :
    (magogSource k l j).2 < (magogSource k l i).2 := by
  simp only [magogSource]
  have : i.val < j.val := hij; omega

lemma mkMagogCell_eq {n k i₁ c₁ i₂ c₂ : ℕ}
    {hi1 : i₁ < k} {hc1 : c₁ < n} {h1 : i₁ + c₁ < n}
    {hi2 : i₂ < k} {hc2 : c₂ < n} {h2 : i₂ + c₂ < n}
    (hi : i₁ = i₂) (hc : c₁ = c₂) :
    mkMagogCell (n := n) (k := k) i₁ c₁ hi1 hc1 h1 = mkMagogCell i₂ c₂ hi2 hc2 h2 :=
  Subtype.ext (Prod.ext (Fin.ext hi) (Fin.ext hc))

def filledMagogEndpts {n k l : ℕ} (hn : k + l + 1 ≤ n)
    (m : FilledMagogTrapezoid n k l) : StrictDecrEndpts n k :=
    let wFun : Fin k → ℕ := fun i =>
      (m.1.entry (mkMagogCell i.val (n - 1 - i.val) i.isLt (by have := i.isLt; omega) (by have := i.isLt; omega)) - 1) +
        (k - 1 - i.val)
    have hw_le : ∀ i : Fin k, wFun i ≤ n + k - 2 := fun i => by
      have htop := magogTrapezoid_le_col_add_one m.1
        (mkMagogCell i.val (n - 1 - i.val) i.isLt (by have := i.isLt; omega) (by have := i.isLt; omega))
      dsimp only [mkMagogCell, wFun] at htop ⊢
      have := i.isLt; omega
    have hw_decr : ∀ i j : Fin k, i < j → wFun j < wFun i := by
      suffices hstep : ∀ (t : ℕ) (ht : t + 1 < k), wFun ⟨t + 1, ht⟩ < wFun ⟨t, by omega⟩ by
        intro i j hij
        induction hd : j.val - i.val generalizing j with
        | zero => have : i.val < j.val := hij; omega
        | succ d ih =>
          let j' : Fin k := ⟨j.val - 1, by omega⟩
          have h1 : wFun j < wFun j' := by
            have hj : j = ⟨j'.val + 1, by simp [j']; have := j.isLt; omega⟩ := Fin.ext (by simp [j']; omega)
            conv_lhs => rw [hj]
            exact hstep j'.val (by simp [j']; have := j.isLt; omega)
          by_cases hd0 : d = 0
          · have hij' : i = j' := Fin.ext (by simp [j']; have : i.val < j.val := hij; omega)
            rwa [hij']
          · exact lt_trans h1 (ih j' (show i.val < j'.val by simp [j']; have : i.val < j.val := hij; omega) (by simp [j']; omega))
      intro t ht
      have hcol := m.1.col_ge t (n - 1 - (t + 1)) ht (by omega) (by omega) (by omega)
      have hrow := m.1.row_le t (n - 1 - (t + 1)) (by omega) (by omega) (by omega) (by omega)
      have hcell : mkMagogCell (n := n) (k := k) t (n - 1 - (t + 1) + 1) (by omega) (by omega) (by omega) =
          mkMagogCell t (n - 1 - t) (by omega) (by omega) (by omega) :=
        mkMagogCell_eq rfl (by omega)
      rw [hcell] at hrow
      have hpos1 := m.1.pos (mkMagogCell (t + 1) (n - 1 - (t + 1)) ht (by omega) (by omega))
      have hpos2 := m.1.pos (mkMagogCell t (n - 1 - t) (by omega) (by omega) (by omega))
      dsimp only [wFun]; omega
    ⟨wFun, hw_le, hw_decr⟩

def filledMagogHeightSeq {n k l : ℕ} (hlk : l ≤ k) (hn : k + l + 1 ≤ n)
    (m : FilledMagogTrapezoid n k l) (i : Fin k) :
    HeightSeq ((n : ℤ) - (magogSource k l i).1).toNat
      ((((filledMagogEndpts hn m).1 i : ℤ) - ((k : ℤ) - 2)) - (magogSource k l i).2).toNat :=
      have hdx : ((n : ℤ) - (magogSource k l i).1).toNat = n - (i.val + 1 + cutoffVec k l i) := by
        have := magogSource_u_le_n hlk hn i; simp only [magogSource] at this ⊢; omega
      have hdy : ((((filledMagogEndpts hn m).1 i : ℤ) - ((k : ℤ) - 2)) - (magogSource k l i).2).toNat =
          m.1.entry (mkMagogCell i.val (n - 1 - i.val) i.isLt (by have := i.isLt; omega) (by have := i.isLt; omega)) - 1 := by
        simp only [filledMagogEndpts, magogSource]; have := i.isLt; omega
      ⟨fun t => m.1.entry (mkMagogCell i.val (cutoffVec k l i + t.val) i.isLt
          (by have := t.isLt; omega) (by have := t.isLt; omega)) - 1,
       fun t₁ t₂ hle => by
         suffices hgen : ∀ (d c : ℕ) (hc : i.val + (c + d) < n),
             m.1.entry (mkMagogCell i.val c i.isLt (by omega) (by omega)) ≤
             m.1.entry (mkMagogCell i.val (c + d) i.isLt (by omega) hc) by
           have h1 := hgen (t₂.val - t₁.val) (cutoffVec k l i + t₁.val) (by have := t₂.isLt; omega)
           have hc : mkMagogCell (n := n) (k := k) i.val (cutoffVec k l i + t₁.val + (t₂.val - t₁.val))
               i.isLt (by have := t₂.isLt; omega) (by have := t₂.isLt; omega) =
               mkMagogCell i.val (cutoffVec k l i + t₂.val) i.isLt (by have := t₂.isLt; omega) (by have := t₂.isLt; omega) :=
             mkMagogCell_eq rfl (by have : t₁.val ≤ t₂.val := hle; omega)
           rw [hc] at h1; dsimp only; omega
         intro d
         induction d with
         | zero => intro c _; exact le_rfl
         | succ d ih =>
           intro c hc
           have h1 := ih c (by omega)
           have h2 := m.1.row_le i.val (c + d) i.isLt (by omega) (by omega) (by omega)
           have hcell : mkMagogCell (n := n) (k := k) i.val (c + d + 1) i.isLt (by omega) (by omega) =
               mkMagogCell i.val (c + (d + 1)) i.isLt (by omega) hc :=
             mkMagogCell_eq rfl (by omega)
           rw [hcell] at h2
           exact le_trans h1 h2,
       fun t => by
         rw [hdy]
         suffices hgen : ∀ (d c : ℕ) (hc : i.val + (c + d) < n),
             m.1.entry (mkMagogCell i.val c i.isLt (by omega) (by omega)) ≤
             m.1.entry (mkMagogCell i.val (c + d) i.isLt (by omega) hc) by
           have h1 := hgen ((n - 1 - i.val) - (cutoffVec k l i + t.val)) (cutoffVec k l i + t.val)
             (by have := t.isLt; have := i.isLt; omega)
           have hc : mkMagogCell (n := n) (k := k) i.val
               (cutoffVec k l i + t.val + (n - 1 - i.val - (cutoffVec k l i + t.val)))
               i.isLt (by have := t.isLt; have := i.isLt; omega) (by have := t.isLt; have := i.isLt; omega) =
               mkMagogCell i.val (n - 1 - i.val) i.isLt (by have := i.isLt; omega) (by have := i.isLt; omega) :=
             mkMagogCell_eq rfl (by have := t.isLt; have := i.isLt; omega)
           rw [hc] at h1; dsimp only; omega
         intro d
         induction d with
         | zero => intro c _; exact le_rfl
         | succ d ih =>
           intro c hc
           have h1 := ih c (by omega)
           have h2 := m.1.row_le i.val (c + d) i.isLt (by omega) (by omega) (by omega)
           have hcell : mkMagogCell (n := n) (k := k) i.val (c + d + 1) i.isLt (by omega) (by omega) =
               mkMagogCell i.val (c + (d + 1)) i.isLt (by omega) hc :=
             mkMagogCell_eq rfl (by omega)
           rw [hcell] at h2
           exact le_trans h1 h2⟩

def filledMagogToPaths {n k l : ℕ} (hlk : l ≤ k) (hn : k + l + 1 ≤ n)
    (m : FilledMagogTrapezoid n k l) :
    Σ w : StrictDecrEndpts n k,
      { P : ∀ i : Fin k, GoodPath (magogSource k l i).1 (magogSource k l i).2
          (n : ℤ) ((w.1 i : ℤ) - ((k : ℤ) - 2)) // IsNonIntersecting P } :=
    let w := filledMagogEndpts hn m
    let mkH := filledMagogHeightSeq hlk hn m
    let P : ∀ i : Fin k, GoodPath (magogSource k l i).1 (magogSource k l i).2
        (n : ℤ) ((w.1 i : ℤ) - ((k : ℤ) - 2)) := fun i =>
      ⟨heightToStep (mkH i),
       magogSource_u_le_n hlk hn i,
       by simp only [w, filledMagogEndpts, magogSource]; have := i.isLt; omega,
       (isGoodPath_iff_colHi _ _ _).mpr fun t ht => by
         have hdx : ((n : ℤ) - (magogSource k l i).1).toNat = n - (i.val + 1 + cutoffVec k l i) := by
           have := magogSource_u_le_n hlk hn i; simp only [magogSource] at this ⊢; omega
         have hst : stepToHeight (heightToStep (mkH i)) = mkH i :=
           (stepPathEquivHeightSeq _ _).right_inv (mkH i)
         unfold colHi; rw [hst]
         split_ifs with hlt
         · have htop := magogTrapezoid_le_col_add_one m.1
             (mkMagogCell i.val (cutoffVec k l i + t) i.isLt (by omega) (by omega))
           dsimp only [mkH, filledMagogHeightSeq, mkMagogCell, magogSource] at htop ⊢; omega
         · have htop := magogTrapezoid_le_col_add_one m.1
             (mkMagogCell i.val (n - 1 - i.val) i.isLt (by have := i.isLt; omega) (by have := i.isLt; omega))
           dsimp only [w, filledMagogEndpts, mkMagogCell, magogSource] at htop ⊢
           have := i.isLt; omega⟩
    -- Non-intersection: at every shared abscissa `u`, `colHi (P j) < colLo (P i)`!
    have hni : IsNonIntersecting P := by
      -- First prove adjacent separation `colHi (P (t+1)) < colLo (P t)` at every `u ∈ [u₀(t+1), n]`
      have hadj : ∀ (a : ℕ) (ha1 : a + 1 < k) (u : ℤ),
          (magogSource k l ⟨a + 1, ha1⟩).1 ≤ u → u ≤ (n : ℤ) →
          colHi (magogSource k l ⟨a + 1, ha1⟩).2 (P ⟨a + 1, ha1⟩).1 (u - (magogSource k l ⟨a + 1, ha1⟩).1).toNat <
          colLo (magogSource k l ⟨a, by omega⟩).2 (P ⟨a, by omega⟩).1 (u - (magogSource k l ⟨a, by omega⟩).1).toNat := by
        intro a ha1 u hu1 hu2
        let i0 : Fin k := ⟨a, by omega⟩
        let i1 : Fin k := ⟨a + 1, ha1⟩
        change (magogSource k l i1).1 ≤ u at hu1
        have hs0 : (magogSource k l i0).1 = (a : ℤ) + 1 + (cutoffVec k l i0 : ℤ) := by
          simp only [magogSource, i0]; omega
        have hs1 : (magogSource k l i1).1 = (a : ℤ) + 2 + (cutoffVec k l i1 : ℤ) := by
          simp only [magogSource, i1]; omega
        have hst0 : stepToHeight (P i0).1 = mkH i0 := (stepPathEquivHeightSeq _ _).right_inv (mkH i0)
        have hst1 : stepToHeight (P i1).1 = mkH i1 := (stepPathEquivHeightSeq _ _).right_inv (mkH i1)
        have hsu : (magogSource k l i0).1 < (magogSource k l i1).1 := magogSource_u_strictMono i0 i1 (show a < a + 1 by omega)
        have hsn0 := magogSource_u_le_n hlk hn i0
        have hsn1 := magogSource_u_le_n hlk hn i1
        -- Set `c = (u - (a + 2)).toNat`: shared column `c` with `cutoffVec i1 ≤ c ≤ n - 2 - a`!
        set c : ℕ := (u - ((a + 2 : ℕ) : ℤ)).toNat
        have hfc : cutoffVec k l i1 ≤ c := by omega
        have hfc0 : cutoffVec k l i0 ≤ c := by
          have : cutoffVec k l i0 ≤ cutoffVec k l i1 := by
            unfold cutoffVec; dsimp only [i0, i1]; split_ifs <;> omega
          omega
        have hc_le : c ≤ n - 2 - a := by omega
        have hcol_ineq := m.1.col_ge a c ha1 (by omega) (by omega) (by omega)
        have hpos0 := m.1.pos (mkMagogCell a c (by omega) (by omega) (by omega))
        have hpos1 := m.1.pos (mkMagogCell (a + 1) c ha1 (by omega) (by omega))
        have ht0_pos : (u - (magogSource k l i0).1).toNat ≠ 0 := by omega
        have ht0_sub : (u - (magogSource k l i0).1).toNat - 1 < ((n : ℤ) - (magogSource k l i0).1).toNat := by omega
        have hlo_eq : colLo (magogSource k l i0).2 (P i0).1 (u - (magogSource k l i0).1).toNat =
            (m.1.entry (mkMagogCell a c (by omega) (by omega) (by omega)) : ℤ) - (a : ℤ) := by
          unfold colLo
          rw [ite_eq_right ht0_pos, dite_eq_left ht0_sub, hst0]
          have hce : cutoffVec k l i0 + ((u - (magogSource k l i0).1).toNat - 1) = c := by omega
          have hcell : mkMagogCell (n := n) (k := k) a (cutoffVec k l i0 + ((u - (magogSource k l i0).1).toNat - 1))
              (by omega) (by omega) (by omega) = mkMagogCell a c (by omega) (by omega) (by omega) :=
            mkMagogCell_eq rfl hce
          change (1 - (a : ℤ)) + ((m.1.entry (mkMagogCell a (cutoffVec k l i0 + ((u - (magogSource k l i0).1).toNat - 1))
            (by omega) (by omega) (by omega)) - 1 : ℕ) : ℤ) = _
          rw [hcell]; omega
        have hhi_eq : colHi (magogSource k l i1).2 (P i1).1 (u - (magogSource k l i1).1).toNat =
            (m.1.entry (mkMagogCell (a + 1) c ha1 (by omega) (by omega)) : ℤ) - ((a + 1 : ℕ) : ℤ) := by
          unfold colHi; rw [hst1]
          by_cases hlt : (u - (magogSource k l i1).1).toNat < ((n : ℤ) - (magogSource k l i1).1).toNat
          · rw [dite_eq_left hlt]
            have hce : cutoffVec k l i1 + (u - (magogSource k l i1).1).toNat = c := by omega
            have hcell : mkMagogCell (n := n) (k := k) (a + 1) (cutoffVec k l i1 + (u - (magogSource k l i1).1).toNat)
                ha1 (by omega) (by omega) = mkMagogCell (a + 1) c ha1 (by omega) (by omega) :=
              mkMagogCell_eq rfl hce
            change (1 - ((a + 1 : ℕ) : ℤ)) + ((m.1.entry (mkMagogCell (a + 1) (cutoffVec k l i1 + (u - (magogSource k l i1).1).toNat)
              ha1 (by omega) (by omega)) - 1 : ℕ) : ℤ) = _
            rw [hcell]; omega
          · rw [dite_eq_right hlt]
            have hce : c = n - 1 - (a + 1) := by omega
            have hcell : mkMagogCell (n := n) (k := k) (a + 1) (n - 1 - (a + 1)) ha1 (by omega) (by omega) =
                mkMagogCell (a + 1) c ha1 (by omega) (by omega) :=
              mkMagogCell_eq rfl (by omega)
            change (1 - ((a + 1 : ℕ) : ℤ)) + (((((m.1.entry (mkMagogCell (a + 1) (n - 1 - (a + 1)) ha1 (by omega) (by omega)) - 1) +
              (k - 1 - (a + 1)) : ℕ) : ℤ) - ((k : ℤ) - 2) - (1 - ((a + 1 : ℕ) : ℤ))).toNat : ℤ) = _
            rw [hcell]; omega
        change colHi (magogSource k l i1).2 (P i1).1 (u - (magogSource k l i1).1).toNat <
          colLo (magogSource k l i0).2 (P i0).1 (u - (magogSource k l i0).1).toNat
        rw [hlo_eq, hhi_eq]; omega
      -- Now chain `hadj` for any `i < j`: at any shared vertex `(u, y)`, `colHi (P j) < colLo (P i)`!
      intro i j hij ⟨r₁, r₂, hmeet⟩
      let pt := pathVertex (magogSource k l i).1 (magogSource k l i).2 (P i).1 r₁
      have hm1 := (mem_pathVertex_iff _ _ (P i).1 pt.1 pt.2).mp ⟨r₁, rfl⟩
      have hm2 := (mem_pathVertex_iff _ _ (P j).1 pt.1 pt.2).mp ⟨r₂, hmeet.symm⟩
      have hu2 : pt.1 ≤ (n : ℤ) := by
        have := magogSource_u_le_n hlk hn j; omega
      have hchain : ∀ (d : ℕ) (a b : Fin k), a.val + d + 1 = b.val → b ≤ j →
          colHi (magogSource k l b).2 (P b).1 (pt.1 - (magogSource k l b).1).toNat <
          colLo (magogSource k l a).2 (P a).1 (pt.1 - (magogSource k l a).1).toNat := by
        intro d
        induction d with
        | zero =>
          intro a b hab hbj
          have ha1 : a.val + 1 < k := by have := b.isLt; omega
          have hb : b = ⟨a.val + 1, ha1⟩ := Fin.ext (by dsimp only; omega)
          have hsu_bj : (magogSource k l b).1 ≤ (magogSource k l j).1 := by
            rcases eq_or_lt_of_le hbj with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (magogSource_u_strictMono b j hlt)
          rw [hb] at hsu_bj ⊢
          exact hadj a.val ha1 pt.1 (le_trans hsu_bj hm2.1) hu2
        | succ d ih =>
          intro a b hab hbj
          have ha1 : a.val + 1 < k := by have := b.isLt; omega
          let mid : Fin k := ⟨a.val + 1, ha1⟩
          have hmid_lt_b : mid < b := show a.val + 1 < b.val by omega
          have h1 := ih mid b (by simp [mid]; omega) hbj
          have hsu_mid : (magogSource k l mid).1 ≤ (magogSource k l j).1 :=
            le_of_lt (magogSource_u_strictMono mid j (lt_of_lt_of_le hmid_lt_b hbj))
          have h2 := hadj a.val ha1 pt.1 (le_trans hsu_mid hm2.1) hu2
          have hlo_le_hi : colLo (magogSource k l mid).2 (P mid).1 (pt.1 - (magogSource k l mid).1).toNat ≤
              colHi (magogSource k l mid).2 (P mid).1 (pt.1 - (magogSource k l mid).1).toNat :=
            colLo_le_colHi _ _ (by omega)
          exact lt_of_lt_of_le h1 (le_trans hlo_le_hi (le_of_lt h2))
      have hij_v : i.val < j.val := hij
      have hlt_all := hchain (j.val - i.val - 1) i j (by omega) le_rfl
      omega
    ⟨w, P, hni⟩

def pathsToFilledMagog {n k l : ℕ} (hlk : l ≤ k) (hn : k + l + 1 ≤ n)
    (x : Σ w : StrictDecrEndpts n k,
      { P : ∀ i : Fin k, GoodPath (magogSource k l i).1 (magogSource k l i).2
          (n : ℤ) ((w.1 i : ℤ) - ((k : ℤ) - 2)) // IsNonIntersecting P }) :
    FilledMagogTrapezoid n k l :=
    let _w := x.1
    let P := x.2.1
    let hni := x.2.2
    -- Helper: recover entry `(i, c)` as `1` for `c < cutoffVec k l i` and `colHi + i` for `c ≥ cutoffVec k l i`
    let entryFn (p : MagogCell n k) : ℕ :=
      let i := p.1.1
      let c := p.1.2.val
      if hc : c < cutoffVec k l i then 1
      else (colHi (magogSource k l i).2 (P i).1 (c - cutoffVec k l i) + (i.val : ℤ)).toNat
    have hcolHi_ge : ∀ (i : Fin k) (t : ℕ), 1 - (i.val : ℤ) ≤ colHi (magogSource k l i).2 (P i).1 t := fun i t => by
      have h1 := colLo_le_colHi (magogSource k l i).2 (P i).1 (t := 0) (Nat.zero_le _)
      have h2 := colHi_mono (magogSource k l i).2 (P i).1 (Nat.zero_le t)
      rw [colLo_zero] at h1
      simp only [magogSource] at h1
      exact le_trans h1 h2
    -- Adjacent path separation from `hni` (same discrete IVT argument as `nonIntersecting_perm_eq_one`!)
    have hsep : ∀ (a : ℕ) (ha1 : a + 1 < k) (d : ℕ),
        d ≤ ((n : ℤ) - (magogSource k l ⟨a + 1, ha1⟩).1).toNat →
        colHi (magogSource k l ⟨a + 1, ha1⟩).2 (P ⟨a + 1, ha1⟩).1 d <
        colLo (magogSource k l ⟨a, by omega⟩).2 (P ⟨a, by omega⟩).1
          (((magogSource k l ⟨a + 1, ha1⟩).1 - (magogSource k l ⟨a, by omega⟩).1).toNat + d) := by
      intro a ha1 d
      let i0 : Fin k := ⟨a, by omega⟩
      let i1 : Fin k := ⟨a + 1, ha1⟩
      have hij : i0 < i1 := show a < a + 1 by omega
      have hsu : (magogSource k l i0).1 < (magogSource k l i1).1 := magogSource_u_strictMono i0 i1 hij
      have hsn0 : (magogSource k l i0).1 ≤ (n : ℤ) := magogSource_u_le_n hlk hn i0
      have hsn1 : (magogSource k l i1).1 ≤ (n : ℤ) := magogSource_u_le_n hlk hn i1
      have hsv : (magogSource k l i1).2 < (magogSource k l i0).2 := magogSource_v_strictAnti i0 i1 hij
      have hdisj_col : ∀ t : ℕ, t ≤ ((n : ℤ) - (magogSource k l i1).1).toNat →
          colLo (magogSource k l i1).2 (P i1).1 t <
          colLo (magogSource k l i0).2 (P i0).1 (((magogSource k l i1).1 - (magogSource k l i0).1).toNat + t) →
          colHi (magogSource k l i1).2 (P i1).1 t <
          colLo (magogSource k l i0).2 (P i0).1 (((magogSource k l i1).1 - (magogSource k l i0).1).toNat + t) := by
        intro t ht hlt
        by_contra hge
        push Not at hge
        let u : ℤ := (magogSource k l i1).1 + (t : ℤ)
        let y : ℤ := colLo (magogSource k l i0).2 (P i0).1 (((magogSource k l i1).1 - (magogSource k l i0).1).toNat + t)
        have hm1 : ∃ r₁, pathVertex (magogSource k l i0).1 (magogSource k l i0).2 (P i0).1 r₁ = (u, y) := by
          rw [mem_pathVertex_iff]
          have hu1 : (u - (magogSource k l i0).1).toNat = ((magogSource k l i1).1 - (magogSource k l i0).1).toNat + t := by
            dsimp only [u]; omega
          rw [hu1]; exact ⟨by omega, by omega, le_rfl, colLo_le_colHi _ _ (by omega)⟩
        have hm2 : ∃ r₂, pathVertex (magogSource k l i1).1 (magogSource k l i1).2 (P i1).1 r₂ = (u, y) := by
          rw [mem_pathVertex_iff]
          have hu2 : (u - (magogSource k l i1).1).toNat = t := by dsimp only [u]; omega
          rw [hu2]; exact ⟨by omega, by omega, le_of_lt hlt, hge⟩
        rcases hm1 with ⟨r₁, hr₁⟩
        rcases hm2 with ⟨r₂, hr₂⟩
        exact hni i0 i1 hij ⟨r₁, r₂, hr₁.trans hr₂.symm⟩
      change d ≤ ((n : ℤ) - (magogSource k l i1).1).toNat →
        colHi (magogSource k l i1).2 (P i1).1 d <
        colLo (magogSource k l i0).2 (P i0).1 (((magogSource k l i1).1 - (magogSource k l i0).1).toNat + d)
      induction d with
      | zero =>
        intro _
        refine hdisj_col 0 (Nat.zero_le _) ?_
        rw [colLo_zero]
        have hge_i : (magogSource k l i0).2 ≤
            colLo (magogSource k l i0).2 (P i0).1 (((magogSource k l i1).1 - (magogSource k l i0).1).toNat + 0) := by
          unfold colLo; split_ifs <;> omega
        omega
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        refine hdisj_col (d + 1) hd ?_
        rw [colLo_succ _ (P i1).1 (by omega)]
        have hstep_i : colLo (magogSource k l i0).2 (P i0).1 (((magogSource k l i1).1 - (magogSource k l i0).1).toNat + d) ≤
            colLo (magogSource k l i0).2 (P i0).1 (((magogSource k l i1).1 - (magogSource k l i0).1).toNat + (d + 1)) := by
          have heq : ((magogSource k l i1).1 - (magogSource k l i0).1).toNat + (d + 1) =
              (((magogSource k l i1).1 - (magogSource k l i0).1).toNat + d) + 1 := by omega
          rw [heq, colLo_succ _ (P i0).1 (by omega)]
          exact colLo_le_colHi _ _ (by omega)
        exact lt_of_lt_of_le hprev hstep_i
    ⟨{ entry := entryFn
       pos := fun p => by
         dsimp only [entryFn]
         split_ifs
         · exact le_rfl
         · have hge := hcolHi_ge p.1.1 (p.1.2.val - cutoffVec k l p.1.1); omega
       row_le := fun i c hi hc1 h1 h2 => by
         dsimp only [entryFn, mkMagogCell]
         split_ifs with hlt1 hlt2 hlt2
         · exact le_rfl
         · have hge := hcolHi_ge ⟨i, hi⟩ (c + 1 - cutoffVec k l ⟨i, hi⟩); dsimp only at hge; omega
         · omega
         · have hmono := colHi_mono (magogSource k l ⟨i, hi⟩).2 (P ⟨i, hi⟩).1
             (show c - cutoffVec k l ⟨i, hi⟩ ≤ c + 1 - cutoffVec k l ⟨i, hi⟩ by omega)
           have hge1 := hcolHi_ge ⟨i, hi⟩ (c - cutoffVec k l ⟨i, hi⟩)
           have hge2 := hcolHi_ge ⟨i, hi⟩ (c + 1 - cutoffVec k l ⟨i, hi⟩)
           dsimp only at hge1 hge2; omega
       col_ge := fun i c hi1 hc h1 h2 => by
         dsimp only [entryFn, mkMagogCell]
         split_ifs with hlt1 hlt2 hlt2
         · exact le_rfl
         · have hge := hcolHi_ge ⟨i, by omega⟩ (c - cutoffVec k l ⟨i, by omega⟩); dsimp only at hge; omega
         · exfalso
           have hcf : cutoffVec k l ⟨i, by omega⟩ ≤ cutoffVec k l ⟨i + 1, hi1⟩ := by
             unfold cutoffVec; dsimp only; split_ifs <;> omega
           omega
         · let i0 : Fin k := ⟨i, by omega⟩
           let i1 : Fin k := ⟨i + 1, hi1⟩
           have hsn1 := magogSource_u_le_n hlk hn i1
           have hd_le : c - cutoffVec k l i1 ≤ ((n : ℤ) - (magogSource k l i1).1).toNat := by
             simp only [magogSource, i1] at hsn1 ⊢; omega
           have hs := hsep i hi1 (c - cutoffVec k l i1) hd_le
           have hidx_eq : ((magogSource k l i1).1 - (magogSource k l i0).1).toNat + (c - cutoffVec k l i1) =
               (c - cutoffVec k l i0) + 1 := by
             have hcf : cutoffVec k l i0 ≤ cutoffVec k l i1 := by
               unfold cutoffVec; dsimp only [i0, i1]; split_ifs <;> omega
             have hge1 : cutoffVec k l i1 ≤ c := Nat.le_of_not_lt hlt1
             have hge0 : cutoffVec k l i0 ≤ c := Nat.le_of_not_lt hlt2
             simp only [magogSource, i0, i1] at hcf hge1 hge0 ⊢; omega
           have hsn0 := magogSource_u_le_n hlk hn i0
           have hlt_dx0 : c - cutoffVec k l i0 < ((n : ℤ) - (magogSource k l i0).1).toNat := by
             simp only [magogSource, i0] at hsn0 ⊢; omega
           change colHi (magogSource k l i1).2 (P i1).1 (c - cutoffVec k l i1) <
             colLo (magogSource k l i0).2 (P i0).1 (((magogSource k l i1).1 - (magogSource k l i0).1).toNat + (c - cutoffVec k l i1)) at hs
           rw [hidx_eq, colLo_succ _ (P i0).1 hlt_dx0] at hs
           have hge0 := hcolHi_ge i0 (c - cutoffVec k l i0)
           have hge1 := hcolHi_ge i1 (c - cutoffVec k l i1)
           dsimp only [i0, i1] at hs hge0 hge1 ⊢
           omega
       top_le := fun hk c hc => by
         dsimp only [entryFn, mkMagogCell]
         split_ifs with hlt
         · omega
         · have hgood := (isGoodPath_iff_colHi _ _ _).mp (P ⟨0, hk⟩).2.2.2
           have hsn0 := magogSource_u_le_n hlk hn ⟨0, hk⟩
           have ht_le : c - cutoffVec k l ⟨0, hk⟩ ≤ ((n : ℤ) - (magogSource k l ⟨0, hk⟩).1).toNat := by
             simp only [magogSource] at hsn0 ⊢; omega
           have h1 := hgood (c - cutoffVec k l ⟨0, hk⟩) ht_le
           have h2 := hcolHi_ge ⟨0, hk⟩ (c - cutoffVec k l ⟨0, hk⟩)
           have hs1 : (magogSource k l ⟨0, hk⟩).1 = (1 + cutoffVec k l ⟨0, hk⟩ : ℕ) := by
             simp only [magogSource]
           dsimp only at h1 h2 ⊢; omega },
     fun p hp => by dsimp only [entryFn]; rw [dite_eq_left hp]⟩

lemma filledMagogToPaths_left_inv {n k l : ℕ} (hlk : l ≤ k) (hn : k + l + 1 ≤ n)
    (m : FilledMagogTrapezoid n k l) :
    pathsToFilledMagog hlk hn (filledMagogToPaths hlk hn m) = m := by
  apply Subtype.ext; ext ⟨⟨i, c⟩, hic⟩
  dsimp only at hic ⊢
  change (if hc : c.val < cutoffVec k l i then 1
    else (colHi (magogSource k l i).2 ((filledMagogToPaths hlk hn m).2.1 i).1
      (c.val - cutoffVec k l i) + (i.val : ℤ)).toNat) = m.1.entry ⟨(i, c), hic⟩
  split_ifs with hlt
  · exact (m.2 ⟨(i, c), hic⟩ hlt).symm
  · have hdx : ((n : ℤ) - (magogSource k l i).1).toNat = n - (i.val + 1 + cutoffVec k l i) := by
      have := magogSource_u_le_n hlk hn i; simp only [magogSource] at this ⊢; omega
    have hpos := m.1.pos ⟨(i, c), hic⟩
    by_cases hlast : c.val - cutoffVec k l i < ((n : ℤ) - (magogSource k l i).1).toNat
    · unfold colHi
      rw [dite_eq_left hlast]
      have hst : (stepToHeight ((filledMagogToPaths hlk hn m).2.1 i).1).1 ⟨c.val - cutoffVec k l i, hlast⟩ =
          m.1.entry (mkMagogCell i.val (cutoffVec k l i + (c.val - cutoffVec k l i))
            i.isLt (by omega) (by omega)) - 1 := by
        change (stepToHeight (heightToStep (filledMagogHeightSeq hlk hn m i))).1 _ = _
        rw [stepToHeight_heightToStep]; rfl
      rw [hst]
      have hcell : mkMagogCell (n := n) (k := k) i.val (cutoffVec k l i + (c.val - cutoffVec k l i))
          i.isLt (by omega) (by omega) = ⟨(i, c), hic⟩ := by
        apply Subtype.ext; exact Prod.ext rfl (Fin.ext (by dsimp only [mkMagogCell]; omega))
      dsimp only [magogSource]
      rw [hcell]; omega
    · unfold colHi
      rw [dite_eq_right hlast]
      have hdy_eq : ((((filledMagogToPaths hlk hn m).1.1 i : ℤ) - ((k : ℤ) - 2)) - (magogSource k l i).2).toNat =
          m.1.entry (mkMagogCell i.val (n - 1 - i.val) i.isLt (by have := i.isLt; omega) (by have := i.isLt; omega)) - 1 := by
        change (((((m.1.entry (mkMagogCell i.val (n - 1 - i.val) i.isLt (by have := i.isLt; omega) (by have := i.isLt; omega)) - 1) +
          (k - 1 - i.val) : ℕ) : ℤ) - ((k : ℤ) - 2)) - (magogSource k l i).2).toNat = _
        simp only [magogSource]; have := i.isLt; omega
      rw [hdy_eq]
      have hc_eq : c.val = n - 1 - i.val := by omega
      have hcell : mkMagogCell (n := n) (k := k) i.val (n - 1 - i.val) i.isLt (by omega) (by omega) =
          ⟨(i, c), hic⟩ := by
        apply Subtype.ext; exact Prod.ext rfl (Fin.ext (by dsimp only [mkMagogCell]; exact hc_eq.symm))
      dsimp only [magogSource]
      rw [hcell]; have := i.isLt; omega

lemma filledMagogToPaths_right_inv {n k l : ℕ} (hlk : l ≤ k) (hn : k + l + 1 ≤ n)
    (x : Σ w : StrictDecrEndpts n k,
      { P : ∀ i : Fin k, GoodPath (magogSource k l i).1 (magogSource k l i).2
          (n : ℤ) ((w.1 i : ℤ) - ((k : ℤ) - 2)) // IsNonIntersecting P }) :
    filledMagogToPaths hlk hn (pathsToFilledMagog hlk hn x) = x := by
  rcases x with ⟨w, P, hni⟩
  have hw_eq : (filledMagogToPaths hlk hn (pathsToFilledMagog hlk hn ⟨w, P, hni⟩)).1 = w := by
    apply Subtype.ext; ext i
    change ((if hc : n - 1 - i.val < cutoffVec k l i then 1
        else (colHi (magogSource k l i).2 (P i).1 (n - 1 - i.val - cutoffVec k l i) + (i.val : ℤ)).toNat) - 1) +
      (k - 1 - i.val) = w.1 i
    have hsn := magogSource_u_le_n hlk hn i
    have hnot : ¬ (n - 1 - i.val < cutoffVec k l i) := by simp only [magogSource] at hsn; omega
    rw [dite_eq_right hnot]
    have hdx : n - 1 - i.val - cutoffVec k l i = ((n : ℤ) - (magogSource k l i).1).toNat := by
      simp only [magogSource] at hsn ⊢; omega
    rw [hdx, colHi_last]
    have hv := (P i).2.2.1
    simp only [magogSource] at hv ⊢
    have := i.isLt; omega
  refine Sigma.ext hw_eq ?_
  have hheq : ∀ (w₁ w₂ : StrictDecrEndpts n k) (hw : w₁ = w₂)
      (P₁ : { P : ∀ i : Fin k, GoodPath (magogSource k l i).1 (magogSource k l i).2
          (n : ℤ) ((w₁.1 i : ℤ) - ((k : ℤ) - 2)) // IsNonIntersecting P })
      (P₂ : { P : ∀ i : Fin k, GoodPath (magogSource k l i).1 (magogSource k l i).2
          (n : ℤ) ((w₂.1 i : ℤ) - ((k : ℤ) - 2)) // IsNonIntersecting P }),
      (∀ i : Fin k, ∀ t : Fin ((n : ℤ) - (magogSource k l i).1).toNat,
        (stepToHeight (P₁.1 i).1).1 t = (stepToHeight (P₂.1 i).1).1 t) →
      HEq P₁ P₂ := by
    intro w₁ w₂ hw P₁ P₂ hh
    subst hw
    apply heq_of_eq; apply Subtype.ext; funext i
    apply Subtype.ext
    apply (stepPathEquivHeightSeq _ _).injective
    apply Subtype.ext; funext t
    exact hh i t
  refine hheq _ w hw_eq _ ⟨P, hni⟩ fun i t => ?_
  change (stepToHeight (heightToStep (filledMagogHeightSeq hlk hn (pathsToFilledMagog hlk hn ⟨w, P, hni⟩) i))).1 t = _
  rw [stepToHeight_heightToStep]
  change (if hc : cutoffVec k l i + t.val < cutoffVec k l i then 1
    else (colHi (magogSource k l i).2 (P i).1 (cutoffVec k l i + t.val - cutoffVec k l i) + (i.val : ℤ)).toNat) - 1 = _
  have hnot : ¬ (cutoffVec k l i + t.val < cutoffVec k l i) := by omega
  rw [dite_eq_right hnot]
  have hsub : cutoffVec k l i + t.val - cutoffVec k l i = t.val := by omega
  rw [hsub]
  unfold colHi
  rw [dite_eq_left t.isLt]
  have heta : (⟨t.val, t.isLt⟩ : Fin ((n : ℤ) - (magogSource k l i).1).toNat) = t := Fin.eta t _
  rw [heta]
  simp only [magogSource]; omega

/-- Helper: `FilledMagogTrapezoid n k l` is in bijection with pairs `(w, P)` where `w` is a strictly
decreasing endpoint tuple (`w i ≤ n + k - 2`) and `P` is a non-intersecting tuple of good paths
from `magogSource k l i` to `(n, w i - (k - 2))`. -/
def filledMagogEquivNonIntersecting {n k l : ℕ} (hlk : l ≤ k) (hn : k + l + 1 ≤ n) :
    FilledMagogTrapezoid n k l ≃
      Σ w : StrictDecrEndpts n k,
        { P : ∀ i : Fin k, GoodPath (magogSource k l i).1 (magogSource k l i).2
            (n : ℤ) ((w.1 i : ℤ) - ((k : ℤ) - 2)) // IsNonIntersecting P } where
  toFun := filledMagogToPaths hlk hn
  invFun := pathsToFilledMagog hlk hn
  left_inv := filledMagogToPaths_left_inv hlk hn
  right_inv := filledMagogToPaths_right_inv hlk hn

/-- **Magog Pentagon Determinant Sum (`card_magogPentagon_eq_sum_det`)**:
For `WidthDomain n k l`, `card (MagogPentagon n k (n + k - 2 - l))` equals the sum over all
strictly decreasing endpoint tuples `w : StrictDecrEndpts n k` of the `k × k` determinant of
univariate power series coefficients `[X^{w j}] (singleDfPoly k (f i) i * (1 - X)^{-(n+k)})`. -/
theorem card_magogPentagon_eq_sum_det {n k l : ℕ} (hdom : WidthDomain n k l) :
    (Fintype.card (MagogPentagon n k (n + k - 2 - l)) : ℚ) =
      ∑ w : StrictDecrEndpts n k,
        (Matrix.of fun i j : Fin k =>
          PowerSeries.coeff (w.1 j)
            ((singleDfPoly k (cutoffVec k l i) i.val : PowerSeries ℚ) *
              ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹) ^ (n + k))).det := by
  have hcard_nat : Fintype.card (MagogPentagon n k (n + k - 2 - l)) =
      ∑ w : StrictDecrEndpts n k,
        Nat.card { P : ∀ i : Fin k, GoodPath (magogSource k l i).1 (magogSource k l i).2
            (n : ℤ) ((w.1 i : ℤ) - ((k : ℤ) - 2)) // IsNonIntersecting P } := by
    rw [← Nat.card_eq_fintype_card,
        Nat.card_congr (magogPentagonEquivFilled hdom.2.1 hdom.2.2),
        Nat.card_congr (filledMagogEquivNonIntersecting hdom.2.1 hdom.2.2),
        Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun _ _ => (Nat.card_eq_fintype_card).symm
  rw [hcard_nat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hlgv := lgv_goodPaths (magogSource k l) (n : ℤ) (fun j : Fin k => (w.1 j : ℤ) - ((k : ℤ) - 2))
    magogSource_u_strictMono (magogSource_u_le_n hdom.2.1 hdom.2.2) magogSource_v_strictAnti
    (fun i j hij => by have := w.2.2 i j hij; omega)
  rw [← Nat.card_eq_fintype_card] at hlgv
  rw [← hlgv]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  have hfn : i.val + 1 + cutoffVec k l i ≤ n := by
    have := magogSource_u_le_n hdom.2.1 hdom.2.2 i
    simp only [magogSource] at this; omega
  have hc := coeff_singleDf_eq_card_goodPath i.isLt hfn (w.2.1 j)
  rw [← Nat.card_eq_fintype_card] at hc ⊢
  exact hc.symm

end BehrendGogMagog

