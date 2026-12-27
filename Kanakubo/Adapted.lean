module

public import Kanakubo.Cartan
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Adapted Sequences, Root Factors, and Piecewise-Linear Unit Actions

This file formalizes §2 of `RESULT-3.md` and §§2.3–2.7 of Kanakubo (2026):
- `IsValidSeq`: infinite sequences `ι : ℕ → I` satisfying Kanakubo's condition (5);
- Single-index ↔ double-index bijection `indexEquiv : ℕ × I ≃ ℕ` via `posOf` and `occLayer`;
- `IsAdapted`: Kanakubo's Definition 2.6 (alternating two-color subwords on adjacent colors)
  and the interlacing characterization with offsets `offset ι hι j i ∈ {0, 1}` satisfying
  `p_{ij} + p_{ji} = 1`;
- Linear forms `Form I := (ℕ × I) →₀ ℤ`, root factors `betaDouble` (eq. (1)/(17)) and
  `betaSingle` (eq. (7)), their exact equality `betaSingle_eq_betaDouble`, and linear
  independence `betaDouble_sum_eq_zero_iff`;
- Positive, negative, and signed unit actions (`posAction`, `negAction`, `unitAction`, eq. (12)),
  positive and signed orbits `PosOrbit` (`U^+(b)`) and `SignedOrbit` (`U(b)`), and the exact
  iteration identity `nzOp_eq_iterate_unitAction` connecting Nakashima–Zelevinsky's `S_r` to `S'_r`.
-/

@[expose] public section

namespace Kanakubo

open Finset

section ValidSeq

variable {I : Type*} [DecidableEq I]

/-- Kanakubo's condition (5): consecutive colors differ and every color recurs infinitely often. -/
structure IsValidSeq (ι : ℕ → I) : Prop where
  adj_ne : ∀ r : ℕ, ι r ≠ ι (r + 1)
  inf_many : ∀ (i : I) (N : ℕ), ∃ r ≥ N, ι r = i

/-- Occurrence count of `ι r` strictly before index `r` (0-indexed layer). -/
def occLayer (ι : ℕ → I) (r : ℕ) : ℕ :=
  ((Finset.range r).filter (fun m => ι m = ι r)).card

/-- Single index of the `(t + 1)`-th occurrence of color `i` in `ι`. -/
noncomputable def posOf (ι : ℕ → I) (hι : IsValidSeq ι) : ℕ → I → ℕ
  | 0, i => Nat.find (hι.inf_many i 0)
  | t + 1, i => Nat.find (hι.inf_many i (posOf ι hι t i + 1))

lemma seq_posOf (ι : ℕ → I) (hι : IsValidSeq ι) (t : ℕ) (i : I) :
    ι (posOf ι hι t i) = i := by
  cases t with
  | zero => exact (Nat.find_spec (hι.inf_many i 0)).2
  | succ t => exact (Nat.find_spec (hι.inf_many i (posOf ι hι t i + 1))).2

lemma posOf_lt_succ (ι : ℕ → I) (hι : IsValidSeq ι) (t : ℕ) (i : I) :
    posOf ι hι t i < posOf ι hι (t + 1) i := by
  have hge := (Nat.find_spec (hι.inf_many i (posOf ι hι t i + 1))).1
  exact Nat.lt_of_succ_le hge

lemma posOf_strictMono (ι : ℕ → I) (hι : IsValidSeq ι) (i : I) :
    StrictMono (fun t => posOf ι hι t i) :=
  strictMono_nat_of_lt_succ (fun t => posOf_lt_succ ι hι t i)

lemma seq_ne_of_lt_posOf_zero (ι : ℕ → I) (hι : IsValidSeq ι) {i : I} {m : ℕ}
    (hm : m < posOf ι hι 0 i) : ι m ≠ i := by
  intro heq
  have hmin := Nat.find_min (hι.inf_many i 0) hm
  exact hmin ⟨Nat.zero_le m, heq⟩

lemma seq_ne_between_posOf (ι : ℕ → I) (hι : IsValidSeq ι) {i : I} {t m : ℕ}
    (h1 : posOf ι hι t i < m) (h2 : m < posOf ι hι (t + 1) i) : ι m ≠ i := by
  intro heq
  have hmin := Nat.find_min (hι.inf_many i (posOf ι hι t i + 1)) h2
  exact hmin ⟨h1, heq⟩

lemma posOf_inj (ι : ℕ → I) (hι : IsValidSeq ι) {u v : ℕ × I}
    (h : posOf ι hι u.1 u.2 = posOf ι hι v.1 v.2) : u = v := by
  rcases u with ⟨t₁, i₁⟩
  rcases v with ⟨t₂, i₂⟩
  dsimp at h
  have hi : i₁ = i₂ := by
    rw [← seq_posOf ι hι t₁ i₁, ← seq_posOf ι hι t₂ i₂, h]
  subst hi
  have ht : t₁ = t₂ := (posOf_strictMono ι hι i₁).injective h
  subst ht
  rfl

/-- Every index `r` with `ι r = i` is `posOf ι hι t i` for some `t`. -/
lemma exists_posOf_eq (ι : ℕ → I) (hι : IsValidSeq ι) (r : ℕ) :
    ∃ t : ℕ, posOf ι hι t (ι r) = r := by
  let i := ι r
  have hex : ∃ t : ℕ, r ≤ posOf ι hι t i :=
    ⟨r, (posOf_strictMono ι hι i).id_le r⟩
  let t := Nat.find hex
  have hle : r ≤ posOf ι hι t i := Nat.find_spec hex
  cases Nat.lt_or_eq_of_le hle with
  | inr heq => exact ⟨t, heq.symm⟩
  | inl hlt =>
    exfalso
    cases ht : t with
    | zero =>
      rw [ht] at hlt
      exact seq_ne_of_lt_posOf_zero ι hι hlt rfl
    | succ t' =>
      have ht_lt : t' < Nat.find hex := by
        change t' < t
        rw [ht]
        exact Nat.lt_succ_self t'
      have hnot : ¬ r ≤ posOf ι hι t' i := Nat.find_min hex ht_lt
      rw [ht] at hlt
      exact seq_ne_between_posOf ι hι (Nat.lt_of_not_ge hnot) hlt rfl

lemma filter_range_posOf (ι : ℕ → I) (hι : IsValidSeq ι) (t : ℕ) (i : I) :
    (Finset.range (posOf ι hι t i)).filter (fun m => ι m = i) =
      (Finset.range t).image (fun s => posOf ι hι s i) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hm, hιm⟩
    rcases exists_posOf_eq ι hι m with ⟨s, hs⟩
    rw [hιm] at hs
    refine ⟨s, ?_, hs⟩
    by_contra hge
    have hts : t ≤ s := Nat.le_of_not_lt hge
    have : posOf ι hι t i ≤ posOf ι hι s i := (posOf_strictMono ι hι i).monotone hts
    omega
  · rintro ⟨s, hs, rfl⟩
    exact ⟨posOf_strictMono ι hι i hs, seq_posOf ι hι s i⟩

lemma occLayer_posOf (ι : ℕ → I) (hι : IsValidSeq ι) (t : ℕ) (i : I) :
    occLayer ι (posOf ι hι t i) = t := by
  unfold occLayer
  rw [seq_posOf ι hι, filter_range_posOf,
    Finset.card_image_of_injective _ (posOf_strictMono ι hι i).injective,
    Finset.card_range]

lemma posOf_occLayer (ι : ℕ → I) (hι : IsValidSeq ι) (r : ℕ) :
    posOf ι hι (occLayer ι r) (ι r) = r := by
  rcases exists_posOf_eq ι hι r with ⟨t, ht⟩
  have hlayer : occLayer ι r = t := by
    rw [← ht]
    exact occLayer_posOf ι hι t (ι r)
  rw [hlayer, ht]

/-- Bijection between double indices `(t, i) ∈ ℕ × I` and single indices `r ∈ ℕ`. -/
noncomputable def indexEquiv (ι : ℕ → I) (hι : IsValidSeq ι) : ℕ × I ≃ ℕ where
  toFun u := posOf ι hι u.1 u.2
  invFun r := (occLayer ι r, ι r)
  left_inv := fun ⟨t, i⟩ => Prod.ext (occLayer_posOf ι hι t i) (seq_posOf ι hι t i)
  right_inv r := posOf_occLayer ι hι r

@[simp]
lemma indexEquiv_apply (ι : ℕ → I) (hι : IsValidSeq ι) (u : ℕ × I) :
    indexEquiv ι hι u = posOf ι hι u.1 u.2 := rfl

@[simp]
lemma indexEquiv_symm_apply (ι : ℕ → I) (hι : IsValidSeq ι) (r : ℕ) :
    (indexEquiv ι hι).symm r = (occLayer ι r, ι r) := rfl

/-- Next single index `r^{(+)}` of the same color as `r`. -/
noncomputable def nextIdx (ι : ℕ → I) (hι : IsValidSeq ι) (r : ℕ) : ℕ :=
  posOf ι hι (occLayer ι r + 1) (ι r)

lemma lt_nextIdx (ι : ℕ → I) (hι : IsValidSeq ι) (r : ℕ) :
    r < nextIdx ι hι r := by
  unfold nextIdx
  conv_lhs => rw [← posOf_occLayer ι hι r]
  exact posOf_lt_succ ι hι (occLayer ι r) (ι r)

lemma seq_nextIdx (ι : ℕ → I) (hι : IsValidSeq ι) (r : ℕ) :
    ι (nextIdx ι hι r) = ι r :=
  seq_posOf ι hι (occLayer ι r + 1) (ι r)

lemma nextIdx_posOf (ι : ℕ → I) (hι : IsValidSeq ι) (t : ℕ) (i : I) :
    nextIdx ι hι (posOf ι hι t i) = posOf ι hι (t + 1) i := by
  unfold nextIdx
  rw [occLayer_posOf, seq_posOf ι hι]

lemma seq_ne_between_nextIdx (ι : ℕ → I) (hι : IsValidSeq ι) {r m : ℕ}
    (h1 : r < m) (h2 : m < nextIdx ι hι r) : ι m ≠ ι r := by
  rw [← posOf_occLayer ι hι r] at h1
  exact seq_ne_between_posOf ι hι h1 h2

/-- Previous single index `r^{(-)}` of the same color as `r`, or `none` at a first occurrence. -/
noncomputable def prevIdx (ι : ℕ → I) (hι : IsValidSeq ι) (r : ℕ) : Option ℕ :=
  match occLayer ι r with
  | 0 => none
  | t + 1 => some (posOf ι hι t (ι r))

lemma prevIdx_posOf_zero (ι : ℕ → I) (hι : IsValidSeq ι) (i : I) :
    prevIdx ι hι (posOf ι hι 0 i) = none := by
  unfold prevIdx
  rw [occLayer_posOf]

lemma prevIdx_posOf_succ (ι : ℕ → I) (hι : IsValidSeq ι) (t : ℕ) (i : I) :
    prevIdx ι hι (posOf ι hι (t + 1) i) = some (posOf ι hι t i) := by
  unfold prevIdx
  rw [occLayer_posOf, seq_posOf ι hι]

lemma nextIdx_of_prevIdx (ι : ℕ → I) (hι : IsValidSeq ι) {r p : ℕ}
    (hp : prevIdx ι hι r = some p) : nextIdx ι hι p = r := by
  unfold prevIdx at hp
  cases h : occLayer ι r with
  | zero => rw [h] at hp; cases hp
  | succ t =>
    rw [h] at hp
    injection hp with hp'
    rw [← hp', nextIdx_posOf, ← h, posOf_occLayer]

lemma prevIdx_lt (ι : ℕ → I) (hι : IsValidSeq ι) {r p : ℕ}
    (hp : prevIdx ι hι r = some p) : p < r := by
  have hn := nextIdx_of_prevIdx ι hι hp
  rw [← hn]
  exact lt_nextIdx ι hι p

lemma seq_of_prevIdx (ι : ℕ → I) (hι : IsValidSeq ι) {r p : ℕ}
    (hp : prevIdx ι hι r = some p) : ι p = ι r := by
  have hn := nextIdx_of_prevIdx ι hι hp
  rw [← hn, seq_nextIdx ι hι]

end ValidSeq

section AdaptedSeq

variable {I : Type*} [DecidableEq I]

/-- Kanakubo's Definition 2.6: `ι` is adapted to `A` if it satisfies (5) and the `{i, j}`-subword
alternates whenever `a_{ij} < 0` (equivalently, no two consecutive entries of the `{i, j}`-subword
have the same color). -/
structure IsAdapted (A : GCM I) (ι : ℕ → I) : Prop where
  valid : IsValidSeq ι
  alt : ∀ i j, A.entry i j < 0 →
    ∀ r₁ r₂, r₁ < r₂ →
      (ι r₁ = i ∨ ι r₁ = j) → (ι r₂ = i ∨ ι r₂ = j) →
      (∀ m, r₁ < m → m < r₂ → ι m ≠ i ∧ ι m ≠ j) →
      ι r₁ ≠ ι r₂

/-- Offset `p_{j, i} ∈ {0, 1}` from Kanakubo (15) / `RESULT-3.md` §2:
`p_{j, i} = 0` if `i` occurs before `j` in `ι`, and `1` otherwise. -/
noncomputable def offset (ι : ℕ → I) (hι : IsValidSeq ι) (j i : I) : ℕ :=
  if posOf ι hι 0 i < posOf ι hι 0 j then 0 else 1

lemma offset_le_one (ι : ℕ → I) (hι : IsValidSeq ι) (j i : I) :
    offset ι hι j i ≤ 1 := by
  unfold offset
  split_ifs <;> omega

lemma offset_eq_zero_iff (ι : ℕ → I) (hι : IsValidSeq ι) (j i : I) :
    offset ι hι j i = 0 ↔ posOf ι hι 0 i < posOf ι hι 0 j := by
  unfold offset
  split_ifs with h <;> simp [h]

lemma offset_add_symm (ι : ℕ → I) (hι : IsValidSeq ι) {i j : I} (hne : i ≠ j) :
    offset ι hι i j + offset ι hι j i = 1 := by
  have hne_pos : posOf ι hι 0 i ≠ posOf ι hι 0 j := by
    intro heq
    have := posOf_inj ι hι (u := (0, i)) (v := (0, j)) heq
    exact hne (congrArg Prod.snd this)
  unfold offset
  rcases lt_or_gt_of_ne hne_pos with hlt | hgt
  · have hnot : ¬ posOf ι hι 0 j < posOf ι hι 0 i := not_lt.mpr (le_of_lt hlt)
    simp [hlt, hnot]
  · have hnot : ¬ posOf ι hι 0 i < posOf ι hι 0 j := not_lt.mpr (le_of_lt hgt)
    simp [hgt, hnot]

/-- Interlacing lemma for two adjacent colors when `i` occurs first. -/
private lemma posOf_interlace_first {A : GCM I} {ι : ℕ → I} (hA : IsAdapted A ι)
    {i j : I} (hij : A.entry i j < 0) (hfirst : posOf ι hA.valid 0 i < posOf ι hA.valid 0 j) :
    ∀ t : ℕ, posOf ι hA.valid t i < posOf ι hA.valid t j ∧
      posOf ι hA.valid t j < posOf ι hA.valid (t + 1) i := by
  have hji : A.entry j i < 0 := (A.neg_iff_neg i j).mp hij
  have hne : i ≠ j := A.ne_of_neg hij
  intro t
  induction t with
  | zero =>
    refine ⟨hfirst, ?_⟩
    by_contra hge
    have hlt : posOf ι hA.valid (0 + 1) i < posOf ι hA.valid 0 j := by
      have hne_pos : posOf ι hA.valid (0 + 1) i ≠ posOf ι hA.valid 0 j := by
        intro heq
        exact hne (congrArg Prod.snd (posOf_inj ι hA.valid (u := (0 + 1, i)) (v := (0, j)) heq))
      omega
    have hbad := hA.alt i j hij (posOf ι hA.valid 0 i) (posOf ι hA.valid (0 + 1) i)
      (posOf_lt_succ ι hA.valid 0 i)
      (Or.inl (seq_posOf ι hA.valid 0 i))
      (Or.inl (seq_posOf ι hA.valid (0 + 1) i))
      (fun m hm1 hm2 => ⟨seq_ne_between_posOf ι hA.valid hm1 hm2,
        seq_ne_of_lt_posOf_zero ι hA.valid (lt_trans hm2 hlt)⟩)
    rw [seq_posOf ι hA.valid, seq_posOf ι hA.valid] at hbad
    exact hbad rfl
  | succ t ih =>
    rcases ih with ⟨ih1, ih2⟩
    have h1 : posOf ι hA.valid (t + 1) i < posOf ι hA.valid (t + 1) j := by
      by_contra hge
      have hlt : posOf ι hA.valid (t + 1) j < posOf ι hA.valid (t + 1) i := by
        have hne_pos : posOf ι hA.valid (t + 1) j ≠ posOf ι hA.valid (t + 1) i := by
          intro heq
          exact hne.symm (congrArg Prod.snd (posOf_inj ι hA.valid
            (u := (t + 1, j)) (v := (t + 1, i)) heq))
        omega
      have hbad := hA.alt j i hji (posOf ι hA.valid t j) (posOf ι hA.valid (t + 1) j)
        (posOf_lt_succ ι hA.valid t j)
        (Or.inl (seq_posOf ι hA.valid t j))
        (Or.inl (seq_posOf ι hA.valid (t + 1) j))
        (fun m hm1 hm2 => ⟨seq_ne_between_posOf ι hA.valid hm1 hm2,
          seq_ne_between_posOf ι hA.valid (lt_trans ih1 hm1) (lt_trans hm2 hlt)⟩)
      rw [seq_posOf ι hA.valid, seq_posOf ι hA.valid] at hbad
      exact hbad rfl
    refine ⟨h1, ?_⟩
    by_contra hge
    have hlt : posOf ι hA.valid (t + 1 + 1) i < posOf ι hA.valid (t + 1) j := by
      have hne_pos : posOf ι hA.valid (t + 1 + 1) i ≠ posOf ι hA.valid (t + 1) j := by
        intro heq
        exact hne (congrArg Prod.snd (posOf_inj ι hA.valid
          (u := (t + 1 + 1, i)) (v := (t + 1, j)) heq))
      omega
    have hbad := hA.alt i j hij (posOf ι hA.valid (t + 1) i) (posOf ι hA.valid (t + 1 + 1) i)
      (posOf_lt_succ ι hA.valid (t + 1) i)
      (Or.inl (seq_posOf ι hA.valid (t + 1) i))
      (Or.inl (seq_posOf ι hA.valid (t + 1 + 1) i))
      (fun m hm1 hm2 => ⟨seq_ne_between_posOf ι hA.valid hm1 hm2,
        seq_ne_between_posOf ι hA.valid (lt_trans ih2 hm1) (lt_trans hm2 hlt)⟩)
    rw [seq_posOf ι hA.valid, seq_posOf ι hA.valid] at hbad
    exact hbad rfl

/-- Interlacing characterization of adaptedness with offset `p_{j,i}`:
for `a_{ij} < 0` and every `t`, `posOf (t, i) < posOf (t + p_{j,i}, j) < posOf (t + 1, i)`. -/
lemma posOf_interlace {A : GCM I} {ι : ℕ → I} (hA : IsAdapted A ι)
    {i j : I} (hij : A.entry i j < 0) (t : ℕ) :
    posOf ι hA.valid t i < posOf ι hA.valid (t + offset ι hA.valid j i) j ∧
      posOf ι hA.valid (t + offset ι hA.valid j i) j < posOf ι hA.valid (t + 1) i := by
  have hne : i ≠ j := A.ne_of_neg hij
  have hne_pos : posOf ι hA.valid 0 i ≠ posOf ι hA.valid 0 j := by
    intro heq
    exact hne (congrArg Prod.snd (posOf_inj ι hA.valid (u := (0, i)) (v := (0, j)) heq))
  unfold offset
  rcases lt_or_gt_of_ne hne_pos with hlt | hgt
  · simp only [hlt, ↓reduceIte, add_zero]
    exact posOf_interlace_first hA hij hlt t
  · have hnot : ¬ posOf ι hA.valid 0 i < posOf ι hA.valid 0 j := not_lt.mpr (le_of_lt hgt)
    simp only [hnot, ↓reduceIte]
    have hji : A.entry j i < 0 := (A.neg_iff_neg i j).mp hij
    have h1 := (posOf_interlace_first hA hji hgt t).2
    have h2 := (posOf_interlace_first hA hji hgt (t + 1)).1
    exact ⟨h1, h2⟩

/-- Converse: the interlacing property implies `IsAdapted`. -/
lemma isAdapted_of_interlace {A : GCM I} {ι : ℕ → I} (hι : IsValidSeq ι)
    (hinter : ∀ i j, A.entry i j < 0 → ∀ t : ℕ,
      posOf ι hι t i < posOf ι hι (t + offset ι hι j i) j ∧
        posOf ι hι (t + offset ι hι j i) j < posOf ι hι (t + 1) i) :
    IsAdapted A ι where
  valid := hι
  alt := by
    intro i j hij r₁ r₂ hlt hr₁ hr₂ hmid heq
    have hji : A.entry j i < 0 := (A.neg_iff_neg i j).mp hij
    rcases hr₁ with h1i | h1j
    · have h2i : ι r₂ = i := heq.symm.trans h1i
      rcases exists_posOf_eq ι hι r₁ with ⟨t₁, ht₁⟩
      rw [h1i] at ht₁
      rcases exists_posOf_eq ι hι r₂ with ⟨t₂, ht₂⟩
      rw [h2i] at ht₂
      have htlt : t₁ < t₂ := by
        by_contra hge
        have := (posOf_strictMono ι hι i).monotone (Nat.le_of_not_lt hge)
        omega
      have hsucc : posOf ι hι (t₁ + 1) i ≤ posOf ι hι t₂ i :=
        (posOf_strictMono ι hι i).monotone htlt
      have ⟨hm1, hm2⟩ := hinter i j hij t₁
      exact (hmid (posOf ι hι (t₁ + offset ι hι j i) j)
        (by omega) (by omega)).2 (seq_posOf ι hι _ j)
    · have h2j : ι r₂ = j := heq.symm.trans h1j
      rcases exists_posOf_eq ι hι r₁ with ⟨t₁, ht₁⟩
      rw [h1j] at ht₁
      rcases exists_posOf_eq ι hι r₂ with ⟨t₂, ht₂⟩
      rw [h2j] at ht₂
      have htlt : t₁ < t₂ := by
        by_contra hge
        have := (posOf_strictMono ι hι j).monotone (Nat.le_of_not_lt hge)
        omega
      have hsucc : posOf ι hι (t₁ + 1) j ≤ posOf ι hι t₂ j :=
        (posOf_strictMono ι hι j).monotone htlt
      have ⟨hm1, hm2⟩ := hinter j i hji t₁
      exact (hmid (posOf ι hι (t₁ + offset ι hι i j) i)
        (by omega) (by omega)).1 (seq_posOf ι hι _ i)

/-- In an adapted sequence, between `posOf (t, i)` and `posOf (t + 1, i)` there is a UNIQUE
occurrence of each adjacent color `j` (`a_{ij} < 0`), namely `posOf (t + p_{j, i}, j)`. -/
lemma unique_occ_between {A : GCM I} {ι : ℕ → I} (hA : IsAdapted A ι)
    {i j : I} (hij : A.entry i j < 0) (t l : ℕ) :
    (posOf ι hA.valid t i < l ∧ l < posOf ι hA.valid (t + 1) i ∧ ι l = j) ↔
      l = posOf ι hA.valid (t + offset ι hA.valid j i) j := by
  constructor
  · rintro ⟨h1, h2, hιl⟩
    rcases exists_posOf_eq ι hA.valid l with ⟨s, hs⟩
    rw [hιl] at hs
    subst hs
    have hji : A.entry j i < 0 := (A.neg_iff_neg i j).mp hij
    have hsum : offset ι hA.valid i j + offset ι hA.valid j i = 1 :=
      offset_add_symm ι hA.valid (A.ne_of_neg hij)
    have hmid := posOf_interlace hA hij t
    -- Show s = t + offset j i by ruling out < and >
    have hle : t + offset ι hA.valid j i ≤ s := by
      by_contra hlt_s
      have hs_lt : s + 1 ≤ t + offset ι hA.valid j i := by omega
      have hsub : s + offset ι hA.valid i j ≤ t := by omega
      have hup := (posOf_interlace hA hji s).1
      have hmon : posOf ι hA.valid (s + offset ι hA.valid i j) i ≤ posOf ι hA.valid t i :=
        (posOf_strictMono ι hA.valid i).monotone hsub
      omega
    have hge : s ≤ t + offset ι hA.valid j i := by
      by_contra hgt_s
      have hsub : t + 1 + offset ι hA.valid j i ≤ s := by omega
      have hlow := (posOf_interlace hA hij (t + 1)).1
      have hmon : posOf ι hA.valid (t + 1 + offset ι hA.valid j i) j ≤ posOf ι hA.valid s j :=
        (posOf_strictMono ι hA.valid j).monotone hsub
      omega
    have hseq : s = t + offset ι hA.valid j i := le_antisymm hge hle
    rw [hseq]
  · rintro rfl
    exact ⟨(posOf_interlace hA hij t).1, (posOf_interlace hA hij t).2, seq_posOf ι hA.valid _ j⟩

end AdaptedSeq

section FormsAndActions

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Finitely supported integer linear forms `H` on double-indexed variables `x_{t,i}`. -/
abbrev Form (I : Type*) := (ℕ × I) →₀ ℤ

/-- Coordinate linear form `x_{t,i}`. -/
noncomputable def xCoord (u : ℕ × I) : Form I := Finsupp.single u 1

omit [Fintype I] in
@[simp]
lemma xCoord_apply (u v : ℕ × I) : xCoord u v = if u = v then 1 else 0 := by
  simp [xCoord, Finsupp.single_apply]

/-- Double-index root factor `β_u^A` (`RESULT-3.md` eq. (1) / Kanakubo eq. (17)). -/
noncomputable def betaDouble (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (u : ℕ × I) : Form I :=
  xCoord u + xCoord (u.1 + 1, u.2) +
    ∑ j : I, if A.entry u.2 j < 0 then
      A.entry u.2 j • xCoord (u.1 + offset ι hι j u.2, j)
    else 0

/-- Single-index interval root factor `β_r` (Kanakubo eq. (7) / NZ eq. (3.2)). -/
noncomputable def betaSingle (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (r : ℕ) : Form I :=
  let e := indexEquiv ι hι
  xCoord (e.symm r) + xCoord (e.symm (nextIdx ι hι r)) +
    ∑ l ∈ Finset.Ioo r (nextIdx ι hι r), A.entry (ι r) (ι l) • xCoord (e.symm l)

/-- Exact equality between Kanakubo's single-index interval formula (7) and double-index
formula (17) / `RESULT-3.md` eq. (1) for every adapted sequence `ι`. -/
theorem betaSingle_eq_betaDouble {A : GCM I} {ι : ℕ → I} (hA : IsAdapted A ι) (u : ℕ × I) :
    betaSingle A ι hA.valid (posOf ι hA.valid u.1 u.2) = betaDouble A ι hA.valid u := by
  rcases u with ⟨t, i⟩
  unfold betaSingle betaDouble
  dsimp only
  have h1 : (indexEquiv ι hA.valid).symm (posOf ι hA.valid t i) = (t, i) :=
    (indexEquiv ι hA.valid).symm_apply_apply (t, i)
  have h2 : (indexEquiv ι hA.valid).symm (nextIdx ι hA.valid (posOf ι hA.valid t i)) = (t + 1, i) := by
    rw [nextIdx_posOf]
    exact (indexEquiv ι hA.valid).symm_apply_apply (t + 1, i)
  rw [h1, h2, nextIdx_posOf, seq_posOf ι hA.valid]
  congr 1
  ext v
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  let r₀ := posOf ι hA.valid t i
  let r₁ := posOf ι hA.valid (t + 1) i
  -- Rewrite LHS by splitting whether `indexEquiv v` lies in `(r₀, r₁)`
  have hlhs :
      (∑ l ∈ Finset.Ioo r₀ r₁, A.entry i (ι l) * xCoord ((indexEquiv ι hA.valid).symm l) v) =
      if r₀ < posOf ι hA.valid v.1 v.2 ∧ posOf ι hA.valid v.1 v.2 < r₁ then
        A.entry i v.2
      else 0 := by
    have hterm : ∀ l : ℕ,
        A.entry i (ι l) * xCoord ((indexEquiv ι hA.valid).symm l) v =
        if l = posOf ι hA.valid v.1 v.2 then A.entry i v.2 else 0 := by
      intro l
      rw [xCoord_apply]
      by_cases hl : l = posOf ι hA.valid v.1 v.2
      · subst hl
        have hsym : (indexEquiv ι hA.valid).symm (posOf ι hA.valid v.1 v.2) = v :=
          (indexEquiv ι hA.valid).symm_apply_apply v
        simp [hsym, seq_posOf]
      · have hne : (indexEquiv ι hA.valid).symm l ≠ v := by
          intro heq
          apply hl
          have := congrArg (indexEquiv ι hA.valid) heq
          simpa only [Equiv.apply_symm_apply, indexEquiv_apply] using this
        rw [ite_eq_right hne, ite_eq_right hl, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_Ioo]
  rw [hlhs]
  -- Simplify RHS: only `j = v.2` can contribute
  have hrhs :
      (∑ j : I,
        (if A.entry i j < 0 then
          A.entry i j • xCoord (t + offset ι hA.valid j i, j)
        else 0) v) =
      if A.entry i v.2 < 0 ∧ v.1 = t + offset ι hA.valid v.2 i then A.entry i v.2 else 0 := by
    have hterm : ∀ j : I,
        (if A.entry i j < 0 then
          A.entry i j • xCoord (t + offset ι hA.valid j i, j)
        else 0) v =
        if j = v.2 then
          (if A.entry i v.2 < 0 ∧ v.1 = t + offset ι hA.valid v.2 i then A.entry i v.2 else 0)
        else 0 := by
      intro j
      by_cases hj : j = v.2
      · subst hj
        by_cases hneg : A.entry i v.2 < 0
        · simp only [hneg, ↓reduceIte, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, xCoord_apply]
          by_cases hv : v.1 = t + offset ι hA.valid v.2 i
          · have hpair : (t + offset ι hA.valid v.2 i, v.2) = v := Prod.ext hv.symm rfl
            simp [hv, hpair]
          · have hpair : (t + offset ι hA.valid v.2 i, v.2) ≠ v :=
              fun h => hv (congrArg Prod.fst h).symm
            simp [hv, hpair]
        · simp [hneg]
      · have hpair : (t + offset ι hA.valid j i, j) ≠ v := fun h => hj (congrArg Prod.snd h)
        by_cases hneg : A.entry i j < 0 <;> simp [hj, hneg, xCoord_apply, hpair]
    simp_rw [hterm]
    simp
  rw [hrhs]
  by_cases hneg : A.entry i v.2 < 0
  · have hiff := unique_occ_between hA hneg t (posOf ι hA.valid v.1 v.2)
    have hmem : (r₀ < posOf ι hA.valid v.1 v.2 ∧ posOf ι hA.valid v.1 v.2 < r₁) ↔
        v.1 = t + offset ι hA.valid v.2 i := by
      constructor
      · rintro ⟨ha, hb⟩
        have heq := hiff.mp ⟨ha, hb, seq_posOf ι hA.valid v.1 v.2⟩
        exact (posOf_strictMono ι hA.valid v.2).injective heq
      · intro hv
        have heq : posOf ι hA.valid v.1 v.2 = posOf ι hA.valid (t + offset ι hA.valid v.2 i) v.2 := by
          rw [hv]
        have := hiff.mpr heq
        exact ⟨this.1, this.2.1⟩
    by_cases hcond : v.1 = t + offset ι hA.valid v.2 i
    · rw [ite_eq_left (hmem.mpr hcond), ite_eq_left ⟨hneg, hcond⟩]
    · rw [ite_eq_right (mt hmem.mp hcond), ite_eq_right (fun h => hcond h.2)]
  · simp only [hneg, false_and, ↓reduceIte]
    split_ifs with hwin
    · have hne : v.2 ≠ i := by
        intro heq
        have hbad := seq_ne_between_posOf ι hA.valid hwin.1 hwin.2
        rw [seq_posOf ι hA.valid] at hbad
        exact hbad heq
      exact A.eq_zero_of_not_neg (Ne.symm hne) hneg
    · rfl

/-- Explicit coefficient evaluation of `betaDouble A ι hι u` at `v`. -/
lemma betaDouble_apply (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (u v : ℕ × I) :
    betaDouble A ι hι u v =
      (if u = v then 1 else 0) +
      (if (u.1 + 1, u.2) = v then 1 else 0) +
      (if A.entry u.2 v.2 < 0 ∧ u.1 + offset ι hι v.2 u.2 = v.1 then A.entry u.2 v.2 else 0) := by
  unfold betaDouble
  simp only [Finsupp.add_apply, xCoord_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
  congr 1
  have hterm : ∀ j : I,
      (if A.entry u.2 j < 0 then
        A.entry u.2 j • xCoord (u.1 + offset ι hι j u.2, j)
      else 0) v =
      if j = v.2 then
        (if A.entry u.2 v.2 < 0 ∧ u.1 + offset ι hι v.2 u.2 = v.1 then A.entry u.2 v.2 else 0)
      else 0 := by
    intro j
    by_cases hj : j = v.2
    · subst hj
      by_cases hneg : A.entry u.2 v.2 < 0
      · simp only [hneg, ↓reduceIte, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, xCoord_apply]
        by_cases hv : u.1 + offset ι hι v.2 u.2 = v.1
        · simp [hv]
        · have hp : (u.1 + offset ι hι v.2 u.2, v.2) ≠ v := fun h => hv (congrArg Prod.fst h)
          simp [hv, hp]
      · simp [hneg]
    · have hp : (u.1 + offset ι hι j u.2, j) ≠ v := fun h => hj (congrArg Prod.snd h)
      by_cases hneg : A.entry u.2 j < 0 <;> simp [hj, hneg, xCoord_apply, hp]
  simp_rw [hterm]
  simp

lemma betaDouble_apply_self (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (u : ℕ × I) :
    betaDouble A ι hι u u = 1 := by
  rw [betaDouble_apply]
  have h1 : ¬ (u.1 + 1, u.2) = u := by
    intro h
    have := congrArg Prod.fst h
    omega
  have h2 : ¬ A.entry u.2 u.2 < 0 := by
    rw [A.diag]
    omega
  simp [h1, h2]

lemma betaDouble_apply_succ (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (u : ℕ × I) :
    betaDouble A ι hι u (u.1 + 1, u.2) = 1 := by
  rw [betaDouble_apply]
  have h1 : ¬ u = (u.1 + 1, u.2) := by
    intro h
    have := congrArg Prod.fst h
    omega
  have h2 : ¬ A.entry u.2 u.2 < 0 := by
    rw [A.diag]
    omega
  simp [h1, h2]

lemma betaDouble_layer_ge (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) {u v : ℕ × I}
    (h : betaDouble A ι hι u v ≠ 0) : u.1 ≤ v.1 := by
  rw [betaDouble_apply] at h
  by_contra hlt
  have h1 : u ≠ v := fun heq => hlt (by rw [heq])
  have h2 : (u.1 + 1, u.2) ≠ v := fun heq => by
    have := congrArg Prod.fst heq; omega
  have h3 : ¬ (A.entry u.2 v.2 < 0 ∧ u.1 + offset ι hι v.2 u.2 = v.1) := by
    rintro ⟨_, heq⟩; omega
  simp [h1, h2, h3] at h

lemma betaDouble_pos_bounds {A : GCM I} {ι : ℕ → I} (hA : IsAdapted A ι) {u v : ℕ × I}
    (h : betaDouble A ι hA.valid u v ≠ 0) :
    posOf ι hA.valid u.1 u.2 ≤ posOf ι hA.valid v.1 v.2 ∧
      posOf ι hA.valid v.1 v.2 ≤ posOf ι hA.valid (u.1 + 1) u.2 := by
  rw [betaDouble_apply] at h
  by_cases h1 : u = v
  · subst h1
    exact ⟨le_refl _, le_of_lt (posOf_lt_succ ι hA.valid u.1 u.2)⟩
  · by_cases h2 : (u.1 + 1, u.2) = v
    · rw [← h2]
      exact ⟨le_of_lt (posOf_lt_succ ι hA.valid u.1 u.2), le_refl _⟩
    · simp only [h1, h2, ↓reduceIte, add_zero, zero_add] at h
      have hcond : A.entry u.2 v.2 < 0 ∧ u.1 + offset ι hA.valid v.2 u.2 = v.1 := by
        by_contra hc
        simp [hc] at h
      rcases hcond with ⟨hneg, hlayer⟩
      have hint := posOf_interlace hA hneg u.1
      rw [hlayer] at hint
      exact ⟨le_of_lt hint.1, le_of_lt hint.2⟩

/-- `ℤ`-linear independence of the root factors `{β_u^A}` (Kanakubo §2.7 / `RESULT-3.md` Lemma 3). -/
theorem betaDouble_sum_eq_zero_iff {A : GCM I} {ι : ℕ → I} (hA : IsAdapted A ι)
    (n : (ℕ × I) →₀ ℤ) :
    (n.sum fun u c => c • betaDouble A ι hA.valid u) = 0 ↔ n = 0 := by
  constructor
  · intro hsum
    by_contra hne
    have hsupp : n.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
    -- Pick u₀ ∈ n.support maximizing posOf (u₀.1 + 1, u₀.2)
    obtain ⟨u₀, hu₀, hmax⟩ :=
      Finset.exists_max_image n.support (fun u => posOf ι hA.valid (u.1 + 1) u.2) hsupp
    have heval := congrArg (fun f : Form I => f (u₀.1 + 1, u₀.2)) hsum
    simp only [Finsupp.zero_apply, Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at heval
    have hzero_other : ∀ u ∈ n.support, u ≠ u₀ →
        n u * betaDouble A ι hA.valid u (u₀.1 + 1, u₀.2) = 0 := by
      intro u hu hne_u
      have hne_succ : posOf ι hA.valid (u.1 + 1) u.2 ≠ posOf ι hA.valid (u₀.1 + 1) u₀.2 := by
        intro heq
        have hpair := posOf_inj ι hA.valid (u := (u.1 + 1, u.2)) (v := (u₀.1 + 1, u₀.2)) heq
        apply hne_u
        have h1 : u.1 = u₀.1 := Nat.succ.inj (Prod.mk.inj hpair).1
        have h2 : u.2 = u₀.2 := (Prod.mk.inj hpair).2
        exact Prod.ext h1 h2
      have hlt : posOf ι hA.valid (u.1 + 1) u.2 < posOf ι hA.valid (u₀.1 + 1) u₀.2 :=
        lt_of_le_of_ne (hmax u hu) hne_succ
      have hb0 : betaDouble A ι hA.valid u (u₀.1 + 1, u₀.2) = 0 := by
        by_contra hbne
        have hbd := (betaDouble_pos_bounds hA hbne).2
        dsimp only at hbd
        omega
      simp [hb0]
    rw [Finset.sum_eq_single u₀ hzero_other (fun h => absurd hu₀ h)] at heval
    rw [betaDouble_apply_succ, mul_one] at heval
    exact (Finsupp.mem_support_iff.mp hu₀) heval
  · rintro rfl
    simp

/-- Positive unit action at occurrence `u`. -/
noncomputable def posAction (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (u : ℕ × I) (φ : Form I) : Form I :=
  if 0 < φ u then φ - betaDouble A ι hι u else φ

/-- Negative unit action at occurrence `u`. -/
noncomputable def negAction (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (u : ℕ × I) (φ : Form I) : Form I :=
  if φ u < 0 then
    match u.1 with
    | 0 => φ
    | t + 1 => φ + betaDouble A ι hι (t, u.2)
  else φ

/-- Signed unit action `S'_u` (Kanakubo eq. (12) / `RESULT-3.md` §2). -/
noncomputable def unitAction (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (u : ℕ × I) (φ : Form I) : Form I :=
  if 0 < φ u then
    φ - betaDouble A ι hι u
  else if φ u < 0 then
    Nat.casesOn u.1 φ (fun t => φ + betaDouble A ι hι (t, u.2))
  else
    φ

/-- Nakashima–Zelevinsky full piecewise-linear operator `S_u` (Kanakubo eq. (8) / NZ eq. (3.3)). -/
noncomputable def nzOp (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (u : ℕ × I) (φ : Form I) : Form I :=
  if 0 < φ u then
    φ - φ u • betaDouble A ι hι u
  else
    Nat.casesOn u.1 φ (fun t => φ - φ u • betaDouble A ι hι (t, u.2))

/-- Iterating the signed unit action `|φ(u)|` times recovers Nakashima–Zelevinsky's `S_u`. -/
theorem nzOp_eq_iterate_unitAction (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (u : ℕ × I) (φ : Form I) :
    (unitAction A ι hι u)^[(φ u).natAbs] φ = nzOp A ι hι u φ := by
  have hpos_iter : ∀ (k : ℕ) (ψ : Form I), ψ u = (k : ℤ) →
      (unitAction A ι hι u)^[k] ψ = ψ - (k : ℤ) • betaDouble A ι hι u := by
    intro k
    induction k with
    | zero => intro ψ _; simp
    | succ k ih =>
      intro ψ hψ
      rw [Function.iterate_succ_apply]
      have hpos : 0 < ψ u := by omega
      have hstep : unitAction A ι hι u ψ = ψ - betaDouble A ι hι u := by
        unfold unitAction
        simp [hpos]
      rw [hstep]
      have hnext : (ψ - betaDouble A ι hι u) u = (k : ℤ) := by
        simp [betaDouble_apply_self, hψ]
      rw [ih _ hnext]
      ext v
      simp only [Finsupp.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
  have hneg_iter : ∀ (k : ℕ) (t : ℕ) (i : I) (ψ : Form I), ψ (t + 1, i) = -(k : ℤ) →
      (unitAction A ι hι (t + 1, i))^[k] ψ = ψ + (k : ℤ) • betaDouble A ι hι (t, i) := by
    intro k
    induction k with
    | zero => intro t i ψ _; simp
    | succ k ih =>
      intro t i ψ hψ
      rw [Function.iterate_succ_apply]
      have hnotpos : ¬ 0 < ψ (t + 1, i) := by omega
      have hneg : ψ (t + 1, i) < 0 := by omega
      have hstep : unitAction A ι hι (t + 1, i) ψ = ψ + betaDouble A ι hι (t, i) := by
        unfold unitAction
        simp [hnotpos, hneg]
      rw [hstep]
      have hnext : (ψ + betaDouble A ι hι (t, i)) (t + 1, i) = -(k : ℤ) := by
        rw [Finsupp.add_apply, hψ, betaDouble_apply_succ A ι hι (t, i)]
        push_cast
        ring
      rw [ih t i _ hnext]
      ext v
      simp only [Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
  by_cases hpos : 0 < φ u
  · have hcast : ((φ u).natAbs : ℤ) = φ u := Int.natAbs_of_nonneg (le_of_lt hpos)
    rw [hpos_iter _ φ hcast.symm, hcast]
    unfold nzOp
    simp [hpos]
  · by_cases hneg : φ u < 0
    · rcases u with ⟨t, i⟩
      cases t with
      | zero =>
        have hfix : ∀ n : ℕ, (unitAction A ι hι (0, i))^[n] φ = φ := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [Function.iterate_succ_apply', ih]
            unfold unitAction
            simp [hpos, hneg]
        rw [hfix]
        unfold nzOp
        simp [hpos]
      | succ t =>
        have hcast : -((φ (t + 1, i)).natAbs : ℤ) = φ (t + 1, i) := by
          have := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
          omega
        rw [hneg_iter _ t i φ hcast.symm]
        unfold nzOp
        simp only [hpos, ↓reduceIte]
        ext v
        simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        conv_rhs => rw [← hcast]
        ring
    · have hzero : φ u = 0 := by omega
      rcases u with ⟨t, i⟩
      cases t <;> simp [hzero, nzOp]

/-- Positive unit-action orbit `U^+(b) = Ξ'^+_{s,k,ι}` of seed `x_b`. -/
inductive PosOrbit (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (b : ℕ × I) : Form I → Prop
  | seed : PosOrbit A ι hι b (xCoord b)
  | step (u : ℕ × I) {φ : Form I} :
      PosOrbit A ι hι b φ → PosOrbit A ι hι b (posAction A ι hι u φ)

/-- Signed unit-action orbit `U(b) = Ξ'_{s,k,ι}` of seed `x_b`. -/
inductive SignedOrbit (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (b : ℕ × I) : Form I → Prop
  | seed : SignedOrbit A ι hι b (xCoord b)
  | step (u : ℕ × I) {φ : Form I} :
      SignedOrbit A ι hι b φ → SignedOrbit A ι hι b (unitAction A ι hι u φ)

lemma posOrbit_subset_signedOrbit (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (b : ℕ × I) :
    {φ | PosOrbit A ι hι b φ} ⊆ {φ | SignedOrbit A ι hι b φ} := by
  intro φ hφ
  induction hφ with
  | seed => exact SignedOrbit.seed
  | @step u ψ _ ih =>
    unfold posAction
    split_ifs with hpos
    · have heq : ψ - betaDouble A ι hι u = unitAction A ι hι u ψ := by
        unfold unitAction; simp [hpos]
      rw [heq]
      exact SignedOrbit.step u ih
    · exact ih

lemma signedOrbit_closed_nzOp (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (b u : ℕ × I)
    {φ : Form I} (hφ : SignedOrbit A ι hι b φ) :
    SignedOrbit A ι hι b (nzOp A ι hι u φ) := by
  rw [← nzOp_eq_iterate_unitAction]
  have hiter : ∀ k : ℕ, SignedOrbit A ι hι b ((unitAction A ι hι u)^[k] φ) := by
    intro k
    induction k with
    | zero => exact hφ
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact SignedOrbit.step u ih
  exact hiter _

end FormsAndActions

end Kanakubo
