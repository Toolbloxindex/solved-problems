module

public import Kanakubo.Folding
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Nakashima–Zelevinsky Crystal `ℤ^∞_ι`, Kashiwara Embedding, and Kanakubo Conjecture 4.1

This file formalizes:
- Linear form evaluation `evalForm ι hι φ a` on finitely supported integer sequences `a : ℕ →₀ ℤ`;
- The Nakashima–Zelevinsky crystal `ℤ^∞_ι` (NZ eqs. (2.28)–(2.30)): `sigma`, `sigmaMax`,
  `minM`, `maxM`, `fTildeZ`, `eTildeZ`, the fundamental identity `evalForm_betaSingle`
  (NZ eq. (3.1)), and crystal reciprocity `fTildeZ_eTildeZ`;
- `ImKashiwara`: the image `Im(Ψ_ι)` of the Kashiwara embedding of `B(∞)` inside `ℤ^∞_ι`,
  together with `range_kashiwara_embedding_eq` (uniqueness for any strict crystal embedding
  from any highest-weight crystal generated from `u_∞` by lowering operators);
- Full proof of **Kanakubo Theorem 2.5 / Nakashima–Zelevinsky Theorem 3.1**
  (`imKashiwara_eq_sigmaPrime` and `imKashiwara_eq_sigma`);
- **Main Theorem (`kanakubo_conjecture_4_1`, Theorem 1 of `RESULT-3.md`)**:
  For EVERY finite index set `I`, EVERY symmetrizable generalized Cartan matrix `A`
  (admitting a positive symmetrizer over an arbitrary linearly ordered field `K`), and
  EVERY adapted sequence `ι`,
  `Im(Ψ_ι) = { a ∈ ℤ^∞ | φ(a) ≥ 0 for all φ ∈ ⋃_{s, k} Trop(M_{s,k,ι}) }`.
-/

@[expose] public section

namespace Kanakubo

open Finset

section FormEvaluation

variable {I : Type*} [DecidableEq I]

/-- Evaluation `φ(a) = ∑_u φ(u) * a(posOf u)` of a linear form `φ ∈ H` on `a ∈ ℤ^∞`. -/
noncomputable def evalForm (ι : ℕ → I) (hι : IsValidSeq ι) (φ : Form I) (a : ℕ →₀ ℤ) : ℤ :=
  φ.sum (fun u c => c * a (posOf ι hι u.1 u.2))

lemma evalForm_zero_left (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) :
    evalForm ι hι 0 a = 0 := by
  simp [evalForm]

lemma evalForm_zero_right (ι : ℕ → I) (hι : IsValidSeq ι) (φ : Form I) :
    evalForm ι hι φ 0 = 0 := by
  simp [evalForm]

lemma evalForm_add_left (ι : ℕ → I) (hι : IsValidSeq ι) (φ₁ φ₂ : Form I) (a : ℕ →₀ ℤ) :
    evalForm ι hι (φ₁ + φ₂) a = evalForm ι hι φ₁ a + evalForm ι hι φ₂ a :=
  Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring)

lemma evalForm_sub_left (ι : ℕ → I) (hι : IsValidSeq ι) (φ₁ φ₂ : Form I) (a : ℕ →₀ ℤ) :
    evalForm ι hι (φ₁ - φ₂) a = evalForm ι hι φ₁ a - evalForm ι hι φ₂ a :=
  Finsupp.sum_sub_index (fun _ _ _ => by ring)

lemma evalForm_zsmul_left (ι : ℕ → I) (hι : IsValidSeq ι) (c : ℤ) (φ : Form I) (a : ℕ →₀ ℤ) :
    evalForm ι hι (c • φ) a = c * evalForm ι hι φ a := by
  unfold evalForm
  induction φ using Finsupp.induction_linear with
  | zero => simp
  | add φ₁ φ₂ h₁ h₂ =>
    rw [smul_add,
      Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring),
      Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring),
      h₁, h₂, mul_add]
  | single u d =>
    rw [Finsupp.smul_single, smul_eq_mul,
      Finsupp.sum_single_index (by ring), Finsupp.sum_single_index (by ring)]
    ring

lemma evalForm_xCoord (ι : ℕ → I) (hι : IsValidSeq ι) (u : ℕ × I) (a : ℕ →₀ ℤ) :
    evalForm ι hι (xCoord u) a = a (posOf ι hι u.1 u.2) := by
  unfold evalForm xCoord
  rw [Finsupp.sum_single_index (by ring), one_mul]

lemma evalForm_sum_left {α : Type*} (s : Finset α) (f : α → Form I)
    (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) :
    evalForm ι hι (∑ x ∈ s, f x) a = ∑ x ∈ s, evalForm ι hι (f x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalForm_zero_left]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, evalForm_add_left, ih]

lemma evalForm_add_right (ι : ℕ → I) (hι : IsValidSeq ι) (φ : Form I) (a b : ℕ →₀ ℤ) :
    evalForm ι hι φ (a + b) = evalForm ι hι φ a + evalForm ι hι φ b := by
  unfold evalForm Finsupp.sum
  simp only [Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

lemma evalForm_sub_right (ι : ℕ → I) (hι : IsValidSeq ι) (φ : Form I) (a b : ℕ →₀ ℤ) :
    evalForm ι hι φ (a - b) = evalForm ι hι φ a - evalForm ι hι φ b := by
  unfold evalForm Finsupp.sum
  simp only [Finsupp.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma evalForm_single_right (ι : ℕ → I) (hι : IsValidSeq ι) (φ : Form I) (r : ℕ) :
    evalForm ι hι φ (Finsupp.single r 1) = φ ((indexEquiv ι hι).symm r) := by
  unfold evalForm Finsupp.sum
  dsimp only
  let u₀ := (indexEquiv ι hι).symm r
  by_cases hmem : u₀ ∈ φ.support
  · rw [Finset.sum_eq_single u₀]
    · have hpos : posOf ι hι u₀.1 u₀.2 = r := (indexEquiv ι hι).apply_symm_apply r
      rw [hpos, Finsupp.single_eq_same, mul_one]
    · intro u _ hne
      have hpos_ne : posOf ι hι u.1 u.2 ≠ r := by
        intro heq
        apply hne
        change u = (indexEquiv ι hι).symm r
        rw [← heq]
        exact ((indexEquiv ι hι).symm_apply_apply u).symm
      rw [Finsupp.single_eq_of_ne hpos_ne, mul_zero]
    · intro h; exact absurd hmem h
  · have h0 : φ u₀ = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [h0]
    apply Finset.sum_eq_zero
    intro u hu
    have hne : u ≠ u₀ := fun h => hmem (h ▸ hu)
    have hpos_ne : posOf ι hι u.1 u.2 ≠ r := by
      intro heq
      apply hne
      change u = (indexEquiv ι hι).symm r
      rw [← heq]
      exact ((indexEquiv ι hι).symm_apply_apply u).symm
    rw [Finsupp.single_eq_of_ne hpos_ne, mul_zero]

lemma evalForm_add_single_right (ι : ℕ → I) (hι : IsValidSeq ι) (φ : Form I)
    (a : ℕ →₀ ℤ) (r : ℕ) :
    evalForm ι hι φ (a + Finsupp.single r 1) = evalForm ι hι φ a + φ ((indexEquiv ι hι).symm r) := by
  rw [evalForm_add_right, evalForm_single_right]

lemma evalForm_sub_single_right (ι : ℕ → I) (hι : IsValidSeq ι) (φ : Form I)
    (a : ℕ →₀ ℤ) (r : ℕ) :
    evalForm ι hι φ (a - Finsupp.single r 1) = evalForm ι hι φ a - φ ((indexEquiv ι hι).symm r) := by
  rw [evalForm_sub_right, evalForm_single_right]

end FormEvaluation

section NZCrystal

variable {I : Type*}

/-- Nakashima–Zelevinsky linear function `σ_r(a) = a_r + ∑_{l > r} a_{ι r, ι l} a_l` (NZ eq. (2.28)). -/
def sigma (A : GCM I) (ι : ℕ → I) (a : ℕ →₀ ℤ) (r : ℕ) : ℤ :=
  a r + ∑ l ∈ a.support.filter (fun l => r < l), A.entry (ι r) (ι l) * a l

/-- **Nakashima–Zelevinsky eq. (3.1)**: `β_r(a) = σ_r(a) - σ_{r^{(+)}}(a)`. -/
lemma evalForm_betaSingle [DecidableEq I] (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (r : ℕ) (a : ℕ →₀ ℤ) :
    evalForm ι hι (betaSingle A ι hι r) a = sigma A ι a r - sigma A ι a (nextIdx ι hι r) := by
  let r' := nextIdx ι hι r
  have hrlt : r < r' := lt_nextIdx ι hι r
  have hιr' : ι r' = ι r := seq_nextIdx ι hι r
  unfold betaSingle
  dsimp only
  rw [evalForm_add_left, evalForm_add_left, evalForm_xCoord, evalForm_xCoord, evalForm_sum_left]
  have hp1 : posOf ι hι ((indexEquiv ι hι).symm r).1 ((indexEquiv ι hι).symm r).2 = r :=
    (indexEquiv ι hι).apply_symm_apply r
  have hp2 : posOf ι hι ((indexEquiv ι hι).symm r').1 ((indexEquiv ι hι).symm r').2 = r' :=
    (indexEquiv ι hι).apply_symm_apply r'
  rw [hp1, hp2]
  have hterm : ∀ l ∈ Finset.Ioo r r',
      evalForm ι hι (A.entry (ι r) (ι l) • xCoord ((indexEquiv ι hι).symm l)) a =
        A.entry (ι r) (ι l) * a l := by
    intro l _
    rw [evalForm_zsmul_left, evalForm_xCoord]
    have hpl : posOf ι hι ((indexEquiv ι hι).symm l).1 ((indexEquiv ι hι).symm l).2 = l :=
      (indexEquiv ι hι).apply_symm_apply l
    rw [hpl]
  rw [Finset.sum_congr rfl hterm]
  -- Split `a.support.filter (r < ·)` into `< r'`, `= r'`, and `> r'`
  unfold sigma
  rw [hιr']
  let S_all := a.support.filter (fun l => r < l)
  let S_mid := a.support.filter (fun l => r < l ∧ l < r')
  let S_ge := a.support.filter (fun l => r' ≤ l)
  let S_gt := a.support.filter (fun l => r' < l)
  have hsplit1 : S_all = S_mid ∪ S_ge := by
    ext l
    simp only [S_all, S_mid, S_ge, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hl, hgt⟩
      by_cases hlt : l < r'
      · exact Or.inl ⟨hl, hgt, hlt⟩
      · exact Or.inr ⟨hl, le_of_not_gt hlt⟩
    · rintro (⟨hl, hgt, _⟩ | ⟨hl, hge⟩)
      · exact ⟨hl, hgt⟩
      · exact ⟨hl, lt_of_lt_of_le hrlt hge⟩
  have hdisj1 : Disjoint S_mid S_ge := by
    rw [Finset.disjoint_filter]
    intro l _ h1 h2; omega
  have hsum_mid : (∑ l ∈ S_mid, A.entry (ι r) (ι l) * a l) =
      ∑ l ∈ Finset.Ioo r r', A.entry (ι r) (ι l) * a l := by
    apply Finset.sum_subset
    · intro l hl
      rw [Finset.mem_Ioo]
      exact (Finset.mem_filter.mp hl).2
    · intro l hl hnot
      have h0 : a l = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, Finset.mem_Ioo.mp hl⟩)
      simp [h0]
  have hsum_ge : (∑ l ∈ S_ge, A.entry (ι r) (ι l) * a l) =
      2 * a r' + ∑ l ∈ S_gt, A.entry (ι r) (ι l) * a l := by
    by_cases hr'm : r' ∈ a.support
    · have hnot : r' ∉ S_gt := by simp [S_gt]
      have hins : S_ge = insert r' S_gt := by
        ext l
        simp only [S_ge, S_gt, Finset.mem_insert, Finset.mem_filter]
        constructor
        · rintro ⟨hl, hge⟩
          rcases eq_or_lt_of_le hge with rfl | hgt
          · exact Or.inl rfl
          · exact Or.inr ⟨hl, hgt⟩
        · rintro (rfl | ⟨hl, hgt⟩)
          · exact ⟨hr'm, le_refl _⟩
          · exact ⟨hl, le_of_lt hgt⟩
      rw [hins, Finset.sum_insert hnot, hιr', A.diag]
    · have ha0 : a r' = 0 := Finsupp.notMem_support_iff.mp hr'm
      have heq : S_ge = S_gt := by
        ext l
        simp only [S_ge, S_gt, Finset.mem_filter]
        constructor
        · rintro ⟨hl, hge⟩
          refine ⟨hl, lt_of_le_of_ne hge ?_⟩
          rintro rfl
          exact hr'm hl
        · rintro ⟨hl, hgt⟩
          exact ⟨hl, le_of_lt hgt⟩
      rw [heq, ha0]
      ring
  change a r + a r' + ∑ l ∈ Finset.Ioo r r', A.entry (ι r) (ι l) * a l =
    (a r + ∑ l ∈ S_all, A.entry (ι r) (ι l) * a l) -
      (a r' + ∑ l ∈ S_gt, A.entry (ι r) (ι l) * a l)
  rw [hsplit1, Finset.sum_union hdisj1, hsum_mid, hsum_ge]
  ring

/-- Strict upper bound strictly above all nonzero indices of `a`. -/
def boundSeq (a : ℕ →₀ ℤ) : ℕ := a.support.sup id + 1

lemma apply_eq_zero_of_boundSeq_le (a : ℕ →₀ ℤ) {l : ℕ} (hl : boundSeq a ≤ l) : a l = 0 := by
  by_contra hne
  have hmem : l ∈ a.support := Finsupp.mem_support_iff.mpr hne
  have hle : l ≤ a.support.sup id := Finset.le_sup (f := id) hmem
  unfold boundSeq at hl
  omega

lemma sigma_eq_zero_of_boundSeq_le (A : GCM I) (ι : ℕ → I) (a : ℕ →₀ ℤ) {r : ℕ}
    (hr : boundSeq a ≤ r) : sigma A ι a r = 0 := by
  unfold sigma
  rw [apply_eq_zero_of_boundSeq_le a hr, zero_add]
  apply Finset.sum_eq_zero
  intro l hl
  have hgt : r < l := (Finset.mem_filter.mp hl).2
  rw [apply_eq_zero_of_boundSeq_le a (by omega), mul_zero]

variable [DecidableEq I]

/-- Witness index `≥ boundSeq a` of color `i` where `σ_r(a) = 0`. -/
noncomputable def tailIdx (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) : ℕ :=
  Nat.find (hι.inf_many i (boundSeq a))

lemma boundSeq_le_tailIdx (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) :
    boundSeq a ≤ tailIdx ι hι a i :=
  (Nat.find_spec (hι.inf_many i (boundSeq a))).1

lemma seq_tailIdx (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) :
    ι (tailIdx ι hι a i) = i :=
  (Nat.find_spec (hι.inf_many i (boundSeq a))).2

/-- Finite nonempty set of color-`i` indices up to `tailIdx`. -/
noncomputable def candSet (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) : Finset ℕ :=
  (Finset.range (tailIdx ι hι a i + 1)).filter (fun r => ι r = i)

lemma tailIdx_mem_candSet (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) :
    tailIdx ι hι a i ∈ candSet ι hι a i :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), seq_tailIdx ι hι a i⟩

lemma candSet_nonempty (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) :
    (candSet ι hι a i).Nonempty :=
  ⟨tailIdx ι hι a i,
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), (Nat.find_spec (hι.inf_many i (boundSeq a))).2⟩⟩

/-- `σ^{(i)}(a) = max_{r : ι r = i} σ_r(a)` (NZ §2.4). -/
noncomputable def sigmaMax (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) : ℤ :=
  (candSet ι hι a i).sup' (candSet_nonempty ι hι a i) (fun r => sigma A ι a r)

lemma zero_le_sigmaMax (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) :
    0 ≤ sigmaMax A ι hι a i := by
  have h0 : sigma A ι a (tailIdx ι hι a i) = 0 :=
    sigma_eq_zero_of_boundSeq_le A ι a (boundSeq_le_tailIdx ι hι a i)
  rw [← h0]
  exact Finset.le_sup' (fun r => sigma A ι a r) (tailIdx_mem_candSet ι hι a i)

lemma sigma_le_sigmaMax (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I)
    {r : ℕ} (hr : ι r = i) : sigma A ι a r ≤ sigmaMax A ι hι a i := by
  by_cases hle : r ≤ tailIdx ι hι a i
  · exact Finset.le_sup' (fun k => sigma A ι a k)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hr⟩)
  · have hge : boundSeq a ≤ r := le_trans (boundSeq_le_tailIdx ι hι a i) (le_of_not_ge hle)
    rw [sigma_eq_zero_of_boundSeq_le A ι a hge]
    exact zero_le_sigmaMax A ι hι a i

/-- Finite nonempty set of maximizers in `candSet`. -/
noncomputable def maxSetZ (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) :
    Finset ℕ :=
  (candSet ι hι a i).filter (fun r => sigma A ι a r = sigmaMax A ι hι a i)

lemma maxSetZ_nonempty (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) :
    (maxSetZ A ι hι a i).Nonempty := by
  obtain ⟨r, hr, heq⟩ :=
    Finset.exists_mem_eq_sup' (candSet_nonempty ι hι a i) (fun r => sigma A ι a r)
  exact ⟨r, Finset.mem_filter.mpr ⟨hr, heq.symm⟩⟩

/-- `min M^{(i)}(a)` (NZ eq. (2.29)). -/
noncomputable def minM (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) : ℕ :=
  (maxSetZ A ι hι a i).min' (maxSetZ_nonempty A ι hι a i)

/-- `max M^{(i)}(a)` (NZ eq. (2.30), exact global maximum whenever `σ^{(i)}(a) > 0`). -/
noncomputable def maxM (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) : ℕ :=
  (maxSetZ A ι hι a i).max' (maxSetZ_nonempty A ι hι a i)

lemma seq_minM (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) :
    ι (minM A ι hι a i) = i :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.min'_mem _ (maxSetZ_nonempty A ι hι a i))).1).2

lemma sigma_minM (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) :
    sigma A ι a (minM A ι hι a i) = sigmaMax A ι hι a i :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (maxSetZ_nonempty A ι hι a i))).2

lemma sigma_lt_of_lt_minM (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I)
    {r : ℕ} (hlt : r < minM A ι hι a i) (hr : ι r = i) :
    sigma A ι a r < sigmaMax A ι hι a i := by
  have hle := sigma_le_sigmaMax A ι hι a i hr
  by_contra hnot
  have heq : sigma A ι a r = sigmaMax A ι hι a i := by omega
  have hmin_lt : minM A ι hι a i < tailIdx ι hι a i + 1 :=
    Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.min'_mem _ (maxSetZ_nonempty A ι hι a i))).1).1
  have hmem : r ∈ maxSetZ A ι hι a i :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hlt hmin_lt), hr⟩, heq⟩
  have hmin_le : minM A ι hι a i ≤ r := Finset.min'_le _ _ hmem
  omega

lemma seq_maxM (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) :
    ι (maxM A ι hι a i) = i :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.max'_mem _ (maxSetZ_nonempty A ι hι a i))).1).2

lemma sigma_maxM (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) :
    sigma A ι a (maxM A ι hι a i) = sigmaMax A ι hι a i :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (maxSetZ_nonempty A ι hι a i))).2

lemma sigma_lt_of_gt_maxM (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I)
    (hpos : 0 < sigmaMax A ι hι a i) {r : ℕ} (hgt : maxM A ι hι a i < r) (hr : ι r = i) :
    sigma A ι a r < sigmaMax A ι hι a i := by
  have hle := sigma_le_sigmaMax A ι hι a i hr
  by_contra hnot
  have heq : sigma A ι a r = sigmaMax A ι hι a i := by omega
  have hr_lt : r < tailIdx ι hι a i + 1 := by
    by_contra hge
    have hb : boundSeq a ≤ r := le_trans (boundSeq_le_tailIdx ι hι a i) (by omega)
    rw [sigma_eq_zero_of_boundSeq_le A ι a hb] at heq
    omega
  have hmem : r ∈ maxSetZ A ι hι a i :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hr⟩, heq⟩
  have hle_max : r ≤ maxM A ι hι a i := Finset.le_max' _ _ hmem
  omega

/-- Crystal lowering operator `f̃_i` on `ℤ^∞_ι` (NZ eq. (2.29)). -/
noncomputable def fTildeZ (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (i : I)
    (a : ℕ →₀ ℤ) : ℕ →₀ ℤ :=
  a + Finsupp.single (minM A ι hι a i) 1

/-- Crystal raising operator `ẽ_i` on `ℤ^∞_ι` (NZ eq. (2.30)). -/
noncomputable def eTildeZ (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (i : I)
    (a : ℕ →₀ ℤ) : Option (ℕ →₀ ℤ) :=
  if 0 < sigmaMax A ι hι a i then some (a - Finsupp.single (maxM A ι hι a i) 1) else none

omit [DecidableEq I] in
/-- How `σ_r` changes when subtracting `e_k` for `ι r = ι k`. -/
lemma sigma_sub_single_same_color (A : GCM I) (ι : ℕ → I) (a : ℕ →₀ ℤ) {r k : ℕ}
    (hcol : ι r = ι k) :
    sigma A ι (a - Finsupp.single k 1) r =
      sigma A ι a r - (if r = k then 1 else 0) - (if r < k then 2 else 0) := by
  let a' := a - Finsupp.single k 1
  let S : Finset ℕ := (a'.support ∪ a.support ∪ {k}).filter (fun l => r < l)
  have h1 : (∑ l ∈ a'.support.filter (fun l => r < l), A.entry (ι r) (ι l) * a' l) =
      ∑ l ∈ S, A.entry (ι r) (ι l) * a' l := by
    apply Finset.sum_subset
    · intro l hl
      rw [Finset.mem_filter] at hl ⊢
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hl.1), hl.2⟩
    · intro l hl hnot
      have h0 : a' l = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, (Finset.mem_filter.mp hl).2⟩)
      simp [h0]
  have h2 : (∑ l ∈ a.support.filter (fun l => r < l), A.entry (ι r) (ι l) * a l) =
      ∑ l ∈ S, A.entry (ι r) (ι l) * a l := by
    apply Finset.sum_subset
    · intro l hl
      rw [Finset.mem_filter] at hl ⊢
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hl.1), hl.2⟩
    · intro l hl hnot
      have h0 : a l = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, (Finset.mem_filter.mp hl).2⟩)
      simp [h0]
  unfold sigma
  change a' r + ∑ l ∈ a'.support.filter (fun l => r < l), A.entry (ι r) (ι l) * a' l = _
  rw [h1, h2]
  have ha'r : a' r = a r - (if r = k then 1 else 0) := by
    simp only [a', Finsupp.sub_apply, Finsupp.single_apply]
    by_cases heq : r = k
    · simp [heq]
    · simp [heq, Ne.symm heq]
  have hsum_diff :
      (∑ l ∈ S, A.entry (ι r) (ι l) * a' l) =
        (∑ l ∈ S, A.entry (ι r) (ι l) * a l) - (if r < k then 2 else 0) := by
    have hterm : ∀ l ∈ S,
        A.entry (ι r) (ι l) * a' l =
          A.entry (ι r) (ι l) * a l - (if k = l then 2 else 0) := by
      intro l _
      simp only [a', Finsupp.sub_apply, Finsupp.single_apply]
      by_cases hkl : k = l
      · subst hkl
        rw [ite_eq_left rfl, ite_eq_left rfl, hcol, A.diag]
        ring
      · rw [ite_eq_right hkl, ite_eq_right hkl]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    congr 1
    have hk_mem : k ∈ S ↔ r < k := by simp [S]
    simp only [Finset.sum_ite_eq, hk_mem]
  rw [ha'r, hsum_diff]
  ring

/-- Crystal reciprocity `f̃_i(ẽ_i a) = a` in `ℤ^∞_ι` whenever `σ^{(i)}(a) > 0`. -/
lemma fTildeZ_eTildeZ (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (i : I)
    {a : ℕ →₀ ℤ} (hpos : 0 < sigmaMax A ι hι a i) :
    fTildeZ A ι hι i (a - Finsupp.single (maxM A ι hι a i) 1) = a := by
  let k := maxM A ι hι a i
  let a' := a - Finsupp.single k 1
  have hιk : ι k = i := seq_maxM A ι hι a i
  have hval : ∀ r : ℕ, ι r = i →
      sigma A ι a' r = sigma A ι a r - (if r = k then 1 else 0) - (if r < k then 2 else 0) :=
    fun r hr => sigma_sub_single_same_color A ι a (hr.trans hιk.symm)
  have hsig_k : sigma A ι a' k = sigmaMax A ι hι a i - 1 := by
    rw [hval k hιk, ite_eq_left rfl, ite_eq_right (lt_irrefl k), sigma_maxM]
    ring
  have hle_all : ∀ r : ℕ, ι r = i → sigma A ι a' r ≤ sigmaMax A ι hι a i - 1 := by
    intro r hr
    rw [hval r hr]
    by_cases h1 : r < k
    · have hne : r ≠ k := ne_of_lt h1
      rw [ite_eq_right hne, ite_eq_left h1]
      linarith [sigma_le_sigmaMax A ι hι a i hr]
    · by_cases h2 : r = k
      · subst h2
        rw [ite_eq_left rfl, ite_eq_right (lt_irrefl k), sigma_maxM]
        ring_nf; rfl
      · have hgt : k < r := by omega
        rw [ite_eq_right h2, ite_eq_right h1]
        have hlt := sigma_lt_of_gt_maxM A ι hι a i hpos hgt hr
        omega
  have hmax' : sigmaMax A ι hι a' i = sigmaMax A ι hι a i - 1 := by
    apply le_antisymm
    · have hmem := Finset.min'_mem (maxSetZ A ι hι a' i) (maxSetZ_nonempty A ι hι a' i)
      have hcol := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
      have hsig := (Finset.mem_filter.mp hmem).2
      rw [← hsig]
      exact hle_all _ hcol
    · rw [← hsig_k]
      exact sigma_le_sigmaMax A ι hι a' i hιk
  have hmin' : minM A ι hι a' i = k := by
    apply le_antisymm
    · by_contra hgt
      have hlt : k < minM A ι hι a' i := lt_of_not_ge hgt
      have hstrict := sigma_lt_of_lt_minM A ι hι a' i hlt hιk
      rw [hsig_k, hmax'] at hstrict
      omega
    · by_contra hlt
      have hlt' : minM A ι hι a' i < k := lt_of_not_ge hlt
      have hcol := seq_minM A ι hι a' i
      have hsig := sigma_minM A ι hι a' i
      rw [hval _ hcol, ite_eq_right (ne_of_lt hlt'), ite_eq_left hlt', hmax'] at hsig
      linarith [sigma_le_sigmaMax A ι hι a i hcol]
  unfold fTildeZ
  change a' + Finsupp.single (minM A ι hι a' i) 1 = a
  rw [hmin']
  ext r
  simp [a']

/-- Image `Im(Ψ_ι) ⊆ ℤ^∞_ι` of the Kashiwara embedding of `B(∞)` (NZ Theorem 2.5):
the subcrystal of `ℤ^∞_ι` generated from `0` by the lowering operators `f̃_i`. -/
inductive ImKashiwara (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) : (ℕ →₀ ℤ) → Prop
  | zero : ImKashiwara A ι hι 0
  | step (i : I) {a : ℕ →₀ ℤ} : ImKashiwara A ι hι a → ImKashiwara A ι hι (fTildeZ A ι hι i a)

/-- Lowering generation predicate for an abstract highest-weight crystal `(B, u₀, fB)`. -/
inductive LoweringGen {B : Type*} (fB : I → B → B) (u₀ : B) : B → Prop
  | seed : LoweringGen fB u₀ u₀
  | step (i : I) {b : B} : LoweringGen fB u₀ b → LoweringGen fB u₀ (fB i b)

/-- Uniqueness of the image of any strict crystal embedding `Ψ : B → ℤ^∞_ι` from a
highest-weight crystal generated from `u₀` (e.g. `B(∞)`) sending `u₀ ↦ 0`. -/
theorem range_kashiwara_embedding_eq {B : Type*} (fB : I → B → B) (u₀ : B)
    (hgen : ∀ b : B, LoweringGen fB u₀ b)
    (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (Ψ : B → (ℕ →₀ ℤ))
    (hΨ0 : Ψ u₀ = 0)
    (hΨf : ∀ i b, Ψ (fB i b) = fTildeZ A ι hι i (Ψ b)) :
    Set.range Ψ = {a | ImKashiwara A ι hι a} := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    induction hgen b with
    | seed => rw [hΨ0]; exact ImKashiwara.zero
    | step i _ ih => rw [hΨf]; exact ImKashiwara.step i ih
  · intro ha
    induction ha with
    | zero => exact ⟨u₀, hΨ0⟩
    | step i _ ih =>
      rcases ih with ⟨b, rfl⟩
      exact ⟨fB i b, hΨf i b⟩

end NZCrystal

section PolyhedralEquivalenceAndMainTheorem

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- `Ξ'_ι = ⋃_{b} U(b)` (Kanakubo eq. (13)). -/
def XiPrime (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) : Set (Form I) :=
  ⋃ b : ℕ × I, {φ | SignedOrbit A ι hι b φ}

/-- `Σ'_ι = { a ∈ ℤ^∞ | φ(a) ≥ 0 ∀ φ ∈ Ξ'_ι }` (Kanakubo eq. (13)). -/
def SigmaPrime (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) : Set (ℕ →₀ ℤ) :=
  {a | ∀ φ ∈ XiPrime A ι hι, 0 ≤ evalForm ι hι φ a}

/-- Original Nakashima–Zelevinsky orbit `Ξ_ι` under full operators `S_u` (Kanakubo eq. (9)). -/
inductive NZOrbit (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) : Form I → Prop
  | seed (b : ℕ × I) : NZOrbit A ι hι (xCoord b)
  | step (u : ℕ × I) {φ : Form I} : NZOrbit A ι hι φ → NZOrbit A ι hι (nzOp A ι hι u φ)

/-- `Σ_ι = { a ∈ ℤ^∞ | φ(a) ≥ 0 ∀ φ ∈ Ξ_ι }` (Kanakubo eq. (10) / NZ eq. (3.6)). -/
def SigmaNZ (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) : Set (ℕ →₀ ℤ) :=
  {a | ∀ φ, NZOrbit A ι hι φ → 0 ≤ evalForm ι hι φ a}

/-- Monomial inequality cone `{ a ∈ ℤ^∞ | φ(a) ≥ 0 ∀ φ ∈ ⋃_{s, k} Trop(M_{s,k,ι}) }`
(Kanakubo Conjecture 4.1 / `RESULT-3.md` Theorem 1). -/
def MonomialCone (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) : Set (ℕ →₀ ℤ) :=
  {a | ∀ (s : ℕ) (k : I) (X : LaurentMonomial I),
    MonomialComp A ι hι s k X → 0 ≤ evalForm ι hι (trop X) a}

/-- Every form in `Ξ_ι` lies in `Ξ'_ι` (via `S_u = (S'_u)^{|φ(u)|}`). -/
lemma nzOrbit_subset_xiPrime (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) :
    {φ | NZOrbit A ι hι φ} ⊆ XiPrime A ι hι := by
  intro φ hφ
  induction hφ with
  | seed b =>
    exact Set.mem_iUnion.mpr ⟨b, SignedOrbit.seed⟩
  | step u _ ih =>
    rcases Set.mem_iUnion.mp ih with ⟨b, hb⟩
    exact Set.mem_iUnion.mpr ⟨b, signedOrbit_closed_nzOp A ι hι b u hb⟩

/-- **Kanakubo Theorem 2.5 / Nakashima–Zelevinsky Theorem 3.1**:
For any adapted sequence `ι` satisfying `Ξ'`-positivity (14),
`Im(Ψ_ι) = Σ'_ι = Σ_ι`. -/
theorem imKashiwara_eq_sigmaPrime {A : GCM I} {ι : ℕ → I} (hA : IsAdapted A ι)
    (hpos : ∀ φ ∈ XiPrime A ι hA.valid, ∀ j : I, 0 ≤ φ (0, j)) :
    {a | ImKashiwara A ι hA.valid a} = SigmaPrime A ι hA.valid ∧
    SigmaPrime A ι hA.valid = SigmaNZ A ι hA.valid := by
  -- 1. 0 ∈ SigmaPrime
  have h0_mem : (0 : ℕ →₀ ℤ) ∈ SigmaPrime A ι hA.valid := by
    intro φ _
    rw [evalForm_zero_right]
  -- 2. SigmaPrime is closed under fTildeZ (NZ eq. (3.7))
  have hf_closed : ∀ i a, a ∈ SigmaPrime A ι hA.valid → fTildeZ A ι hA.valid i a ∈ SigmaPrime A ι hA.valid := by
    intro i a ha φ hφ
    unfold fTildeZ
    set k := minM A ι hA.valid a i
    rw [evalForm_add_single_right]
    set u := (indexEquiv ι hA.valid).symm k
    by_cases hneg : φ u < 0
    · -- By Ξ'-positivity (14), u.1 cannot be 0, so u = (t + 1, i)
      have hu1_pos : 0 < u.1 := by
        by_contra h0
        have hu0 : u.1 = 0 := by omega
        have hge := hpos φ hφ u.2
        have hu_eq : u = (0, u.2) := Prod.ext hu0 rfl
        rw [hu_eq] at hneg
        omega
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hu1_pos)
      have hu_eq : u = (t + 1, i) := by
        refine Prod.ext ht ?_
        exact seq_minM A ι hA.valid a i
      have hk_eq : k = posOf ι hA.valid (t + 1) i := by
        have := (indexEquiv ι hA.valid).apply_symm_apply k
        change posOf ι hA.valid u.1 u.2 = k at this
        rw [hu_eq] at this
        exact this.symm
      let p := posOf ι hA.valid t i
      have hplt : p < k := by rw [hk_eq]; exact posOf_lt_succ ι hA.valid t i
      have hσ_lt : sigma A ι a p < sigma A ι a k := by
        rw [sigma_minM]
        exact sigma_lt_of_lt_minM A ι hA.valid a i hplt (seq_posOf ι hA.valid t i)
      have hβ_le : evalForm ι hA.valid (betaDouble A ι hA.valid (t, i)) a ≤ -1 := by
        rw [← betaSingle_eq_betaDouble hA (t, i), evalForm_betaSingle, nextIdx_posOf]
        change sigma A ι a p - sigma A ι a (posOf ι hA.valid (t + 1) i) ≤ -1
        rw [← hk_eq]
        omega
      -- nzOp u φ ∈ XiPrime
      have hnz_mem : nzOp A ι hA.valid u φ ∈ XiPrime A ι hA.valid := by
        rcases Set.mem_iUnion.mp hφ with ⟨b, hb⟩
        exact Set.mem_iUnion.mpr ⟨b, signedOrbit_closed_nzOp A ι hA.valid b u hb⟩
      have hnz_ge := ha (nzOp A ι hA.valid u φ) hnz_mem
      have hnz_eq : nzOp A ι hA.valid u φ = φ - φ u • betaDouble A ι hA.valid (t, i) := by
        unfold nzOp
        have hnotpos : ¬ 0 < φ u := by omega
        rw [ite_eq_right hnotpos, hu_eq]
      rw [hnz_eq, evalForm_sub_left, evalForm_zsmul_left] at hnz_ge
      nlinarith
    · have hge_a := ha φ hφ
      omega
  -- 4. SigmaPrime (and SigmaNZ) is closed under eTildeZ when σMax > 0 (NZ eq. (3.8))
  have he_closed_NZ : ∀ i a, a ∈ SigmaNZ A ι hA.valid →
      ∀ (_ : 0 < sigmaMax A ι hA.valid a i),
        (a - Finsupp.single (maxM A ι hA.valid a i) 1) ∈ SigmaNZ A ι hA.valid := by
    intro i a ha hσpos φ hφ
    set k := maxM A ι hA.valid a i
    rw [evalForm_sub_single_right]
    set u := (indexEquiv ι hA.valid).symm k
    by_cases hpos_c : 0 < φ u
    · have hk_eq : posOf ι hA.valid u.1 u.2 = k := (indexEquiv ι hA.valid).apply_symm_apply k
      have hβ_ge : 1 ≤ evalForm ι hA.valid (betaDouble A ι hA.valid u) a := by
        rw [← betaSingle_eq_betaDouble hA u, hk_eq, evalForm_betaSingle]
        have hgt : k < nextIdx ι hA.valid k := lt_nextIdx ι hA.valid k
        have hcol : ι (nextIdx ι hA.valid k) = i :=
          (seq_nextIdx ι hA.valid k).trans (seq_maxM A ι hA.valid a i)
        have hlt := sigma_lt_of_gt_maxM A ι hA.valid a i hσpos hgt hcol
        rw [sigma_maxM]
        omega
      have hnz_mem : NZOrbit A ι hA.valid (nzOp A ι hA.valid u φ) := NZOrbit.step u hφ
      have hnz_ge := ha (nzOp A ι hA.valid u φ) hnz_mem
      have hnz_eq : nzOp A ι hA.valid u φ = φ - φ u • betaDouble A ι hA.valid u := by
        unfold nzOp
        rw [ite_eq_left hpos_c]
      rw [hnz_eq, evalForm_sub_left, evalForm_zsmul_left] at hnz_ge
      nlinarith
    · have hge_a := ha φ hφ
      omega
  -- 5. ImKashiwara ⊆ SigmaPrime ⊆ SigmaNZ
  have hIm_sub_SP : {a | ImKashiwara A ι hA.valid a} ⊆ SigmaPrime A ι hA.valid := by
    intro a ha
    induction ha with
    | zero => exact h0_mem
    | step i _ ih => exact hf_closed i _ ih
  have hSP_sub_SNZ : SigmaPrime A ι hA.valid ⊆ SigmaNZ A ι hA.valid := fun a ha φ hφ =>
    ha φ (nzOrbit_subset_xiPrime A ι hA.valid hφ)
  -- 6. SigmaNZ ⊆ ImKashiwara by induction on total coordinate sum ∑_r (a r).natAbs
  have hSNZ_nonneg : ∀ a ∈ SigmaNZ A ι hA.valid, ∀ r : ℕ, 0 ≤ a r := by
    intro a ha r
    let u := (indexEquiv ι hA.valid).symm r
    have hge := ha (xCoord u) (NZOrbit.seed u)
    rw [evalForm_xCoord] at hge
    have hpos_r : posOf ι hA.valid u.1 u.2 = r := (indexEquiv ι hA.valid).apply_symm_apply r
    rwa [hpos_r] at hge
  have hSNZ_sub_Im : ∀ (N : ℕ) (a : ℕ →₀ ℤ), a ∈ SigmaNZ A ι hA.valid →
      (a.sum fun _ c => c.natAbs) = N → ImKashiwara A ι hA.valid a := by
    intro N
    induction N with
    | zero =>
      intro a _ hN
      have ha0 : a = 0 := by
        ext r
        by_contra hne
        have hr : r ∈ a.support := Finsupp.mem_support_iff.mpr hne
        have hpos_r : 0 < (a r).natAbs := Int.natAbs_pos.mpr hne
        have hle : (a r).natAbs ≤ a.sum (fun _ c => c.natAbs) :=
          Finset.single_le_sum (f := fun l => (a l).natAbs) (fun _ _ => Nat.zero_le _) hr
        omega
      rw [ha0]
      exact ImKashiwara.zero
    | succ N ih =>
      intro a ha hN
      have hne : a ≠ 0 := by
        rintro rfl
        simp at hN
      have hsupp_ne : a.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
      let j := a.support.max' hsupp_ne
      have hj_mem : j ∈ a.support := Finset.max'_mem a.support hsupp_ne
      have haj_pos : 0 < a j := by
        have hnn := hSNZ_nonneg a ha j
        have hnz : a j ≠ 0 := Finsupp.mem_support_iff.mp hj_mem
        omega
      have hσj : sigma A ι a j = a j := by
        unfold sigma
        have hzero : ∑ l ∈ a.support.filter (fun l => j < l), A.entry (ι j) (ι l) * a l = 0 := by
          apply Finset.sum_eq_zero
          intro l hl
          have hmem_l : l ∈ a.support := (Finset.mem_filter.mp hl).1
          have hgt_l : j < l := (Finset.mem_filter.mp hl).2
          have hle_j : l ≤ j := Finset.le_max' a.support l hmem_l
          omega
        rw [hzero, add_zero]
      have hσpos : 0 < sigmaMax A ι hA.valid a (ι j) := by
        have hle := sigma_le_sigmaMax A ι hA.valid a (ι j) (r := j) rfl
        omega
      let k := maxM A ι hA.valid a (ι j)
      let a' := a - Finsupp.single k 1
      have ha'_mem : a' ∈ SigmaNZ A ι hA.valid := he_closed_NZ (ι j) a ha hσpos
      -- Since a' ∈ SigmaNZ, 0 ≤ a' k = a k - 1, so a k ≥ 1 and total sum drops by 1!
      have ha'k_nn : 0 ≤ a' k := hSNZ_nonneg a' ha'_mem k
      have hak_ge1 : 1 ≤ a k := by
        simp only [a', Finsupp.sub_apply, Finsupp.single_eq_same] at ha'k_nn
        omega
      have hsum_drop : (a'.sum fun _ c => c.natAbs) = N := by
        let S : Finset ℕ := a.support ∪ a'.support ∪ {k}
        have hSa : (a.sum fun _ c => c.natAbs) = ∑ r ∈ S, (a r).natAbs := by
          apply Finset.sum_subset
          · intro r hr; exact Finset.mem_union_left _ (Finset.mem_union_left _ hr)
          · intro r _ hnot; simp [Finsupp.notMem_support_iff.mp hnot]
        have hSa' : (a'.sum fun _ c => c.natAbs) = ∑ r ∈ S, (a' r).natAbs := by
          apply Finset.sum_subset
          · intro r hr; exact Finset.mem_union_left _ (Finset.mem_union_right _ hr)
          · intro r _ hnot; simp [Finsupp.notMem_support_iff.mp hnot]
        have hkS : k ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self k)
        have hdiff_sum : (∑ r ∈ S, (a r).natAbs) = (∑ r ∈ S, (a' r).natAbs) + 1 := by
          rw [← Finset.add_sum_erase S _ hkS, ← Finset.add_sum_erase S _ hkS]
          have hrest : ∑ r ∈ S.erase k, (a r).natAbs = ∑ r ∈ S.erase k, (a' r).natAbs := by
            apply Finset.sum_congr rfl
            intro r hr
            have hne_rk : r ≠ k := Finset.ne_of_mem_erase hr
            simp [a', Finsupp.single_eq_of_ne hne_rk]
          rw [hrest]
          have ha'k_eq : a' k = a k - 1 := by simp [a']
          have h1 : ((a k).natAbs : ℤ) = a k := Int.natAbs_of_nonneg (by omega)
          have h2 : ((a' k).natAbs : ℤ) = a' k := Int.natAbs_of_nonneg ha'k_nn
          omega
        omega
      have ha'_Im : ImKashiwara A ι hA.valid a' := ih a' ha'_mem hsum_drop
      have hrec := fTildeZ_eTildeZ A ι hA.valid (ι j) hσpos
      rw [← hrec]
      exact ImKashiwara.step (ι j) ha'_Im
  have hSNZ_sub_Im' : SigmaNZ A ι hA.valid ⊆ {a | ImKashiwara A ι hA.valid a} := fun a ha =>
    hSNZ_sub_Im (a.sum fun _ c => c.natAbs) a ha rfl
  exact ⟨Set.Subset.antisymm hIm_sub_SP (hSP_sub_SNZ.trans hSNZ_sub_Im'),
    Set.Subset.antisymm hSP_sub_SNZ (hSNZ_sub_Im'.trans hIm_sub_SP)⟩

/-- **Theorem 1 (`RESULT-3.md`) — Yuki Kanakubo's Conjecture 4.1 (2026)**:
For EVERY finite index type `I`, EVERY symmetrizable generalized Cartan matrix `A`
(admitting a positive symmetrizer over an arbitrary linearly ordered field `K`, e.g. `ℚ` or `ℝ`,
covering all finite, affine, and indefinite Kac–Moody types), and EVERY adapted sequence `ι`:
1. `Im(Ψ_ι) = { a ∈ ℤ^∞ | φ(a) ≥ 0 for every φ ∈ ⋃_{s, k} Trop(M_{s,k,ι}) }`;
2. `Im(Ψ_ι) = Σ'_ι = Σ_ι`;
3. Kanakubo's criterion (21) `U^+(b) = U(b) = Trop(M_{s,k,ι})` holds for every seed `b = (s, k)`. -/
theorem kanakubo_conjecture_4_1
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : GCM I} (hSym : A.IsSymmetrizableOver K) {ι : ℕ → I} (hA : IsAdapted A ι) :
    ({a | ImKashiwara A ι hA.valid a} = MonomialCone A ι hA.valid) ∧
    ({a | ImKashiwara A ι hA.valid a} = SigmaPrime A ι hA.valid) ∧
    (SigmaPrime A ι hA.valid = SigmaNZ A ι hA.valid) ∧
    (∀ b : ℕ × I,
      {φ | PosOrbit A ι hA.valid b φ} = {φ | SignedOrbit A ι hA.valid b φ} ∧
      {φ | SignedOrbit A ι hA.valid b φ} =
        trop '' {X | MonomialComp A ι hA.valid b.1 b.2 X}) := by
  have h21 : ∀ b : ℕ × I,
      ({φ | SignedOrbit A ι hA.valid b φ} = {φ | PosOrbit A ι hA.valid b φ}) ∧
      ({φ | PosOrbit A ι hA.valid b φ} =
        trop '' {X | MonomialComp A ι hA.valid b.1 b.2 X}) ∧
      (∀ φ, SignedOrbit A ι hA.valid b φ → ∀ j : I, 0 ≤ φ (0, j)) :=
    fun b => kanakubo_criterion_21 hSym hA b
  have hpos : ∀ φ ∈ XiPrime A ι hA.valid, ∀ j : I, 0 ≤ φ (0, j) := by
    intro φ hφ j
    rcases Set.mem_iUnion.mp hφ with ⟨b, hb⟩
    exact (h21 b).2.2 φ hb j
  obtain ⟨hIm_SP, hSP_SNZ⟩ := imKashiwara_eq_sigmaPrime hA hpos
  have hSP_eq_MC : SigmaPrime A ι hA.valid = MonomialCone A ι hA.valid := by
    ext a
    simp only [SigmaPrime, MonomialCone, Set.mem_ofPred_eq, XiPrime, Set.mem_iUnion]
    constructor
    · intro ha s k X hX
      have hmem : trop X ∈ {φ | SignedOrbit A ι hA.valid (s, k) φ} := by
        rw [(h21 (s, k)).1, (h21 (s, k)).2.1]
        exact ⟨X, hX, rfl⟩
      exact ha (trop X) ⟨(s, k), hmem⟩
    · rintro ha φ ⟨⟨s, k⟩, hφ⟩
      have hmem : φ ∈ trop '' {X | MonomialComp A ι hA.valid s k X} := by
        rw [← (h21 (s, k)).2.1, ← (h21 (s, k)).1]
        exact hφ
      rcases hmem with ⟨X, hX, rfl⟩
      exact ha s k X hX
  refine ⟨hIm_SP.trans hSP_eq_MC, hIm_SP, hSP_SNZ, fun b => ?_⟩
  exact ⟨(h21 b).1.symm, (h21 b).1.trans (h21 b).2.1⟩

/-- **Corollary (Abstract Kashiwara Embedding Version of Kanakubo Conjecture 4.1)**:
For ANY symmetrizable generalized Cartan matrix `A`, ANY adapted sequence `ι`, and ANY
strict crystal embedding `Ψ : B → ℤ^∞_ι` from a highest-weight crystal `(B, u₀, fB)`
generated from `u₀` by lowering operators (`B(∞)`), the image `Set.range Ψ` equals
the polyhedral monomial cone `{ a ∈ ℤ^∞ | φ(a) ≥ 0 ∀ φ ∈ ⋃_{s, k} Trop(M_{s,k,ι}) }`. -/
theorem kanakubo_conjecture_4_1_embedding
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : GCM I} (hSym : A.IsSymmetrizableOver K) {ι : ℕ → I} (hA : IsAdapted A ι)
    {B : Type*} (fB : I → B → B) (u₀ : B) (hgen : ∀ b : B, LoweringGen fB u₀ b)
    (Ψ : B → (ℕ →₀ ℤ)) (hΨ0 : Ψ u₀ = 0)
    (hΨf : ∀ i b, Ψ (fB i b) = fTildeZ A ι hA.valid i (Ψ b)) :
    Set.range Ψ = MonomialCone A ι hA.valid :=
  (range_kashiwara_embedding_eq fB u₀ hgen A ι hA.valid Ψ hΨ0 hΨf).trans
    (kanakubo_conjecture_4_1 hSym hA).1

end PolyhedralEquivalenceAndMainTheorem

end Kanakubo
