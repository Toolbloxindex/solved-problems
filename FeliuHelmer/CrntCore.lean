module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# CrntCore: Reusable CRNT and Univariate Root-Counting Primitives

This module provides reusable building blocks for formalizing upper bounds on the number
of positive mass-action steady states in chemical reaction network theory (CRNT):

1. Mass-action monomials, positive steady states for fully open single-reversible-reaction
   networks, reaction-orientation symmetry, and cardinality-transfer helpers.
2. General Rolle root-counting lemmas on convex intervals in `ℝ`, including strict
   concavity / nonvanishing second-derivative root bounds (`≤ 2` zeros) and an
   inflection-sign lemma (`f = 0 → f' > 0` implies `≤ 1` zero).
3. Logarithmic differentiation of finite products and third-order derivative sign
   preservation (`HasDeriv3On` / `NonnegDeriv3On`) for products, positive affine powers,
   and reciprocal affine powers.
4. Log-barrier rational derivative bounds (`h = w' / (1 - w)` and `(t * h)'' > 0`) and
   affine-ratio second-derivative bounds.
-/

@[expose] public section

namespace FeliuHelmer

/-! ## 1. Mass-Action CRNT Primitives and Cardinality Helpers -/

/-- Mass-action monomial `x^a = ∏ i, (x i) ^ (a i)`. -/
def monomial {n : ℕ} (x : Fin n → ℝ) (a : Fin n → ℕ) : ℝ :=
  ∏ i, (x i) ^ (a i)

lemma monomial_pos {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (a : Fin n → ℕ) :
    0 < monomial x a := by
  unfold monomial
  exact Finset.prod_pos fun i _ => pow_pos (hx i) (a i)

lemma monomial_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (a : Fin n → ℕ) :
    monomial x a ≠ 0 :=
  (monomial_pos hx a).ne'

/-- Positive mass-action steady-state predicate for a fully open network with one
reversible reaction `∑ a_i X_i <-> ∑ b_i X_i` (rate constants `k_pos, k_neg`) and
inflows/outflows `0 <-> X_i` (rate constants `p_i, q_i`). -/
def IsPosSteadyState {n : ℕ} (a b : Fin n → ℕ) (k_pos k_neg : ℝ)
    (p q : Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧
  ∀ i, ((b i : ℝ) - (a i : ℝ)) * (k_pos * monomial x a - k_neg * monomial x b) +
    p i - q i * x i = 0

/-- The set of all positive mass-action steady states. -/
def posSteadyStates {n : ℕ} (a b : Fin n → ℕ) (k_pos k_neg : ℝ)
    (p q : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | IsPosSteadyState a b k_pos k_neg p q x}

/-- Exchanging forward and reverse directions of the reaction leaves the set of positive
mass-action steady states literally unchanged. -/
lemma posSteadyStates_swap {n : ℕ} (a b : Fin n → ℕ) (k_pos k_neg : ℝ)
    (p q : Fin n → ℝ) :
    posSteadyStates b a k_neg k_pos p q = posSteadyStates a b k_pos k_neg p q := by
  ext x
  simp only [posSteadyStates, Set.mem_ofPred_eq, IsPosSteadyState]
  constructor
  · rintro ⟨hx, heq⟩
    refine ⟨hx, fun i => ?_⟩
    have hi := heq i
    linarith
  · rintro ⟨hx, heq⟩
    refine ⟨hx, fun i => ?_⟩
    have hi := heq i
    linarith

/-- If `S` is finite with `S.ncard ≤ k`, then no injective map from `Fin (k + 1)` lands in `S`. -/
lemma no_injective_into_of_ncard_le {α : Type*} {S : Set α} {k : ℕ}
    (hfin : S.Finite) (hcard : S.ncard ≤ k)
    (f : Fin (k + 1) → α) (hinj : Function.Injective f) (hmem : ∀ i, f i ∈ S) : False := by
  have hsub : Set.range f ⊆ S := by
    rintro _ ⟨i, rfl⟩
    exact hmem i
  have hle : (Set.range f).ncard ≤ S.ncard := Set.ncard_le_ncard hsub hfin
  have hrange : (Set.range f).ncard = k + 1 := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
  omega

/-- If `S` is finite with `S.ncard ≤ 3`, there do not exist 4 pairwise distinct elements in `S`. -/
lemma no_four_distinct_of_ncard_le_three {α : Type*} {S : Set α}
    (hfin : S.Finite) (hcard : S.ncard ≤ 3)
    {x₁ x₂ x₃ x₄ : α} (h1 : x₁ ∈ S) (h2 : x₂ ∈ S) (h3 : x₃ ∈ S) (h4 : x₄ ∈ S)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) : False := by
  let f : Fin 4 → α := ![x₁, x₂, x₃, x₄]
  refine no_injective_into_of_ncard_le hfin hcard f ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    · exact (h12 hij).elim
    · exact (h13 hij).elim
    · exact (h14 hij).elim
    · exact (h12 hij.symm).elim
    · exact (h23 hij).elim
    · exact (h24 hij).elim
    · exact (h13 hij.symm).elim
    · exact (h23 hij.symm).elim
    · exact (h34 hij).elim
    · exact (h14 hij.symm).elim
    · exact (h24 hij.symm).elim
    · exact (h34 hij.symm).elim
  · intro i
    fin_cases i <;> simp [f, h1, h2, h3, h4]

/-- Transfer `Finite` and `ncard ≤ k` backward along an injection `f : S → T`. -/
lemma finite_and_ncard_le_of_injOn {α β : Type*} {S : Set α} {T : Set β} {f : α → β}
    (hinj : Set.InjOn f S) (hmaps : Set.MapsTo f S T)
    (hfin : T.Finite) {k : ℕ} (hcard : T.ncard ≤ k) :
    S.Finite ∧ S.ncard ≤ k := by
  have hsub : f '' S ⊆ T := hmaps.image_subset
  have hSfin : S.Finite := Set.Finite.of_finite_image (hfin.subset hsub) hinj
  have hScard : S.ncard ≤ k := by
    calc S.ncard = (f '' S).ncard := (hinj.ncard_image).symm
      _ ≤ T.ncard := Set.ncard_le_ncard hsub hfin
      _ ≤ k := hcard
  exact ⟨hSfin, hScard⟩

/-- Transfer `Finite` and `ncard ≤ k` forward along a bijection `f : S ↔ T`. -/
lemma finite_and_ncard_le_of_bijOn {α β : Type*} {S : Set α} {T : Set β} {f : α → β}
    (hbij : Set.BijOn f S T) (hfin : S.Finite) {k : ℕ} (hcard : S.ncard ≤ k) :
    T.Finite ∧ T.ncard ≤ k := by
  have hT : T = f '' S := hbij.image_eq.symm
  rw [hT]
  refine ⟨hfin.image f, ?_⟩
  calc (f '' S).ncard = S.ncard := hbij.injOn.ncard_image
    _ ≤ k := hcard

/-! ## 2. General Rolle Root-Counting on Convex Intervals -/

/-- A subset `A ⊆ ℝ` is finite with `A.ncard ≤ k` if and only if it contains no strictly
increasing `(k + 1)`-tuple. -/
theorem finite_and_ncard_le_iff_no_strictMono {A : Set ℝ} {k : ℕ} :
    (A.Finite ∧ A.ncard ≤ k) ↔
      ∀ g : Fin (k + 1) → ℝ, StrictMono g → ¬ ∀ i, g i ∈ A := by
  constructor
  · rintro ⟨hfin, hcard⟩ g hg hmem
    exact no_injective_into_of_ncard_le hfin hcard g hg.injective hmem
  · intro hno
    have hfin : A.Finite := by
      by_contra hinf
      obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 1)
      let e := F.orderEmbOfFin hFcard
      refine hno e e.strictMono fun i => hFsub ?_
      exact F.orderEmbOfFin_mem hFcard i
    refine ⟨hfin, ?_⟩
    by_contra hgt
    have hle : k + 1 ≤ hfin.toFinset.card := by
      have hnc : A.ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card A hfin
      omega
    obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hle
    let e := F.orderEmbOfFin hFcard
    refine hno e e.strictMono fun i => ?_
    have hi : e i ∈ F := F.orderEmbOfFin_mem hFcard i
    exact (hfin.mem_toFinset).mp (hFsub hi)

/-- Rolle step on strictly increasing tuples: if `f'` has no strictly increasing `m`-tuple
of zeros in a convex set `J`, then `f` has no strictly increasing `(m + 1)`-tuple of zeros
in `J`. -/
lemma no_strictMono_zeros_of_deriv {J : Set ℝ} (hJ : Convex ℝ J)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ J, HasDerivAt f (f' t) t) {m : ℕ}
    (h : ∀ g : Fin m → ℝ, StrictMono g → (∀ i, g i ∈ J) → ¬ ∀ i, f' (g i) = 0) :
    ∀ g : Fin (m + 1) → ℝ, StrictMono g → (∀ i, g i ∈ J) → ¬ ∀ i, f (g i) = 0 := by
  intro g hg hmem hzero
  have hex : ∀ i : Fin m, ∃ c ∈ Set.Ioo (g i.castSucc) (g i.succ), f' c = 0 := by
    intro i
    have hlt : g i.castSucc < g i.succ := hg Fin.castSucc_lt_succ
    have hsub : Set.Icc (g i.castSucc) (g i.succ) ⊆ J :=
      hJ.ordConnected.out (hmem i.castSucc) (hmem i.succ)
    have hcont : ContinuousOn f (Set.Icc (g i.castSucc) (g i.succ)) :=
      fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo (g i.castSucc) (g i.succ), HasDerivAt f (f' x) x :=
      fun x hx => hf x (hsub (Set.Ioo_subset_Icc_self hx))
    have heq : f (g i.castSucc) = f (g i.succ) := by
      rw [hzero i.castSucc, hzero i.succ]
    exact exists_hasDerivAt_eq_zero hlt hcont heq hderiv
  choose c hcIoo hczero using hex
  have hc_mono : StrictMono c := by
    intro i j hij
    have hle_idx : i.succ ≤ j.castSucc := by
      rw [Fin.le_iff_val_le_val]
      simp only [Fin.val_succ, Fin.val_castSucc]
      exact Nat.succ_le_of_lt hij
    calc c i < g i.succ := (hcIoo i).2
      _ ≤ g j.castSucc := hg.monotone hle_idx
      _ < c j := (hcIoo j).1
  have hc_mem : ∀ i, c i ∈ J := by
    intro i
    exact hJ.ordConnected.out (hmem i.castSucc) (hmem i.succ) (Set.Ioo_subset_Icc_self (hcIoo i))
  exact h c hc_mono hc_mem hczero

/-- General Rolle root-counting bound on a convex set `J ⊆ ℝ`: if `{t ∈ J | f' t = 0}`
is finite of cardinality at most `k`, then `{t ∈ J | f t = 0}` is finite of cardinality at
most `k + 1`. -/
theorem rolle_ncard_le {J : Set ℝ} (hJ : Convex ℝ J)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ J, HasDerivAt f (f' t) t)
    {k : ℕ} (hfin : {t ∈ J | f' t = 0}.Finite)
    (hcard : {t ∈ J | f' t = 0}.ncard ≤ k) :
    {t ∈ J | f t = 0}.Finite ∧ {t ∈ J | f t = 0}.ncard ≤ k + 1 := by
  rw [finite_and_ncard_le_iff_no_strictMono]
  have hno' := (finite_and_ncard_le_iff_no_strictMono).mp ⟨hfin, hcard⟩
  intro g hg hmem
  exact no_strictMono_zeros_of_deriv hJ hf
    (fun c hc hcJ hcz => hno' c hc fun i => ⟨hcJ i, hcz i⟩)
    g hg (fun i => (hmem i).1) (fun i => (hmem i).2)

/-- If `f' ≠ 0` everywhere on a convex set `J`, then `f` has at most 1 zero in `J`. -/
theorem zeros_ncard_le_one_of_deriv_ne_zero {J : Set ℝ} (hJ : Convex ℝ J)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ J, HasDerivAt f (f' t) t)
    (hne : ∀ t ∈ J, f' t ≠ 0) :
    {t ∈ J | f t = 0}.Finite ∧ {t ∈ J | f t = 0}.ncard ≤ 1 := by
  have hempty : {t ∈ J | f' t = 0} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact hne t
  have h0 : {t ∈ J | f' t = 0}.Finite ∧ {t ∈ J | f' t = 0}.ncard ≤ 0 := by
    rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩
  simpa using rolle_ncard_le hJ hf h0.1 h0.2

/-- If `f'' ≠ 0` everywhere on a convex set `J`, then `f` has at most 2 distinct zeros in `J`. -/
theorem zeros_ncard_le_two_of_second_deriv_ne_zero {J : Set ℝ} (hJ : Convex ℝ J)
    {f f' f'' : ℝ → ℝ} (hf1 : ∀ t ∈ J, HasDerivAt f (f' t) t)
    (hf2 : ∀ t ∈ J, HasDerivAt f' (f'' t) t)
    (hne : ∀ t ∈ J, f'' t ≠ 0) :
    {t ∈ J | f t = 0}.Finite ∧ {t ∈ J | f t = 0}.ncard ≤ 2 := by
  have h1 := zeros_ncard_le_one_of_deriv_ne_zero hJ hf2 hne
  exact rolle_ncard_le hJ hf1 h1.1 h1.2

/-- Strict concavity root bound: if `f'' < 0` on a convex set `J`, then `f` has at most 2
distinct zeros in `J`. -/
theorem zeros_ncard_le_two_of_second_deriv_neg {J : Set ℝ} (hJ : Convex ℝ J)
    {f f' f'' : ℝ → ℝ} (hf1 : ∀ t ∈ J, HasDerivAt f (f' t) t)
    (hf2 : ∀ t ∈ J, HasDerivAt f' (f'' t) t)
    (hneg : ∀ t ∈ J, f'' t < 0) :
    {t ∈ J | f t = 0}.Finite ∧ {t ∈ J | f t = 0}.ncard ≤ 2 :=
  zeros_ncard_le_two_of_second_deriv_ne_zero hJ hf1 hf2 fun t ht => (hneg t ht).ne

/-- Inflection / sign-change root bound (reusable for Tang-Wang sequestration networks):
if `f` is differentiable on a convex set `J` and `f'(t) > 0` at every zero `t ∈ J` of `f`,
then `f` has at most 1 zero in `J`. -/
theorem zeros_ncard_le_one_of_deriv_pos_at_zeros {J : Set ℝ} (hJ : Convex ℝ J)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ J, HasDerivAt f (f' t) t)
    (hpos : ∀ t ∈ J, f t = 0 → 0 < f' t) :
    {t ∈ J | f t = 0}.Finite ∧ {t ∈ J | f t = 0}.ncard ≤ 1 := by
  rw [finite_and_ncard_le_iff_no_strictMono]
  intro g hg hmem
  have hab : g 0 < g 1 := hg (by decide : (0 : Fin 2) < 1)
  have haJ : g 0 ∈ J := (hmem 0).1
  have hbJ : g 1 ∈ J := (hmem 1).1
  have ha0 : f (g 0) = 0 := (hmem 0).2
  have hb0 : f (g 1) = 0 := (hmem 1).2
  have hsub : Set.Icc (g 0) (g 1) ⊆ J := hJ.ordConnected.out haJ hbJ
  have hcont : ContinuousOn f (Set.Icc (g 0) (g 1)) :=
    fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt
  -- Near `g 0` on the right, `f > 0`.
  have hslope_a : Filter.Tendsto (fun x => (x - g 0)⁻¹ * (f x - f (g 0)))
      (nhdsWithin (g 0) (Set.Ioi (g 0))) (nhds (f' (g 0))) := by
    have h := (hasDerivAt_iff_tendsto_slope_left_right.mp (hf (g 0) haJ)).2
    have hfun : slope f (g 0) = fun x => (x - g 0)⁻¹ * (f x - f (g 0)) := by
      ext x
      rw [slope_def_field, div_eq_inv_mul]
    rwa [hfun] at h
  have hgt_a : ∀ᶠ x in nhdsWithin (g 0) (Set.Ioi (g 0)), 0 < (x - g 0)⁻¹ * (f x - f (g 0)) :=
    hslope_a.eventually (Ioi_mem_nhds (hpos (g 0) haJ ha0))
  have hIoo_a : ∀ᶠ x in nhdsWithin (g 0) (Set.Ioi (g 0)), x ∈ Set.Ioo (g 0) (g 1) :=
    Ioo_mem_nhdsGT hab
  obtain ⟨x₁, hx₁_Ioo, hx₁_slope⟩ := (hIoo_a.and hgt_a).exists
  have hx₁_pos : 0 < f x₁ := by
    have hdx : 0 < x₁ - g 0 := sub_pos.mpr hx₁_Ioo.1
    rw [ha0, sub_zero] at hx₁_slope
    nlinarith [inv_pos.mpr hdx, mul_inv_cancel₀ hdx.ne']
  -- Near `g 1` on the left, `f < 0`.
  have hslope_b : Filter.Tendsto (fun x => (x - g 1)⁻¹ * (f x - f (g 1)))
      (nhdsWithin (g 1) (Set.Iio (g 1))) (nhds (f' (g 1))) := by
    have h := (hasDerivAt_iff_tendsto_slope_left_right.mp (hf (g 1) hbJ)).1
    have hfun : slope f (g 1) = fun x => (x - g 1)⁻¹ * (f x - f (g 1)) := by
      ext x
      rw [slope_def_field, div_eq_inv_mul]
    rwa [hfun] at h
  have hgt_b : ∀ᶠ x in nhdsWithin (g 1) (Set.Iio (g 1)), 0 < (x - g 1)⁻¹ * (f x - f (g 1)) :=
    hslope_b.eventually (Ioi_mem_nhds (hpos (g 1) hbJ hb0))
  have hIoo_b : ∀ᶠ x in nhdsWithin (g 1) (Set.Iio (g 1)), x ∈ Set.Ioo x₁ (g 1) :=
    Ioo_mem_nhdsLT hx₁_Ioo.2
  obtain ⟨x₂, hx₂_Ioo, hx₂_slope⟩ := (hIoo_b.and hgt_b).exists
  have hx₂_neg : f x₂ < 0 := by
    have hdx : x₂ - g 1 < 0 := sub_neg.mpr hx₂_Ioo.2
    rw [hb0, sub_zero] at hx₂_slope
    have hinv : (x₂ - g 1)⁻¹ < 0 := inv_lt_zero.mpr hdx
    nlinarith
  -- Let `c` be the infimum of `{x ∈ [x₁, g 1] | f x ≤ 0}`.
  let S : Set ℝ := {x ∈ Set.Icc x₁ (g 1) | f x ≤ 0}
  have hS_nonempty : S.Nonempty := ⟨x₂, ⟨hx₂_Ioo.1.le, hx₂_Ioo.2.le⟩, hx₂_neg.le⟩
  have hS_bdd : BddBelow S := ⟨x₁, fun x hx => hx.1.1⟩
  let c : ℝ := sInf S
  have hc_ge : x₁ ≤ c := le_csInf hS_nonempty fun x hx => hx.1.1
  have hc_le : c ≤ x₂ := csInf_le hS_bdd ⟨⟨hx₂_Ioo.1.le, hx₂_Ioo.2.le⟩, hx₂_neg.le⟩
  have hc_Icc : c ∈ Set.Icc (g 0) (g 1) :=
    ⟨hx₁_Ioo.1.le.trans hc_ge, hc_le.trans hx₂_Ioo.2.le⟩
  have hc_J : c ∈ J := hsub hc_Icc
  have hS_closed : IsClosed S := by
    have hcont1 : ContinuousOn f (Set.Icc x₁ (g 1)) :=
      hcont.mono (Set.Icc_subset_Icc hx₁_Ioo.1.le le_rfl)
    exact hcont1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hc_mem : c ∈ S := hS_closed.csInf_mem hS_nonempty hS_bdd
  have hfc_le : f c ≤ 0 := hc_mem.2
  have hx₁_lt_c : x₁ < c := by
    rcases eq_or_lt_of_le hc_ge with hEq | hLt
    · exfalso
      rw [← hEq] at hfc_le
      linarith
    · exact hLt
  have hpos_left : ∀ y ∈ Set.Ico x₁ c, 0 < f y := by
    intro y hy
    by_contra hle
    have hle' : f y ≤ 0 := not_lt.mp hle
    have hyS : y ∈ S := ⟨⟨hy.1, hy.2.le.trans (hc_le.trans hx₂_Ioo.2.le)⟩, hle'⟩
    have : c ≤ y := csInf_le hS_bdd hyS
    linarith [hy.2]
  have hIco_ev : ∀ᶠ y in nhdsWithin c (Set.Iio c), y ∈ Set.Ico x₁ c :=
    Ico_mem_nhdsLT hx₁_lt_c
  have hfc_ge : 0 ≤ f c := by
    have hcont_c : ContinuousWithinAt f (Set.Iio c) c :=
      (hf c hc_J).continuousAt.continuousWithinAt
    have hge : ∀ᶠ y in nhdsWithin c (Set.Iio c), 0 ≤ f y :=
      hIco_ev.mono fun y hy => (hpos_left y hy).le
    exact ge_of_tendsto hcont_c hge
  have hfc_eq : f c = 0 := le_antisymm hfc_le hfc_ge
  have hderiv_le : f' c ≤ 0 := by
    have hslope_c : Filter.Tendsto (fun y => (y - c)⁻¹ * (f y - f c))
        (nhdsWithin c (Set.Iio c)) (nhds (f' c)) := by
      have h := (hasDerivAt_iff_tendsto_slope_left_right.mp (hf c hc_J)).1
      have hfun : slope f c = fun y => (y - c)⁻¹ * (f y - f c) := by
        ext y
        rw [slope_def_field, div_eq_inv_mul]
      rwa [hfun] at h
    have hle : ∀ᶠ y in nhdsWithin c (Set.Iio c), (y - c)⁻¹ * (f y - f c) ≤ 0 := by
      refine hIco_ev.mono fun y hy => ?_
      rw [hfc_eq, sub_zero]
      have h1 : 0 < f y := hpos_left y hy
      have h2 : (y - c)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hy.2)
      nlinarith
    exact le_of_tendsto hslope_c hle
  linarith [hpos c hc_J hfc_eq]

/-! ## 3. Logarithmic Derivative of Products and Third-Order Derivative Sign Preservation -/

/-- Logarithmic derivative rule for a finite product of nonvanishing differentiable functions. -/
lemma hasDerivAt_finset_prod_logDeriv {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t : ℝ}
    (hd : ∀ i ∈ s, HasDerivAt (f i) (f' i) t)
    (hne : ∀ i ∈ s, f i t ≠ 0) :
    HasDerivAt (fun x => ∏ i ∈ s, f i x)
      ((∏ i ∈ s, f i t) * ∑ i ∈ s, f' i / f i t) t := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using hasDerivAt_const t (1 : ℝ)
  | @insert a s ha ih =>
    have hd_a : HasDerivAt (f a) (f' a) t := hd a (Finset.mem_insert_self a s)
    have hne_a : f a t ≠ 0 := hne a (Finset.mem_insert_self a s)
    have ih' := ih
      (fun i hi => hd i (Finset.mem_insert_of_mem hi))
      (fun i hi => hne i (Finset.mem_insert_of_mem hi))
    have hmul : HasDerivAt (fun x => f a x * ∏ i ∈ s, f i x)
        (f' a * (∏ i ∈ s, f i t) + f a t * ((∏ i ∈ s, f i t) * ∑ i ∈ s, f' i / f i t)) t :=
      hd_a.mul ih'
    have hfun : (fun x => ∏ i ∈ insert a s, f i x) =
        fun x => f a x * ∏ i ∈ s, f i x := by
      ext x
      exact Finset.prod_insert ha
    rw [hfun]
    refine hmul.congr_deriv ?_
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    field_simp [hne_a]

/-- `HasDeriv3On f f1 f2 f3 S` records that `f` has three successive derivatives
`f1`, `f2`, `f3` at every point of `S`. -/
structure HasDeriv3On (f f1 f2 f3 : ℝ → ℝ) (S : Set ℝ) : Prop where
  deriv1 : ∀ t ∈ S, HasDerivAt f (f1 t) t
  deriv2 : ∀ t ∈ S, HasDerivAt f1 (f2 t) t
  deriv3 : ∀ t ∈ S, HasDerivAt f2 (f3 t) t

lemma hasDeriv3On_const (c : ℝ) (S : Set ℝ) :
    HasDeriv3On (fun _ => c) (fun _ => 0) (fun _ => 0) (fun _ => 0) S where
  deriv1 t _ := hasDerivAt_const t c
  deriv2 t _ := hasDerivAt_const t 0
  deriv3 t _ := hasDerivAt_const t 0

/-- Third-order Leibniz product rule on `S`. -/
lemma hasDeriv3On_mul {f f1 f2 f3 g g1 g2 g3 : ℝ → ℝ} {S : Set ℝ}
    (hf : HasDeriv3On f f1 f2 f3 S) (hg : HasDeriv3On g g1 g2 g3 S) :
    HasDeriv3On
      (fun t => f t * g t)
      (fun t => f1 t * g t + f t * g1 t)
      (fun t => f2 t * g t + 2 * f1 t * g1 t + f t * g2 t)
      (fun t => f3 t * g t + 3 * f2 t * g1 t + 3 * f1 t * g2 t + f t * g3 t) S where
  deriv1 t ht := (hf.deriv1 t ht).mul (hg.deriv1 t ht)
  deriv2 t ht := by
    have h1 := (hf.deriv2 t ht).mul (hg.deriv1 t ht)
    have h2 := (hf.deriv1 t ht).mul (hg.deriv2 t ht)
    exact (h1.add h2).congr_deriv (by ring)
  deriv3 t ht := by
    have h1 := (hf.deriv3 t ht).mul (hg.deriv1 t ht)
    have h2 : HasDerivAt (fun x => 2 * f1 x * g1 x)
        (2 * f2 t * g1 t + 2 * f1 t * g2 t) t := by
      have h2' := ((hf.deriv2 t ht).const_mul 2).mul (hg.deriv2 t ht)
      exact h2'.congr_deriv (by ring)
    have h3 := (hf.deriv1 t ht).mul (hg.deriv3 t ht)
    exact ((h1.add h2).add h3).congr_deriv (by ring)

/-- `NonnegDeriv3On f S` means `f` has three successive derivatives on `S` such that
`f`, `f'`, `f''`, and `f'''` are all nonnegative on `S`. -/
def NonnegDeriv3On (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∃ f1 f2 f3 : ℝ → ℝ, HasDeriv3On f f1 f2 f3 S ∧
    (∀ t ∈ S, 0 ≤ f t) ∧ (∀ t ∈ S, 0 ≤ f1 t) ∧
    (∀ t ∈ S, 0 ≤ f2 t) ∧ (∀ t ∈ S, 0 ≤ f3 t)

lemma nonnegDeriv3On_const {c : ℝ} (hc : 0 ≤ c) (S : Set ℝ) :
    NonnegDeriv3On (fun _ => c) S :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, hasDeriv3On_const c S,
    fun _ _ => hc, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl⟩

/-- Product of two nonnegative `C^3` functions with nonnegative derivatives up to order 3
again has nonnegative derivatives up to order 3. -/
lemma nonnegDeriv3On_mul {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : NonnegDeriv3On f S) (hg : NonnegDeriv3On g S) :
    NonnegDeriv3On (fun t => f t * g t) S := by
  rcases hf with ⟨f1, f2, f3, hfd, hf0, hf1, hf2, hf3⟩
  rcases hg with ⟨g1, g2, g3, hgd, hg0, hg1, hg2, hg3⟩
  refine ⟨_, _, _, hasDeriv3On_mul hfd hgd, ?_, ?_, ?_, ?_⟩
  · intro t ht; exact mul_nonneg (hf0 t ht) (hg0 t ht)
  · intro t ht; have := hf0 t ht; have := hf1 t ht; have := hg0 t ht; have := hg1 t ht; positivity
  · intro t ht
    have := hf0 t ht; have := hf1 t ht; have := hf2 t ht
    have := hg0 t ht; have := hg1 t ht; have := hg2 t ht
    positivity
  · intro t ht
    have := hf0 t ht; have := hf1 t ht; have := hf2 t ht; have := hf3 t ht
    have := hg0 t ht; have := hg1 t ht; have := hg2 t ht; have := hg3 t ht
    positivity

lemma nonnegDeriv3On_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, NonnegDeriv3On (f i) S) :
    NonnegDeriv3On (fun t => ∏ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using nonnegDeriv3On_const (c := 1) zero_le_one S
  | @insert a s ha ih =>
    have hfun : (fun t => ∏ i ∈ insert a s, f i t) =
        fun t => f a t * ∏ i ∈ s, f i t := by
      ext t
      exact Finset.prod_insert ha
    rw [hfun]
    exact nonnegDeriv3On_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma hasDerivAt_affine (r s t : ℝ) :
    HasDerivAt (fun x => r + s * x) s t := by
  have h1 : HasDerivAt (fun x => s * x) s t := by
    exact ((hasDerivAt_id t).const_mul s).congr_deriv (mul_one s)
  exact h1.const_add r

lemma hasDerivAt_affine_pow (r s t : ℝ) (k : ℕ) :
    HasDerivAt (fun x => (r + s * x) ^ k) ((k : ℝ) * s * (r + s * t) ^ (k - 1)) t := by
  exact ((hasDerivAt_affine r s t).pow k).congr_deriv (by ring)

/-- Explicit first three derivatives of a positive-integer power `(r + s * t) ^ k` of an
affine function. -/
lemma hasDeriv3On_affine_pow (r s : ℝ) (k : ℕ) (S : Set ℝ) :
    HasDeriv3On
      (fun t => (r + s * t) ^ k)
      (fun t => (k : ℝ) * s * (r + s * t) ^ (k - 1))
      (fun t => ((k * (k - 1) : ℕ) : ℝ) * s ^ 2 * (r + s * t) ^ (k - 2))
      (fun t => ((k * (k - 1) * (k - 2) : ℕ) : ℝ) * s ^ 3 * (r + s * t) ^ (k - 3)) S where
  deriv1 t _ := hasDerivAt_affine_pow r s t k
  deriv2 t _ := by
    have h : HasDerivAt (fun x => (k : ℝ) * s * (r + s * x) ^ (k - 1))
        ((k : ℝ) * s * (((k - 1 : ℕ) : ℝ) * s * (r + s * t) ^ (k - 1 - 1))) t :=
      (hasDerivAt_affine_pow r s t (k - 1)).const_mul ((k : ℝ) * s)
    refine h.congr_deriv ?_
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [hsub]
    push_cast
    ring
  deriv3 t _ := by
    have h : HasDerivAt (fun x => ((k * (k - 1) : ℕ) : ℝ) * s ^ 2 * (r + s * x) ^ (k - 2))
        (((k * (k - 1) : ℕ) : ℝ) * s ^ 2 * (((k - 2 : ℕ) : ℝ) * s * (r + s * t) ^ (k - 2 - 1))) t :=
      (hasDerivAt_affine_pow r s t (k - 2)).const_mul (((k * (k - 1) : ℕ) : ℝ) * s ^ 2)
    refine h.congr_deriv ?_
    have hsub : k - 2 - 1 = k - 3 := by omega
    rw [hsub]
    push_cast
    ring

/-- Positive affine powers `(r + s * t) ^ k` with `s ≥ 0` and `r + s * t ≥ 0` on `S` have
nonnegative derivatives up to order 3. -/
lemma nonnegDeriv3On_affine_pow {r s : ℝ} {k : ℕ} {S : Set ℝ}
    (hs : 0 ≤ s) (hpos : ∀ t ∈ S, 0 ≤ r + s * t) :
    NonnegDeriv3On (fun t => (r + s * t) ^ k) S := by
  refine ⟨_, _, _, hasDeriv3On_affine_pow r s k S, ?_, ?_, ?_, ?_⟩
  · intro t ht; exact pow_nonneg (hpos t ht) k
  · intro t ht; have := hpos t ht; positivity
  · intro t ht; have := hpos t ht; positivity
  · intro t ht; have := hpos t ht; positivity

lemma hasDerivAt_affine_zpow {r s t : ℝ} (d : ℤ) (hne : r + s * t ≠ 0) :
    HasDerivAt (fun x => (r + s * x) ^ d) ((d : ℝ) * (r + s * t) ^ (d - 1) * s) t := by
  have hz : HasDerivAt (fun y : ℝ => y ^ d) ((d : ℝ) * (r + s * t) ^ (d - 1)) (r + s * t) :=
    hasDerivAt_zpow d (r + s * t) (Or.inl hne)
  exact hz.comp t (hasDerivAt_affine r s t)

lemma hasDerivAt_affine_neg_zpow {r s t : ℝ} (m : ℕ) (hne : r + s * t ≠ 0) :
    HasDerivAt (fun x => (r + s * x) ^ (-(m : ℤ)))
      ((m : ℝ) * (-s) * (r + s * t) ^ (-((m + 1 : ℕ) : ℤ))) t := by
  refine (hasDerivAt_affine_zpow (-(m : ℤ)) hne).congr_deriv ?_
  have hexp : (-(m : ℤ) - 1) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hexp]
  push_cast
  ring

/-- Explicit first three derivatives of a reciprocal affine power `(r + s * t) ^ (-k)`
on any set `S` where `r + s * t ≠ 0`. -/
lemma hasDeriv3On_affine_neg_zpow {r s : ℝ} (k : ℕ) {S : Set ℝ}
    (hne : ∀ t ∈ S, r + s * t ≠ 0) :
    HasDeriv3On
      (fun t => (r + s * t) ^ (-(k : ℤ)))
      (fun t => (k : ℝ) * (-s) * (r + s * t) ^ (-((k + 1 : ℕ) : ℤ)))
      (fun t => ((k * (k + 1) : ℕ) : ℝ) * (-s) ^ 2 * (r + s * t) ^ (-((k + 2 : ℕ) : ℤ)))
      (fun t => ((k * (k + 1) * (k + 2) : ℕ) : ℝ) * (-s) ^ 3 * (r + s * t) ^ (-((k + 3 : ℕ) : ℤ)))
      S where
  deriv1 t ht := hasDerivAt_affine_neg_zpow k (hne t ht)
  deriv2 t ht := by
    have h := (hasDerivAt_affine_neg_zpow (k + 1) (hne t ht)).const_mul ((k : ℝ) * (-s))
    refine h.congr_deriv ?_
    have hexp : k + 1 + 1 = k + 2 := by omega
    rw [hexp]
    push_cast
    ring
  deriv3 t ht := by
    have h := (hasDerivAt_affine_neg_zpow (k + 2) (hne t ht)).const_mul
      (((k * (k + 1) : ℕ) : ℝ) * (-s) ^ 2)
    refine h.congr_deriv ?_
    have hexp : k + 2 + 1 = k + 3 := by omega
    rw [hexp]
    push_cast
    ring

/-- For `k ≥ 1`, `s < 0`, and `r + s * t > 0` on `S`, the reciprocal affine power
`(r + s * t) ^ (-k)` has strictly positive first three derivatives on `S`. -/
lemma posDeriv3On_affine_neg_zpow {r s : ℝ} {k : ℕ} {S : Set ℝ}
    (hk : 1 ≤ k) (hs : s < 0) (hpos : ∀ t ∈ S, 0 < r + s * t) :
    ∃ f1 f2 f3 : ℝ → ℝ, HasDeriv3On (fun t => (r + s * t) ^ (-(k : ℤ))) f1 f2 f3 S ∧
      (∀ t ∈ S, 0 < f1 t) ∧ (∀ t ∈ S, 0 < f2 t) ∧ (∀ t ∈ S, 0 < f3 t) := by
  refine ⟨_, _, _, hasDeriv3On_affine_neg_zpow k (fun t ht => (hpos t ht).ne'), ?_, ?_, ?_⟩
  · intro t ht
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hms : 0 < -s := neg_pos.mpr hs
    have hzp : 0 < (r + s * t) ^ (-((k + 1 : ℕ) : ℤ)) := zpow_pos (hpos t ht) _
    positivity
  · intro t ht
    have hk0 : (0 : ℝ) < ((k * (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hk) (Nat.succ_pos k)
    have hms : 0 < -s := neg_pos.mpr hs
    have hzp : 0 < (r + s * t) ^ (-((k + 2 : ℕ) : ℤ)) := zpow_pos (hpos t ht) _
    positivity
  · intro t ht
    have hk0 : (0 : ℝ) < ((k * (k + 1) * (k + 2) : ℕ) : ℝ) := by
      have h1 : 0 < k * (k + 1) :=
        Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hk) (Nat.succ_pos k)
      exact_mod_cast Nat.mul_pos h1 (Nat.succ_pos (k + 1))
    have hms : 0 < -s := neg_pos.mpr hs
    have hzp : 0 < (r + s * t) ^ (-((k + 3 : ℕ) : ℤ)) := zpow_pos (hpos t ht) _
    positivity

/-- Reciprocal affine powers `(r + s * t) ^ (-k)` with `s ≤ 0` and `r + s * t > 0` on `S`
have nonnegative derivatives up to order 3. -/
lemma nonnegDeriv3On_affine_neg_zpow {r s : ℝ} {k : ℕ} {S : Set ℝ}
    (hs : s ≤ 0) (hpos : ∀ t ∈ S, 0 < r + s * t) :
    NonnegDeriv3On (fun t => (r + s * t) ^ (-(k : ℤ))) S := by
  refine ⟨_, _, _, hasDeriv3On_affine_neg_zpow k (fun t ht => (hpos t ht).ne'), ?_, ?_, ?_, ?_⟩
  · intro t ht; exact (zpow_pos (hpos t ht) _).le
  · intro t ht
    have hms : 0 ≤ -s := neg_nonneg.mpr hs
    have hzp : 0 ≤ (r + s * t) ^ (-((k + 1 : ℕ) : ℤ)) := (zpow_pos (hpos t ht) _).le
    positivity
  · intro t ht
    have hms : 0 ≤ -s := neg_nonneg.mpr hs
    have hzp : 0 ≤ (r + s * t) ^ (-((k + 2 : ℕ) : ℤ)) := (zpow_pos (hpos t ht) _).le
    positivity
  · intro t ht
    have hms : 0 ≤ -s := neg_nonneg.mpr hs
    have hzp : 0 ≤ (r + s * t) ^ (-((k + 3 : ℕ) : ℤ)) := (zpow_pos (hpos t ht) _).le
    positivity

/-- Unified integer-power affine derivative lemma: whenever `d * s ≥ 0` and `r + s * t > 0`
on `S`, the function `t ↦ (r + s * t) ^ d` has nonnegative derivatives up to order 3 on `S`. -/
lemma nonnegDeriv3On_affine_zpow {r s : ℝ} {d : ℤ} {S : Set ℝ}
    (hds : 0 ≤ (d : ℝ) * s) (hpos : ∀ t ∈ S, 0 < r + s * t) :
    NonnegDeriv3On (fun t => (r + s * t) ^ d) S := by
  rcases lt_trichotomy d 0 with hneg | rfl | hpos_d
  · lift (-d) to ℕ using (by omega) with k hk
    have hd : d = -(k : ℤ) := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 0 < (k : ℤ) := by omega
      exact_mod_cast this
    have hs : s ≤ 0 := by
      rw [hd] at hds
      push_cast at hds
      nlinarith
    rw [hd]
    exact nonnegDeriv3On_affine_neg_zpow hs hpos
  · simp only [zpow_zero]
    exact nonnegDeriv3On_const zero_le_one S
  · lift d to ℕ using (by omega) with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hpos_d
    have hs : 0 ≤ s := by
      push_cast at hds
      nlinarith
    have hfun : (fun t => (r + s * t) ^ (k : ℤ)) = fun t => (r + s * t) ^ k := by
      ext t
      exact zpow_natCast (r + s * t) k
    rw [hfun]
    exact nonnegDeriv3On_affine_pow hs fun t ht => (hpos t ht).le

/-! ## 4. Log-Barrier Rational Derivative and Affine-Ratio Curvature Lemmas -/

/-- First and second derivatives of the affine ratio `t ↦ s * t / (r + s * t)` and
concavity sign when `r > 0` and `r + s * t > 0`. -/
lemma hasDerivAt_affine_ratio_deriv1 {r s t : ℝ} (hne : r + s * t ≠ 0) :
    HasDerivAt (fun x => s * x / (r + s * x)) (r * s / (r + s * t) ^ 2) t := by
  have hnum : HasDerivAt (fun x => s * x) s t :=
    ((hasDerivAt_id t).const_mul s).congr_deriv (mul_one s)
  have hden : HasDerivAt (fun x => r + s * x) s t := hasDerivAt_affine r s t
  refine (hnum.div hden hne).congr_deriv ?_
  field_simp [hne]
  ring

lemma hasDerivAt_affine_ratio_deriv2 {r s t : ℝ} (hne : r + s * t ≠ 0) :
    HasDerivAt (fun x => r * s / (r + s * x) ^ 2) (-2 * r * s ^ 2 / (r + s * t) ^ 3) t := by
  have hden : HasDerivAt (fun x => (r + s * x) ^ 2) (2 * s * (r + s * t)) t :=
    ((hasDerivAt_affine r s t).pow 2).congr_deriv (by ring)
  have h := (hasDerivAt_const t (r * s)).div hden (pow_ne_zero 2 hne)
  refine h.congr_deriv ?_
  field_simp [hne]
  ring

lemma affine_ratio_second_deriv_nonpos {r s t : ℝ} (hr : 0 < r) (hx : 0 < r + s * t) :
    -2 * r * s ^ 2 / (r + s * t) ^ 3 ≤ 0 := by
  have hnum : 0 ≤ 2 * r * s ^ 2 := by positivity
  have hden : 0 < (r + s * t) ^ 3 := pow_pos hx 3
  have hdiv : 0 ≤ 2 * r * s ^ 2 / (r + s * t) ^ 3 := div_nonneg hnum hden.le
  linarith [show -2 * r * s ^ 2 / (r + s * t) ^ 3 = -(2 * r * s ^ 2 / (r + s * t) ^ 3) by ring]

/-- Log-barrier rational derivative lemma: for `w < 1` with `w' > 0`, `w'' ≥ 0`, `w''' ≥ 0`,
setting `h = w' / (1 - w)` gives `h' > 0` and `h'' ≥ 0`, and for `t > 0`,
`(t * h)'' = 2 * h' + t * h'' > 0`. -/
lemma logBarrier_derivs {w w1 w2 w3 : ℝ → ℝ} {J : Set ℝ}
    (hw : HasDeriv3On w w1 w2 w3 J)
    (hw_lt : ∀ t ∈ J, w t < 1)
    (hw1_pos : ∀ t ∈ J, 0 < w1 t)
    (hw2_nonneg : ∀ t ∈ J, 0 ≤ w2 t)
    (hw3_nonneg : ∀ t ∈ J, 0 ≤ w3 t) :
    let h := fun t => w1 t / (1 - w t)
    let h1 := fun t => w2 t / (1 - w t) + (w1 t) ^ 2 / (1 - w t) ^ 2
    let h2 := fun t =>
      w3 t / (1 - w t) + 3 * w1 t * w2 t / (1 - w t) ^ 2 + 2 * (w1 t) ^ 3 / (1 - w t) ^ 3
    (∀ t ∈ J, HasDerivAt h (h1 t) t) ∧
    (∀ t ∈ J, 0 < h1 t) ∧
    (∀ t ∈ J, HasDerivAt h1 (h2 t) t) ∧
    (∀ t ∈ J, 0 ≤ h2 t) ∧
    (∀ t ∈ J, HasDerivAt (fun x => x * h x) (h t + t * h1 t) t) ∧
    (∀ t ∈ J, HasDerivAt (fun x => h x + x * h1 x) (2 * h1 t + t * h2 t) t) ∧
    (∀ t ∈ J, 0 < t → 0 < 2 * h1 t + t * h2 t) := by
  intro h h1 h2
  have h1mw_pos : ∀ t ∈ J, 0 < 1 - w t := fun t ht => sub_pos.mpr (hw_lt t ht)
  have h1mw_ne : ∀ t ∈ J, 1 - w t ≠ 0 := fun t ht => (h1mw_pos t ht).ne'
  have hd_1mw : ∀ t ∈ J, HasDerivAt (fun x => 1 - w x) (-w1 t) t :=
    fun t ht => (hw.deriv1 t ht).const_sub (1 : ℝ)
  have hh1 : ∀ t ∈ J, HasDerivAt h (h1 t) t := by
    intro t ht
    refine ((hw.deriv2 t ht).div (hd_1mw t ht) (h1mw_ne t ht)).congr_deriv ?_
    dsimp only [h1]
    field_simp [h1mw_ne t ht]
    ring
  have hh1_pos : ∀ t ∈ J, 0 < h1 t := by
    intro t ht
    dsimp only [h1]
    have hden := h1mw_pos t ht
    have hw1 := hw1_pos t ht
    have hw2 := hw2_nonneg t ht
    have hterm1 : 0 ≤ w2 t / (1 - w t) := div_nonneg hw2 hden.le
    have hterm2 : 0 < (w1 t) ^ 2 / (1 - w t) ^ 2 := div_pos (sq_pos_of_pos hw1) (sq_pos_of_pos hden)
    linarith
  have hh2 : ∀ t ∈ J, HasDerivAt h1 (h2 t) t := by
    intro t ht
    have hdA : HasDerivAt (fun x => w2 x / (1 - w x))
        ((w3 t * (1 - w t) - w2 t * (-w1 t)) / (1 - w t) ^ 2) t :=
      (hw.deriv3 t ht).div (hd_1mw t ht) (h1mw_ne t ht)
    have hdNumB : HasDerivAt (fun x => (w1 x) ^ 2) (2 * w1 t * w2 t) t :=
      ((hw.deriv2 t ht).pow 2).congr_deriv (by ring)
    have hdDenB : HasDerivAt (fun x => (1 - w x) ^ 2) (2 * (1 - w t) * (-w1 t)) t :=
      ((hd_1mw t ht).pow 2).congr_deriv (by ring)
    have hdB := hdNumB.div hdDenB (pow_ne_zero 2 (h1mw_ne t ht))
    refine (hdA.add hdB).congr_deriv ?_
    dsimp only [h2]
    field_simp [h1mw_ne t ht]
    ring
  have hh2_nonneg : ∀ t ∈ J, 0 ≤ h2 t := by
    intro t ht
    dsimp only [h2]
    have hden := h1mw_pos t ht
    have hw1 := hw1_pos t ht
    have hw2 := hw2_nonneg t ht
    have hw3 := hw3_nonneg t ht
    positivity
  have hV1 : ∀ t ∈ J, HasDerivAt (fun x => x * h x) (h t + t * h1 t) t := by
    intro t ht
    exact ((hasDerivAt_id' t).mul (hh1 t ht)).congr_deriv (by ring)
  have hV2 : ∀ t ∈ J, HasDerivAt (fun x => h x + x * h1 x) (2 * h1 t + t * h2 t) t := by
    intro t ht
    have hmul := (hasDerivAt_id' t).mul (hh2 t ht)
    exact ((hh1 t ht).add hmul).congr_deriv (by ring)
  have hV2_pos : ∀ t ∈ J, 0 < t → 0 < 2 * h1 t + t * h2 t := by
    intro t ht ht_pos
    have h1p := hh1_pos t ht
    have h2n := hh2_nonneg t ht
    nlinarith
  exact ⟨hh1, hh1_pos, hh2, hh2_nonneg, hV1, hV2, hV2_pos⟩

end FeliuHelmer
