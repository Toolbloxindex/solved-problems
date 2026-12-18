module

public import DavenportIncidence.RankFour
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# General Rank-r Integral Hierarchy for C_2^r and Square-Root Bound (Lemma 6.1 & Theorem 5)

This module formalizes Section 7 (**Lemma 6.1**, `lem:binom-mono`, and **Theorem 5**,
`thm:general-r`) of *Coding-Theoretic Zero-Sum Incidence Identities, Characteristic-p Exactness,
and Exact Thresholds for Elementary Abelian 2-Groups*:

- **Lemma 6.1 (`lem:binom-mono`)**: Monotonicity of the central binomial tail: for all
  integers `c ≥ 2` and `t ≥ 0`, with `N := 2t + c`,
  `2^{-(N+2)} ∑_{k=0}^{t+1} C(N+2, k) - 2^{-N} ∑_{k=0}^t C(N, k) = 2^{-(N+2)} [C(N, t+1) - C(N, t)] > 0`.
- **Theorem 5 (`thm:general-r`)**: Defining `c_r` as the least integer `c ≥ r + 1` such that
  either `c ≥ 2^{r-1}` or (with `t^* := 2^{r-1} - c ≥ 1`)
  `2^r ∑_{k=0}^{t^*} C(2^r - c, k) < 2^{2^r - c}`:
  1. For every `r ≥ 2` and `t ≥ 1`, every indexed sequence of length `2t + c_r` over `C_2^r`
     admits an integral `I_t`-identity.
  2. For every `r ≥ 2`, `c_r ≤ ceil(sqrt((2 ln 2) * r) * 2^{r/2})`.
  3. For every `r ≥ 2`, every odd prime `p`, and every nontrivial finite abelian `p`-group `H`,
     `D(C_2^r × H) ≤ 2 (D(H) - 1) + c_r ≤ 2 (D(H) - 1) + ceil(sqrt((2 ln 2) * r) * 2^{r/2})`.
-/

@[expose] public section

namespace DavenportIncidence

open Finset

section LemmaBinomMono

/-- Exact natural-number Pascal identity for the central binomial tail:
`∑_{k=0}^{t+1} C(N+2, k) + C(N, t) = 4 ∑_{k=0}^t C(N, k) + C(N, t+1)`. -/
theorem binom_tail_step_nat (N t : ℕ) :
    (∑ k ∈ Finset.range (t + 2), (N + 2).choose k) + N.choose t =
      4 * (∑ k ∈ Finset.range (t + 1), N.choose k) + N.choose (t + 1) := by
  induction t with
  | zero =>
    simp [Finset.sum_range_succ, Nat.choose_zero_right, Nat.choose_one_right]
    omega
  | succ t ih =>
    have hpascal : (N + 2).choose (t + 2) =
        N.choose t + 2 * N.choose (t + 1) + N.choose (t + 2) := by
      have h1 : (N + 2).choose (t + 2) = (N + 1).choose (t + 1) + (N + 1).choose (t + 2) :=
        Nat.choose_succ_succ (N + 1) (t + 1)
      have h2 : (N + 1).choose (t + 1) = N.choose t + N.choose (t + 1) :=
        Nat.choose_succ_succ N t
      have h3 : (N + 1).choose (t + 2) = N.choose (t + 1) + N.choose (t + 2) :=
        Nat.choose_succ_succ N (t + 1)
      omega
    rw [Finset.sum_range_succ (fun k => (N + 2).choose k) (t + 2),
        Finset.sum_range_succ (fun k => N.choose k) (t + 1)]
    have ht2 : t + 1 + 1 = t + 2 := rfl
    rw [ht2]
    omega

/-- For `c ≥ 2` and `N = 2t + c`, `C(N, t) < C(N, t + 1)`. -/
theorem choose_lt_choose_succ_of_two_mul_add {c t : ℕ} (hc : 2 ≤ c) :
    (2 * t + c).choose t < (2 * t + c).choose (t + 1) := by
  have hrel : (2 * t + c).choose (t + 1) * (t + 1) =
      (2 * t + c).choose t * (2 * t + c - t) :=
    Nat.choose_succ_right_eq (2 * t + c) t
  have hpos : 0 < (2 * t + c).choose t := Nat.choose_pos (by omega)
  have hlt : t + 1 < 2 * t + c - t := by omega
  have hmul : (2 * t + c).choose t * (t + 1) < (2 * t + c).choose (t + 1) * (t + 1) := by
    rw [hrel]
    exact Nat.mul_lt_mul_of_pos_left hlt hpos
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- **Lemma 6.1 (`lem:binom-mono`, exact identity and positivity)**:
For all integers `c ≥ 2` and `t ≥ 0`, with `N := 2t + c`,
`2^{-(N+2)} ∑_{k=0}^{t+1} C(N+2, k) - 2^{-N} ∑_{k=0}^t C(N, k) = 2^{-(N+2)} [C(N, t+1) - C(N, t)] > 0`. -/
theorem central_binom_tail_mono {c t : ℕ} (hc : 2 ≤ c) :
    let N := 2 * t + c
    (1 / (2 : ℝ) ^ (N + 2)) * (∑ k ∈ Finset.range (t + 2), ((N + 2).choose k : ℝ)) -
        (1 / (2 : ℝ) ^ N) * (∑ k ∈ Finset.range (t + 1), (N.choose k : ℝ)) =
      (1 / (2 : ℝ) ^ (N + 2)) * ((N.choose (t + 1) : ℝ) - (N.choose t : ℝ)) ∧
    0 < (1 / (2 : ℝ) ^ (N + 2)) * ((N.choose (t + 1) : ℝ) - (N.choose t : ℝ)) := by
  intro N
  have hnat := binom_tail_step_nat N t
  have hreal :
      (∑ k ∈ Finset.range (t + 2), ((N + 2).choose k : ℝ)) + (N.choose t : ℝ) =
        4 * (∑ k ∈ Finset.range (t + 1), (N.choose k : ℝ)) + (N.choose (t + 1) : ℝ) := by
    exact_mod_cast hnat
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ (N + 2) := by positivity
  constructor
  · have hpow_eq : (2 : ℝ) ^ (N + 2) = 4 * (2 : ℝ) ^ N := by
      rw [pow_add]
      norm_num
      ring
    rw [hpow_eq]
    have h4ne : (4 * (2 : ℝ) ^ N) ≠ 0 := by positivity
    have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
    field_simp [h4ne, hne]
    linarith
  · have hlt : (N.choose t : ℝ) < (N.choose (t + 1) : ℝ) := by
      exact_mod_cast choose_lt_choose_succ_of_two_mul_add hc
    have hdiff : 0 < (N.choose (t + 1) : ℝ) - (N.choose t : ℝ) := sub_pos.mpr hlt
    exact mul_pos (div_pos one_pos hpow2_pos) hdiff

/-- Natural-number monotonicity of the central binomial tail ratio:
for `c ≥ 2` and `t₁ ≤ t₂`,
`(∑_{k=0}^{t₁} C(2t₁ + c, k)) * 2^{2t₂ + c} ≤ (∑_{k=0}^{t₂} C(2t₂ + c, k)) * 2^{2t₁ + c}`. -/
theorem binom_tail_ratio_mono_nat {c t₁ t₂ : ℕ} (hc : 2 ≤ c) (hle : t₁ ≤ t₂) :
    (∑ k ∈ Finset.range (t₁ + 1), (2 * t₁ + c).choose k) * 2 ^ (2 * t₂ + c) ≤
      (∑ k ∈ Finset.range (t₂ + 1), (2 * t₂ + c).choose k) * 2 ^ (2 * t₁ + c) := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hstep_nat := binom_tail_step_nat (2 * m + c) m
    have hlt := choose_lt_choose_succ_of_two_mul_add (c := c) (t := m) hc
    have hfour : 4 * (∑ k ∈ Finset.range (m + 1), (2 * m + c).choose k) ≤
        ∑ k ∈ Finset.range (m + 2), (2 * m + c + 2).choose k := by omega
    have hrew : 2 * (m + 1) + c = 2 * m + c + 2 := by omega
    rw [hrew]
    have hpow : 2 ^ (2 * m + c + 2) = 2 ^ (2 * m + c) * 4 := by
      rw [pow_add]
      norm_num
    rw [hpow, ← mul_assoc]
    calc (∑ k ∈ Finset.range (t₁ + 1), (2 * t₁ + c).choose k) * 2 ^ (2 * m + c) * 4
        ≤ (∑ k ∈ Finset.range (m + 1), (2 * m + c).choose k) * 2 ^ (2 * t₁ + c) * 4 :=
          Nat.mul_le_mul_right 4 ih
      _ = (4 * ∑ k ∈ Finset.range (m + 1), (2 * m + c).choose k) * 2 ^ (2 * t₁ + c) := by ring
      _ ≤ (∑ k ∈ Finset.range (m + 2), (2 * m + c + 2).choose k) * 2 ^ (2 * t₁ + c) :=
          Nat.mul_le_mul_right _ hfour

end LemmaBinomMono

section TheoremGeneralRank

/-- Condition defining the additive constant `c_r` in Theorem 5 (`thm:general-r`):
`c ≥ r + 1`, and either `c ≥ 2^{r-1}` or (with `t^* := 2^{r-1} - c ≥ 1`)
`2^r * ∑_{k=0}^{t^*} C(2^r - c, k) < 2^{2^r - c}`. -/
def crCond (r c : ℕ) : Prop :=
  r + 1 ≤ c ∧
    (2 ^ (r - 1) ≤ c ∨
      2 ^ r * ∑ k ∈ Finset.range (2 ^ (r - 1) - c + 1), (2 ^ r - c).choose k < 2 ^ (2 ^ r - c))

instance instDecidableCrCond (r c : ℕ) : Decidable (crCond r c) := by
  unfold crCond
  infer_instance

lemma exists_crCond (r : ℕ) : ∃ c : ℕ, crCond r c :=
  ⟨max (r + 1) (2 ^ (r - 1)), le_max_left _ _, Or.inl (le_max_right _ _)⟩

/-- The least integer `c_r ≥ r + 1` satisfying the Theorem 5 threshold condition. -/
def cConst (r : ℕ) : ℕ := Nat.find (exists_crCond r)

lemma cConst_spec (r : ℕ) : crCond r (cConst r) := Nat.find_spec (exists_crCond r)

lemma cConst_le_of_crCond {r c : ℕ} (h : crCond r c) : cConst r ≤ c :=
  Nat.find_min' (exists_crCond r) h

lemma succ_le_cConst (r : ℕ) : r + 1 ≤ cConst r := (cConst_spec r).1

/-- Hierarchy length function `L_r(0) = r + 1`, `L_r(t) = 2t + c_r` for `t ≥ 1`. -/
def Lr (r t : ℕ) : ℕ :=
  if t = 0 then r + 1 else 2 * t + cConst r

/-- Auxiliary induction step proving every sequence of length `L_r(t)` over `C_2^r` admits an
integral `I_t`-identity for all `r ≥ 2` and `t ≥ 0`. -/
theorem general_r_integral_hierarchy_all {r : ℕ} (hr : 2 ≤ r) (t : ℕ) :
    ∀ U : Fin (Lr r t) → (Fin r → ZMod 2), HasIncidenceIdentity ℤ U t := by
  induction t with
  | zero =>
    intro U
    have hvol : 2 ^ r * ∑ k ∈ Finset.range (0 + 1), (Lr r 0).choose k < 2 ^ Lr r 0 := by
      simp only [Lr, ↓reduceIte, zero_add, Finset.range_one, Finset.sum_singleton,
        Nat.choose_zero_right, mul_one]
      exact Nat.pow_lt_pow_right (by omega : 1 < 2) (Nat.lt_succ_self r)
    obtain ⟨c, _⟩ := sphere_packing_binary_pm_one (r := r) (N := Lr r 0) (t := 0) hvol U
    exact ⟨c⟩
  | succ t' ih =>
    intro U
    let t := t' + 1
    have ht_pos : 1 ≤ t := Nat.succ_pos t'
    have hLr_eq : Lr r t = 2 * t + cConst r := by
      simp only [Lr, t, Nat.succ_ne_zero, ↓reduceIte]
    have hcr_ge : r + 1 ≤ cConst r := succ_le_cConst r
    have hcr_ge2 : 2 ≤ cConst r := by omega
    by_cases hcase : t + cConst r ≤ 2 ^ (r - 1)
    · -- Case 1: `1 ≤ t ≤ 2^{r-1} - c_r`; sphere-packing via Lemma 6.1.
      have hcr_lt : cConst r < 2 ^ (r - 1) := by omega
      have hcond := (cConst_spec r).2
      have hvol_star :
          2 ^ r * ∑ k ∈ Finset.range (2 ^ (r - 1) - cConst r + 1),
            (2 ^ r - cConst r).choose k < 2 ^ (2 ^ r - cConst r) := by
        rcases hcond with hge | hlt
        · omega
        · exact hlt
      let tStar := 2 ^ (r - 1) - cConst r
      have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
        have : r = (r - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have hNstar : 2 * tStar + cConst r = 2 ^ r - cConst r := by omega
      have ht_le : t ≤ tStar := by omega
      have hmono := binom_tail_ratio_mono_nat (c := cConst r) hcr_ge2 ht_le
      rw [hNstar] at hmono
      have hvol_t :
          2 ^ r * ∑ k ∈ Finset.range (t + 1), (2 * t + cConst r).choose k <
            2 ^ (2 * t + cConst r) := by
        have hpos : 0 < 2 ^ (2 ^ r - cConst r) := pow_pos (by omega) _
        have hmul_lt :
            (2 ^ r * ∑ k ∈ Finset.range (t + 1), (2 * t + cConst r).choose k) *
              2 ^ (2 ^ r - cConst r) <
            2 ^ (2 * t + cConst r) * 2 ^ (2 ^ r - cConst r) := by
          calc (2 ^ r * ∑ k ∈ Finset.range (t + 1), (2 * t + cConst r).choose k) *
                  2 ^ (2 ^ r - cConst r)
              = 2 ^ r * ((∑ k ∈ Finset.range (t + 1), (2 * t + cConst r).choose k) *
                  2 ^ (2 ^ r - cConst r)) := by ring
            _ ≤ 2 ^ r * ((∑ k ∈ Finset.range (tStar + 1), (2 ^ r - cConst r).choose k) *
                  2 ^ (2 * t + cConst r)) := Nat.mul_le_mul_left _ hmono
            _ = (2 ^ r * ∑ k ∈ Finset.range (tStar + 1), (2 ^ r - cConst r).choose k) *
                  2 ^ (2 * t + cConst r) := by ring
            _ < 2 ^ (2 ^ r - cConst r) * 2 ^ (2 * t + cConst r) :=
                  Nat.mul_lt_mul_of_pos_right hvol_star (pow_pos (by omega) _)
            _ = 2 ^ (2 * t + cConst r) * 2 ^ (2 ^ r - cConst r) := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul_lt
      rw [← hLr_eq] at hvol_t
      obtain ⟨c, _⟩ := sphere_packing_binary_pm_one (r := r) (N := Lr r t) (t := t) hvol_t U
      exact ⟨c⟩
    · -- Case 2: `t ≥ 2^{r-1} + 1 - c_r`; short-zero lifting or hyperplane-Fourier criterion.
      rcases elemTwo_shortZero_or_injective U with ⟨B, hB, hBcard⟩ | hinj
      · have hlen : Lr r t' + 2 ≤ Lr r t := by
          rw [hLr_eq]
          by_cases ht0 : t' = 0
          · subst ht0
            simp only [Lr, ↓reduceIte, t]
            omega
          · simp only [Lr, ht0, ↓reduceIte, t]
            omega
        obtain ⟨ι, hdisj⟩ := exists_emb_disjoint_of_card_le_two hBcard hlen
        exact short_zero_lifting (t := t) ht_pos hB ι hdisj (ih (U ∘ ι))
      · have hN : 2 ^ (r - 1) + t + 1 ≤ Lr r t := by
          rw [hLr_eq]
          omega
        exact ⟨hyperplaneFourierIdentity U hinj hN⟩

/-- **Theorem 5(1) (`thm:general-r`)**: For every `r ≥ 2` and `t ≥ 1`, every indexed sequence of
length `2t + c_r` over `C_2^r` admits an integral `I_t`-identity. -/
theorem general_r_integral_hierarchy {r : ℕ} (hr : 2 ≤ r) {t : ℕ} (ht : 1 ≤ t) :
    ∀ U : Fin (2 * t + cConst r) → (Fin r → ZMod 2), HasIncidenceIdentity ℤ U t := by
  intro U
  have hLr : Lr r t = 2 * t + cConst r := by
    simp only [Lr, show t ≠ 0 by omega, ↓reduceIte]
  have hU : HasIncidenceIdentity ℤ (U ∘ Fin.castOrderIso hLr) t :=
    general_r_integral_hierarchy_all hr t (U ∘ Fin.castOrderIso hLr)
  exact hasIncidenceIdentity_of_emb (Fin.castOrderIso hLr).toEquiv.toEmbedding hU

/-- Elementary analytic inequality `cosh x ≤ exp (x^2 / 2)` for all `x ∈ ℝ`, proved via
elementary calculus without series machinery. -/
theorem cosh_le_exp_sq_div_two (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cosh y ≤ Real.exp (y ^ 2 / 2) := by
    intro y hy
    -- First show `0 ≤ z * cosh z - sinh z` for all `z ≥ 0`.
    let g : ℝ → ℝ := fun z => z * Real.cosh z - Real.sinh z
    have hg_deriv : ∀ z : ℝ, HasDerivAt g (z * Real.sinh z) z := by
      intro z
      have h1 : HasDerivAt (fun u : ℝ => u * Real.cosh u)
          (1 * Real.cosh z + z * Real.sinh z) z :=
        (hasDerivAt_id z).mul (Real.hasDerivAt_cosh z)
      have h2 := h1.sub (Real.hasDerivAt_sinh z)
      convert h2 using 1
      ring
    have hg_mono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (fun z _ => (hg_deriv z).continuousAt.continuousWithinAt)
      · exact (fun z _ => (hg_deriv z).differentiableAt.differentiableWithinAt)
      · intro z hz
        rw [interior_Ici] at hz
        rw [(hg_deriv z).deriv]
        exact mul_nonneg (le_of_lt hz) (Real.sinh_nonneg_iff.mpr (le_of_lt hz))
    have hg_nonneg : ∀ z : ℝ, 0 ≤ z → 0 ≤ z * Real.cosh z - Real.sinh z := by
      intro z hz
      have h0 : g 0 = 0 := by simp [g]
      have hle : g 0 ≤ g z := hg_mono (Set.mem_Ici.mpr le_rfl) hz hz
      linarith
    -- Next show `f z = exp (-(z^2 / 2)) * cosh z` is antitone on `[0, ∞)`.
    let f : ℝ → ℝ := fun z => Real.exp (-(z ^ 2 / 2)) * Real.cosh z
    have hf_deriv : ∀ z : ℝ,
        HasDerivAt f (Real.exp (-(z ^ 2 / 2)) * (Real.sinh z - z * Real.cosh z)) z := by
      intro z
      have hsq : HasDerivAt (fun u : ℝ => -(u ^ 2 / 2)) (-z) z := by
        have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * z ^ (2 - 1)) z := hasDerivAt_pow 2 z
        have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) ((2 * z ^ (2 - 1)) / 2) z := h1.div_const 2
        have h3 := h2.neg
        convert h3 using 1
        ring
      have hexp : HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2 / 2)))
          (Real.exp (-(z ^ 2 / 2)) * (-z)) z := hsq.exp
      have hprod := hexp.mul (Real.hasDerivAt_cosh z)
      convert hprod using 1
      ring
    have hf_anti : AntitoneOn f (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact (fun z _ => (hf_deriv z).continuousAt.continuousWithinAt)
      · exact (fun z _ => (hf_deriv z).differentiableAt.differentiableWithinAt)
      · intro z hz
        rw [interior_Ici] at hz
        rw [(hf_deriv z).deriv]
        have h1 : 0 ≤ Real.exp (-(z ^ 2 / 2)) := (Real.exp_pos _).le
        have h2 : Real.sinh z - z * Real.cosh z ≤ 0 := by
          have := hg_nonneg z (le_of_lt hz)
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    have hf_le : f y ≤ f 0 := hf_anti (Set.mem_Ici.mpr le_rfl) hy hy
    have hf0 : f 0 = 1 := by simp [f]
    rw [hf0] at hf_le
    have hmul : Real.exp (y ^ 2 / 2) * f y ≤ Real.exp (y ^ 2 / 2) * 1 :=
      mul_le_mul_of_nonneg_left hf_le (Real.exp_pos _).le
    have hlhs : Real.exp (y ^ 2 / 2) * f y = Real.cosh y := by
      simp only [f]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have hneg := hnonneg (-x) (neg_nonneg.mpr hx)
    rw [Real.cosh_neg, neg_sq] at hneg
    exact hneg

/-- Auxiliary bound `r + 3 ≤ 2 ^ r` for all `r ≥ 4`. -/
lemma add_three_le_two_pow {r : ℕ} (hr : 4 ≤ r) : r + 3 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ']
    omega

/-- **Theorem 5(2) (`thm:general-r`)**: Analytical square-root upper bound
`c_r ≤ ceil(sqrt((2 ln 2) * r) * 2^{r/2})` for every integer `r ≥ 2`. -/
theorem cConst_le_ceil_sqrt {r : ℕ} (hr : 2 ≤ r) :
    cConst r ≤ Nat.ceil (Real.sqrt ((2 * Real.log 2) * (r : ℝ)) * (2 : ℝ) ^ ((r : ℝ) / 2)) := by
  let X : ℝ := Real.sqrt ((2 * Real.log 2) * (r : ℝ)) * (2 : ℝ) ^ ((r : ℝ) / 2)
  let B : ℕ := Nat.ceil X
  change cConst r ≤ B
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hX_nonneg : 0 ≤ X :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by norm_num) _)
  have hX_sq : X ^ 2 = (2 * Real.log 2) * (r : ℝ) * (2 : ℝ) ^ r := by
    simp only [X, mul_pow]
    rw [Real.sq_sqrt (by positivity)]
    have hpow2 : ((2 : ℝ) ^ ((r : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ r := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((r : ℝ) / 2)) 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : (r : ℝ) / 2 * (2 : ℕ) = (r : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    rw [hpow2]
  -- Step 1: `r + 1 ≤ B`.
  have hr1_lt_Xsq : ((r + 1 : ℕ) : ℝ) ^ 2 < X ^ 2 := by
    rw [hX_sq]
    by_cases hr2 : r = 2
    · subst hr2
      norm_num
      nlinarith
    · by_cases hr3 : r = 3
      · subst hr3
        norm_num
        nlinarith
      · have hr4 : 4 ≤ r := by omega
        have h2r : (r + 3 : ℝ) ≤ (2 : ℝ) ^ r := by
          exact_mod_cast add_three_le_two_pow hr4
        have hr4_real : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
        have hstep1 : ((r + 1 : ℕ) : ℝ) ^ 2 < (r : ℝ) * (r + 3 : ℝ) := by
          push_cast
          nlinarith
        have hstep2 : (r : ℝ) * (r + 3 : ℝ) ≤ (r : ℝ) * (2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left h2r (le_of_lt hr_pos)
        have hstep3 : 1 * ((r : ℝ) * (2 : ℝ) ^ r) < (2 * Real.log 2) * ((r : ℝ) * (2 : ℝ) ^ r) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
        linarith
  have hr1_le_B : r + 1 ≤ B := by
    have hX_le_B : X ≤ (B : ℝ) := Nat.le_ceil X
    have hlt_X : ((r + 1 : ℕ) : ℝ) < X := by
      nlinarith [hX_nonneg]
    have hlt_B : ((r + 1 : ℕ) : ℝ) < (B : ℝ) := lt_of_lt_of_le hlt_X hX_le_B
    have hlt_nat : r + 1 < B := by exact_mod_cast hlt_B
    omega
  -- Step 2: show `crCond r B`.
  apply cConst_le_of_crCond
  refine ⟨hr1_le_B, ?_⟩
  by_cases hBbig : 2 ^ (r - 1) ≤ B
  · exact Or.inl hBbig
  · right
    have hBlt : B < 2 ^ (r - 1) := by omega
    let tStar := 2 ^ (r - 1) - B
    let N := 2 ^ r - B
    have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hN_eq : N = 2 * tStar + B := by omega
    have hN_pos : 0 < N := by omega
    have hB_pos : 0 < B := by omega
    have hN_lt : N < 2 ^ r := by omega
    have htStar_le_N : tStar ≤ N := by omega
    -- Cast target inequality to `ℝ`.
    suffices hreal :
        (2 : ℝ) ^ r * (∑ k ∈ Finset.range (tStar + 1), (N.choose k : ℝ)) < (2 : ℝ) ^ N by
      exact_mod_cast hreal
    have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hB_posR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
    let lam : ℝ := 2 * (B : ℝ) / (N : ℝ)
    have hlam_pos : 0 < lam := by positivity
    -- Chernoff upper bound on the binomial tail.
    have htail_le :
        ∑ k ∈ Finset.range (tStar + 1), (N.choose k : ℝ) ≤
          ∑ k ∈ Finset.range (N + 1),
            (N.choose k : ℝ) * Real.exp (lam * ((tStar : ℝ) - (k : ℝ))) := by
      have hterm :
          ∑ k ∈ Finset.range (tStar + 1), (N.choose k : ℝ) ≤
            ∑ k ∈ Finset.range (tStar + 1),
              (N.choose k : ℝ) * Real.exp (lam * ((tStar : ℝ) - (k : ℝ))) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_le : k ≤ tStar := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hdiff_nonneg : 0 ≤ (tStar : ℝ) - (k : ℝ) := by
          have : (k : ℝ) ≤ (tStar : ℝ) := by exact_mod_cast hk_le
          linarith
        have hexp_ge : 1 ≤ Real.exp (lam * ((tStar : ℝ) - (k : ℝ))) :=
          Real.one_le_exp (mul_nonneg hlam_pos.le hdiff_nonneg)
        have hc_nonneg : (0 : ℝ) ≤ (N.choose k : ℝ) := Nat.cast_nonneg _
        nlinarith
      refine hterm.trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega : tStar + 1 ≤ N + 1)) ?_
      intro k _ _
      exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
    have hbinom_eval :
        ∑ k ∈ Finset.range (N + 1),
            (N.choose k : ℝ) * Real.exp (lam * ((tStar : ℝ) - (k : ℝ))) =
          Real.exp (lam * (tStar : ℝ)) * (Real.exp (-lam) + 1) ^ N := by
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [one_pow, mul_one]
      have hexp_pow : (Real.exp (-lam)) ^ k = Real.exp (-(lam * (k : ℝ))) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
      rw [hexp_pow]
      have hcomb : Real.exp (lam * (tStar : ℝ)) * Real.exp (-(lam * (k : ℝ))) =
          Real.exp (lam * ((tStar : ℝ) - (k : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc (N.choose k : ℝ) * Real.exp (lam * ((tStar : ℝ) - (k : ℝ)))
          = (N.choose k : ℝ) * (Real.exp (lam * (tStar : ℝ)) * Real.exp (-(lam * (k : ℝ)))) := by
              rw [hcomb]
        _ = Real.exp (lam * (tStar : ℝ)) * (Real.exp (-(lam * (k : ℝ))) * (N.choose k : ℝ)) := by
              ring
    have hcosh_factor : Real.exp (-lam) + 1 =
        2 * Real.exp (-(lam / 2)) * Real.cosh (lam / 2) := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (-(lam / 2)) * Real.exp (lam / 2) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2 : Real.exp (-(lam / 2)) * Real.exp (-(lam / 2)) = Real.exp (-lam) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc Real.exp (-lam) + 1
          = Real.exp (-(lam / 2)) * Real.exp (-(lam / 2)) +
              Real.exp (-(lam / 2)) * Real.exp (lam / 2) := by rw [h1, h2]
        _ = 2 * Real.exp (-(lam / 2)) *
              ((Real.exp (lam / 2) + Real.exp (-(lam / 2))) / 2) := by ring
    have hpow_cosh :
        Real.exp (lam * (tStar : ℝ)) * (Real.exp (-lam) + 1) ^ N ≤
          (2 : ℝ) ^ N * Real.exp (-((B : ℝ) ^ 2 / (2 * (N : ℝ)))) := by
      rw [hcosh_factor, mul_pow, mul_pow]
      have hN_real : (N : ℝ) = 2 * (tStar : ℝ) + (B : ℝ) := by exact_mod_cast hN_eq
      have hexp_comb :
          Real.exp (lam * (tStar : ℝ)) * (Real.exp (-(lam / 2))) ^ N =
            Real.exp (-(lam * (B : ℝ) / 2)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1
        rw [hN_real]
        ring
      have hcosh_pow :
          (Real.cosh (lam / 2)) ^ N ≤ Real.exp ((N : ℝ) * lam ^ 2 / 8) := by
        have h1 : (Real.cosh (lam / 2)) ^ N ≤ (Real.exp ((lam / 2) ^ 2 / 2)) ^ N :=
          pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_le_exp_sq_div_two (lam / 2)) N
        rw [← Real.exp_natCast_mul] at h1
        convert h1 using 2
        ring
      have hquad : -(lam * (B : ℝ) / 2) + (N : ℝ) * lam ^ 2 / 8 =
          -((B : ℝ) ^ 2 / (2 * (N : ℝ))) := by
        simp only [lam]
        have hNne : (N : ℝ) ≠ 0 := hN_posR.ne'
        field_simp [hNne]
        ring
      calc Real.exp (lam * (tStar : ℝ)) *
              ((2 : ℝ) ^ N * (Real.exp (-(lam / 2))) ^ N * (Real.cosh (lam / 2)) ^ N)
          = (2 : ℝ) ^ N * (Real.exp (lam * (tStar : ℝ)) * (Real.exp (-(lam / 2))) ^ N) *
              (Real.cosh (lam / 2)) ^ N := by ring
        _ = (2 : ℝ) ^ N * Real.exp (-(lam * (B : ℝ) / 2)) * (Real.cosh (lam / 2)) ^ N := by
              rw [hexp_comb]
        _ ≤ (2 : ℝ) ^ N * Real.exp (-(lam * (B : ℝ) / 2)) * Real.exp ((N : ℝ) * lam ^ 2 / 8) := by
              have hfac_pos : 0 ≤ (2 : ℝ) ^ N * Real.exp (-(lam * (B : ℝ) / 2)) := by positivity
              exact mul_le_mul_of_nonneg_left hcosh_pow hfac_pos
        _ = (2 : ℝ) ^ N * Real.exp (-(lam * (B : ℝ) / 2) + (N : ℝ) * lam ^ 2 / 8) := by
              rw [mul_assoc, ← Real.exp_add]
        _ = (2 : ℝ) ^ N * Real.exp (-((B : ℝ) ^ 2 / (2 * (N : ℝ)))) := by
              rw [hquad]
    -- Compare exponent `-B^2 / (2N)` with `-r * log 2`.
    have hBsq_ge : (2 * Real.log 2) * (r : ℝ) * (2 : ℝ) ^ r ≤ (B : ℝ) ^ 2 := by
      rw [← hX_sq]
      exact pow_le_pow_left₀ hX_nonneg (Nat.le_ceil X) 2
    have hN_ltR : (N : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast hN_lt
    have hexp_lt : (r : ℝ) * Real.log 2 < (B : ℝ) ^ 2 / (2 * (N : ℝ)) := by
      have h1 : (r : ℝ) * Real.log 2 =
          ((2 * Real.log 2) * (r : ℝ) * (2 : ℝ) ^ r) / (2 * (2 : ℝ) ^ r) := by
        have h2rne : (2 : ℝ) ^ r ≠ 0 := by positivity
        field_simp [h2rne]
      have h2 : ((2 * Real.log 2) * (r : ℝ) * (2 : ℝ) ^ r) / (2 * (2 : ℝ) ^ r) ≤
          (B : ℝ) ^ 2 / (2 * (2 : ℝ) ^ r) :=
        div_le_div_of_nonneg_right hBsq_ge (by positivity)
      have h3 : (B : ℝ) ^ 2 / (2 * (2 : ℝ) ^ r) < (B : ℝ) ^ 2 / (2 * (N : ℝ)) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
      linarith
    have hcancel : (2 : ℝ) ^ r * Real.exp (-((r : ℝ) * Real.log 2)) = 1 := by
      have h2r_exp : (2 : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log 2) := by
        rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
      rw [h2r_exp, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hbound : ∑ k ∈ Finset.range (tStar + 1), (N.choose k : ℝ) ≤
        (2 : ℝ) ^ N * Real.exp (-((B : ℝ) ^ 2 / (2 * (N : ℝ)))) :=
      htail_le.trans (hbinom_eval ▸ hpow_cosh)
    calc (2 : ℝ) ^ r * ∑ k ∈ Finset.range (tStar + 1), (N.choose k : ℝ)
        ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ N * Real.exp (-((B : ℝ) ^ 2 / (2 * (N : ℝ))))) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ < (2 : ℝ) ^ r * ((2 : ℝ) ^ N * Real.exp (-((r : ℝ) * Real.log 2))) := by
          apply mul_lt_mul_of_pos_left _ (by positivity)
          apply mul_lt_mul_of_pos_left _ (by positivity)
          exact Real.exp_lt_exp.mpr (neg_lt_neg hexp_lt)
      _ = (2 : ℝ) ^ N * ((2 : ℝ) ^ r * Real.exp (-((r : ℝ) * Real.log 2))) := by ring
      _ = (2 : ℝ) ^ N := by rw [hcancel, mul_one]

/-- **Theorem 5(3) (`thm:general-r`)**: General rank-`r` Davenport bound for `C_2^r × H`:
for every `r ≥ 2`, every odd prime `p`, and every nontrivial finite abelian `p`-group `H`,
`D(C_2^r × H) ≤ 2 (D(H) - 1) + c_r ≤ 2 (D(H) - 1) + ceil(sqrt((2 ln 2) * r) * 2^{r/2})`. -/
theorem general_r_davenport_bound {r : ℕ} (hr : 2 ≤ r) {p : ℕ} [Fact p.Prime] (_hp_odd : p ≠ 2)
    (H : Type*) [AddCommGroup H] [Fintype H] [Nontrivial H]
    (hH : IsPGroup p (Multiplicative H)) :
    davenportConst ((Fin r → ZMod 2) × H) ≤ 2 * (davenportConst H - 1) + cConst r ∧
      2 * (davenportConst H - 1) + cConst r ≤
        2 * (davenportConst H - 1) +
          Nat.ceil (Real.sqrt ((2 * Real.log 2) * (r : ℝ)) * (2 : ℝ) ^ ((r : ℝ) / 2)) := by
  have hDge2 : 2 ≤ davenportConst H := two_le_davenportConst_of_nontrivial H
  have ht1 : 1 ≤ davenportConst H - 1 := by omega
  have h1 : davenportConst ((Fin r → ZMod 2) × H) ≤ 2 * (davenportConst H - 1) + cConst r := by
    apply prt_transfer_int_davenport_le hH (by omega)
    exact general_r_integral_hierarchy hr ht1
  refine ⟨h1, Nat.add_le_add_left (cConst_le_ceil_sqrt hr) _⟩

/-- Exact small-rank values of `c_r` from Table 1 of the paper (`r = 2, 3, 4, 5`):
`c_2 = 3`, `c_3 = 4`, `c_4 = 6`, `c_5 = 10`. -/
theorem cConst_small_values :
    cConst 2 = 3 ∧ cConst 3 = 4 ∧ cConst 4 = 6 ∧ cConst 5 = 10 := by
  have h2 : cConst 2 = 3 := by
    apply le_antisymm
    · exact cConst_le_of_crCond (by decide : crCond 2 3)
    · exact succ_le_cConst 2
  have h3 : cConst 3 = 4 := by
    apply le_antisymm
    · exact cConst_le_of_crCond (by decide : crCond 3 4)
    · exact succ_le_cConst 3
  have h4 : cConst 4 = 6 := by
    apply le_antisymm
    · exact cConst_le_of_crCond (by decide : crCond 4 6)
    · have hge := succ_le_cConst 4
      have hne5 : cConst 4 ≠ 5 := by
        intro h5
        have hspec := cConst_spec 4
        rw [h5] at hspec
        exact absurd hspec (by decide)
      omega
  have h5 : cConst 5 = 10 := by
    apply le_antisymm
    · exact cConst_le_of_crCond (by decide : crCond 5 10)
    · by_contra hlt
      push Not at hlt
      have hge := succ_le_cConst 5
      have hspec := cConst_spec 5
      interval_cases h : cConst 5
      · exact absurd hspec (by decide)
      · exact absurd hspec (by decide)
      · exact absurd hspec (by decide)
      · exact absurd hspec (by decide)
  exact ⟨h2, h3, h4, h5⟩

end TheoremGeneralRank

end DavenportIncidence
