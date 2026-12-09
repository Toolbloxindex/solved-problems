import CsirmazConj3
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Formal Proof of the Exact `z = 0` Boundary of Csirmaz–Csirmaz Conjecture 2 (`W_{1/2}`)

This file formalizes the exact `z = 0` boundary components
for the fair-bit Ingleton region `W_{1/2}`
(`arXiv:2612.04559v2`, §7, Conjecture 2), upgraded with our new 4-line + 3-line
power-series-free elementary Book proofs of `Q(1) < 0` and `φ'(t) > 0`:

1. **Exact single-copy boundary curve `f_nat u = u * binEntropy (1 / (2 * u))` and
   `f_bits u = f_nat u / log 2` on `[1/2, 1]`**: proved continuous and strictly increasing
   (`f_nat (1/2) = 0`, `f_nat 1 = log 2`).
2. **Sufficiency inside `W_{1/2}` (`z0_sufficiency`)**:
   For all `α, β ∈ [1/2, 1]` with `α * β ≥ 1/2`, the point `(f_bits β, f_bits α, 0)`
   lies in `W_half` (via an explicit `3 × 2` finite `FairBitLaw 1 (Option Bool) Bool`
   realizing independent binary variables + independent erasure channel).
3. **Proposition 1.4 (`binary_face_ineq`)**:
   Exact boundary theorem on the Binary-`C` face (`A₂ = 1`, and symmetrically `U₂ = 1`):
   for `p ∈ [0, 1]`, `0 ≤ U₁ ≤ U₂ ≤ 1`, `p * U₂ + (1 - p) * U₁ = 1/2`,
   `f_nat β = p * h(U₂) + (1 - p) * h(U₁)` and `f_nat α = (U₂ - U₁) * h(p)` imply `α * β ≥ 1/2`.
4. **Lemma 1.5 Core (`lemma15_Q1_neg` and `lemma15_phi_deriv_num_pos`)**:
   Power-series-free elementary Book proofs of `Q(1) < 0` and `φ'(t) > 0` for all `t > 0`.
-/

open scoped BigOperators
open Real Finset CsirmazConj3

namespace CsirmazConj2Z0

/-! ## Section 1: The Single-Copy Boundary Function `f` on `[1/2, 1]` -/

/-- Natural-log boundary curve `f_nat(u) = u * h_nat(1 / (2 * u))` on `[1/2, 1]`. -/
noncomputable def f_nat (u : ℝ) : ℝ := u * Real.binEntropy ((2 * u)⁻¹)

/-- Bit-valued boundary curve `f_bits(u) = f_nat(u) / log 2` on `[1/2, 1]`. -/
noncomputable def f_bits (u : ℝ) : ℝ := f_nat u / Real.log 2

lemma f_nat_half : f_nat (2⁻¹ : ℝ) = 0 := by simp [f_nat]
lemma f_nat_one : f_nat 1 = Real.log 2 := by simp [f_nat]
lemma f_bits_half : f_bits (2⁻¹ : ℝ) = 0 := by simp [f_bits, f_nat_half]
lemma f_bits_one : f_bits 1 = 1 := by
  simp [f_bits, f_nat_one, div_self (ne_of_gt (Real.log_pos one_lt_two))]

/-- Exact formula `f_nat u = (1/2) * log 2 + negMulLog (u - 1/2) - negMulLog u` for `u ≥ 1/2`. -/
lemma f_nat_eq_negMulLog {u : ℝ} (hu : (2 : ℝ)⁻¹ ≤ u) :
    f_nat u = (2 : ℝ)⁻¹ * Real.log 2 + Real.negMulLog (u - (2 : ℝ)⁻¹) - Real.negMulLog u := by
  have hu_pos : 0 < u := by linarith
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  simp only [f_nat, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog]
  have h1sub : 1 - (2 * u)⁻¹ = (u - (2 : ℝ)⁻¹) / u := by field_simp [hu_ne]
  rw [h1sub, Real.log_inv, Real.log_mul two_ne_zero hu_ne]
  by_cases hhalf : u - (2 : ℝ)⁻¹ = 0
  · have hu_eq : u = (2 : ℝ)⁻¹ := by linarith
    subst hu_eq
    simp [Real.log_inv]
  · rw [Real.log_div hhalf hu_ne]
    field_simp [hu_ne]
    ring

lemma continuousOn_f_nat : ContinuousOn f_nat (Set.Icc (2⁻¹ : ℝ) 1) := by
  refine ContinuousOn.congr ?_ (fun u hu => f_nat_eq_negMulLog hu.1)
  fun_prop

lemma hasDerivAt_f_nat {u : ℝ} (hu : (2 : ℝ)⁻¹ < u) :
    HasDerivAt f_nat (Real.log (u / (u - (2 : ℝ)⁻¹))) u := by
  have hu_pos : 0 < u := by linarith
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have hsub_pos : 0 < u - (2 : ℝ)⁻¹ := by linarith
  have hsub_ne : u - (2 : ℝ)⁻¹ ≠ 0 := ne_of_gt hsub_pos
  have hev : f_nat =ᶠ[nhds u]
      fun t => (2 : ℝ)⁻¹ * Real.log 2 + Real.negMulLog (t - (2 : ℝ)⁻¹) - Real.negMulLog t := by
    filter_upwards [eventually_gt_nhds hu] with t ht
    exact f_nat_eq_negMulLog ht.le
  have h1 : HasDerivAt (fun t : ℝ => Real.negMulLog (t - (2 : ℝ)⁻¹)) (-Real.log (u - (2 : ℝ)⁻¹) - 1) u := by
    have hc := (Real.hasDerivAt_negMulLog hsub_ne).comp u ((hasDerivAt_id' u).sub_const (2⁻¹ : ℝ))
    rw [mul_one] at hc
    exact hc
  have h2 : HasDerivAt Real.negMulLog (-Real.log u - 1) u := Real.hasDerivAt_negMulLog hu_ne
  have hcomb : HasDerivAt (fun t => (2 : ℝ)⁻¹ * Real.log 2 + Real.negMulLog (t - (2 : ℝ)⁻¹) - Real.negMulLog t)
      (0 + (-Real.log (u - (2 : ℝ)⁻¹) - 1) - (-Real.log u - 1)) u :=
    ((hasDerivAt_const u ((2 : ℝ)⁻¹ * Real.log 2)).add h1).sub h2
  have heq : 0 + (-Real.log (u - (2 : ℝ)⁻¹) - 1) - (-Real.log u - 1) = Real.log (u / (u - (2 : ℝ)⁻¹)) := by
    rw [Real.log_div hu_ne hsub_ne]; ring
  exact (heq ▸ hcomb).congr_of_eventuallyEq hev

/-- `f_nat` is strictly increasing on `[1/2, 1]`. -/
theorem strictMonoOn_f_nat : StrictMonoOn f_nat (Set.Icc (2⁻¹ : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (2⁻¹ : ℝ) 1) continuousOn_f_nat
  intro u hu
  rw [interior_Icc] at hu
  rw [(hasDerivAt_f_nat hu.1).deriv]
  apply Real.log_pos
  have hsub : 0 < u - (2 : ℝ)⁻¹ := by linarith [hu.1]
  rw [one_lt_div hsub]
  linarith

/-- Exact relation `f_nat (1 / (2 * u)) = binEntropy u / (2 * u)` for `u > 0`. -/
lemma f_nat_inv_two_mul {u : ℝ} (hu0 : 0 < u) :
    f_nat ((2 * u)⁻¹) = Real.binEntropy u / (2 * u) := by
  have h2u : 2 * u ≠ 0 := by positivity
  simp only [f_nat]
  have harg : (2 * (2 * u)⁻¹)⁻¹ = u := by field_simp [h2u]
  rw [harg, inv_mul_eq_div]

/-! ## Section 2: Sufficiency (`α * β ≥ 1/2 → (f_bits β, f_bits α, 0) ∈ W_half`) -/

/-- Explicit `3 × 2` finite independent law (`C : Option Bool`, `D : Bool`) with
`D ~ Bern(α)`, `C₀ ~ Bern(β̃)` independent (`α * β̃ = 1/2`), `A = C₀ ∧ D`, `B = !A`,
and `C` obtained by passing `C₀` through an independent erasure channel of erasure probability `e`. -/
noncomputable def z0Witness (α βt e : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ βt) (hβ1 : βt ≤ 1)
    (hprod : α * βt = (2 : ℝ)⁻¹)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) : FairBitLaw 1 (Option Bool) Bool where
  P a b c d :=
    let pD : ℝ := if d then α else 1 - α
    let pC0_0 : ℝ := 1 - βt
    let pC0_1 : ℝ := βt
    if b ≠ bitCompl a then 0
    else if a 0 then
      if d then
        match c with
        | none => e * (pC0_1 * pD)
        | some true => (1 - e) * (pC0_1 * pD)
        | some false => 0
      else 0
    else
      match c with
      | none => e * (pC0_0 * pD + if d then 0 else pC0_1 * pD)
      | some false => (1 - e) * (pC0_0 * pD)
      | some true => if d then 0 else (1 - e) * (pC0_1 * pD)
  nonneg a b c d := by
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have h1β : 0 ≤ 1 - βt := sub_nonneg.mpr hβ1
    have h1e : 0 ≤ 1 - e := sub_nonneg.mpr he1
    cases d <;> cases c with
    | none =>
      by_cases hb : b = bitCompl a
      · cases ha : a 0 <;> simp [hb] <;> positivity
      · simp [hb]
    | some cv =>
      cases cv <;>
      · by_cases hb : b = bitCompl a
        · cases ha : a 0 <;> (simp [hb]; try positivity)
        · simp [hb]
  ab_marginal a b := by
    by_cases hb : b = bitCompl a
    · subst hb
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, pow_one]
      have hsum_opt : ∀ f : Option Bool → ℝ, ∑ c : Option Bool, f c = f none + f (some false) + f (some true) := by
        intro f; rw [Fintype.sum_option, Fintype.sum_bool]; ring
      rw [hsum_opt]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      cases a 0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
    · simp [hb]

/-- **Sufficiency of the Exact `z = 0` Boundary inside `W_{1/2}`:**
For all `α, β ∈ [1/2, 1]` with `α * β ≥ 1/2`, the point `(f_bits β, f_bits α, 0)` belongs to `W_half`. -/
theorem z0_sufficiency {α β : ℝ}
    (hα_lo : (2 : ℝ)⁻¹ ≤ α) (hα_hi : α ≤ 1)
    (hβ_lo : (2 : ℝ)⁻¹ ≤ β) (hβ_hi : β ≤ 1)
    (hprod : (2 : ℝ)⁻¹ ≤ α * β) :
    (f_bits β, f_bits α, (0 : ℝ)) ∈ W_half := by
  have hα_pos : 0 < α := by linarith
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  set βt := (2 * α)⁻¹
  have hβt_lo : (2 : ℝ)⁻¹ ≤ βt := by
    simp only [βt]
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    linarith
  have hβt_le_β : βt ≤ β := by
    simp only [βt]
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hβt_hi : βt ≤ 1 := le_trans hβt_le_β hβ_hi
  have hαβt : α * βt = (2 : ℝ)⁻¹ := by simp only [βt]; field_simp [hα_ne]
  have hβtα : βt * α = (2 : ℝ)⁻¹ := by linarith [mul_comm α βt, hαβt]
  have hf_le : f_nat βt ≤ f_nat β :=
    strictMonoOn_f_nat.monotoneOn ⟨hβt_lo, hβt_hi⟩ ⟨hβ_lo, hβ_hi⟩ hβt_le_β
  have hf_le_log2 : f_nat β ≤ Real.log 2 := by
    rw [← f_nat_one]
    exact strictMonoOn_f_nat.monotoneOn ⟨hβ_lo, hβ_hi⟩ ⟨by norm_num, le_refl 1⟩ hβ_hi
  have hfβt_le_log2 : f_nat βt ≤ Real.log 2 := le_trans hf_le hf_le_log2
  set e : ℝ := if f_nat βt = Real.log 2 then 0 else (f_nat β - f_nat βt) / (Real.log 2 - f_nat βt)
  have he0 : 0 ≤ e := by
    simp only [e]
    split_ifs with h
    · exact le_refl 0
    · exact div_nonneg (by linarith) (by linarith)
  have he1 : e ≤ 1 := by
    simp only [e]
    split_ifs with h
    · exact zero_le_one
    · have hlt : f_nat βt < Real.log 2 := lt_of_le_of_ne hfβt_le_log2 h
      rw [div_le_one (sub_pos.mpr hlt)]
      linarith
  have he_eq : (1 - e) * f_nat βt + e * Real.log 2 = f_nat β := by
    simp only [e]
    split_ifs with h
    · have : f_nat β = Real.log 2 := by linarith
      linarith
    · have hden : Real.log 2 - f_nat βt ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      field_simp [hden]
      ring
  let L := z0Witness α βt e (by linarith) hα_hi (by linarith) hβt_hi hαβt he0 he1
  apply subset_closure
  refine ⟨Option Bool, Bool, inferInstance, inferInstance, L, ?_⟩
  have hsum_opt : ∀ f : Option Bool → ℝ, ∑ c : Option Bool, f c = f none + f (some false) + f (some true) := by
    intro f; rw [Fintype.sum_option, Fintype.sum_bool]; ring
  have hsum_fin1 : ∀ f : (Fin 1 → Bool) → ℝ, ∑ a : Fin 1 → Bool, f a = f (fun _ => false) + f (fun _ => true) := by
    intro f
    have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
      intro h; have := congr_fun h 0; simp at this
    have hu : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} := by
      ext a; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      cases ha : a 0
      · left; ext i; fin_cases i; exact ha
      · right; ext i; fin_cases i; exact ha
    rw [hu, sum_pair hne]
  have hP_sum_b : ∀ (a : Fin 1 → Bool) (c : Option Bool) (d : Bool),
      ∑ b : Fin 1 → Bool, L.P a b c d = L.P a (bitCompl a) c d := by
    intro a c d
    rw [Finset.sum_eq_single (bitCompl a)]
    · intro b _ hb; simp [L, z0Witness, hb]
    · intro h; exact absurd (mem_univ _) h
  let qC : Option Bool → ℝ
    | none => e
    | some false => (1 - e) * (1 - βt)
    | some true => (1 - e) * βt
  let qD : Bool → ℝ
    | true => α
    | false => 1 - α
  have hpCD : ∀ cd : Option Bool × Bool, L.pCD cd = qC cd.1 * qD cd.2 := by
    rintro ⟨c, d⟩
    simp only [FairBitLaw.pCD, hP_sum_b, hsum_fin1]
    cases c with
    | none => cases d <;> (simp only [L, z0Witness, qC, qD, ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true]; ring)
    | some cv => cases cv <;> cases d <;> (simp only [L, z0Witness, qC, qD, ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true]; ring)
  have hpC : ∀ c : Option Bool, L.pC c = qC c := by
    intro c
    have : L.pC c = ∑ d : Bool, L.pCD (c, d) := by
      simp only [FairBitLaw.pC, FairBitLaw.pCD]
      have h1 : ∀ a : Fin 1 → Bool, ∑ b : Fin 1 → Bool, ∑ d : Bool, L.P a b c d =
          ∑ d : Bool, ∑ b : Fin 1 → Bool, L.P a b c d := fun a => Finset.sum_comm
      simp_rw [h1]; exact Finset.sum_comm
    rw [this, Fintype.sum_bool, hpCD, hpCD]; simp only [qD]; ring
  have hpD : ∀ d : Bool, L.pD d = qD d := by
    intro d
    have : L.pD d = ∑ c : Option Bool, L.pCD (c, d) := by
      simp only [FairBitLaw.pD, FairBitLaw.pCD]
      have h1 : ∀ a : Fin 1 → Bool, ∑ b : Fin 1 → Bool, ∑ c : Option Bool, L.P a b c d =
          ∑ c : Option Bool, ∑ b : Fin 1 → Bool, L.P a b c d := fun a => Finset.sum_comm
      simp_rw [h1]; exact Finset.sum_comm
    rw [this, hsum_opt, hpCD, hpCD, hpCD]; simp only [qC]; ring
  have hsum_qC : ∑ c : Option Bool, qC c = 1 := by rw [hsum_opt]; simp only [qC]; ring
  have hsum_qD : ∑ d : Bool, qD d = 1 := by rw [Fintype.sum_bool]; simp only [qD]; ring
  have hHCD : Hnat L.pCD = Hnat L.pC + Hnat L.pD := by
    simp only [Hnat, hpCD, hpC, hpD, Fintype.sum_prod_type]
    have hmul : ∀ c : Option Bool, ∑ d : Bool, Real.negMulLog (qC c * qD d) =
        Real.negMulLog (qC c) + qC c * ∑ d : Bool, Real.negMulLog (qD d) := by
      intro c
      simp_rw [Real.negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum, hsum_qD, one_mul]
    simp_rw [hmul, sum_add_distrib, ← sum_mul, hsum_qC, one_mul]
  have hHAD : Hnat L.pAD - Hnat L.pD = f_nat α := by
    have hpAD_0 : ∀ d : Bool, L.pAD (fun _ => false, d) = if d then α - (2 : ℝ)⁻¹ else 1 - α := by
      intro d
      simp only [FairBitLaw.pAD]
      have hsw : ∑ b : Fin 1 → Bool, ∑ c : Option Bool, L.P (fun _ => false) b c d =
          ∑ c : Option Bool, L.P (fun _ => false) (bitCompl (fun _ => false)) c d := by
        rw [Finset.sum_comm]; refine sum_congr rfl fun c _ => hP_sum_b _ c d
      rw [hsw, hsum_opt]
      cases d
      · simp only [L, z0Witness, ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true]; ring
      · simp only [L, z0Witness, ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true]
        linear_combination -hαβt
    have hpAD_1 : ∀ d : Bool, L.pAD (fun _ => true, d) = if d then (2 : ℝ)⁻¹ else 0 := by
      intro d
      simp only [FairBitLaw.pAD]
      have hsw : ∑ b : Fin 1 → Bool, ∑ c : Option Bool, L.P (fun _ => true) b c d =
          ∑ c : Option Bool, L.P (fun _ => true) (bitCompl (fun _ => true)) c d := by
        rw [Finset.sum_comm]; refine sum_congr rfl fun c _ => hP_sum_b _ c d
      rw [hsw, hsum_opt]
      cases d
      · simp [L, z0Witness]
      · simp only [L, z0Witness, ne_eq, not_true_eq_false, ↓reduceIte]; linear_combination hαβt
    simp only [Hnat, Fintype.sum_prod_type, hsum_fin1, Fintype.sum_bool, hpAD_0, hpAD_1, hpD, qD,
      ↓reduceIte, Bool.false_eq_true, Real.negMulLog_zero]
    rw [f_nat_eq_negMulLog hα_lo]
    have hhalf_nml : Real.negMulLog (2⁻¹ : ℝ) = (2 : ℝ)⁻¹ * Real.log 2 := by
      simp [Real.negMulLog, Real.log_inv]
    rw [hhalf_nml]; ring
  have hHAC : Hnat L.pAC - Hnat L.pC = f_nat β := by
    have hpAC_0 : ∀ c : Option Bool, L.pAC (fun _ => false, c) =
        match c with
        | none => e * (2 : ℝ)⁻¹
        | some false => (1 - e) * (1 - βt)
        | some true => (1 - e) * (βt - (2 : ℝ)⁻¹) := by
      intro c
      simp only [FairBitLaw.pAC]
      have hsw : ∑ b : Fin 1 → Bool, ∑ d : Bool, L.P (fun _ => false) b c d =
          ∑ d : Bool, L.P (fun _ => false) (bitCompl (fun _ => false)) c d := by
        rw [Finset.sum_comm]; refine sum_congr rfl fun d _ => hP_sum_b _ c d
      rw [hsw, Fintype.sum_bool]
      cases c with
      | none =>
          simp only [L, z0Witness, ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true]
          linear_combination -e * hαβt
      | some cv =>
          cases cv
          · simp only [L, z0Witness, ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true]; ring
          · simp only [L, z0Witness, ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true]
            linear_combination -(1 - e) * hαβt
    have hpAC_1 : ∀ c : Option Bool, L.pAC (fun _ => true, c) =
        match c with
        | none => e * (2 : ℝ)⁻¹
        | some false => 0
        | some true => (1 - e) * (2 : ℝ)⁻¹ := by
      intro c
      simp only [FairBitLaw.pAC]
      have hsw : ∑ b : Fin 1 → Bool, ∑ d : Bool, L.P (fun _ => true) b c d =
          ∑ d : Bool, L.P (fun _ => true) (bitCompl (fun _ => true)) c d := by
        rw [Finset.sum_comm]; refine sum_congr rfl fun d _ => hP_sum_b _ c d
      rw [hsw, Fintype.sum_bool]
      cases c with
      | none =>
          simp only [L, z0Witness, ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true]
          linear_combination e * hαβt
      | some cv =>
          cases cv
          · simp [L, z0Witness]
          · simp only [L, z0Witness, ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true]
            linear_combination (1 - e) * hαβt
    simp only [Hnat, Fintype.sum_prod_type, hsum_fin1, hsum_opt, hpAC_0, hpAC_1, hpC, qC,
      Real.negMulLog_zero]
    simp only [Real.negMulLog_mul]
    have hhalf_nml : Real.negMulLog (2⁻¹ : ℝ) = (2 : ℝ)⁻¹ * Real.log 2 := by
      simp [Real.negMulLog, Real.log_inv]
    rw [hhalf_nml, ← he_eq, f_nat_eq_negMulLog hβt_lo]
    ring
  simp only [FairBitLaw.coords, FairBitLaw.condMI_AB_given_C_eq, FairBitLaw.condMI_AB_given_D_eq,
    FairBitLaw.mutualInfo_CD, Hbits, f_bits]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only; rw [← sub_div, hHAC]
  · dsimp only; rw [← sub_div, hHAD]
  · dsimp only; rw [hHCD]; ring

/-- Symmetric `z = 0` frontier point `(f_bits (1 / √2), f_bits (1 / √2), 0) ∈ W_{1/2}`
(approx. `(0.6169007..., 0.6169007..., 0)` bits). -/
theorem z0_symmetric_frontier_mem_W_half :
    (f_bits ((Real.sqrt 2)⁻¹), f_bits ((Real.sqrt 2)⁻¹), (0 : ℝ)) ∈ W_half := by
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hlo : (2 : ℝ)⁻¹ ≤ (Real.sqrt 2)⁻¹ := by
    rw [inv_le_inv₀ two_pos hsq_pos]
    have h : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hhi : (Real.sqrt 2)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right
    have h1 : Real.sqrt 1 ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    rw [Real.sqrt_one] at h1
    exact h1
  have hprod : (2 : ℝ)⁻¹ ≤ (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact z0_sufficiency hlo hhi hlo hhi hprod

/-! ## Section 3: Proposition 1.4 — Exact Binary-`C` Face Theorem (`A₂ = 1`) -/

private noncomputable def g_fn (t : ℝ) : ℝ := Real.log ((1 + 2 * t) / (1 - 2 * t))

private lemma g_fn_zero : g_fn 0 = 0 := by simp [g_fn]

private lemma hasDerivAt_g_fn {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < (2 : ℝ)⁻¹) :
    HasDerivAt g_fn (4 / (1 - 4 * t ^ 2)) t := by
  have h1 : 1 + 2 * t ≠ 0 := by linarith
  have h2 : 1 - 2 * t ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun x : ℝ => 1 + 2 * x) 2 t := by
    have h := (hasDerivAt_id' t).const_mul (2 : ℝ)
    simpa using h.const_add (1 : ℝ)
  have hd2 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) t := by
    have h := (hasDerivAt_id' t).const_mul (2 : ℝ)
    simpa using h.const_sub (1 : ℝ)
  have hdiv := (hd1.div hd2 h2).log (div_ne_zero h1 h2)
  have heq : (2 * (1 - 2 * t) - (1 + 2 * t) * -2) / (1 - 2 * t) ^ 2 / ((1 + 2 * t) / (1 - 2 * t)) =
      4 / (1 - 4 * t ^ 2) := by
    have hsq : 1 - 4 * t ^ 2 = (1 - 2 * t) * (1 + 2 * t) := by ring
    rw [hsq]; field_simp [h1, h2]; ring
  exact heq ▸ hdiv

private lemma g_fn_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < (2 : ℝ)⁻¹) : 0 < g_fn t := by
  simp only [g_fn]; apply Real.log_pos; rw [one_lt_div (by linarith)]; linarith

private lemma strictConvexOn_g_fn : StrictConvexOn ℝ (Set.Ico (0 : ℝ) (2⁻¹ : ℝ)) g_fn := by
  apply strictConvexOn_of_deriv2_pos (convex_Ico 0 (2⁻¹ : ℝ))
  · exact fun t ht => (hasDerivAt_g_fn ht.1 ht.2).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ico] at ht
    have hderiv_eq : deriv g_fn =ᶠ[nhds t] fun x => 4 / (1 - 4 * x ^ 2) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      exact (hasDerivAt_g_fn hx.1.le hx.2).deriv
    have h1m : 1 - 4 * t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hd : HasDerivAt (fun x : ℝ => 4 / (1 - 4 * x ^ 2)) (32 * t / (1 - 4 * t ^ 2) ^ 2) t := by
      have hden : HasDerivAt (fun x : ℝ => 1 - 4 * x ^ 2) (-8 * t) t := by
        have hp := ((hasDerivAt_id' t).pow 2).const_mul (4 : ℝ)
        have hs := hp.const_sub (1 : ℝ)
        have heq : -(4 * (2 * t ^ (2 - 1) * 1)) = -8 * t := by ring
        exact heq ▸ hs
      have hq := (hasDerivAt_const t (4 : ℝ)).div hden h1m
      have heq : (0 * (1 - 4 * t ^ 2) - 4 * (-8 * t)) / (1 - 4 * t ^ 2) ^ 2 =
          32 * t / (1 - 4 * t ^ 2) ^ 2 := by ring
      exact heq ▸ hq
    have h2 : HasDerivAt (deriv g_fn) (32 * t / (1 - 4 * t ^ 2) ^ 2) t :=
      hd.congr_of_eventuallyEq hderiv_eq
    rw [Function.iterate_succ_apply', Function.iterate_one, h2.deriv]
    exact div_pos (by linarith [ht.1]) (sq_pos_of_ne_zero h1m)

private lemma binEntropy_diff_lt_trapezoid {a b : ℝ} (hb0 : 0 < b) (hba : b < a) (ha : a < (2 : ℝ)⁻¹) :
    Real.binEntropy ((2 : ℝ)⁻¹ + b) - Real.binEntropy ((2 : ℝ)⁻¹ + a) <
      (a - b) / 2 * (g_fn a + g_fn b) := by
  let H : ℝ → ℝ := fun t =>
    Real.binEntropy ((2 : ℝ)⁻¹ + b) - Real.binEntropy ((2 : ℝ)⁻¹ + t) -
    (t - b) / 2 * (g_fn t + g_fn b)
  have hH_b : H b = 0 := by simp [H]
  have hderiv_H : ∀ t ∈ Set.Icc b a,
      HasDerivAt H (2⁻¹ * (g_fn t - g_fn b - (t - b) * (4 / (1 - 4 * t ^ 2)))) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hb0 ht.1
    have ht1 : t < (2 : ℝ)⁻¹ := lt_of_le_of_lt ht.2 ha
    have hbin : HasDerivAt (fun x : ℝ => Real.binEntropy ((2 : ℝ)⁻¹ + x)) (-g_fn t) t := by
      have hadd : HasDerivAt (fun x : ℝ => (2 : ℝ)⁻¹ + x) 1 t := by
        simpa using (hasDerivAt_id' t).const_add (2⁻¹ : ℝ)
      have hdiff : DifferentiableAt ℝ Real.binEntropy ((2 : ℝ)⁻¹ + t) :=
        Real.differentiableAt_binEntropy (by linarith) (by linarith)
      have hc := hdiff.hasDerivAt.comp t hadd
      rw [Real.deriv_binEntropy, mul_one] at hc
      have heq : Real.log (1 - ((2 : ℝ)⁻¹ + t)) - Real.log ((2 : ℝ)⁻¹ + t) = -g_fn t := by
        simp only [g_fn]
        have h1 : 1 - ((2 : ℝ)⁻¹ + t) = (1 - 2 * t) / 2 := by ring
        have h2 : (2 : ℝ)⁻¹ + t = (1 + 2 * t) / 2 := by ring
        rw [h1, h2, Real.log_div (by linarith) two_ne_zero, Real.log_div (by linarith) two_ne_zero,
            Real.log_div (by linarith) (by linarith)]; ring
      exact heq ▸ hc
    have hlin : HasDerivAt (fun x : ℝ => (x - b) / 2) (2⁻¹ : ℝ) t := by
      simpa using ((hasDerivAt_id' t).sub_const b).div_const (2 : ℝ)
    have hgf : HasDerivAt (fun x : ℝ => g_fn x + g_fn b) (4 / (1 - 4 * t ^ 2)) t := by
      simpa using (hasDerivAt_g_fn ht0.le ht1).add_const (g_fn b)
    have hprod := hlin.mul hgf
    have hcomb := (hbin.const_sub (Real.binEntropy ((2 : ℝ)⁻¹ + b))).sub hprod
    have heq : -(-g_fn t) - (2⁻¹ * (g_fn t + g_fn b) + (t - b) / 2 * (4 / (1 - 4 * t ^ 2))) =
        2⁻¹ * (g_fn t - g_fn b - (t - b) * (4 / (1 - 4 * t ^ 2))) := by ring
    exact heq ▸ hcomb
  have hanti : StrictAntiOn H (Set.Icc b a) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc b a)
    · exact fun t ht => (hderiv_H t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv_H t ⟨ht.1.le, ht.2.le⟩).deriv]
      have ht0 : 0 < t := lt_trans hb0 ht.1
      have ht1 : t < (2 : ℝ)⁻¹ := lt_trans ht.2 ha
      have hsec : (g_fn t - g_fn b) / (t - b) < 4 / (1 - 4 * t ^ 2) := by
        have hmvt := exists_hasDerivAt_eq_slope g_fn (fun x => 4 / (1 - 4 * x ^ 2)) ht.1
          (fun x hx => (hasDerivAt_g_fn (lt_of_lt_of_le hb0 hx.1).le (lt_trans (lt_of_le_of_lt hx.2 ht.2) ha)).continuousAt.continuousWithinAt)
          (fun x hx => hasDerivAt_g_fn (lt_trans hb0 hx.1).le (lt_trans hx.2 ht1))
        rcases hmvt with ⟨c, ⟨hbc, hct⟩, hslope⟩
        rw [← hslope]
        have hc0 : 0 < c := lt_trans hb0 hbc
        have hden_t : 0 < 1 - 4 * t ^ 2 := by nlinarith [ht0, ht1]
        have hden_c : 0 < 1 - 4 * c ^ 2 := by nlinarith [hc0, hct, ht1]
        rw [div_lt_div_iff₀ hden_c hden_t]
        nlinarith [hc0, hct]
      have htb : 0 < t - b := sub_pos.mpr ht.1
      have hlt : g_fn t - g_fn b < (t - b) * (4 / (1 - 4 * t ^ 2)) := by
        rwa [div_lt_iff₀ htb, mul_comm] at hsec
      linarith
  have hlt := hanti ⟨le_refl b, hba.le⟩ ⟨hba.le, le_refl a⟩ hba
  rw [hH_b] at hlt
  simpa [H] using sub_neg.mp hlt

private lemma g_fn_secant_lt {a b : ℝ} (hb0 : 0 < b) (hba : b < a) (ha : a < (2 : ℝ)⁻¹) :
    (a / b) * g_fn b < g_fn a := by
  have hslope := strictConvexOn_g_fn.secant_strict_mono
    ⟨le_refl 0, by norm_num⟩ ⟨hb0.le, lt_trans hba ha⟩ ⟨(lt_trans hb0 hba).le, ha⟩
    (ne_of_gt hb0) (ne_of_gt (lt_trans hb0 hba)) hba
  simp only [g_fn_zero, sub_zero] at hslope
  have ha0 : 0 < a := lt_trans hb0 hba
  rw [div_lt_div_iff₀ hb0 ha0] at hslope
  rw [div_mul_eq_mul_div, div_lt_iff₀ hb0]
  linarith

private lemma neg_mul_log_lt_one_sub {p : ℝ} (hp0 : (2 : ℝ)⁻¹ < p) (hp1 : p < 1) :
    -p * Real.log p < -(1 - p) * Real.log (1 - p) := by
  let ψ : ℝ → ℝ := fun t => Real.negMulLog (1 - t) - Real.negMulLog t
  have hψ_half : ψ (2⁻¹ : ℝ) = 0 := by simp [ψ]; norm_num
  have hψ_one : ψ 1 = 0 := by simp [ψ]
  have hderiv1 : ∀ t ∈ Set.Ioo (2⁻¹ : ℝ) 1,
      HasDerivAt ψ (Real.log (1 - t) + Real.log t + 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun x : ℝ => Real.negMulLog (1 - x)) (Real.log (1 - t) + 1) t := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      have hc := (Real.hasDerivAt_negMulLog ht1).comp t hsub
      have heq : (-Real.log (1 - t) - 1) * -1 = Real.log (1 - t) + 1 := by ring
      exact heq ▸ hc
    have h2 : HasDerivAt Real.negMulLog (-Real.log t - 1) t := Real.hasDerivAt_negMulLog ht0
    have hcomb := h1.sub h2
    have heq : Real.log (1 - t) + 1 - (-Real.log t - 1) = Real.log (1 - t) + Real.log t + 2 := by ring
    exact heq ▸ hcomb
  have hstrictConc : StrictConcaveOn ℝ (Set.Icc (2⁻¹ : ℝ) 1) ψ := by
    apply strictConcaveOn_of_deriv2_neg (convex_Icc (2⁻¹ : ℝ) 1)
    · fun_prop
    · intro t ht
      rw [interior_Icc] at ht
      have hdeq : deriv ψ =ᶠ[nhds t] fun x => Real.log (1 - x) + Real.log x + 2 := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
        exact (hderiv1 x hx).deriv
      have ht0 : 0 < t := by linarith [ht.1]
      have ht1 : 0 < 1 - t := by linarith [ht.2]
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - t)⁻¹) t := by
        have h := hsub.log (ne_of_gt ht1)
        have heq : -1 / (1 - t) = -(1 - t)⁻¹ := by ring
        exact heq ▸ h
      have hd2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt ht0)
      have hd3 := (hd1.add hd2).add_const (2 : ℝ)
      have h2 := hd3.congr_of_eventuallyEq hdeq
      rw [Function.iterate_succ_apply', Function.iterate_one, h2.deriv]
      have hrew : -(1 - t)⁻¹ + t⁻¹ = (1 - 2 * t) / (t * (1 - t)) := by
        field_simp [ne_of_gt ht0, ne_of_gt ht1]; ring
      rw [hrew]
      exact div_neg_of_neg_of_pos (by linarith [ht.1]) (mul_pos ht0 ht1)
  have hw1 : 0 < 2 - 2 * p := by linarith
  have hw2 : 0 < 2 * p - 1 := by linarith
  have hwsum : (2 - 2 * p) + (2 * p - 1) = 1 := by ring
  have hlt := hstrictConc.2 ⟨le_refl (2⁻¹ : ℝ), by norm_num⟩ ⟨by norm_num, le_refl 1⟩
    (by norm_num) hw1 hw2 hwsum
  have harg : (2 - 2 * p) • (2⁻¹ : ℝ) + (2 * p - 1) • (1 : ℝ) = p := by
    simp only [smul_eq_mul]; ring
  rw [harg, hψ_half, hψ_one] at hlt
  simp only [smul_eq_mul, mul_zero, add_zero, ψ, Real.negMulLog] at hlt
  linarith

/-- **Proposition 1.4 (Exact Binary-`C` Face Theorem, `A₂ = 1`):**
For all `p ∈ [0, 1]` and `0 ≤ U₁ ≤ U₂ ≤ 1` with `p * U₂ + (1 - p) * U₁ = 1/2`,
if `α, β ∈ [1/2, 1]` satisfy `f_nat β = p * h(U₂) + (1 - p) * h(U₁)` and
`f_nat α = (U₂ - U₁) * h(p)`, then `1/2 ≤ α * β`. -/
theorem binary_face_ineq {p U1 U2 α β : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hU1 : 0 ≤ U1) (hU12 : U1 ≤ U2) (hU2 : U2 ≤ 1)
    (hmean : p * U2 + (1 - p) * U1 = (2 : ℝ)⁻¹)
    (hα0 : (2 : ℝ)⁻¹ ≤ α) (hα1 : α ≤ 1)
    (hβ0 : (2 : ℝ)⁻¹ ≤ β) (hβ1 : β ≤ 1)
    (hx : f_nat β = p * Real.binEntropy U2 + (1 - p) * Real.binEntropy U1)
    (hy : f_nat α = (U2 - U1) * Real.binEntropy p) :
    (2 : ℝ)⁻¹ ≤ α * β := by
  wlog hp_half : (2 : ℝ)⁻¹ ≤ p generalizing p U1 U2
  · apply this (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p ≤ 1)
      (by linarith : 0 ≤ 1 - U2) (by linarith : 1 - U2 ≤ 1 - U1) (by linarith : 1 - U1 ≤ 1)
      (by linarith) (by rw [hx, Real.binEntropy_one_sub U2, Real.binEntropy_one_sub U1]; ring)
      (by rw [hy, Real.binEntropy_one_sub p]; ring) (by linarith)
  by_cases hα_eq_half : α = (2 : ℝ)⁻¹
  · have hy0 : (U2 - U1) * Real.binEntropy p = 0 := by rw [← hy, hα_eq_half, f_nat_half]
    have hx_log2 : f_nat β = Real.log 2 := by
      rcases mul_eq_zero.mp hy0 with hdu | hhp
      · have hUeq12 : U2 = U1 := sub_eq_zero.mp hdu
        subst hUeq12
        have hUeq : U2 = (2 : ℝ)⁻¹ := by linarith
        rw [hx, hUeq, Real.binEntropy_two_inv]; ring
      · rcases Real.binEntropy_eq_zero.mp hhp with hpz | hpo
        · linarith
        · subst hpo
          have : U2 = (2 : ℝ)⁻¹ := by linarith
          rw [hx, this, Real.binEntropy_two_inv]; ring
    have hβ_one : β = 1 := strictMonoOn_f_nat.injOn ⟨hβ0, hβ1⟩ ⟨by norm_num, le_refl 1⟩
      (by rw [hx_log2, f_nat_one])
    rw [hα_eq_half, hβ_one]; norm_num
  · by_cases hα_eq_one : α = 1
    · rw [hα_eq_one]; linarith
    · have hα_gt : (2 : ℝ)⁻¹ < α := lt_of_le_of_ne hα0 (Ne.symm hα_eq_half)
      have hα_lt : α < 1 := lt_of_le_of_ne hα1 hα_eq_one
      have hα_pos : 0 < α := by linarith
      set y := f_nat α
      have hy_pos : 0 < y := by
        rw [← f_nat_half]; exact strictMonoOn_f_nat ⟨le_refl _, by norm_num⟩ ⟨hα0, hα1⟩ hα_gt
      set βs := (2 * α)⁻¹
      have hβs_gt : (2 : ℝ)⁻¹ < βs := by
        simp only [βs]; rw [inv_lt_inv₀ (by positivity) (by positivity)]; linarith
      have hβs_lt : βs < 1 := by
        simp only [βs]; rw [inv_lt_one_iff₀]; right; linarith
      have hp_lt_one : p < 1 := by
        by_contra h
        have hpo : p = 1 := le_antisymm hp1 (not_lt.mp h)
        rw [hpo, Real.binEntropy_one, mul_zero] at hy
        linarith
      have hp_pos : 0 < p := by linarith
      have hhp_pos : 0 < Real.binEntropy p := Real.binEntropy_pos hp_pos hp_lt_one
      have hp_le_βs : p ≤ βs := by
        have hΔ : U2 - U1 = y / Real.binEntropy p := by
          rw [eq_div_iff (ne_of_gt hhp_pos)]; exact hy.symm
        have hU1_eq : U1 = (2 : ℝ)⁻¹ - p * (U2 - U1) := by linarith
        have hpΔ_le : p * (y / Real.binEntropy p) ≤ (2 : ℝ)⁻¹ := by rw [← hΔ]; linarith
        have hy_le : y ≤ Real.binEntropy p / (2 * p) := by
          rw [le_div_iff₀ (by linarith : 0 < 2 * p)]
          have h1 := mul_le_mul_of_nonneg_right hpΔ_le hhp_pos.le
          rw [mul_div_assoc', div_mul_cancel₀ _ (ne_of_gt hhp_pos)] at h1
          linarith
        rw [← f_nat_inv_two_mul hp_pos] at hy_le
        have hinv_mem : (2 * p)⁻¹ ∈ Set.Icc (2⁻¹ : ℝ) 1 :=
          ⟨by rw [inv_le_inv₀ (by positivity) (by positivity)]; linarith,
           by rw [inv_le_one_iff₀]; right; linarith⟩
        have hα_le : α ≤ (2 * p)⁻¹ :=
          (strictMonoOn_f_nat.le_iff_le ⟨hα0, hα1⟩ hinv_mem).mp hy_le
        have h2pα : α * (2 * p) ≤ 1 := by
          rw [inv_eq_one_div, le_div_iff₀ (by positivity)] at hα_le
          exact hα_le
        simp only [βs]
        rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
        linarith
      let Δ : ℝ → ℝ := fun q => y / Real.binEntropy q
      let u1 : ℝ → ℝ := fun q => (2 : ℝ)⁻¹ - q * Δ q
      let u2 : ℝ → ℝ := fun q => (2 : ℝ)⁻¹ + (1 - q) * Δ q
      let X : ℝ → ℝ := fun q => q * Real.binEntropy (u2 q) + (1 - q) * Real.binEntropy (u1 q)
      have hX_p : X p = f_nat β := by
        have hΔp : Δ p = U2 - U1 := by simp only [Δ]; rw [div_eq_iff (ne_of_gt hhp_pos)]; exact hy
        have hu1p : u1 p = U1 := by simp only [u1, hΔp]; linarith
        have hu2p : u2 p = U2 := by simp only [u2, hΔp]; linarith
        simp only [X, hu1p, hu2p, hx]
      have hX_βs : X βs = f_nat βs := by
        have hβs_pos : 0 < βs := by linarith
        have hβs_ne : βs ≠ 0 := ne_of_gt hβs_pos
        have hhβs : Real.binEntropy βs = 2 * βs * y := by
          have := f_nat_inv_two_mul hβs_pos
          have harg : (2 * βs)⁻¹ = α := by simp only [βs]; field_simp [ne_of_gt hα_pos]
          rw [harg] at this
          rw [eq_div_iff (by positivity : 2 * βs ≠ 0)] at this
          linarith
        have hΔβs : Δ βs = (2 * βs)⁻¹ := by simp only [Δ, hhβs]; field_simp [ne_of_gt hy_pos, hβs_ne]
        have hu1βs : u1 βs = 0 := by simp only [u1, hΔβs]; field_simp [hβs_ne]; ring
        have hu2βs : u2 βs = (2 * βs)⁻¹ := by simp only [u2, hΔβs]; field_simp [hβs_ne]; ring
        simp only [X, hu1βs, hu2βs, Real.binEntropy_zero, mul_zero, add_zero, f_nat]
      have hcont_X : ContinuousOn X (Set.Icc (2⁻¹ : ℝ) βs) := by
        have hΔ_cont : ContinuousOn Δ (Set.Icc (2⁻¹ : ℝ) βs) := by
          refine ContinuousOn.div continuousOn_const Real.binEntropy_continuous.continuousOn ?_
          intro q hq
          exact ne_of_gt (Real.binEntropy_pos (by linarith [hq.1]) (lt_of_le_of_lt hq.2 hβs_lt))
        have hu1_cont : ContinuousOn u1 (Set.Icc (2⁻¹ : ℝ) βs) :=
          continuousOn_const.sub (continuousOn_id.mul hΔ_cont)
        have hu2_cont : ContinuousOn u2 (Set.Icc (2⁻¹ : ℝ) βs) :=
          continuousOn_const.add ((continuousOn_const.sub continuousOn_id).mul hΔ_cont)
        exact (continuousOn_id.mul (Real.binEntropy_continuous.comp_continuousOn hu2_cont)).add
          ((continuousOn_const.sub continuousOn_id).mul (Real.binEntropy_continuous.comp_continuousOn hu1_cont))
      -- Helper: for `q ∈ (1/2, βs)`, we have `q * Δ q < 1/2`
      have hqΔ_lt : ∀ q ∈ Set.Ioo (2⁻¹ : ℝ) βs, q * Δ q < (2 : ℝ)⁻¹ := by
        intro q hq
        have hq0 : 0 < q := by linarith [hq.1]
        have hq1 : q < 1 := lt_trans hq.2 hβs_lt
        have hhq_pos : 0 < Real.binEntropy q := Real.binEntropy_pos hq0 hq1
        have h2qα : α * (2 * q) < 1 := by
          have hq2 : q < (2 * α)⁻¹ := hq.2
          rw [inv_eq_one_div, lt_div_iff₀ (by positivity)] at hq2
          linarith
        have hinv_gt : α < (2 * q)⁻¹ := by
          rw [inv_eq_one_div, lt_div_iff₀ (by positivity)]
          exact h2qα
        have hinv_mem : (2 * q)⁻¹ ∈ Set.Icc (2⁻¹ : ℝ) 1 :=
          ⟨by rw [inv_le_inv₀ (by positivity) (by positivity)]; linarith,
           by rw [inv_le_one_iff₀]; right; linarith [hq.1]⟩
        have hf_gt : y < f_nat ((2 * q)⁻¹) := strictMonoOn_f_nat ⟨hα0, hα1⟩ hinv_mem hinv_gt
        rw [f_nat_inv_two_mul hq0, lt_div_iff₀ (by linarith)] at hf_gt
        simp only [Δ]
        rw [mul_div_assoc', div_lt_iff₀ hhq_pos]; linarith
      -- Show `X` has negative derivative at every `q ∈ (1/2, βs)`, hence is antitone on `[1/2, βs]`!
      have hderiv_X_neg : ∀ q ∈ Set.Ioo (2⁻¹ : ℝ) βs, ∃ dX, HasDerivAt X dX q ∧ dX < 0 := by
        intro q hq
        have hq0 : 0 < q := by linarith [hq.1]
        have hq1 : q < 1 := lt_trans hq.2 hβs_lt
        have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq1
        have hhq_pos : 0 < Real.binEntropy q := Real.binEntropy_pos hq0 hq1
        have hhq_ne : Real.binEntropy q ≠ 0 := ne_of_gt hhq_pos
        have hΔ_pos : 0 < Δ q := div_pos hy_pos hhq_pos
        set a := q * Δ q
        set b := (1 - q) * Δ q
        have hb_pos : 0 < b := mul_pos h1mq_pos hΔ_pos
        have hba : b < a := mul_lt_mul_of_pos_right (by linarith [hq.1]) hΔ_pos
        have ha_lt : a < (2 : ℝ)⁻¹ := hqΔ_lt q hq
        have hu1_eq : u1 q = (2 : ℝ)⁻¹ - a := rfl
        have hu2_eq : u2 q = (2 : ℝ)⁻¹ + b := rfl
        have hd_h : HasDerivAt Real.binEntropy (Real.log (1 - q) - Real.log q) q := by
          have hd := (Real.differentiableAt_binEntropy (ne_of_gt hq0) (ne_of_lt hq1)).hasDerivAt
          rwa [Real.deriv_binEntropy] at hd
        have hd_Δ : HasDerivAt Δ (-Δ q * (Real.log (1 - q) - Real.log q) / Real.binEntropy q) q := by
          have hdiv := (hasDerivAt_const q y).div hd_h hhq_ne
          have heq : (0 * Real.binEntropy q - y * (Real.log (1 - q) - Real.log q)) / Real.binEntropy q ^ 2 =
              -Δ q * (Real.log (1 - q) - Real.log q) / Real.binEntropy q := by
            simp only [Δ]; field_simp [hhq_ne]; ring
          exact heq ▸ hdiv
        have h_id1 : Real.binEntropy q - q * (Real.log (1 - q) - Real.log q) = -Real.log (1 - q) := by
          rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp only [Real.negMulLog]; ring
        have h_id2 : Real.binEntropy q + (1 - q) * (Real.log (1 - q) - Real.log q) = -Real.log q := by
          rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp only [Real.negMulLog]; ring
        have hd_u1 : HasDerivAt u1 (Δ q * Real.log (1 - q) / Real.binEntropy q) q := by
          have h := ((hasDerivAt_id' q).mul hd_Δ).const_sub (2⁻¹ : ℝ)
          have heq : -(1 * Δ q + q * (-Δ q * (Real.log (1 - q) - Real.log q) / Real.binEntropy q)) =
              Δ q * Real.log (1 - q) / Real.binEntropy q := by
            have hstep : 1 * Δ q + q * (-Δ q * (Real.log (1 - q) - Real.log q) / Real.binEntropy q) =
                Δ q * (Real.binEntropy q - q * (Real.log (1 - q) - Real.log q)) / Real.binEntropy q := by
              field_simp [hhq_ne]; ring
            rw [hstep, h_id1]; ring
          exact heq ▸ h
        have hd_u2 : HasDerivAt u2 (Δ q * Real.log q / Real.binEntropy q) q := by
          have h1mq : HasDerivAt (fun x : ℝ => 1 - x) (-1) q := by
            simpa using (hasDerivAt_id' q).const_sub (1 : ℝ)
          have h := (h1mq.mul hd_Δ).const_add (2⁻¹ : ℝ)
          have heq : -1 * Δ q + (1 - q) * (-Δ q * (Real.log (1 - q) - Real.log q) / Real.binEntropy q) =
              Δ q * Real.log q / Real.binEntropy q := by
            have hstep : -1 * Δ q + (1 - q) * (-Δ q * (Real.log (1 - q) - Real.log q) / Real.binEntropy q) =
                -(Δ q * (Real.binEntropy q + (1 - q) * (Real.log (1 - q) - Real.log q))) / Real.binEntropy q := by
              field_simp [hhq_ne]; ring
            rw [hstep, h_id2]; ring
          exact heq ▸ h
        have hbin'_u1 : deriv Real.binEntropy (u1 q) = g_fn a := by
          rw [Real.deriv_binEntropy, hu1_eq, g_fn]
          have h1 : 1 - ((2 : ℝ)⁻¹ - a) = (1 + 2 * a) / 2 := by ring
          have h2 : (2 : ℝ)⁻¹ - a = (1 - 2 * a) / 2 := by ring
          rw [h1, h2, Real.log_div (by linarith) two_ne_zero, Real.log_div (by linarith) two_ne_zero,
              Real.log_div (by linarith) (by linarith)]; ring
        have hbin'_u2 : deriv Real.binEntropy (u2 q) = -g_fn b := by
          rw [Real.deriv_binEntropy, hu2_eq, g_fn]
          have h1 : 1 - ((2 : ℝ)⁻¹ + b) = (1 - 2 * b) / 2 := by ring
          have h2 : (2 : ℝ)⁻¹ + b = (1 + 2 * b) / 2 := by ring
          rw [h1, h2, Real.log_div (by linarith) two_ne_zero, Real.log_div (by linarith) two_ne_zero,
              Real.log_div (by linarith) (by linarith)]; ring
        have hd_hu1 : HasDerivAt (fun t => Real.binEntropy (u1 t))
            (g_fn a * (Δ q * Real.log (1 - q) / Real.binEntropy q)) q := by
          have h := (Real.differentiableAt_binEntropy (by linarith) (by linarith)).hasDerivAt.comp q hd_u1
          rwa [hbin'_u1] at h
        have hd_hu2 : HasDerivAt (fun t => Real.binEntropy (u2 t))
            ((-g_fn b) * (Δ q * Real.log q / Real.binEntropy q)) q := by
          have h := (Real.differentiableAt_binEntropy (by linarith) (by linarith)).hasDerivAt.comp q hd_u2
          rwa [hbin'_u2] at h
        have h1mq : HasDerivAt (fun x : ℝ => 1 - x) (-1) q := by
          simpa using (hasDerivAt_id' q).const_sub (1 : ℝ)
        have hd_X := ((hasDerivAt_id' q).mul hd_hu2).add (h1mq.mul hd_hu1)
        refine ⟨_, hd_X, ?_⟩
        set θ := -q * Real.log q / Real.binEntropy q
        have h1subθ : 1 - θ = -(1 - q) * Real.log (1 - q) / Real.binEntropy q := by
          simp only [θ]
          have : Real.binEntropy q = -q * Real.log q + -(1 - q) * Real.log (1 - q) := by
            rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp only [Real.negMulLog]
          field_simp [hhq_ne]; linarith
        have hθ_lt : θ < (2 : ℝ)⁻¹ := by
          have hlt := neg_mul_log_lt_one_sub hq.1 hq1
          simp only [θ]
          rw [div_lt_iff₀ hhq_pos]
          have : Real.binEntropy q = -q * Real.log q + -(1 - q) * Real.log (1 - q) := by
            rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp only [Real.negMulLog]
          linarith
        have hrew_X' : 1 * Real.binEntropy (u2 q) + q * (-g_fn b * (Δ q * Real.log q / Real.binEntropy q)) +
            (-1 * Real.binEntropy (u1 q) + (1 - q) * (g_fn a * (Δ q * Real.log (1 - q) / Real.binEntropy q))) =
            (Real.binEntropy ((2 : ℝ)⁻¹ + b) - Real.binEntropy ((2 : ℝ)⁻¹ + a)) +
            Δ q * (-(1 - θ) * g_fn a + θ * g_fn b) := by
          rw [hu2_eq, hu1_eq, Real.binEntropy_two_inv_add a]
          have hterm1 : q * (-g_fn b * (Δ q * Real.log q / Real.binEntropy q)) = Δ q * (θ * g_fn b) := by
            simp only [θ]; ring
          have hterm2 : (1 - q) * (g_fn a * (Δ q * Real.log (1 - q) / Real.binEntropy q)) =
              Δ q * (-(1 - θ) * g_fn a) := by
            rw [h1subθ]; ring
          linarith
        rw [hrew_X']
        have htrap := binEntropy_diff_lt_trapezoid hb_pos hba ha_lt
        have hsec := g_fn_secant_lt hb_pos hba ha_lt
        have hab_diff : (a - b) / 2 = Δ q * (q - (2 : ℝ)⁻¹) := by simp only [a, b]; ring
        have hab_ratio : a / b = q / (1 - q) := by
          simp only [a, b]; field_simp [ne_of_gt hΔ_pos, ne_of_gt h1mq_pos]
        rw [hab_diff] at htrap
        rw [hab_ratio] at hsec
        have hcoef_pos : 0 < (3 / 2 : ℝ) - q - θ := by linarith
        have hgb_pos : 0 < g_fn b := g_fn_pos hb_pos (lt_trans hba ha_lt)
        have hstep1 : (Real.binEntropy ((2 : ℝ)⁻¹ + b) - Real.binEntropy ((2 : ℝ)⁻¹ + a)) +
            Δ q * (-(1 - θ) * g_fn a + θ * g_fn b) <
            Δ q * (-((3 / 2 : ℝ) - q - θ) * g_fn a + (q + θ - (2 : ℝ)⁻¹) * g_fn b) := by
          have : Δ q * (q - (2 : ℝ)⁻¹) * (g_fn a + g_fn b) + Δ q * (-(1 - θ) * g_fn a + θ * g_fn b) =
              Δ q * (-((3 / 2 : ℝ) - q - θ) * g_fn a + (q + θ - (2 : ℝ)⁻¹) * g_fn b) := by ring
          linarith
        have hmul_sec : ((3 / 2 : ℝ) - q - θ) * ((q / (1 - q)) * g_fn b) <
            ((3 / 2 : ℝ) - q - θ) * g_fn a := mul_lt_mul_of_pos_left hsec hcoef_pos
        have halg : -((3 / 2 : ℝ) - q - θ) * ((q / (1 - q)) * g_fn b) + (q + θ - (2 : ℝ)⁻¹) * g_fn b =
            -((2 : ℝ)⁻¹ - θ) / (1 - q) * g_fn b := by
          field_simp [ne_of_gt h1mq_pos]; ring
        have hneg : -((2 : ℝ)⁻¹ - θ) / (1 - q) * g_fn b < 0 := by
          have h1 : 0 < ((2 : ℝ)⁻¹ - θ) / (1 - q) * g_fn b :=
            mul_pos (div_pos (by linarith) h1mq_pos) hgb_pos
          rw [neg_div, neg_mul]
          linarith
        have hstep3 : Δ q * (-((3 / 2 : ℝ) - q - θ) * g_fn a + (q + θ - (2 : ℝ)⁻¹) * g_fn b) < 0 :=
          mul_neg_of_pos_of_neg hΔ_pos (by linarith)
        linarith
      have hanti_X : AntitoneOn X (Set.Icc (2⁻¹ : ℝ) βs) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (2⁻¹ : ℝ) βs) hcont_X
        · intro q hq
          rw [interior_Icc] at hq
          obtain ⟨_, hd, _⟩ := hderiv_X_neg q hq
          exact hd.differentiableAt.differentiableWithinAt
        · intro q hq
          rw [interior_Icc] at hq
          obtain ⟨dX, hd, hneg⟩ := hderiv_X_neg q hq
          rw [hd.deriv]; exact hneg.le
      have hX_ge : f_nat βs ≤ f_nat β := by
        rw [← hX_p, ← hX_βs]
        exact hanti_X ⟨hp_half, hp_le_βs⟩ ⟨hβs_gt.le, le_refl βs⟩ hp_le_βs
      have hβ_ge : βs ≤ β :=
        (strictMonoOn_f_nat.le_iff_le ⟨hβs_gt.le, hβs_lt.le⟩ ⟨hβ0, hβ1⟩).mp hX_ge
      simp only [βs] at hβ_ge
      rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 2 * α)] at hβ_ge
      linarith

/-! ## Section 4: Power-Series-Free Book Proofs of `Q(1) < 0` and `φ'(t) > 0` (Lemma 1.5 Core) -/

/-- Elementary bound `cosh t ≥ 1 + t^2 / 2` for all `t : ℝ`. -/
private lemma one_add_sq_div_two_le_cosh (t : ℝ) : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
  wlog ht : 0 ≤ t generalizing t
  · simpa [Real.cosh_neg] using this (-t) (by linarith)
  have hsinh : ∀ x : ℝ, 0 ≤ x → x ≤ Real.sinh x := by
    intro x hx
    have hmono : MonotoneOn (fun s => Real.sinh s - s) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · intro s _
        have hd : HasDerivAt (fun u => Real.sinh u - u) (Real.cosh s - 1) s :=
          (Real.hasDerivAt_sinh s).sub (hasDerivAt_id' s)
        exact hd.differentiableAt.differentiableWithinAt
      · intro s _
        have hd : HasDerivAt (fun u => Real.sinh u - u) (Real.cosh s - 1) s :=
          (Real.hasDerivAt_sinh s).sub (hasDerivAt_id' s)
        rw [hd.deriv]; linarith [Real.one_le_cosh s]
    have h := hmono (le_refl (0 : ℝ)) hx hx
    simpa using h
  have hmono : MonotoneOn (fun s => Real.cosh s - (1 + s ^ 2 / 2)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · intro s _
      have hd : HasDerivAt (fun x => Real.cosh x - (1 + x ^ 2 / 2)) (Real.sinh s - s) s := by
        have h1 := (((hasDerivAt_id' s).pow 2).div_const (2 : ℝ)).const_add (1 : ℝ)
        have h2 := (Real.hasDerivAt_cosh s).sub h1
        have heq : Real.sinh s - (2 * s ^ (2 - 1) * 1 / 2) = Real.sinh s - s := by ring
        exact heq ▸ h2
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hd : HasDerivAt (fun x => Real.cosh x - (1 + x ^ 2 / 2)) (Real.sinh s - s) s := by
        have h1 := (((hasDerivAt_id' s).pow 2).div_const (2 : ℝ)).const_add (1 : ℝ)
        have h2 := (Real.hasDerivAt_cosh s).sub h1
        have heq : Real.sinh s - (2 * s ^ (2 - 1) * 1 / 2) = Real.sinh s - s := by ring
        exact heq ▸ h2
      rw [hd.deriv]; linarith [hsinh s hs.le]
  have h := hmono (le_refl (0 : ℝ)) ht ht
  simpa using h

/-- Strict hyperbolic inequality `tanh t < t / √(1 + (2/3) * t^2)` for all `t > 0`. -/
lemma tanh_lt_div_sqrt {t : ℝ} (ht : 0 < t) :
    Real.tanh t < t / Real.sqrt (1 + (2 / 3 : ℝ) * t ^ 2) := by
  let ψ : ℝ → ℝ := fun x => x / Real.sqrt (1 + (2 / 3 : ℝ) * x ^ 2) - Real.tanh x
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hderiv : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt ψ ((1 + (2 / 3 : ℝ) * x ^ 2) ^ (-(3 / 2 : ℝ)) - (Real.cosh x) ^ (-2 : ℤ)) x := by
    intro x _
    have hpos : 0 < 1 + (2 / 3 : ℝ) * x ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (1 + (2 / 3 : ℝ) * x ^ 2) := Real.sqrt_pos.mpr hpos
    have hd_in : HasDerivAt (fun y : ℝ => 1 + (2 / 3 : ℝ) * y ^ 2) ((4 / 3 : ℝ) * x) x := by
      have h := (((hasDerivAt_id' x).pow 2).const_mul (2 / 3 : ℝ)).const_add (1 : ℝ)
      have heq : 2 / 3 * (2 * x ^ (2 - 1) * 1) = 4 / 3 * x := by ring
      exact heq ▸ h
    have hd_sq : HasDerivAt (fun y : ℝ => Real.sqrt (1 + (2 / 3 : ℝ) * y ^ 2))
        ((4 / 3 : ℝ) * x / (2 * Real.sqrt (1 + (2 / 3 : ℝ) * x ^ 2))) x := by
      have h := hd_in.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt hpos))
      have hfun : (fun y : ℝ => (1 + (2 / 3 : ℝ) * y ^ 2) ^ (1 / 2 : ℝ)) =
          fun y : ℝ => Real.sqrt (1 + (2 / 3 : ℝ) * y ^ 2) := by
        ext y; exact (Real.sqrt_eq_rpow _).symm
      rw [hfun] at h
      have heq : (4 / 3 : ℝ) * x * (1 / 2 : ℝ) * (1 + (2 / 3 : ℝ) * x ^ 2) ^ ((1 / 2 : ℝ) - 1) =
          (4 / 3 : ℝ) * x / (2 * Real.sqrt (1 + (2 / 3 : ℝ) * x ^ 2)) := by
        have hsub_exp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
        rw [hsub_exp, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]; ring
      exact heq ▸ h
    have hd_q := (hasDerivAt_id' x).div hd_sq (ne_of_gt hsq_pos)
    have hd_tanh : HasDerivAt Real.tanh ((Real.cosh x) ^ (-2 : ℤ)) x := by
      have hc_ne : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
      have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc_ne
      have hfun : Real.sinh / Real.cosh = Real.tanh := by
        ext y; exact (Real.tanh_eq_sinh_div_cosh y).symm
      rw [hfun] at h
      have heq : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
          Real.cosh x ^ (-2 : ℤ) := by
        have hcs : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
          simpa [sq] using Real.cosh_sq_sub_sinh_sq x
        rw [hcs, zpow_neg, zpow_two, ← sq, one_div]
      exact heq ▸ h
    have hsub := hd_q.sub hd_tanh
    have heq_lhs : (1 * Real.sqrt (1 + 2 / 3 * x ^ 2) -
        x * (4 / 3 * x / (2 * Real.sqrt (1 + 2 / 3 * x ^ 2)))) /
        Real.sqrt (1 + 2 / 3 * x ^ 2) ^ 2 - Real.cosh x ^ (-2 : ℤ) =
        (1 + (2 / 3 : ℝ) * x ^ 2) ^ (-(3 / 2 : ℝ)) - Real.cosh x ^ (-2 : ℤ) := by
      congr 1
      set u := 1 + (2 / 3 : ℝ) * x ^ 2
      have hu_pos : 0 < u := hpos
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
      have hnum : 1 * Real.sqrt u - x * (4 / 3 * x / (2 * Real.sqrt u)) = 1 / Real.sqrt u := by
        field_simp [ne_of_gt hsq_pos]; rw [hsq]; simp only [u]; ring
      rw [hnum, hsq, div_div]
      have hrpow : u ^ (-(3 / 2 : ℝ)) = (Real.sqrt u * u)⁻¹ := by
        rw [Real.rpow_neg hu_pos.le, Real.sqrt_eq_rpow]
        congr 1; rw [← Real.rpow_add_one (ne_of_gt hu_pos)]; norm_num
      rw [hrpow, one_div]
    exact heq_lhs ▸ hsub
  have hstrict : StrictMonoOn ψ (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hderiv x hx.le).deriv]
      have hu_pos : 0 < 1 + (2 / 3 : ℝ) * x ^ 2 := by positivity
      have hpow4 : (1 + (2 / 3 : ℝ) * x ^ 2) ^ 3 < Real.cosh x ^ 4 := by
        have h2 : (1 + x ^ 2 / 2) ^ 4 ≤ Real.cosh x ^ 4 :=
          pow_le_pow_left₀ (by positivity) (one_add_sq_div_two_le_cosh x) 4
        have h3 : (1 + (2 / 3 : ℝ) * x ^ 2) ^ 3 < (1 + x ^ 2 / 2) ^ 4 := by
          have hx4 : 0 < x ^ 4 := pow_pos hx 4
          have hx6 : 0 ≤ x ^ 6 := by positivity
          have hx8 : 0 ≤ x ^ 8 := by positivity
          nlinarith
        linarith
      have hrpow_lt : (1 + (2 / 3 : ℝ) * x ^ 2) ^ (3 / 2 : ℝ) < Real.cosh x ^ 2 := by
        have hsq_lt : ((1 + (2 / 3 : ℝ) * x ^ 2) ^ (3 / 2 : ℝ)) ^ 2 < (Real.cosh x ^ 2) ^ 2 := by
          have h1 : ((1 + (2 / 3 : ℝ) * x ^ 2) ^ (3 / 2 : ℝ)) ^ 2 = (1 + (2 / 3 : ℝ) * x ^ 2) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
          rw [h1]; convert hpow4 using 1; ring
        nlinarith [Real.rpow_nonneg hu_pos.le (3 / 2 : ℝ), sq_nonneg (Real.cosh x)]
      have hrew1 : (1 + (2 / 3 : ℝ) * x ^ 2) ^ (-(3 / 2 : ℝ)) =
          ((1 + (2 / 3 : ℝ) * x ^ 2) ^ (3 / 2 : ℝ))⁻¹ := Real.rpow_neg hu_pos.le _
      have hrew2 : Real.cosh x ^ (-2 : ℤ) = (Real.cosh x ^ 2)⁻¹ := by
        rw [zpow_neg, zpow_two, ← sq]
      rw [hrew1, hrew2, sub_pos]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hu_pos _) hrpow_lt
  have hlt := hstrict (le_refl (0 : ℝ)) ht.le ht
  rw [hψ0] at hlt
  simpa [ψ] using sub_pos.mp hlt

/-- **Power-Series-Free Book Proof of `Q(1) < 0` in Lemma 1.5:**
For all `t > 0`, `sinh³ t + t sinh² t cosh t - t² sinh t cosh² t - t³ cosh t < 0`. -/
theorem lemma15_Q1_neg {t : ℝ} (ht : 0 < t) :
    Real.sinh t ^ 3 + t * Real.sinh t ^ 2 * Real.cosh t -
      t ^ 2 * Real.sinh t * Real.cosh t ^ 2 - t ^ 3 * Real.cosh t < 0 := by
  set s := Real.sinh t
  set c := Real.cosh t
  set u := Real.tanh t
  have hs_pos : 0 < s := Real.sinh_pos_iff.mpr ht
  have hc_pos : 0 < c := Real.cosh_pos t
  have hu_def : u = s / c := Real.tanh_eq_sinh_div_cosh t
  have hu_pos : 0 < u := by rw [hu_def]; exact div_pos hs_pos hc_pos
  have hu_lt_one : u < 1 := by
    rw [hu_def, div_lt_one hc_pos]
    have h2 : c ^ 2 - s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    nlinarith
  have h1sub_u2 : 1 - u ^ 2 = (c ^ 2)⁻¹ := by
    rw [hu_def, div_pow, one_sub_div (ne_of_gt (sq_pos_of_pos hc_pos)), Real.cosh_sq_sub_sinh_sq, one_div]
  have hfac : s ^ 3 + t * s ^ 2 * c - t ^ 2 * s * c ^ 2 - t ^ 3 * c =
      s * c ^ 2 * (u ^ 2 + t * u - t ^ 2 - t ^ 3 * (1 - u ^ 2) / u) := by
    rw [h1sub_u2, hu_def]
    field_simp [ne_of_gt hs_pos, ne_of_gt hc_pos]
  rw [hfac]
  refine mul_neg_of_pos_of_neg (mul_pos hs_pos (sq_pos_of_pos hc_pos)) ?_
  by_cases hcase : u ≤ t / 2
  · have h1 : u ^ 2 + t * u - t ^ 2 ≤ -(t ^ 2 / 4) := by nlinarith
    have h2 : 0 < t ^ 3 * (1 - u ^ 2) / u := by
      have : 0 < 1 - u ^ 2 := by nlinarith
      positivity
    nlinarith
  · have hgt : t / 2 < u := not_le.mp hcase
    have htub := tanh_lt_div_sqrt ht
    have hsq_u : u ^ 2 * (1 + (2 / 3 : ℝ) * t ^ 2) < t ^ 2 := by
      have hden_pos : 0 < Real.sqrt (1 + (2 / 3 : ℝ) * t ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have h1 : u * Real.sqrt (1 + (2 / 3 : ℝ) * t ^ 2) < t := (lt_div_iff₀ hden_pos).mp htub
      have h2 : (u * Real.sqrt (1 + (2 / 3 : ℝ) * t ^ 2)) ^ 2 < t ^ 2 :=
        pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
      exact h2
    have hfrac : t ^ 3 / (u + t) < (2 / 3 : ℝ) * t ^ 2 := by
      rw [div_lt_iff₀ (by linarith)]
      have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
      have hstep : t < (2 / 3 : ℝ) * (u + t) := by linarith
      have hmul := mul_lt_mul_of_pos_left hstep ht2
      linarith
    have hmain : u ^ 2 * (1 + t ^ 3 / (u + t)) < t ^ 2 := by
      have h1 : u ^ 2 * (1 + t ^ 3 / (u + t)) < u ^ 2 * (1 + (2 / 3 : ℝ) * t ^ 2) :=
        mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hu_pos)
      linarith
    have hrew : u ^ 2 + t * u - t ^ 2 - t ^ 3 * (1 - u ^ 2) / u =
        (u + t) / u * (u ^ 2 * (1 + t ^ 3 / (u + t)) - t ^ 2) := by
      field_simp [ne_of_gt hu_pos, ne_of_gt (by linarith : 0 < u + t)]
      ring
    rw [hrew]
    exact mul_neg_of_pos_of_neg (div_pos (by linarith) hu_pos) (by linarith)

/-- **Power-Series-Free Book Proof of `φ'(t) > 0` in Lemma 1.5:**
For all `t > 0`, `t^3 * cosh t < sinh^3 t` (equivalently `t < sinh t / (cosh t)^(1/3)`). -/
theorem lemma15_phi_deriv_num_pos {t : ℝ} (ht : 0 < t) :
    t ^ 3 * Real.cosh t < Real.sinh t ^ 3 := by
  let ψ : ℝ → ℝ := fun x => Real.sinh x * Real.cosh x ^ (-(1 / 3 : ℝ)) - x
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hderiv : ∀ x : ℝ,
      HasDerivAt ψ ((1 + (2 / 3 : ℝ) * Real.sinh x ^ 2) * Real.cosh x ^ (-(4 / 3 : ℝ)) - 1) x := by
    intro x
    have hc_pos : 0 < Real.cosh x := Real.cosh_pos x
    have hd_pow : HasDerivAt (fun y => Real.cosh y ^ (-(1 / 3 : ℝ)))
        (-(1 / 3 : ℝ) * Real.cosh x ^ (-(4 / 3 : ℝ)) * Real.sinh x) x := by
      have h := (Real.hasDerivAt_cosh x).rpow_const (p := -(1 / 3 : ℝ)) (Or.inl (ne_of_gt hc_pos))
      have hexp : -(1 / 3 : ℝ) - 1 = -(4 / 3 : ℝ) := by norm_num
      rw [hexp] at h
      have heq : Real.sinh x * -(1 / 3 : ℝ) * Real.cosh x ^ (-(4 / 3 : ℝ)) =
          -(1 / 3 : ℝ) * Real.cosh x ^ (-(4 / 3 : ℝ)) * Real.sinh x := by ring
      exact heq ▸ h
    have hprod := (Real.hasDerivAt_sinh x).mul hd_pow
    have hsub := hprod.sub (hasDerivAt_id' x)
    have heq : Real.cosh x * Real.cosh x ^ (-(1 / 3 : ℝ)) +
        Real.sinh x * (-(1 / 3 : ℝ) * Real.cosh x ^ (-(4 / 3 : ℝ)) * Real.sinh x) - 1 =
        (1 + (2 / 3 : ℝ) * Real.sinh x ^ 2) * Real.cosh x ^ (-(4 / 3 : ℝ)) - 1 := by
      have h1 : Real.cosh x * Real.cosh x ^ (-(1 / 3 : ℝ)) =
          Real.cosh x ^ 2 * Real.cosh x ^ (-(4 / 3 : ℝ)) := by
        have hstep : Real.cosh x * Real.cosh x ^ (-(4 / 3 : ℝ)) = Real.cosh x ^ (-(1 / 3 : ℝ)) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (Real.cosh x)]
          rw [← Real.rpow_add hc_pos]
          congr 1; norm_num
        rw [sq, mul_assoc, hstep]
      rw [h1]
      have hcs : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
      rw [hcs]; ring
    exact heq ▸ hsub
  have hstrict : StrictMonoOn ψ (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hderiv x).deriv]
      have hc_pos : 0 < Real.cosh x := Real.cosh_pos x
      set w := Real.sinh x ^ 2
      have hw_pos : 0 < w := sq_pos_of_pos (Real.sinh_pos_iff.mpr hx)
      have hcs : Real.cosh x ^ 2 = 1 + w := by simp only [w]; linarith [Real.cosh_sq_sub_sinh_sq x]
      have hcube : (Real.cosh x ^ (4 / 3 : ℝ)) ^ 3 < (1 + (2 / 3 : ℝ) * w) ^ 3 := by
        have h1 : (Real.cosh x ^ (4 / 3 : ℝ)) ^ 3 = (Real.cosh x ^ 2) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le]
          have : (4 / 3 : ℝ) * (3 : ℕ) = (4 : ℕ) := by norm_num
          rw [this, Real.rpow_natCast]; ring
        rw [h1, hcs]
        nlinarith [sq_pos_of_pos hw_pos, pow_pos hw_pos 3]
      have hlt : Real.cosh x ^ (4 / 3 : ℝ) < 1 + (2 / 3 : ℝ) * w := by
        by_contra h
        have hle : 1 + (2 / 3 : ℝ) * w ≤ Real.cosh x ^ (4 / 3 : ℝ) := not_lt.mp h
        have := pow_le_pow_left₀ (by positivity) hle 3
        linarith
      have hinv : Real.cosh x ^ (-(4 / 3 : ℝ)) = (Real.cosh x ^ (4 / 3 : ℝ))⁻¹ :=
        Real.rpow_neg hc_pos.le _
      rw [hinv, sub_pos, ← div_eq_mul_inv, one_lt_div (Real.rpow_pos_of_pos hc_pos _)]
      exact hlt
  have hlt := hstrict (le_refl (0 : ℝ)) ht.le ht
  rw [hψ0] at hlt
  have hpos : t < Real.sinh t * Real.cosh t ^ (-(1 / 3 : ℝ)) := by simpa [ψ] using sub_pos.mp hlt
  have hc_pos : 0 < Real.cosh t := Real.cosh_pos t
  have h1 : t * Real.cosh t ^ (1 / 3 : ℝ) < Real.sinh t := by
    have := mul_lt_mul_of_pos_right hpos (Real.rpow_pos_of_pos hc_pos (1 / 3 : ℝ))
    rw [mul_assoc, ← Real.rpow_add hc_pos] at this
    simpa using this
  have h3 : (t * Real.cosh t ^ (1 / 3 : ℝ)) ^ 3 < Real.sinh t ^ 3 :=
    pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  have hlhs : (t * Real.cosh t ^ (1 / 3 : ℝ)) ^ 3 = t ^ 3 * Real.cosh t := by
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le]
    norm_num
  rwa [hlhs] at h3

end CsirmazConj2Z0

#print axioms CsirmazConj2Z0.strictMonoOn_f_nat
#print axioms CsirmazConj2Z0.z0_sufficiency
#print axioms CsirmazConj2Z0.z0_symmetric_frontier_mem_W_half
#print axioms CsirmazConj2Z0.binary_face_ineq
#print axioms CsirmazConj2Z0.lemma15_Q1_neg
#print axioms CsirmazConj2Z0.lemma15_phi_deriv_num_pos
