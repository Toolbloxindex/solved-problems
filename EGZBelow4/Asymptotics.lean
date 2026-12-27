module

public import EGZBelow4.Submult
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace EGZBelow4

open Finset Filter Topology

/-!
# Exponential Base `Gamma_{q, L}`, Explicit Bounds, and Exact Asymptotics (Theorem 1)

This module completes **Theorem 1 (`thm:main`)** by proving:
- **Exponential upper bound**:
  `M_q(n, floor(n(q - 1)/L)) <= Gamma_{q, L}^n` for all `q >= 2, L >= 2, n >= 1`,
  yielding `b_p(n) <= Gamma_{p, p}^n`, `s(F_p^n) <= 1 + 2(p - 1) Gamma_{p, p}^n`, and
  `s(C_m^n) <= 1 + 2(m - 1) Gamma_{P^+(m), P^+(m)}^n`.
- **Explicit universal bounds (eq. (1.3))**:
  `4 * 4^(-1/p) * (1 - (3/4)^p) <= Gamma_{p, p} <= 4 * 2^(-1/p) * (1 - 2^(-p)) < 4`
  for every `p >= 2`.
- **Exact exponential growth rate**:
  `lim_{n -> infty} (b_p(n) : R)^(1/n) = Gamma_{p, p}` for every `p >= 2`.
-/

section ExponentialUpperBound

lemma NPoly_pow_eq_sum_redExpBox (q n : ℕ) (t : ℝ) :
    (NPoly q t) ^ n = ∑ α ∈ redExpBox (fun _ : Fin n => q), t ^ (expDeg α) := by
  unfold NPoly redExpBox expDeg
  have hprod : (∑ j ∈ Finset.range q, t ^ j) ^ n =
      ∏ _i : Fin n, ∑ j ∈ Finset.range q, t ^ j := by simp
  rw [hprod, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.prod_pow_eq_pow_sum]

/-- Universal Chernoff-type upper bound:
`M_q(n, floor(n * (q - 1) / L)) <= Gamma_{q, L}^n` for all `q >= 2, L >= 2, n >= 1`. -/
theorem MCount_le_Gamma_pow {q L n : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) (hn : 1 ≤ n) :
    (MCount q n (n * (q - 1) / L) : ℝ) ≤ (Gamma q L) ^ n := by
  set D := n * (q - 1) / L
  have hD_le : (D : ℝ) ≤ (n : ℝ) * (((q - 1 : ℕ) : ℝ) / (L : ℝ)) := by
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    rw [← mul_div_assoc, le_div_iff₀ hLpos]
    have hnat : D * L ≤ n * (q - 1) := Nat.div_mul_le_self _ _
    exact_mod_cast hnat
  have hforAll : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (MCount q n D : ℝ) ^ ((n : ℝ)⁻¹) ≤ gammaObj q L t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hpow_le : (MCount q n D : ℝ) * t ^ ((n : ℝ) * (((q - 1 : ℕ) : ℝ) / (L : ℝ))) ≤
        (NPoly q t) ^ n := by
      rw [NPoly_pow_eq_sum_redExpBox]
      let S := (redExpBox (fun _ : Fin n => q)).filter (fun α => expDeg α ≤ D)
      calc
        (MCount q n D : ℝ) * t ^ ((n : ℝ) * (((q - 1 : ℕ) : ℝ) / (L : ℝ)))
            = ∑ _α ∈ S, t ^ ((n : ℝ) * (((q - 1 : ℕ) : ℝ) / (L : ℝ))) := by
          simp [MCount, boxCount, S]
        _ ≤ ∑ α ∈ S, t ^ (expDeg α) := by
          refine Finset.sum_le_sum fun α hα => ?_
          have hαD : (expDeg α : ℝ) ≤ (n : ℝ) * (((q - 1 : ℕ) : ℝ) / (L : ℝ)) :=
            (Nat.cast_le.mpr (Finset.mem_filter.mp hα).2).trans hD_le
          rw [← Real.rpow_natCast t (expDeg α)]
          exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hαD
        _ ≤ ∑ α ∈ redExpBox (fun _ : Fin n => q), t ^ (expDeg α) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => pow_nonneg ht0.le _)
    have hM_le_pow : (MCount q n D : ℝ) ≤ (gammaObj q L t) ^ n := by
      unfold gammaObj
      rw [div_pow, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht0.le, mul_comm _ (n : ℝ)]
      have hden_pos : 0 < t ^ ((n : ℝ) * (((q - 1 : ℕ) : ℝ) / (L : ℝ))) :=
        Real.rpow_pos_of_pos ht0 _
      exact (le_div_iff₀ hden_pos).mpr hpow_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hobj_nonneg : 0 ≤ gammaObj q L t := (gammaObj_pos (by omega) ht0).le
    calc
      (MCount q n D : ℝ) ^ ((n : ℝ)⁻¹)
          ≤ ((gammaObj q L t) ^ n) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hM_le_pow (inv_nonneg.mpr hn_pos.le)
      _ = gammaObj q L t := by
        rw [← Real.rpow_natCast (gammaObj q L t) n, ← Real.rpow_mul hobj_nonneg,
          mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
  have hroot : (MCount q n D : ℝ) ^ ((n : ℝ)⁻¹) ≤ Gamma q L :=
    le_Gamma_of_forall hforAll
  have hM_nonneg : (0 : ℝ) ≤ (MCount q n D : ℝ) := Nat.cast_nonneg _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc
    (MCount q n D : ℝ) = ((MCount q n D : ℝ) ^ ((n : ℝ)⁻¹)) ^ n := by
      rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hM_nonneg,
        inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
    _ ≤ (Gamma q L) ^ n :=
      pow_le_pow_left₀ (Real.rpow_nonneg hM_nonneg _) hroot n

/-- Theorem 1: `b_p(n) <= Gamma_{p, p}^n`. -/
theorem bp_le_Gamma_pow {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    (bp p n : ℝ) ≤ (Gamma p p) ^ n :=
  MCount_le_Gamma_pow hp hp hn

/-- Theorem 1: `s(F_p^n) <= 1 + 2 * (p - 1) * Gamma_{p, p}^n`. -/
theorem egzConst_fin_zmod_prime_le_Gamma {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    (egzConst (Fin n → ZMod p) : ℝ) ≤ 1 + 2 * ((p - 1 : ℕ) : ℝ) * (Gamma p p) ^ n := by
  have hp : p.Prime := Fact.out
  have hnat : (egzConst (Fin n → ZMod p) : ℝ) ≤ 1 + 2 * ((p - 1 : ℕ) : ℝ) * (bp p n : ℝ) := by
    exact_mod_cast egzConst_fin_zmod_prime_le (p := p) (by omega : 0 < n)
  have hbp := bp_le_Gamma_pow hp.two_le hn
  have hc : (0 : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by positivity
  nlinarith

/-- Theorem 1: `s(C_m^n) <= 1 + 2 * (m - 1) * Gamma_{P^+(m), P^+(m)}^n`. -/
theorem egzConst_fin_zmod_composite_le_Gamma {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    have : NeZero m := ⟨by omega⟩
    (egzConst (Fin n → ZMod m) : ℝ) ≤
      1 + 2 * ((m - 1 : ℕ) : ℝ) * (Gamma (largestPrimeFactor m) (largestPrimeFactor m)) ^ n := by
  have : NeZero m := ⟨by omega⟩
  have hP : 2 ≤ largestPrimeFactor m := (largestPrimeFactor_prime hm).two_le
  have hnat : (egzConst (Fin n → ZMod m) : ℝ) ≤
      1 + 2 * ((m - 1 : ℕ) : ℝ) * (bp (largestPrimeFactor m) n : ℝ) := by
    exact_mod_cast egzConst_fin_zmod_composite_le hm (by omega : 0 < n)
  have hbp := bp_le_Gamma_pow hP hn
  have hc : (0 : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by positivity
  nlinarith

end ExponentialUpperBound

section ExplicitUniversalBounds

lemma NPoly_eq_geom {q : ℕ} {t : ℝ} (ht : t ≠ 1) :
    NPoly q t = (1 - t ^ q) / (1 - t) := by
  unfold NPoly
  rw [geom_sum_eq ht, ← neg_div_neg_eq]
  ring

lemma NPoly_mono {q : ℕ} {t₁ t₂ : ℝ} (ht1 : 0 ≤ t₁) (h : t₁ ≤ t₂) :
    NPoly q t₁ ≤ NPoly q t₂ := by
  unfold NPoly
  exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ ht1 h j

/-- **Theorem 1 (explicit universal bounds, eq. (1.3))**:
For every integer `p >= 2`:
`4 * 4^(-1/p) * (1 - (3/4)^p) <= Gamma_{p, p} <= 4 * 2^(-1/p) * (1 - 2^(-p)) < 4`. -/
theorem Gamma_explicit_bounds {p : ℕ} (hp : 2 ≤ p) :
    4 * (4 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) * (1 - (3 / 4 : ℝ) ^ p) ≤ Gamma p p ∧
    Gamma p p ≤ 4 * (2 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) * (1 - (2 : ℝ) ^ (-(p : ℝ))) ∧
    4 * (2 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) * (1 - (2 : ℝ) ^ (-(p : ℝ))) < 4 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hexp_eq : ((p - 1 : ℕ) : ℝ) / (p : ℝ) = 1 - 1 / (p : ℝ) := by
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hp1, sub_div, div_self hp_pos.ne']
  refine ⟨?_, ?_, ?_⟩
  · -- Lower bound: split `(0, 1]` into `(0, 1/4]`, `[1/4, 3/4]`, and `[3/4, 1]`
    apply le_Gamma_of_forall
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have h4inv_le1 : (4 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) ≤ 1 := by
      calc
        (4 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) ≤ (4 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have : 0 < (1 : ℝ) / (p : ℝ) := div_pos zero_lt_one hp_pos
            rw [neg_div]; linarith)
        _ = 1 := Real.rpow_zero 4
    have h4inv_pos : 0 < (4 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have h34_lt1 : (3 / 4 : ℝ) ^ p < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have h34_nonneg : 0 ≤ (3 / 4 : ℝ) ^ p := pow_nonneg (by norm_num) p
    by_cases h1 : t ≤ 1 / 4
    · -- Case `0 < t <= 1/4`
      have hN1 : (1 : ℝ) ≤ NPoly p t := by
        unfold NPoly
        have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
        calc
          (1 : ℝ) = t ^ 0 := by simp
          _ ≤ ∑ j ∈ Finset.range p, t ^ j :=
            Finset.single_le_sum (f := fun j => t ^ j) (fun j _ => pow_nonneg ht0.le j) h0
      have hpow_le : t ^ (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ≤
          (1 / 4 : ℝ) ^ (((p - 1 : ℕ) : ℝ) / (p : ℝ)) :=
        Real.rpow_le_rpow ht0.le h1 (by positivity)
      have h14_eval : (1 / 4 : ℝ) ^ (((p - 1 : ℕ) : ℝ) / (p : ℝ)) =
          (4 * (4 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)))⁻¹ := by
        rw [hexp_eq, one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4),
          Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_one,
          div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), neg_div]
      have hobj : 4 * (4 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) ≤ gammaObj p p t := by
        unfold gammaObj
        rw [le_div_iff₀ (Real.rpow_pos_of_pos ht0 _)]
        calc
          4 * (4 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) * t ^ (((p - 1 : ℕ) : ℝ) / (p : ℝ))
              ≤ 4 * (4 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) * (1 / 4 : ℝ) ^ (((p - 1 : ℕ) : ℝ) / (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = 1 := by rw [h14_eval, mul_inv_cancel₀ (by positivity)]
          _ ≤ NPoly p t := hN1
      nlinarith
    · by_cases h2 : t ≤ 3 / 4
      · -- Case `1/4 < t <= 3/4`
        have ht_ge : 1 / 4 ≤ t := le_of_not_ge h1
        have ht_ne1 : t ≠ 1 := by linarith
        have h1mt_pos : 0 < 1 - t := by linarith
        have ht1mt : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
        have ht_pow_le : t ^ p ≤ (3 / 4 : ℝ) ^ p := pow_le_pow_left₀ ht0.le h2 p
        have ht_rpow_ge : (4 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) ≤ t ^ ((1 : ℝ) / (p : ℝ)) := by
          have h14_eq : (4 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) = (1 / 4 : ℝ) ^ ((1 : ℝ) / (p : ℝ)) := by
            rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4),
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), neg_div]
          rw [h14_eq]
          exact Real.rpow_le_rpow (by norm_num) ht_ge (by positivity)
        have hrewrite : gammaObj p p t = t ^ ((1 : ℝ) / (p : ℝ)) * (1 - t ^ p) / (t * (1 - t)) := by
          unfold gammaObj
          rw [NPoly_eq_geom ht_ne1, hexp_eq, Real.rpow_sub ht0, Real.rpow_one]
          have htp_pos : 0 < t ^ ((1 : ℝ) / (p : ℝ)) := Real.rpow_pos_of_pos ht0 _
          field_simp
        rw [hrewrite, le_div_iff₀ (mul_pos ht0 h1mt_pos)]
        calc
          4 * (4 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) * (1 - (3 / 4 : ℝ) ^ p) * (t * (1 - t))
              ≤ 4 * (4 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) * (1 - (3 / 4 : ℝ) ^ p) * (1 / 4) := by
            refine mul_le_mul_of_nonneg_left ht1mt ?_
            have : 0 ≤ 1 - (3 / 4 : ℝ) ^ p := by linarith
            positivity
          _ = (4 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) * (1 - (3 / 4 : ℝ) ^ p) := by ring
          _ ≤ t ^ ((1 : ℝ) / (p : ℝ)) * (1 - t ^ p) :=
            mul_le_mul ht_rpow_ge (by linarith) (by linarith) (Real.rpow_nonneg ht0.le _)
      · -- Case `3/4 < t <= 1`
        have ht_ge : 3 / 4 ≤ t := le_of_not_ge h2
        have hN_ge : 4 * (1 - (3 / 4 : ℝ) ^ p) ≤ NPoly p t := by
          have hN34 : NPoly p (3 / 4 : ℝ) = 4 * (1 - (3 / 4 : ℝ) ^ p) := by
            rw [NPoly_eq_geom (by norm_num : (3 / 4 : ℝ) ≠ 1)]
            ring
          rw [← hN34]
          exact NPoly_mono (by norm_num) ht_ge
        have hden_le : t ^ (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ≤ 1 :=
          Real.rpow_le_one ht0.le ht1 (by positivity)
        unfold gammaObj
        rw [le_div_iff₀ (Real.rpow_pos_of_pos ht0 _)]
        calc
          4 * (4 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) * (1 - (3 / 4 : ℝ) ^ p) *
              t ^ (((p - 1 : ℕ) : ℝ) / (p : ℝ))
              ≤ 4 * 1 * (1 - (3 / 4 : ℝ) ^ p) * 1 := by
            have hstep1 : 4 * (4 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) * (1 - (3 / 4 : ℝ) ^ p) ≤
                4 * 1 * (1 - (3 / 4 : ℝ) ^ p) := by
              have : 0 ≤ 1 - (3 / 4 : ℝ) ^ p := by linarith
              nlinarith
            have hstep2 : 0 ≤ 4 * (4 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) * (1 - (3 / 4 : ℝ) ^ p) := by
              have : 0 ≤ 1 - (3 / 4 : ℝ) ^ p := by linarith
              positivity
            calc
              _ ≤ 4 * (4 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) * (1 - (3 / 4 : ℝ) ^ p) * 1 :=
                mul_le_mul_of_nonneg_left hden_le hstep2
              _ ≤ 4 * 1 * (1 - (3 / 4 : ℝ) ^ p) * 1 := by linarith
          _ = 4 * (1 - (3 / 4 : ℝ) ^ p) := by ring
          _ ≤ NPoly p t := hN_ge
  · -- Upper bound: evaluate at `t = 1/2`
    have hle := Gamma_le_gammaObj (q := p) (L := p) (by omega)
      (t := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
    have heval : gammaObj p p (1 / 2 : ℝ) =
        4 * (2 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) * (1 - (2 : ℝ) ^ (-(p : ℝ))) := by
      unfold gammaObj
      rw [NPoly_eq_geom (by norm_num : (1 / 2 : ℝ) ≠ 1), hexp_eq]
      have h1 : (1 / 2 : ℝ) ^ p = (2 : ℝ) ^ (-(p : ℝ)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) p, ← Real.rpow_neg (by norm_num)]
      have h2 : (1 / 2 : ℝ) ^ (1 - 1 / (p : ℝ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / (p : ℝ)) := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one, one_div (2 : ℝ),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
      have h3 : ((2 : ℝ) ^ ((1 : ℝ) / (p : ℝ)))⁻¹ = (2 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) := by
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_div]
      rw [h1, h2]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / (p : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      rw [← h3]
      field_simp
      ring
    linarith
  · -- Strict inequality `< 4`
    have h2inv_lt1 : (2 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) < 1 := by
      calc
        (2 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by
            have : 0 < (1 : ℝ) / (p : ℝ) := div_pos zero_lt_one hp_pos
            rw [neg_div]; linarith)
        _ = 1 := Real.rpow_zero 2
    have h2inv_pos : 0 < (2 : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have h2p_pos : 0 < (2 : ℝ) ^ (-(p : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have h2p_lt1 : (2 : ℝ) ^ (-(p : ℝ)) < 1 := by
      calc
        (2 : ℝ) ^ (-(p : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 1 := Real.rpow_zero 2
    nlinarith

end ExplicitUniversalBounds

section ExactAsymptoticLimit

/-- Exact value `Gamma 2 2 = 2`. -/
lemma Gamma_two_two : Gamma 2 2 = 2 := by
  apply le_antisymm
  · have hle := Gamma_le_gammaObj (q := 2) (L := 2) (by omega) (t := (1 : ℝ)) ⟨zero_lt_one, le_rfl⟩
    have h1 : gammaObj 2 2 1 = 2 := by
      unfold gammaObj NPoly
      norm_num [Finset.sum_range_succ]
    linarith
  · apply le_Gamma_of_forall
    intro t ht
    have ht0 : 0 < t := ht.1
    unfold gammaObj NPoly
    have hsum : ∑ j ∈ Finset.range 2, t ^ j = 1 + t := by
      simp [Finset.sum_range_succ]
    have hpow : t ^ (((2 - 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = Real.sqrt t := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    rw [hsum, hpow, le_div_iff₀ (Real.sqrt_pos.mpr ht0)]
    have hsq : 0 ≤ (Real.sqrt t - 1) ^ 2 := sq_nonneg _
    have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    nlinarith

/-- Binary lower bound `2^(n - 1) <= b_2(n)` via complement pairing. -/
lemma two_pow_pred_le_bp_two {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n - 1) ≤ bp 2 n := by
  let B := redExpBox (fun _ : Fin n => 2)
  let S := B.filter (fun α => expDeg α ≤ Dp 2 n)
  let comp : (Fin n → ℕ) → (Fin n → ℕ) := fun α i => 1 - α i
  have hcomp_mem : ∀ α ∈ B, comp α ∈ B := by
    intro α hα
    rw [mem_redExpBox] at hα ⊢
    intro i; have := hα i; dsimp only [comp]; omega
  have hcomp_deg : ∀ α ∈ B, expDeg α + expDeg (comp α) = n := by
    intro α hα
    unfold expDeg comp
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin n, α i + (1 - α i) = 1 := fun i => by
      have := mem_redExpBox.mp hα i; omega
    simp [h1]
  have hcover : B ⊆ S ∪ S.image comp := by
    intro α hα
    rw [Finset.mem_union]
    have hdeg := hcomp_deg α hα
    have hD : Dp 2 n = n / 2 := by unfold Dp; simp
    by_cases hle : expDeg α ≤ Dp 2 n
    · exact Or.inl (Finset.mem_filter.mpr ⟨hα, hle⟩)
    · right
      rw [Finset.mem_image]
      refine ⟨comp α, Finset.mem_filter.mpr ⟨hcomp_mem α hα, ?_⟩, ?_⟩
      · omega
      · ext i
        have := mem_redExpBox.mp hα i
        dsimp only [comp]
        omega
  have hcardB : B.card = 2 ^ n := by
    simp [B, card_redExpBox]
  have hle : 2 ^ n ≤ 2 * S.card := by
    calc
      2 ^ n = B.card := hcardB.symm
      _ ≤ (S ∪ S.image comp).card := Finset.card_le_card hcover
      _ ≤ S.card + (S.image comp).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * S.card := by ring
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [pow_succ']
  change 2 ^ (n - 1) ≤ S.card
  omega

/-- Elementary method-of-types inequality: `k^m * k! <= k^k * m!` for all `k, m : ℕ`. -/
lemma nat_pow_mul_factorial_le (k m : ℕ) :
    k ^ m * k.factorial ≤ k ^ k * m.factorial := by
  by_cases hkm : k ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    clear hkm
    rw [pow_add]
    have hfac : k.factorial * k ^ d ≤ (k + d).factorial := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, Nat.factorial_succ]
        have hstep : k.factorial * k ^ d * k ≤ (k + d).factorial * (k + d + 1) :=
          Nat.mul_le_mul ih (by omega)
        linarith
    calc
      k ^ k * k ^ d * k.factorial = k ^ k * (k.factorial * k ^ d) := by ring
      _ ≤ k ^ k * (k + d).factorial := Nat.mul_le_mul_left _ hfac
  · have hmk : m ≤ k := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    clear hkm hmk
    rw [pow_add]
    have hfac : (m + d).factorial ≤ m.factorial * (m + d) ^ d := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
        have hpow_mono : (m + d) ^ d ≤ (m + d + 1) ^ d :=
          Nat.pow_le_pow_left (by omega) d
        have h1 : (m + d).factorial ≤ m.factorial * (m + d + 1) ^ d :=
          ih.trans (Nat.mul_le_mul_left _ hpow_mono)
        have h2 : (m + d + 1) * (m + d).factorial ≤
            (m + d + 1) * (m.factorial * (m + d + 1) ^ d) := Nat.mul_le_mul_left _ h1
        linarith
    calc
      (m + d) ^ m * (m + d).factorial
          ≤ (m + d) ^ m * (m.factorial * (m + d) ^ d) := Nat.mul_le_mul_left _ hfac
      _ = (m + d) ^ m * (m + d) ^ d * m.factorial := by ring

/-- The set of sequences `f : Fin n -> Fin p` with exact digit-count vector `m : Fin p -> ℕ`. -/
def typeFiber (p n : ℕ) (m : Fin p → ℕ) : Finset (Fin n → Fin p) :=
  Finset.univ.filter (fun f : Fin n → Fin p =>
    ∀ j : Fin p, (Finset.univ.filter (fun i : Fin n => f i = j)).card = m j)

/-- Exact multinomial fiber count: `|typeFiber p n m| * prod_j (m_j)! = n!` whenever `sum m_j = n`. -/
lemma card_typeFiber_mul_prod_factorial (p n : ℕ) :
    ∀ m : Fin p → ℕ, (∑ j : Fin p, m j = n) →
      (typeFiber p n m).card * ∏ j : Fin p, (m j).factorial = n.factorial := by
  induction n with
  | zero =>
    intro m hm
    have hm0 : ∀ j, m j = 0 := fun j =>
      (Finset.sum_eq_zero_iff.mp hm) j (Finset.mem_univ j)
    have hfib : typeFiber p 0 m = {Fin.elim0} := by
      refine Finset.ext fun f => ?_
      simp only [typeFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · rintro rfl j; simp [hm0 j]
    rw [hfib, Finset.card_singleton, one_mul, Nat.factorial_zero]
    simp [hm0]
  | succ n ih =>
    intro m hm
    -- Partition `typeFiber p (n + 1) m` by the last coordinate `f (Fin.last n) = j0`.
    have hpart : (typeFiber p (n + 1) m).card =
        ∑ j0 : Fin p, ((typeFiber p (n + 1) m).filter (fun f => f (Fin.last n) = j0)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        refine Finset.ext fun f => ?_
        simp
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro f h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Finset.sum_mul]
    have hterm : ∀ j0 : Fin p,
        ((typeFiber p (n + 1) m).filter (fun f => f (Fin.last n) = j0)).card *
          ∏ j : Fin p, (m j).factorial = m j0 * n.factorial := by
      intro j0
      by_cases hj0 : m j0 = 0
      · have hempty : (typeFiber p (n + 1) m).filter (fun f => f (Fin.last n) = j0) = ∅ := by
          refine Finset.ext fun f => ?_
          simp only [Finset.mem_filter, typeFiber, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hcnt hlast
          have hmem : Fin.last n ∈ Finset.univ.filter (fun i : Fin (n + 1) => f i = j0) := by
            simp [hlast]
          have hpos : 0 < (Finset.univ.filter (fun i : Fin (n + 1) => f i = j0)).card :=
            Finset.card_pos.mpr ⟨Fin.last n, hmem⟩
          rw [hcnt j0, hj0] at hpos
          omega
        rw [hempty, Finset.card_empty, hj0, zero_mul, zero_mul]
      · let m' : Fin p → ℕ := Function.update m j0 (m j0 - 1)
        have hm'_sum : ∑ j : Fin p, m' j = n := by
          have h1 := Finset.add_sum_erase Finset.univ m (Finset.mem_univ j0)
          have h2 := Finset.add_sum_erase Finset.univ m' (Finset.mem_univ j0)
          have heq : ∑ j ∈ Finset.univ.erase j0, m' j = ∑ j ∈ Finset.univ.erase j0, m j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            exact Function.update_of_ne (Finset.mem_erase.mp hj).1 _ m
          have hval : m' j0 = m j0 - 1 := Function.update_self j0 _ m
          omega
        have hbij : ((typeFiber p (n + 1) m).filter (fun f => f (Fin.last n) = j0)).card =
            (typeFiber p n m').card := by
          let snocJ : (Fin n → Fin p) → (Fin (n + 1) → Fin p) := fun g => Fin.snoc g j0
          have hinj : Function.Injective snocJ := by
            intro g₁ g₂ h
            funext i
            have := congrFun h i.castSucc
            simpa [snocJ] using this
          have hcount_snoc : ∀ (g : Fin n → Fin p) (j : Fin p),
              (Finset.univ.filter (fun i : Fin (n + 1) => snocJ g i = j)).card =
                (Finset.univ.filter (fun i : Fin n => g i = j)).card + (if j0 = j then 1 else 0) := by
            intro g j
            have hcast : ∀ s : Finset (Fin n),
                (s.map (Fin.castSuccEmb)).card = s.card := fun s => Finset.card_map _
            by_cases hjj : j0 = j
            · subst hjj
              have heq : Finset.univ.filter (fun i : Fin (n + 1) => snocJ g i = j0) =
                  insert (Fin.last n)
                    ((Finset.univ.filter (fun i : Fin n => g i = j0)).map Fin.castSuccEmb) := by
                refine Finset.ext fun i => ?_
                refine Fin.lastCases ?_ ?_ i
                · simp [snocJ]
                · intro k
                  simp [snocJ, Fin.castSucc_ne_last]
              rw [heq, Finset.card_insert_of_notMem, hcast]
              · simp
              · simp [Fin.castSucc_ne_last]
            · have heq : Finset.univ.filter (fun i : Fin (n + 1) => snocJ g i = j) =
                  (Finset.univ.filter (fun i : Fin n => g i = j)).map Fin.castSuccEmb := by
                refine Finset.ext fun i => ?_
                refine Fin.lastCases ?_ ?_ i
                · simp [snocJ, hjj]
                · intro k
                  simp [snocJ]
              rw [heq, hcast, ite_eq_right hjj, add_zero]
          have hset : (typeFiber p (n + 1) m).filter (fun f => f (Fin.last n) = j0) =
              (typeFiber p n m').image snocJ := by
            refine Finset.ext fun f => ?_
            simp only [Finset.mem_filter, typeFiber, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨hcnt, hlast⟩
              let g : Fin n → Fin p := fun i => f i.castSucc
              have hf_eq : snocJ g = f := by
                ext i
                refine Fin.lastCases ?_ ?_ i
                · simp [snocJ, hlast]
                · intro k; simp [snocJ, g]
              refine ⟨g, ?_, hf_eq⟩
              intro j
              have hc := hcount_snoc g j
              rw [hf_eq, hcnt j] at hc
              dsimp only [m']
              by_cases hjj : j = j0
              · subst hjj; rw [Function.update_self]; simp only [↓reduceIte] at hc; omega
              · rw [Function.update_of_ne hjj]
                have hne : j0 ≠ j := Ne.symm hjj
                simp only [ite_eq_right hne, add_zero] at hc
                omega
            · rintro ⟨g, hg, rfl⟩
              refine ⟨?_, by simp [snocJ]⟩
              intro j
              rw [hcount_snoc g j, hg j]
              dsimp only [m']
              by_cases hjj : j = j0
              · subst hjj; rw [Function.update_self]; simp only [↓reduceIte]; omega
              · rw [Function.update_of_ne hjj]
                have hne : j0 ≠ j := Ne.symm hjj
                simp only [ite_eq_right hne, add_zero]
          rw [hset, Finset.card_image_of_injective _ hinj]
        have hfac_eq : ∏ j : Fin p, (m j).factorial =
            m j0 * ∏ j : Fin p, (m' j).factorial := by
          rw [← Finset.mul_prod_erase Finset.univ (fun j => (m j).factorial) (Finset.mem_univ j0),
            ← Finset.mul_prod_erase Finset.univ (fun j => (m' j).factorial) (Finset.mem_univ j0)]
          have hprod_eq : ∏ j ∈ Finset.univ.erase j0, (m' j).factorial =
              ∏ j ∈ Finset.univ.erase j0, (m j).factorial := by
            refine Finset.prod_congr rfl fun j hj => ?_
            dsimp only [m']
            rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
          rw [hprod_eq]
          have hm'_j0 : m' j0 = m j0 - 1 := Function.update_self j0 _ m
          rw [hm'_j0]
          have hfac_j0 : (m j0).factorial = m j0 * (m j0 - 1).factorial := by
            obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hj0
            rw [ht, Nat.factorial_succ]
            simp
          rw [hfac_j0, mul_assoc]
        rw [hbij, hfac_eq]
        calc
          (typeFiber p n m').card * (m j0 * ∏ j : Fin p, (m' j).factorial)
              = m j0 * ((typeFiber p n m').card * ∏ j : Fin p, (m' j).factorial) := by ring
          _ = m j0 * n.factorial := by rw [ih m' hm'_sum]
    rw [Finset.sum_congr rfl fun j0 _ => hterm j0, ← Finset.sum_mul, hm, Nat.factorial_succ]

/-- For `p >= 3`, `gammaObj p p` attains its minimum at an interior point `tau in (0, 1)` where
the tilted digit distribution `pi_j = tau^j / N_p(tau)` has mean `(p - 1) / p`. -/
lemma exists_tilted_minimizer {p : ℕ} (hp : 3 ≤ p) :
    ∃ τ ∈ Set.Ioo (0 : ℝ) 1,
      gammaObj p p τ = Gamma p p ∧
      ∑ j : Fin p, (j.1 : ℝ) * (τ ^ j.1 / NPoly p τ) = ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  -- Step 1: Restrict infimum to `[eps, 1]` where `eps = (1 / (p + 1))^2`.
  let eps : ℝ := (1 / ((p : ℝ) + 1)) ^ 2
  have heps_pos : 0 < eps := by positivity
  have heps_lt1 : eps < 1 := by
    have hp1 : (1 : ℝ) < (p : ℝ) + 1 := by linarith
    have h1 : 1 / ((p : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr hp1
    have h0 : 0 < 1 / ((p : ℝ) + 1) := by positivity
    nlinarith
  have hsmall : ∀ t ∈ Set.Ioc (0 : ℝ) eps, gammaObj p p 1 ≤ gammaObj p p t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht_le_eps : t ≤ eps := ht.2
    have ht1 : t ≤ 1 := ht_le_eps.trans heps_lt1.le
    have hN1 : (1 : ℝ) ≤ NPoly p t := by
      unfold NPoly
      calc
        (1 : ℝ) = t ^ 0 := by simp
        _ ≤ ∑ j ∈ Finset.range p, t ^ j :=
          Finset.single_le_sum (f := fun j => t ^ j) (fun j _ => pow_nonneg ht0.le j)
            (Finset.mem_range.mpr (by omega))
    have hexp_ge : (1 / 2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hp_pos]
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      rw [hp1]
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have hden_le : t ^ (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ≤ 1 / ((p : ℝ) + 1) := by
      calc
        t ^ (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ≤ t ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hexp_ge
        _ ≤ eps ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow ht0.le ht_le_eps (by norm_num)
        _ = 1 / ((p : ℝ) + 1) := by
          dsimp only [eps]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
          norm_num
    have hobj1 : gammaObj p p 1 = (p : ℝ) := by
      unfold gammaObj NPoly
      simp
    rw [hobj1]
    unfold gammaObj
    rw [le_div_iff₀ (Real.rpow_pos_of_pos ht0 _)]
    calc
      (p : ℝ) * t ^ (((p - 1 : ℕ) : ℝ) / (p : ℝ))
          ≤ (p : ℝ) * (1 / ((p : ℝ) + 1)) := mul_le_mul_of_nonneg_left hden_le hp_pos.le
      _ ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        linarith
      _ ≤ NPoly p t := hN1
  -- Step 2: Continuity of `gammaObj p p` on `[eps, 1]` and attainment of minimum `tau`.
  have hcont : ContinuousOn (gammaObj p p) (Set.Icc eps 1) := by
    unfold gammaObj NPoly
    refine ContinuousOn.div ?_ ?_ ?_
    · fun_prop
    · exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (heps_pos.trans_le ht.1).ne')
    · intro t ht
      exact (Real.rpow_pos_of_pos (heps_pos.trans_le ht.1) _).ne'
  rcases isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr heps_lt1.le) hcont with
    ⟨τ, hτ_Icc, hτ_min⟩
  have hτ_min_Ioc : ∀ t ∈ Set.Ioc (0 : ℝ) 1, gammaObj p p τ ≤ gammaObj p p t := by
    intro t ht
    by_cases hteps : t ≤ eps
    · exact (hτ_min ⟨heps_lt1.le, le_rfl⟩).trans (hsmall t ⟨ht.1, hteps⟩)
    · exact hτ_min ⟨le_of_not_ge hteps, ht.2⟩
  have hτ_eq_Gamma : gammaObj p p τ = Gamma p p := by
    apply le_antisymm
    · exact le_Gamma_of_forall hτ_min_Ioc
    · exact Gamma_le_gammaObj (by omega) ⟨heps_pos.trans_le hτ_Icc.1, hτ_Icc.2⟩
  -- Step 3: Derivative formula for `gammaObj p p` on `(0, infinity)`.
  let α : ℝ := ((p - 1 : ℕ) : ℝ) / (p : ℝ)
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt (gammaObj p p)
        (((∑ j ∈ Finset.range p, (j : ℝ) * x ^ (j - 1)) * x ^ α -
          NPoly p x * (α * x ^ (α - 1))) / (x ^ α) ^ 2) x := by
    intro x hx
    have hN : HasDerivAt (NPoly p) (∑ j ∈ Finset.range p, (j : ℝ) * x ^ (j - 1)) x := by
      unfold NPoly
      have hterm : ∀ j ∈ Finset.range p,
          HasDerivAt (fun t : ℝ => t ^ j) ((j : ℝ) * x ^ (j - 1)) x := by
        intro j _
        simpa using hasDerivAt_pow j x
      exact HasDerivAt.fun_sum hterm
    have hD : HasDerivAt (fun t : ℝ => t ^ α) (α * x ^ (α - 1)) x := by
      simpa using (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
    exact hN.div hD (Real.rpow_pos_of_pos hx α).ne'
  -- Step 4: Show `tau < 1` because `(gammaObj p p)'(1) > 0` for `p >= 3`.
  have hτ_lt1 : τ < 1 := by
    rcases lt_or_eq_of_le hτ_Icc.2 with hlt | heq
    · exact hlt
    · exfalso
      have hd1 := hderiv 1 zero_lt_one
      have hsum_j : ∑ j ∈ Finset.range p, (j : ℝ) * (1 : ℝ) ^ (j - 1) =
          (p : ℝ) * ((p - 1 : ℕ) : ℝ) / 2 := by
        simp only [one_pow, mul_one]
        have hnat : 2 * ∑ j ∈ Finset.range p, j = p * (p - 1) := by
          have := Finset.sum_range_id_mul_two p
          linarith
        have hreal : (2 : ℝ) * ∑ j ∈ Finset.range p, (j : ℝ) = (p : ℝ) * ((p - 1 : ℕ) : ℝ) := by
          have := congrArg (fun k : ℕ => (k : ℝ)) hnat
          simpa [Nat.cast_sum] using this
        linarith
      have hN1 : NPoly p 1 = (p : ℝ) := by unfold NPoly; simp
      have hval_pos :
          0 < (((∑ j ∈ Finset.range p, (j : ℝ) * (1 : ℝ) ^ (j - 1)) * (1 : ℝ) ^ α -
            NPoly p 1 * (α * (1 : ℝ) ^ (α - 1))) / ((1 : ℝ) ^ α) ^ 2) := by
        rw [hsum_j, hN1, Real.one_rpow, Real.one_rpow]
        dsimp only [α]
        have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        rw [hp1]
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        field_simp
        nlinarith
      -- Positive derivative at `1` implies `gammaObj p p t < gammaObj p p 1` for `t < 1` near `1`.
      have hslope := hd1.tendsto_slope_zero_left
      have hev := (hslope.eventually (Ioi_mem_nhds hval_pos))
      rw [eventually_nhdsWithin_iff] at hev
      rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ_pos, hδ⟩
      let h := min (δ / 2) (1 / 2)
      have hh_pos : 0 < h := lt_min (by linarith) (by norm_num)
      have hneg_mem : -h ∈ Set.Iio (0 : ℝ) := by simp [hh_pos]
      have hdist : dist (-h) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hh_pos]
        have : h ≤ δ / 2 := min_le_left _ _
        linarith
      have hpos_slope := hδ hdist hneg_mem
      have ht_in : 1 + (-h) ∈ Set.Ioc (0 : ℝ) 1 := by
        have : h ≤ 1 / 2 := min_le_right _ _
        constructor <;> linarith
      have hmin_le : gammaObj p p 1 ≤ gammaObj p p (1 + (-h)) := by
        simpa [heq] using hτ_min_Ioc (1 + (-h)) ht_in
      simp only [smul_eq_mul] at hpos_slope
      have hinv_neg : (-h)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
      have hdiff_neg : gammaObj p p (1 + (-h)) - gammaObj p p 1 < 0 := by
        nlinarith
      linarith
  -- Step 5: `tau` is a local minimum on `(0, 1)`, so derivative vanishes at `tau`.
  have hτ_pos : 0 < τ := heps_pos.trans_le hτ_Icc.1
  have hloc : IsLocalMin (gammaObj p p) τ := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 τ := Ioo_mem_nhds hτ_pos hτ_lt1
    exact Filter.eventually_of_mem hmem fun t ht => hτ_min_Ioc t ⟨ht.1, ht.2.le⟩
  have hd0 := hloc.hasDerivAt_eq_zero (hderiv τ hτ_pos)
  have hden_ne : ((τ ^ α) ^ 2) ≠ 0 := pow_ne_zero 2 (Real.rpow_pos_of_pos hτ_pos α).ne'
  have hnum0 : (∑ j ∈ Finset.range p, (j : ℝ) * τ ^ (j - 1)) * τ ^ α -
      NPoly p τ * (α * τ ^ (α - 1)) = 0 := (div_eq_zero_iff.mp hd0).resolve_right hden_ne
  refine ⟨τ, ⟨hτ_pos, hτ_lt1⟩, hτ_eq_Gamma, ?_⟩
  have hNpos : 0 < NPoly p τ := NPoly_pos (by omega) hτ_pos.le
  have hsum_mul : ∑ j : Fin p, (j.1 : ℝ) * τ ^ j.1 =
      τ * ∑ j ∈ Finset.range p, (j : ℝ) * τ ^ (j - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (j : ℝ) * τ ^ j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases j with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ']
      ring
  have hpow_rel : τ ^ α = τ * τ ^ (α - 1) := by
    rw [Real.rpow_sub hτ_pos, Real.rpow_one, mul_div_cancel₀ _ hτ_pos.ne']
  have hα_eq : τ * ∑ j ∈ Finset.range p, (j : ℝ) * τ ^ (j - 1) = NPoly p τ * α := by
    have hτa1_pos : 0 < τ ^ (α - 1) := Real.rpow_pos_of_pos hτ_pos _
    rw [hpow_rel] at hnum0
    nlinarith
  calc
    ∑ j : Fin p, (j.1 : ℝ) * (τ ^ j.1 / NPoly p τ)
        = (∑ j : Fin p, (j.1 : ℝ) * τ ^ j.1) / NPoly p τ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    _ = (τ * ∑ j ∈ Finset.range p, (j : ℝ) * τ ^ (j - 1)) / NPoly p τ := by rw [hsum_mul]
    _ = (NPoly p τ * α) / NPoly p τ := by rw [hα_eq]
    _ = α := mul_div_cancel_left₀ α hNpos.ne'

/-- Helper limit: `(n + 1 : ℝ) ^ (-(p : ℝ) / n) -> 1` as `n -> infty`. -/
lemma tendsto_add_one_rpow_neg_div (p : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-(p : ℝ) / (n : ℝ))) atTop (nhds 1) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have hshift : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h1 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (nhds 0) :=
    hlog.comp hshift
  have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hadd : Tendsto (fun n : ℕ => (1 : ℝ) + (n : ℝ)⁻¹) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hexp_arg : Tendsto (fun n : ℕ => (-(p : ℝ)) * (Real.log ((n : ℝ) + 1) / (n : ℝ))) atTop (nhds 0) := by
    have hprod := (tendsto_const_nhds (x := -(p : ℝ))).mul (h1.mul hratio)
    simp only [mul_zero, zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(p : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ)))) atTop (nhds 1) := by
    have hcomp := (Real.continuous_exp.tendsto 0).comp hexp_arg
    rw [Real.exp_zero] at hcomp
    exact hcomp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.rpow_def_of_pos hpos]
  congr 1
  ring

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (h : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

private lemma tendsto_finset_prod_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (h : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x => ∏ i ∈ s, f i x) l (nhds (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa [Finset.prod_insert hi] using h1.mul h2

private lemma finset_prod_rpow_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self i s))
        (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- **Theorem 1 (exact exponential base limit)**:
For every `p >= 2`, `lim_{n -> infty} (b_p(n) : R)^(1/n) = Gamma_{p, p}`. -/
theorem tendsto_bp_rpow_inv {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (fun n : ℕ => (bp p n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (nhds (Gamma p p)) := by
  by_cases hp2 : p = 2
  · -- Case `p = 2`: `2 * 2^(-1/n) <= b_2(n)^(1/n) <= 2 = Gamma 2 2`
    subst hp2
    rw [Gamma_two_two]
    have hlower : Tendsto (fun n : ℕ => (2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ)⁻¹)) atTop (nhds 2) := by
      have hinv : Tendsto (fun n : ℕ => -((n : ℝ)⁻¹)) atTop (nhds 0) := by
        simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).neg
      have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ)⁻¹)) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.rpow hinv (Or.inl (by norm_num : (2 : ℝ) ≠ 0))
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hpow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hbp : ((2 ^ (n - 1) : ℕ) : ℝ) ≤ (bp 2 n : ℝ) := by
        exact_mod_cast two_pow_pred_le_bp_two hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlhs : (2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ)⁻¹) = ((2 ^ (n - 1) : ℕ) : ℝ) ^ ((n : ℝ)⁻¹) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (n - 1),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub hn, Nat.cast_one]
        rw [hsub, sub_mul, mul_inv_cancel₀ hn_pos.ne', one_mul,
          Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
      rw [hlhs]
      exact Real.rpow_le_rpow (by positivity) hbp (inv_nonneg.mpr hn_pos.le)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hbp := bp_le_Gamma_pow (p := 2) (by omega) hn
      rw [Gamma_two_two] at hbp
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      calc
        (bp 2 n : ℝ) ^ ((n : ℝ)⁻¹) ≤ ((2 : ℝ) ^ n) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hbp (inv_nonneg.mpr hn_pos.le)
        _ = 2 := by
          rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
  · -- Case `p >= 3`: Method of types at the unique interior minimizer `tau in (0, 1)`.
    have hp3 : 3 ≤ p := by omega
    rcases exists_tilted_minimizer hp3 with ⟨τ, hτ_Ioo, hτ_Gamma, hτ_mean⟩
    have hτ_pos : 0 < τ := hτ_Ioo.1
    have hNpos : 0 < NPoly p τ := NPoly_pos (by omega) hτ_pos.le
    let π : Fin p → ℝ := fun j => τ ^ j.1 / NPoly p τ
    have hπ_pos : ∀ j : Fin p, 0 < π j := fun j => div_pos (pow_pos hτ_pos j.1) hNpos
    have hπ_sum : ∑ j : Fin p, π j = 1 := by
      dsimp only [π]
      rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun j => τ ^ j)]
      exact div_self hNpos.ne'
    -- Entropy identity: `(prod_j pi_j^(pi_j))⁻¹ = Gamma p p`
    have hprod_π : (∏ j : Fin p, (π j) ^ (π j))⁻¹ = Gamma p p := by
      rw [← hτ_Gamma]
      have hlog_eq : Real.log (∏ j : Fin p, (π j) ^ (π j)) = -Real.log (gammaObj p p τ) := by
        rw [Real.log_prod (fun j _ => (Real.rpow_pos_of_pos (hπ_pos j) _).ne')]
        have hterm : ∀ j : Fin p,
            Real.log ((π j) ^ (π j)) =
              (j.1 : ℝ) * π j * Real.log τ - π j * Real.log (NPoly p τ) := by
          intro j
          rw [Real.log_rpow (hπ_pos j)]
          dsimp only [π]
          rw [Real.log_div (pow_pos hτ_pos j.1).ne' hNpos.ne', Real.log_pow]
          ring
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hπ_sum, one_mul]
        have hmean : ∑ j : Fin p, (j.1 : ℝ) * π j = ((p - 1 : ℕ) : ℝ) / (p : ℝ) := hτ_mean
        rw [hmean]
        unfold gammaObj
        rw [Real.log_div hNpos.ne' (Real.rpow_pos_of_pos hτ_pos _).ne',
          Real.log_rpow hτ_pos]
        ring
      have hprod_pos : 0 < ∏ j : Fin p, (π j) ^ (π j) :=
        Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hπ_pos j) _
      have hobj_pos : 0 < gammaObj p p τ := gammaObj_pos (by omega) hτ_pos
      have hlog_inv : Real.log (∏ j : Fin p, (π j) ^ (π j))⁻¹ = Real.log (gammaObj p p τ) := by
        rw [Real.log_inv, hlog_eq, neg_neg]
      exact Real.log_injOn_pos (inv_pos.mpr hprod_pos) hobj_pos hlog_inv
    -- Define integer digit counts `k n j` approximating `n * π j` with degree `<= D_p(n)`
    let nonZero : Finset (Fin p) := Finset.univ.filter (fun j : Fin p => j.1 ≠ 0)
    let jZero : Fin p := ⟨0, by omega⟩
    let k : ℕ → Fin p → ℕ := fun n j =>
      if j.1 = 0 then n - ∑ j' ∈ nonZero, Nat.floor ((n : ℝ) * π j')
      else Nat.floor ((n : ℝ) * π j)
    have hk_sum_nz : ∀ n : ℕ, (∑ j' ∈ nonZero, Nat.floor ((n : ℝ) * π j')) ≤ n := by
      intro n
      have hreal : (∑ j' ∈ nonZero, (Nat.floor ((n : ℝ) * π j') : ℝ)) ≤ (n : ℝ) := by
        calc
          ∑ j' ∈ nonZero, (Nat.floor ((n : ℝ) * π j') : ℝ)
              ≤ ∑ j' ∈ nonZero, (n : ℝ) * π j' :=
            Finset.sum_le_sum fun j' _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hπ_pos j').le)
          _ ≤ ∑ j' : Fin p, (n : ℝ) * π j' :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun j' _ _ => mul_nonneg (Nat.cast_nonneg n) (hπ_pos j').le)
          _ = (n : ℝ) * ∑ j' : Fin p, π j' := (Finset.mul_sum _ _ _).symm
          _ = (n : ℝ) := by rw [hπ_sum, mul_one]
      exact_mod_cast hreal
    have hk_sum : ∀ n : ℕ, ∑ j : Fin p, k n j = n := by
      intro n
      rw [← Finset.add_sum_erase Finset.univ (k n) (Finset.mem_univ jZero)]
      have herase : Finset.univ.erase jZero = nonZero := by
        refine Finset.ext fun j => ?_
        simp [nonZero, jZero, Fin.ext_iff]
      rw [herase]
      have hcongr : ∑ j ∈ nonZero, k n j = ∑ j ∈ nonZero, Nat.floor ((n : ℝ) * π j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj0 : j.1 ≠ 0 := (Finset.mem_filter.mp hj).2
        simp [k, hj0]
      rw [hcongr]
      have hk0 : k n jZero = n - ∑ j' ∈ nonZero, Nat.floor ((n : ℝ) * π j') := by simp [k, jZero]
      rw [hk0]
      exact Nat.sub_add_cancel (hk_sum_nz n)
    have hk_deg : ∀ n : ℕ, ∑ j : Fin p, j.1 * k n j ≤ Dp p n := by
      intro n
      have hreal : (∑ j : Fin p, (j.1 : ℝ) * (k n j : ℝ)) ≤
          (n : ℝ) * (((p - 1 : ℕ) : ℝ) / (p : ℝ)) := by
        calc
          ∑ j : Fin p, (j.1 : ℝ) * (k n j : ℝ)
              ≤ ∑ j : Fin p, (j.1 : ℝ) * ((n : ℝ) * π j) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hj0 : j.1 = 0
            · simp [hj0]
            · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              simp only [k, ite_eq_right hj0]
              exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hπ_pos j).le)
          _ = (n : ℝ) * ∑ j : Fin p, (j.1 : ℝ) * π j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          _ = (n : ℝ) * (((p - 1 : ℕ) : ℝ) / (p : ℝ)) := by rw [hτ_mean]
      have hnat : (∑ j : Fin p, j.1 * k n j) * p ≤ n * (p - 1) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        have h1 : (∑ j : Fin p, (j.1 : ℝ) * (k n j : ℝ)) * (p : ℝ) ≤
            (n : ℝ) * ((p - 1 : ℕ) : ℝ) := by
          rw [← mul_div_assoc, le_div_iff₀ hp_pos] at hreal
          exact hreal
        exact_mod_cast h1
      unfold Dp
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hnat
    -- Every `f in typeFiber p n (k n)` gives a reduced monomial of degree `<= D_p(n)`.
    have hfiber_le_bp : ∀ n : ℕ, (typeFiber p n (k n)).card ≤ bp p n := by
      intro n
      let emb : (Fin n → Fin p) → (Fin n → ℕ) := fun f i => (f i).1
      have hemb_inj : Function.Injective emb := by
        intro f₁ f₂ h
        ext i
        exact congrFun h i
      rw [← Finset.card_image_of_injective (typeFiber p n (k n)) hemb_inj]
      refine Finset.card_le_card fun α hα => ?_
      rcases Finset.mem_image.mp hα with ⟨f, hf, rfl⟩
      have hfcnt := (Finset.mem_filter.mp hf).2
      rw [Finset.mem_filter, mem_redExpBox]
      refine ⟨fun i => (f i).isLt, ?_⟩
      have hdeg_eq : expDeg (emb f) = ∑ j : Fin p, j.1 * k n j := by
        unfold expDeg emb
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := f)
          (f := fun i => (f i).1) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hconst : ∑ i ∈ Finset.univ.filter (fun i : Fin n => f i = j), (f i).1 =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin n => f i = j), j.1 :=
          Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        rw [hconst, Finset.sum_const, smul_eq_mul, hfcnt j, mul_comm]
      rw [hdeg_eq]
      exact hk_deg n
    -- Lower bound `(bp p n : R)^(1/n) >= (n + 1)^(-p/n) * (prod_j (k n j / n)^(k n j / n))⁻¹`
    let lb : ℕ → ℝ := fun n =>
      ((n : ℝ) + 1) ^ (-(p : ℝ) / (n : ℝ)) *
        (∏ j : Fin p, ((k n j : ℝ) / (n : ℝ)) ^ ((k n j : ℝ) / (n : ℝ)))⁻¹
    -- Convergence of `k n j / n -> π j` for every `j : Fin p`
    have hk_tendsto : ∀ j : Fin p, Tendsto (fun n : ℕ => (k n j : ℝ) / (n : ℝ)) atTop (nhds (π j)) := by
      have hnz_lim : ∀ j : Fin p, j.1 ≠ 0 →
          Tendsto (fun n : ℕ => (Nat.floor ((n : ℝ) * π j) : ℝ) / (n : ℝ)) atTop (nhds (π j)) := by
        intro j _
        have hlow : Tendsto (fun n : ℕ => π j - (n : ℝ)⁻¹) atTop (nhds (π j)) := by
          simpa using (tendsto_const_nhds (x := π j)).sub
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hfl : (n : ℝ) * π j - 1 < (Nat.floor ((n : ℝ) * π j) : ℝ) :=
            Nat.sub_one_lt_floor _
          rw [le_div_iff₀ hn_pos]
          have : (π j - (n : ℝ)⁻¹) * (n : ℝ) = (n : ℝ) * π j - 1 := by
            field_simp
          linarith
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          rw [div_le_iff₀ hn_pos]
          have hfl : (Nat.floor ((n : ℝ) * π j) : ℝ) ≤ (n : ℝ) * π j :=
            Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hπ_pos j).le)
          linarith
      intro j
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = jZero := Fin.ext hj0
        subst hj_eq
        have hsum_lim : Tendsto (fun n : ℕ => ∑ j' ∈ nonZero, (Nat.floor ((n : ℝ) * π j') : ℝ) / (n : ℝ))
            atTop (nhds (∑ j' ∈ nonZero, π j')) :=
          tendsto_finset_sum_real nonZero _ _ fun j' hj' => hnz_lim j' (Finset.mem_filter.mp hj').2
        have hsub_lim : Tendsto (fun n : ℕ => (1 : ℝ) - ∑ j' ∈ nonZero, (Nat.floor ((n : ℝ) * π j') : ℝ) / (n : ℝ))
            atTop (nhds (1 - ∑ j' ∈ nonZero, π j')) :=
          tendsto_const_nhds.sub hsum_lim
        have hπ0_eq : 1 - ∑ j' ∈ nonZero, π j' = π jZero := by
          have herase : Finset.univ.erase jZero = nonZero := by
            refine Finset.ext fun x => ?_
            simp [nonZero, jZero, Fin.ext_iff]
          have hsplit := Finset.add_sum_erase Finset.univ π (Finset.mem_univ jZero)
          rw [herase, hπ_sum] at hsplit
          linarith
        rw [hπ0_eq] at hsub_lim
        refine hsub_lim.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        simp only [k, jZero, ↓reduceIte]
        rw [Nat.cast_sub (hk_sum_nz n), Nat.cast_sum, sub_div, div_self hn0, Finset.sum_div]
      · refine (hnz_lim j hj0).congr fun n => ?_
        simp [k, hj0]
    -- Convergence of `lb n -> Gamma p p`
    have hlb_tendsto : Tendsto lb atTop (nhds (Gamma p p)) := by
      have hterm_lim : ∀ j : Fin p,
          Tendsto (fun n : ℕ => ((k n j : ℝ) / (n : ℝ)) ^ ((k n j : ℝ) / (n : ℝ)))
            atTop (nhds ((π j) ^ (π j))) := fun j =>
        (hk_tendsto j).rpow (hk_tendsto j) (Or.inl (hπ_pos j).ne')
      have hprod_lim : Tendsto
          (fun n : ℕ => ∏ j : Fin p, ((k n j : ℝ) / (n : ℝ)) ^ ((k n j : ℝ) / (n : ℝ)))
          atTop (nhds (∏ j : Fin p, (π j) ^ (π j))) :=
        tendsto_finset_prod_real Finset.univ _ _ fun j _ => hterm_lim j
      have hprod_ne : (∏ j : Fin p, (π j) ^ (π j)) ≠ 0 :=
        (Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hπ_pos j) _).ne'
      have hinv_lim := hprod_lim.inv₀ hprod_ne
      rw [hprod_π] at hinv_lim
      simpa using (tendsto_add_one_rpow_neg_div p).mul hinv_lim
    -- Squeeze `lb n <= (bp p n : R)^(1/n) <= Gamma p p` for `n >= 1`
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tendsto tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      -- Multinomial expansion `1 = (sum_j k_j / n)^n = sum_{types m} |fiber m| * prod_j (k_j / n)^{m_j}`
      let compSet : Finset (Fin p → ℕ) :=
        (Fintype.piFinset (fun _ : Fin p => Finset.range (n + 1))).filter (fun m => ∑ j, m j = n)
      have hcomp_card : compSet.card ≤ (n + 1) ^ p := by
        calc
          compSet.card ≤ (Fintype.piFinset (fun _ : Fin p => Finset.range (n + 1))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          _ = (n + 1) ^ p := by simp
      let q : Fin p → ℝ := fun j => (k n j : ℝ) / (n : ℝ)
      have hq_sum : ∑ j : Fin p, q j = 1 := by
        dsimp only [q]
        rw [← Finset.sum_div, ← Nat.cast_sum, hk_sum n, div_self hn_pos.ne']
      -- Compare each type `m` against `k n` using `nat_pow_mul_factorial_le`
      have htype_max : ∀ m ∈ compSet,
          ((typeFiber p n m).card : ℝ) * ∏ j : Fin p, (q j) ^ (m j) ≤
            ((typeFiber p n (k n)).card : ℝ) * ∏ j : Fin p, (q j) ^ (k n j) := by
        intro m hm
        have hm_sum : ∑ j : Fin p, m j = n := (Finset.mem_filter.mp hm).2
        have hfm : ((typeFiber p n m).card : ℝ) * ∏ j : Fin p, ((m j).factorial : ℝ) =
            (n.factorial : ℝ) := by
          exact_mod_cast card_typeFiber_mul_prod_factorial p n m hm_sum
        have hfk : ((typeFiber p n (k n)).card : ℝ) * ∏ j : Fin p, ((k n j).factorial : ℝ) =
            (n.factorial : ℝ) := by
          exact_mod_cast card_typeFiber_mul_prod_factorial p n (k n) (hk_sum n)
        have hprod_fac_m_pos : (0 : ℝ) < ∏ j : Fin p, ((m j).factorial : ℝ) :=
          Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hprod_fac_k_pos : (0 : ℝ) < ∏ j : Fin p, ((k n j).factorial : ℝ) :=
          Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hpow_q : ∀ v : Fin p → ℕ, (∑ j : Fin p, v j = n) →
            ∏ j : Fin p, (q j) ^ (v j) = (∏ j : Fin p, (k n j : ℝ) ^ (v j)) / (n : ℝ) ^ n := by
          intro v hv
          dsimp only [q]
          simp_rw [div_pow]
          rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hv]
        rw [hpow_q m hm_sum, hpow_q (k n) (hk_sum n)]
        have hcore_nat : (∏ j : Fin p, (k n j) ^ (m j)) * (∏ j : Fin p, (k n j).factorial) ≤
            (∏ j : Fin p, (k n j) ^ (k n j)) * (∏ j : Fin p, (m j).factorial) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          exact Finset.prod_le_prod fun j _ => nat_pow_mul_factorial_le (k n j) (m j)
        have hcore : (∏ j : Fin p, (k n j : ℝ) ^ (m j)) * (∏ j : Fin p, ((k n j).factorial : ℝ)) ≤
            (∏ j : Fin p, (k n j : ℝ) ^ (k n j)) * (∏ j : Fin p, ((m j).factorial : ℝ)) := by
          exact_mod_cast hcore_nat
        have h1 : ((typeFiber p n m).card : ℝ) =
            (n.factorial : ℝ) / ∏ j : Fin p, ((m j).factorial : ℝ) :=
          eq_div_of_mul_eq hprod_fac_m_pos.ne' hfm
        have h2 : ((typeFiber p n (k n)).card : ℝ) =
            (n.factorial : ℝ) / ∏ j : Fin p, ((k n j).factorial : ℝ) :=
          eq_div_of_mul_eq hprod_fac_k_pos.ne' hfk
        rw [h1, h2]
        have hnn_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hn_pos n
        have hnfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
        rw [div_mul_div_comm, div_mul_div_comm,
          div_le_div_iff₀ (mul_pos hprod_fac_m_pos hnn_pos) (mul_pos hprod_fac_k_pos hnn_pos)]
        nlinarith [mul_pos hnfac_pos hnn_pos]
      -- Sum over all types `m ∈ compSet` equals `(sum q)^n = 1`
      have htotal_eq : ∑ m ∈ compSet, ((typeFiber p n m).card : ℝ) * ∏ j : Fin p, (q j) ^ (m j) = 1 := by
        have hexp1 : (1 : ℝ) = ∑ f : Fin n → Fin p, ∏ i : Fin n, q (f i) := by
          calc
            (1 : ℝ) = (∑ j : Fin p, q j) ^ n := by rw [hq_sum, one_pow]
            _ = ∏ _i : Fin n, ∑ j : Fin p, q j := by simp
            _ = ∑ f : Fin n → Fin p, ∏ i : Fin n, q (f i) := Fintype.prod_sum (fun _ j => q j)
        rw [hexp1]
        symm
        let typeOf : (Fin n → Fin p) → (Fin p → ℕ) :=
          fun f j => (Finset.univ.filter (fun i : Fin n => f i = j)).card
        have hmaps : ∀ f ∈ (Finset.univ : Finset (Fin n → Fin p)), typeOf f ∈ compSet := by
          intro f _
          rw [Finset.mem_filter, Fintype.mem_piFinset]
          have hsum_f : ∑ j : Fin p, typeOf f j = n := by
            unfold typeOf
            rw [← Finset.card_biUnion]
            · convert Finset.card_fin n
              ext i; simp
            · intro j₁ _ j₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro i h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          refine ⟨fun j => Finset.mem_range.mpr ?_, hsum_f⟩
          have hle : typeOf f j ≤ ∑ j' : Fin p, typeOf f j' :=
            Finset.single_le_sum (f := typeOf f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hfib_eq : Finset.univ.filter (fun f : Fin n → Fin p => typeOf f = m) = typeFiber p n m := by
          refine Finset.ext fun f => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, typeFiber, funext_iff, typeOf]
        rw [hfib_eq]
        have hconst : ∀ f ∈ typeFiber p n m, ∏ i : Fin n, q (f i) = ∏ j : Fin p, (q j) ^ (m j) := by
          intro f hf
          have hfcnt := (Finset.mem_filter.mp hf).2
          rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := f)
            (f := fun i => q (f i)) (fun _ _ => Finset.mem_univ _)]
          refine Finset.prod_congr rfl fun j _ => ?_
          have hc : ∏ i ∈ Finset.univ.filter (fun i : Fin n => f i = j), q (f i) =
              ∏ _i ∈ Finset.univ.filter (fun i : Fin n => f i = j), q j :=
            Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
          rw [hc, Finset.prod_const, hfcnt j]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have h1_le : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ p * ((bp p n : ℝ) * ∏ j : Fin p, (q j) ^ (k n j)) := by
        calc
          (1 : ℝ) = ∑ m ∈ compSet, ((typeFiber p n m).card : ℝ) * ∏ j : Fin p, (q j) ^ (m j) :=
            htotal_eq.symm
          _ ≤ ∑ _m ∈ compSet, ((typeFiber p n (k n)).card : ℝ) * ∏ j : Fin p, (q j) ^ (k n j) :=
            Finset.sum_le_sum htype_max
          _ = (compSet.card : ℝ) * (((typeFiber p n (k n)).card : ℝ) * ∏ j : Fin p, (q j) ^ (k n j)) := by
            simp
          _ ≤ ((n : ℝ) + 1) ^ p * ((bp p n : ℝ) * ∏ j : Fin p, (q j) ^ (k n j)) := by
            have hcc : (compSet.card : ℝ) ≤ ((n : ℝ) + 1) ^ p := by exact_mod_cast hcomp_card
            have hfb : ((typeFiber p n (k n)).card : ℝ) ≤ (bp p n : ℝ) := by
              exact_mod_cast hfiber_le_bp n
            have hq_nn : (0 : ℝ) ≤ ∏ j : Fin p, (q j) ^ (k n j) :=
              Finset.prod_nonneg fun j _ => pow_nonneg (by positivity) _
            exact mul_le_mul hcc (mul_le_mul_of_nonneg_right hfb hq_nn)
              (mul_nonneg (Nat.cast_nonneg _) hq_nn) (by positivity)
      -- Take `n`-th root of `h1_le`
      have hq_prod_pos : (0 : ℝ) < ∏ j : Fin p, (q j) ^ (k n j) := by
        by_contra hle
        push Not at hle
        have h0 : ∏ j : Fin p, (q j) ^ (k n j) = 0 :=
          le_antisymm hle (Finset.prod_nonneg fun j _ => pow_nonneg (by positivity) _)
        rw [h0, mul_zero, mul_zero] at h1_le
        linarith
      have hbp_ge : (((n : ℝ) + 1) ^ p * ∏ j : Fin p, (q j) ^ (k n j))⁻¹ ≤ (bp p n : ℝ) := by
        have hden_pos : 0 < ((n : ℝ) + 1) ^ p * ∏ j : Fin p, (q j) ^ (k n j) :=
          mul_pos (by positivity) hq_prod_pos
        rw [inv_le_iff_one_le_mul₀ hden_pos]
        linarith
      have hrpow_q : (∏ j : Fin p, (q j) ^ (k n j)) ^ ((n : ℝ)⁻¹) =
          ∏ j : Fin p, (q j) ^ (q j) := by
        rw [finset_prod_rpow_real _ _ _ (fun j _ => pow_nonneg (by positivity) _)]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Real.rpow_natCast (q j) (k n j), ← Real.rpow_mul (by positivity)]
        congr 1
      have hlb_eq : lb n =
          ((((n : ℝ) + 1) ^ p * ∏ j : Fin p, (q j) ^ (k n j))⁻¹) ^ ((n : ℝ)⁻¹) := by
        rw [Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) hq_prod_pos.le,
          hrpow_q, mul_inv, ← Real.rpow_natCast ((n : ℝ) + 1) p,
          ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
        dsimp only [lb, q]
        congr 2
        ring
      rw [hlb_eq]
      exact Real.rpow_le_rpow (by positivity) hbp_ge (inv_nonneg.mpr hn_pos.le)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hbp := bp_le_Gamma_pow hp hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hG_nn : 0 ≤ Gamma p p := by
        rw [← hτ_Gamma]
        exact (gammaObj_pos (by omega) hτ_pos).le
      calc
        (bp p n : ℝ) ^ ((n : ℝ)⁻¹) ≤ ((Gamma p p) ^ n) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hbp (inv_nonneg.mpr hn_pos.le)
        _ = Gamma p p := by
          rw [← Real.rpow_natCast (Gamma p p) n, ← Real.rpow_mul hG_nn,
            mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]

end ExactAsymptoticLimit

end EGZBelow4
