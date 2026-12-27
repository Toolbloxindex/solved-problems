module

public import RSWShuffling.MixedNoncomm
public import RSWShuffling.BernsteinOverlap
public import RSWShuffling.ForwardCommute
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Folded Bernstein-Legendre Commutation and Theorem 1 (Sections 4.1 & 4.4)

This module completes the proof of **Theorem 1 (`thm:comm`)**:
1. Kernel eigenvalues `F_val r c`, order-statistic Beta densities `f_poly c h`, self-adjoint
   kernel operator `K_op_poly c` diagonalized by `{shiftLeg r}`, and the exact kernel sum
   identity `sum_polyInt01_shiftLeg_f_poly`.
2. Barycentric monomial Bernstein coefficients (`bernsteinCoeffQ_baryMonom`) and unified
   placement-column formulas (`colVec_same_block_eq_bernsteinVec`,
   `colVec_diff_block_eq_bernsteinVec`) via `BlockColoring` double-counting.
3. Folded Bernstein-Legendre basis `basisPoly`, `basisVec`, rational matrix inverse dual
   vectors `dualVec`, high-degree diagonal action of `A_op` (`A_op_dualVec_high_deg`, `eq:L1`),
   and the weight-ratio criterion (`ratio_criterion_of_J_N_ne_zero`, `eq:L2`).
4. **Proposition `prop:same-top` (`prop_same_top_noncomm`)**: distinct mixed partitions sharing
   their largest two parts `>= 3` fail to commute on `V^+ ⊕ V^-`.
5. **Theorem 1 (`theorem_1_commutativity_classification`)**: complete commutativity
   classification of `nu_lam` and `nu_gam` in `ℂ[S_n]` and on `rhoOrd n`.
-/

namespace RSWShuffling

open scoped BigOperators Matrix

/-! ## Section 1: Kernel Eigenvalues `F_val` and Order-Statistic Operator `K_op_poly` -/

/-- Kernel eigenvalue `F_r(c) = c * ∏_{i=1}^r (c - i) / (c + i)` for `r < c`, and `0` for `r ≥ c`. -/
noncomputable def F_val (r c : ℕ) : ℚ :=
  if r < c then
    (c : ℚ) * ∏ i ∈ Finset.Icc 1 r, ((c - i : ℕ) : ℚ) / ((c + i : ℕ) : ℚ)
  else 0

lemma F_val_zero {c : ℕ} (hc : 1 ≤ c) : F_val 0 c = (c : ℚ) := by
  unfold F_val
  rw [ite_eq_left (by omega)]
  simp

lemma F_val_eq_zero_of_le {r c : ℕ} (h : c ≤ r) : F_val r c = 0 := by
  unfold F_val; rw [ite_eq_right (by omega)]

lemma F_val_pos {r c : ℕ} (h : r < c) : 0 < F_val r c := by
  unfold F_val
  rw [ite_eq_left h]
  have hc : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr (by omega)
  refine mul_pos hc (Finset.prod_pos fun i hi => ?_)
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hir⟩
  have h1 : (0 : ℚ) < ((c - i : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have h2 : (0 : ℚ) < ((c + i : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  exact div_pos h1 h2

lemma F_val_nonneg (r c : ℕ) : 0 ≤ F_val r c := by
  by_cases h : r < c
  · exact le_of_lt (F_val_pos h)
  · rw [F_val_eq_zero_of_le (by omega)]

lemma F_val_lt_succ {r c : ℕ} (h : r ≤ c) : F_val r c < F_val r (c + 1) := by
  by_cases hlt : r < c
  · unfold F_val
    rw [ite_eq_left hlt, ite_eq_left (by omega)]
    have hc_pos : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr (by omega)
    have hc_lt : (c : ℚ) < ((c + 1 : ℕ) : ℚ) := by push_cast; linarith
    have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 r, ((c - i : ℕ) : ℚ) / ((c + i : ℕ) : ℚ) := by
      refine Finset.prod_pos fun i hi => ?_
      rcases Finset.mem_Icc.mp hi with ⟨_, hir⟩
      exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have hprod_le :
        (∏ i ∈ Finset.Icc 1 r, ((c - i : ℕ) : ℚ) / ((c + i : ℕ) : ℚ)) ≤
        (∏ i ∈ Finset.Icc 1 r, ((c + 1 - i : ℕ) : ℚ) / ((c + 1 + i : ℕ) : ℚ)) := by
      refine Finset.prod_le_prod₀ (fun i hi => ?_) (fun i hi => ?_)
      · rcases Finset.mem_Icc.mp hi with ⟨_, hir⟩
        exact le_of_lt (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
      · rcases Finset.mem_Icc.mp hi with ⟨hi1, hir⟩
        have hd1 : (0 : ℚ) < ((c + i : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
        have hd2 : (0 : ℚ) < ((c + 1 + i : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_div_iff₀ hd1 hd2]
        have hnat : (c - i) * (c + 1 + i) ≤ (c + 1 - i) * (c + i) := by
          have h1 : c + 1 - i = (c - i) + 1 := by omega
          have h2 : c - i ≤ c := Nat.sub_le c i
          rw [h1]
          nlinarith
        exact_mod_cast hnat
    exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hc_lt hprod_le hprod_pos (by positivity)
  · have hEq : r = c := by omega
    rw [F_val_eq_zero_of_le (by omega)]
    exact F_val_pos (by omega)

lemma F_val_eq_desc_div_desc {r c : ℕ} (hr : r < c) :
    F_val r c = ((c.descFactorial (r + 1) : ℕ) : ℚ) / (((c + r).descFactorial r : ℕ) : ℚ) := by
  induction r with
  | zero =>
      rw [F_val_zero (by omega)]
      simp [Nat.descFactorial_zero]
  | succ r ih =>
      unfold F_val at ih ⊢
      rw [ite_eq_left hr]
      rw [ite_eq_left (by omega)] at ih
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ r + 1), ← mul_assoc, ih (by omega)]
      have hnum : c.descFactorial (r + 2) = (c - (r + 1)) * c.descFactorial (r + 1) :=
        Nat.descFactorial_succ c (r + 1)
      have hden : (c + (r + 1)).descFactorial (r + 1) = (c + (r + 1)) * (c + r).descFactorial r := by
        rw [show c + (r + 1) = (c + r) + 1 by omega, Nat.succ_descFactorial_succ]
      rw [show r + 1 + 1 = r + 2 by omega, hnum, hden]
      push_cast
      have hne1 : (((c + r).descFactorial r : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))
      have hne2 : ((c : ℚ) + (r : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hne1, hne2]

/-- Order-statistic Beta density polynomial `f_{c, h}(u) = c * C(c - 1, h) * u^h * (1 - u)^{c - 1 - h}`. -/
noncomputable def f_poly (c h : ℕ) : Polynomial ℚ :=
  Polynomial.C ((c : ℚ) * (((c - 1).choose h : ℕ) : ℚ)) *
    Polynomial.X ^ h * (1 - Polynomial.X) ^ (c - 1 - h)

lemma f_poly_natDegree_le {c h : ℕ} (hc : 1 ≤ c) (hh : h < c) :
    (f_poly c h).natDegree ≤ c - 1 := by
  unfold f_poly
  have h1 : (Polynomial.C ((c : ℚ) * (((c - 1).choose h : ℕ) : ℚ)) * Polynomial.X ^ h).natDegree ≤ h :=
    le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have h2 : ((1 - Polynomial.X : Polynomial ℚ) ^ (c - 1 - h)).natDegree ≤ c - 1 - h := by
    refine le_trans (Polynomial.natDegree_pow_le) ?_
    have hdeg1 : (1 - Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by
      have : (1 - Polynomial.X : Polynomial ℚ) = -(Polynomial.X - Polynomial.C 1) := by simp
      rw [this, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
    exact le_trans (Nat.mul_le_mul_left _ hdeg1) (by omega)
  exact le_trans (Polynomial.natDegree_mul_le) (by omega)

/-- Exact Beta moment of `f_poly c h`: `∫_0^1 u^m f_{c, h}(u) du = (h + m)_m / (c + m)_m`. -/
lemma polyInt01_X_pow_mul_f_poly {c h : ℕ} (hc : 1 ≤ c) (hh : h < c) (m : ℕ) :
    polyInt01 (Polynomial.X ^ m * f_poly c h) =
      (((h + m).descFactorial m : ℕ) : ℚ) / (((c + m).descFactorial m : ℕ) : ℚ) := by
  unfold f_poly
  have hrew : Polynomial.X ^ m *
      (Polynomial.C ((c : ℚ) * (((c - 1).choose h : ℕ) : ℚ)) * Polynomial.X ^ h * (1 - Polynomial.X) ^ (c - 1 - h)) =
      Polynomial.C ((c : ℚ) * (((c - 1).choose h : ℕ) : ℚ)) *
        (Polynomial.X ^ (h + m) * (1 - Polynomial.X) ^ (c - 1 - h)) := by
    rw [pow_add]; ring
  rw [hrew, polyInt01_C_mul, polyInt01_beta (h + m) (c - 1 - h)]
  have hsum : (h + m) + (c - 1 - h) + 1 = c + m := by omega
  rw [hsum]
  have hnat : c * (c - 1).choose h * ((h + m).factorial * (c - 1 - h).factorial) * (c + m).descFactorial m =
      (h + m).descFactorial m * (c + m).factorial := by
    have hch : (c - 1).choose h * h.factorial * (c - 1 - h).factorial = (c - 1).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show h ≤ c - 1 by omega)
      exact this
    have hc_fac : c * (c - 1).factorial = c.factorial := by
      cases c with
      | zero => omega
      | succ c' => exact Nat.factorial_succ c' |>.symm
    have hd_h : (h + m).descFactorial m * h.factorial = (h + m).factorial := by
      have := Nat.factorial_mul_descFactorial (show m ≤ h + m by omega)
      rw [Nat.add_sub_cancel] at this; linarith
    have hd_c : (c + m).descFactorial m * c.factorial = (c + m).factorial := by
      have := Nat.factorial_mul_descFactorial (show m ≤ c + m by omega)
      rw [Nat.add_sub_cancel] at this; linarith
    have hpos : 0 < h.factorial := Nat.factorial_pos h
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc c * (c - 1).choose h * ((h + m).factorial * (c - 1 - h).factorial) * (c + m).descFactorial m * h.factorial
        = c * ((c - 1).choose h * h.factorial * (c - 1 - h).factorial) * (h + m).factorial * (c + m).descFactorial m := by ring
      _ = (c * (c - 1).factorial) * (h + m).factorial * (c + m).descFactorial m := by rw [hch]
      _ = (h + m).factorial * ((c + m).descFactorial m * c.factorial) := by rw [hc_fac]; ring
      _ = ((h + m).descFactorial m * h.factorial) * (c + m).factorial := by rw [hd_c, ← hd_h]
      _ = (h + m).descFactorial m * (c + m).factorial * h.factorial := by ring
  have hne1 : (((c + m).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : (((c + m).descFactorial m : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))
  have hq : ((c : ℚ) * (((c - 1).choose h : ℕ) : ℚ)) *
      (((h + m).factorial * (c - 1 - h).factorial : ℕ) : ℚ) * (((c + m).descFactorial m : ℕ) : ℚ) =
      (((h + m).descFactorial m : ℕ) : ℚ) * (((c + m).factorial : ℕ) : ℚ) := by
    exact_mod_cast hnat
  field_simp [hne1, hne2]
  linarith

/-- Self-adjoint kernel integral operator `K_c(P)(u) = ∑_{h=0}^{c-1} (∫_0^1 P f_{c,h}) f_{c,h}(u)`. -/
noncomputable def K_op_poly (c : ℕ) (P : Polynomial ℚ) : Polynomial ℚ :=
  ∑ h ∈ Finset.range c, Polynomial.C (polyInt01 (P * f_poly c h)) * f_poly c h

lemma K_op_poly_add (c : ℕ) (P Q : Polynomial ℚ) :
    K_op_poly c (P + Q) = K_op_poly c P + K_op_poly c Q := by
  unfold K_op_poly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [add_mul, polyInt01_add, map_add, add_mul]

lemma K_op_poly_C_mul (c : ℕ) (a : ℚ) (P : Polynomial ℚ) :
    K_op_poly c (Polynomial.C a * P) = Polynomial.C a * K_op_poly c P := by
  unfold K_op_poly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mul_assoc, polyInt01_C_mul, map_mul, mul_assoc]

lemma K_op_poly_sum {ι : Type*} (c : ℕ) (s : Finset ι) (f : ι → Polynomial ℚ) :
    K_op_poly c (∑ i ∈ s, f i) = ∑ i ∈ s, K_op_poly c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [K_op_poly, polyInt01_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, K_op_poly_add, ih]

lemma polyInt01_K_op_poly_symm (c : ℕ) (P Q : Polynomial ℚ) :
    polyInt01 (P * K_op_poly c Q) = polyInt01 (K_op_poly c P * Q) := by
  unfold K_op_poly
  rw [Finset.mul_sum, Finset.sum_mul, polyInt01_sum, polyInt01_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have h1 : P * (Polynomial.C (polyInt01 (Q * f_poly c h)) * f_poly c h) =
      Polynomial.C (polyInt01 (Q * f_poly c h)) * (P * f_poly c h) := by ring
  have h2 : Polynomial.C (polyInt01 (P * f_poly c h)) * f_poly c h * Q =
      Polynomial.C (polyInt01 (P * f_poly c h)) * (Q * f_poly c h) := by ring
  rw [h1, h2, polyInt01_C_mul, polyInt01_C_mul, mul_comm]

lemma K_op_poly_natDegree_le_pred {c : ℕ} (hc : 1 ≤ c) (P : Polynomial ℚ) :
    (K_op_poly c P).natDegree ≤ c - 1 := by
  unfold K_op_poly
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun h hh =>
    le_trans (Polynomial.natDegree_C_mul_le _ _) (f_poly_natDegree_le hc (Finset.mem_range.mp hh))

/-- Falling-factorial expansion of `(h + m)_m`:
`(h + m).descFactorial m = ∑_{t=0}^m m.choose t * m.descFactorial (m - t) * h.descFactorial t`. -/
lemma descFactorial_add_eq_sum (h m : ℕ) :
    (h + m).descFactorial m =
      ∑ t ∈ Finset.range (m + 1), m.choose t * m.descFactorial (m - t) * h.descFactorial t := by
  -- Follows directly from Vandermonde's identity `C(h + m, m) = ∑_{t=0}^m C(h, t) * C(m, m - t)`!
  have hv := Nat.add_choose_eq h m m
  have hmul := congrArg (fun x => m.factorial * x) hv
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Finset.mul_sum] at hmul
  rw [hmul]
  -- Reindex `Antidiagonal m` by `t = x.1 ∈ range (m + 1)`.
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => m.factorial * (h.choose a * m.choose b))]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hch_m : m.choose t * t.factorial * (m - t).factorial = m.factorial :=
    Nat.choose_mul_factorial_mul_factorial htm
  have hsym : m.choose (m - t) = m.choose t := Nat.choose_symm htm
  rw [hsym]
  have hdesc_h : t.factorial * h.choose t = h.descFactorial t :=
    (Nat.descFactorial_eq_factorial_mul_choose h t).symm
  have hdesc_m : (m - t).factorial * m.choose (m - t) = m.descFactorial (m - t) :=
    (Nat.descFactorial_eq_factorial_mul_choose m (m - t)).symm
  rw [hsym] at hdesc_m
  calc m.factorial * (h.choose t * m.choose t)
      = (m.choose t * t.factorial * (m - t).factorial) * (h.choose t * m.choose t) := by rw [hch_m]
    _ = m.choose t * ((m - t).factorial * m.choose t) * (t.factorial * h.choose t) := by ring
    _ = m.choose t * m.descFactorial (m - t) * h.descFactorial t := by rw [hdesc_m, hdesc_h]

/-- Binomial falling-factorial polynomial identity:
`∑_{h=0}^{c-1} C(c - 1, h) * h.descFactorial t * X^h * (1 - X)^{c - 1 - h} = (c - 1).descFactorial t * X^t`. -/
lemma sum_choose_descFactorial_bernstein (c t : ℕ) (hc : 1 ≤ c) :
    (∑ h ∈ Finset.range c,
      Polynomial.C ((((c - 1).choose h * h.descFactorial t : ℕ) : ℚ)) *
        Polynomial.X ^ h * (1 - Polynomial.X) ^ (c - 1 - h)) =
      Polynomial.C (((c - 1).descFactorial t : ℕ) : ℚ) * Polynomial.X ^ t := by
  by_cases ht : c ≤ t
  · have hdesc0 : (c - 1).descFactorial t = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hdesc0]; simp only [Nat.cast_zero, map_zero, zero_mul]
    apply Finset.sum_eq_zero; intro h hh
    have hh' : h < c := Finset.mem_range.mp hh
    have hd0 : h.descFactorial t = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hd0]; simp
  · have htc : t ≤ c - 1 := by omega
    -- Drop terms with `h < t`, then reindex `h = t + j` for `j ∈ range (c - t)`!
    have hsplit : (∑ h ∈ Finset.range c,
        Polynomial.C ((((c - 1).choose h * h.descFactorial t : ℕ) : ℚ)) *
          Polynomial.X ^ h * (1 - Polynomial.X) ^ (c - 1 - h)) =
        ∑ j ∈ Finset.range (c - t),
          Polynomial.C ((((c - 1).choose (t + j) * (t + j).descFactorial t : ℕ) : ℚ)) *
            Polynomial.X ^ (t + j) * (1 - Polynomial.X) ^ (c - 1 - (t + j)) := by
      have hfilt : (∑ h ∈ Finset.range c,
          Polynomial.C ((((c - 1).choose h * h.descFactorial t : ℕ) : ℚ)) *
            Polynomial.X ^ h * (1 - Polynomial.X) ^ (c - 1 - h)) =
          ∑ h ∈ (Finset.range c).filter (fun h => t ≤ h),
            Polynomial.C ((((c - 1).choose h * h.descFactorial t : ℕ) : ℚ)) *
              Polynomial.X ^ h * (1 - Polynomial.X) ^ (c - 1 - h) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro h hh hnot
        have hlt : h < t := by
          simp only [Finset.mem_filter, hh, true_and, not_le] at hnot; exact hnot
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
      rw [hfilt]
      refine Finset.sum_bij (fun h _ => h - t) ?_ ?_ ?_ ?_
      · intro h hh
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hh).1
        have h2 := (Finset.mem_filter.mp hh).2
        exact Finset.mem_range.mpr (by omega)
      · intro h₁ h1 h₂ h2 heq
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2
        omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨t + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      · intro h hh
        have a := (Finset.mem_filter.mp hh).2
        rw [show t + (h - t) = h by omega]
    rw [hsplit]
    have hcoeff : ∀ j ∈ Finset.range (c - t),
        (c - 1).choose (t + j) * (t + j).descFactorial t =
          (c - 1).descFactorial t * (c - 1 - t).choose j := by
      intro j hj
      have hj' : j ≤ c - 1 - t := by have := Finset.mem_range.mp hj; omega
      have hpos : 0 < j.factorial * (c - 1 - t - j).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hpos
      have h1 : (c - 1).choose (t + j) * (t + j).factorial * (c - 1 - (t + j)).factorial = (c - 1).factorial :=
        Nat.choose_mul_factorial_mul_factorial (by omega)
      have h2 : (t + j).descFactorial t * j.factorial = (t + j).factorial := by
        have := Nat.factorial_mul_descFactorial (show t ≤ t + j by omega)
        rw [show t + j - t = j by omega] at this; linarith
      have h3 : (c - 1).descFactorial t * (c - 1 - t).factorial = (c - 1).factorial := by
        have := Nat.factorial_mul_descFactorial htc; linarith
      have h4 : (c - 1 - t).choose j * j.factorial * (c - 1 - t - j).factorial = (c - 1 - t).factorial :=
        Nat.choose_mul_factorial_mul_factorial hj'
      have hsub : c - 1 - (t + j) = c - 1 - t - j := by omega
      rw [hsub] at h1
      calc (c - 1).choose (t + j) * (t + j).descFactorial t * (j.factorial * (c - 1 - t - j).factorial)
          = (c - 1).choose (t + j) * ((t + j).descFactorial t * j.factorial) * (c - 1 - t - j).factorial := by ring
        _ = (c - 1).choose (t + j) * (t + j).factorial * (c - 1 - t - j).factorial := by rw [h2]
        _ = (c - 1).factorial := h1
        _ = (c - 1).descFactorial t * (c - 1 - t).factorial := h3.symm
        _ = (c - 1).descFactorial t * ((c - 1 - t).choose j * j.factorial * (c - 1 - t - j).factorial) := by rw [← h4]
        _ = (c - 1).descFactorial t * (c - 1 - t).choose j * (j.factorial * (c - 1 - t - j).factorial) := by ring
    have hrew : (∑ j ∈ Finset.range (c - t),
          Polynomial.C ((((c - 1).choose (t + j) * (t + j).descFactorial t : ℕ) : ℚ)) *
            Polynomial.X ^ (t + j) * (1 - Polynomial.X) ^ (c - 1 - (t + j))) =
        (Polynomial.C (((c - 1).descFactorial t : ℕ) : ℚ) * Polynomial.X ^ t) *
          ∑ j ∈ Finset.range (c - 1 - t + 1),
            Polynomial.X ^ j * (1 - Polynomial.X) ^ (c - 1 - t - j) * (((c - 1 - t).choose j : ℕ) : Polynomial ℚ) := by
      rw [show c - 1 - t + 1 = c - t by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hcoeff j hj, Nat.cast_mul, map_mul, pow_add, show c - 1 - (t + j) = c - 1 - t - j by omega,
          Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]
      ring
    rw [hrew, ← add_pow, add_sub_cancel, one_pow, mul_one]

/-- Exact action of `K_op_poly c` on monomials `X^m`. -/
lemma K_op_poly_X_pow {c : ℕ} (hc : 1 ≤ c) (m : ℕ) :
    K_op_poly c (Polynomial.X ^ m) =
      ∑ t ∈ Finset.range (m + 1),
        Polynomial.C ((((c * m.choose t * m.descFactorial (m - t) * (c - 1).descFactorial t : ℕ) : ℚ) /
          (((c + m).descFactorial m : ℕ) : ℚ))) * Polynomial.X ^ t := by
  unfold K_op_poly
  have h1 : ∀ h ∈ Finset.range c,
      Polynomial.C (polyInt01 (Polynomial.X ^ m * f_poly c h)) * f_poly c h =
      ∑ t ∈ Finset.range (m + 1),
        Polynomial.C ((((c * m.choose t * m.descFactorial (m - t) : ℕ) : ℚ) / (((c + m).descFactorial m : ℕ) : ℚ))) *
          (Polynomial.C ((((c - 1).choose h * h.descFactorial t : ℕ) : ℚ)) *
            Polynomial.X ^ h * (1 - Polynomial.X) ^ (c - 1 - h)) := by
    intro h hh
    have hh' : h < c := Finset.mem_range.mp hh
    rw [polyInt01_X_pow_mul_f_poly hc hh' m, descFactorial_add_eq_sum h m]
    unfold f_poly
    rw [Nat.cast_sum, Finset.sum_div, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hcoeff_eq :
        Polynomial.C (((m.choose t * m.descFactorial (m - t) * h.descFactorial t : ℕ) : ℚ) /
            (((c + m).descFactorial m : ℕ) : ℚ)) *
          Polynomial.C ((c : ℚ) * (((c - 1).choose h : ℕ) : ℚ)) =
        Polynomial.C (((c * m.choose t * m.descFactorial (m - t) : ℕ) : ℚ) /
            (((c + m).descFactorial m : ℕ) : ℚ)) *
          Polynomial.C ((((c - 1).choose h * h.descFactorial t : ℕ) : ℚ)) := by
      rw [← map_mul, ← map_mul]; congr 1; push_cast; ring
    calc Polynomial.C (((m.choose t * m.descFactorial (m - t) * h.descFactorial t : ℕ) : ℚ) /
              (((c + m).descFactorial m : ℕ) : ℚ)) *
            (Polynomial.C ((c : ℚ) * (((c - 1).choose h : ℕ) : ℚ)) * Polynomial.X ^ h *
            (1 - Polynomial.X) ^ (c - 1 - h))
        = (Polynomial.C (((m.choose t * m.descFactorial (m - t) * h.descFactorial t : ℕ) : ℚ) /
              (((c + m).descFactorial m : ℕ) : ℚ)) *
            Polynomial.C ((c : ℚ) * (((c - 1).choose h : ℕ) : ℚ))) *
            Polynomial.X ^ h * (1 - Polynomial.X) ^ (c - 1 - h) := by ring
      _ = _ := by rw [hcoeff_eq]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, sum_choose_descFactorial_bernstein c t hc, ← mul_assoc, ← map_mul]
  congr 2; push_cast; ring

lemma K_op_poly_natDegree_le {c : ℕ} (hc : 1 ≤ c) (P : Polynomial ℚ) :
    (K_op_poly c P).natDegree ≤ P.natDegree := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
  rw [K_op_poly_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hm' : m ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [K_op_poly_C_mul, K_op_poly_X_pow hc m]
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
  have ht' : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp; omega)

lemma K_op_poly_coeff_top {c : ℕ} (hc : 1 ≤ c) (P : Polynomial ℚ) (r : ℕ)
    (hdeg : P.natDegree ≤ r) :
    (K_op_poly c P).coeff r = F_val r c * P.coeff r := by
  have hP : P = ∑ m ∈ Finset.range (r + 1), Polynomial.C (P.coeff m) * Polynomial.X ^ m :=
    Polynomial.as_sum_range_C_mul_X_pow' P (by omega)
  conv_lhs => rw [hP]
  rw [K_op_poly_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single r]
  · rw [K_op_poly_C_mul, K_op_poly_X_pow hc r, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single r]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      by_cases hrc : r < c
      · rw [F_val_eq_desc_div_desc hrc, Nat.choose_self, Nat.sub_self, Nat.descFactorial_zero]
        have hdesc : c * (c - 1).descFactorial r = c.descFactorial (r + 1) := by
          cases c with
          | zero => omega
          | succ c' =>
              rw [show c' + 1 - 1 = c' by omega, Nat.succ_descFactorial_succ]
        rw [mul_one, mul_one, hdesc]; ring
      · rw [F_val_eq_zero_of_le (by omega),
            Nat.descFactorial_eq_zero_iff_lt.mpr (show c - 1 < r by omega)]
        simp
    · intro t _ htr; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm htr)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · intro m hm hmr
    have hm_lt : m < r := by have := Finset.mem_range.mp hm; omega
    rw [K_op_poly_C_mul, Polynomial.coeff_C_mul]
    have hdeg_m : (K_op_poly c (Polynomial.X ^ m)).natDegree < r := by
      have h1 := K_op_poly_natDegree_le hc (Polynomial.X ^ m)
      have h2 : (Polynomial.X ^ m : Polynomial ℚ).natDegree ≤ m := by simp
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_m, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Positivity of `L^2([0, 1])` norm on `Polynomial ℚ`: `polyInt01 (P * P) = 0 → P = 0`. -/
lemma eq_zero_of_polyInt01_mul_self {P : Polynomial ℚ} (h : polyInt01 (P * P) = 0) : P = 0 := by
  rcases exists_shiftLeg_expansion P.natDegree P le_rfl with ⟨c, hP⟩
  have hsq : polyInt01 (P * P) =
      ∑ j : Fin (P.natDegree + 1), c j ^ 2 / ((2 * j.val + 1 : ℕ) : ℚ) := by
    conv_lhs => rw [hP]
    rw [Finset.sum_mul, polyInt01_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, polyInt01_sum]
    rw [Finset.sum_eq_single j]
    · have h1 : Polynomial.C (c j) * shiftLeg j.val * (Polynomial.C (c j) * shiftLeg j.val) =
          Polynomial.C (c j ^ 2) * (shiftLeg j.val * shiftLeg j.val) := by rw [sq, map_mul]; ring
      rw [h1, polyInt01_C_mul, polyInt01_shiftLeg_mul_self]; push_cast; ring
    · intro k _ hkj
      have h1 : Polynomial.C (c j) * shiftLeg j.val * (Polynomial.C (c k) * shiftLeg k.val) =
          Polynomial.C (c j * c k) * (shiftLeg j.val * shiftLeg k.val) := by rw [map_mul]; ring
      have hne : j.val ≠ k.val := fun hv => hkj (Fin.ext hv.symm)
      rw [h1, polyInt01_C_mul, polyInt01_shiftLeg_orth, ite_eq_right hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  rw [hsq] at h
  have hterm0 : ∀ j ∈ (Finset.univ : Finset (Fin (P.natDegree + 1))), c j ^ 2 / ((2 * j.val + 1 : ℕ) : ℚ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).mp h
  rw [hP]
  apply Finset.sum_eq_zero; intro j hj
  have h0 := hterm0 j hj
  have hd : ((2 * j.val + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hc2 : c j ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right hd
  have hcj : c j = 0 := sq_eq_zero_iff.mp hc2
  rw [hcj, map_zero, zero_mul]

/-- **Eigenfunction theorem for `K_op_poly c`**: for all `1 ≤ c` and all `r : ℕ`,
`K_op_poly c (shiftLeg r) = C (F_val r c) * shiftLeg r`. -/
theorem K_op_poly_shiftLeg {c : ℕ} (hc : 1 ≤ c) (r : ℕ) :
    K_op_poly c (shiftLeg r) = Polynomial.C (F_val r c) * shiftLeg r := by
  let Q : Polynomial ℚ := K_op_poly c (shiftLeg r) - Polynomial.C (F_val r c) * shiftLeg r
  have hdeg_le : Q.natDegree ≤ r := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (K_op_poly_natDegree_le hc _) (by rw [shiftLeg_natDegree])
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [shiftLeg_natDegree])
  have hcoeff_r : Q.coeff r = 0 := by
    change (K_op_poly c (shiftLeg r) - Polynomial.C (F_val r c) * shiftLeg r).coeff r = 0
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        K_op_poly_coeff_top hc (shiftLeg r) r (by rw [shiftLeg_natDegree])]
    ring
  have hdeg_lt : Q = 0 ∨ Q.natDegree < r := by
    by_cases hQ0 : Q = 0
    · exact Or.inl hQ0
    · right
      have hne : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
      have hne_r : Q.natDegree ≠ r := fun h => hne (h ▸ hcoeff_r)
      omega
  rcases hdeg_lt with hQ0 | hQlt
  · exact sub_eq_zero.mp hQ0
  · -- `Q` has degree `< r`, so `polyInt01 (Q * Q) = polyInt01 (Q * K_op_poly c L_r) - F_val r c * polyInt01 (Q * L_r) = 0`!
    have hQQ : polyInt01 (Q * Q) = 0 := by
      have h1 : polyInt01 (Q * (K_op_poly c (shiftLeg r) - Polynomial.C (F_val r c) * shiftLeg r)) =
          polyInt01 (Q * K_op_poly c (shiftLeg r)) - F_val r c * polyInt01 (Q * shiftLeg r) := by
        have hrew : Q * (K_op_poly c (shiftLeg r) - Polynomial.C (F_val r c) * shiftLeg r) =
            Q * K_op_poly c (shiftLeg r) - Polynomial.C (F_val r c) * (Q * shiftLeg r) := by ring
        rw [hrew, polyInt01_sub, polyInt01_C_mul]
      change polyInt01 (Q * (K_op_poly c (shiftLeg r) - Polynomial.C (F_val r c) * shiftLeg r)) = 0
      rw [h1, polyInt01_K_op_poly_symm]
      have hKQ_lt : (K_op_poly c Q).natDegree < r := lt_of_le_of_lt (K_op_poly_natDegree_le hc Q) hQlt
      rw [mul_comm (K_op_poly c Q), polyInt01_shiftLeg_mul_of_natDegree_lt _ _ hKQ_lt,
          mul_comm Q, polyInt01_shiftLeg_mul_of_natDegree_lt _ _ hQlt]
      ring
    exact sub_eq_zero.mp (eq_zero_of_polyInt01_mul_self hQQ)

/-- **Kernel Sum Identity**: for every `1 ≤ c` and `r, s : ℕ`,
`∑_{h=0}^{c-1} (∫ L_r f_{c,h}) (∫ L_s f_{c,h}) = δ_{r, s} F_r(c) / (2r + 1)`. -/
theorem sum_polyInt01_shiftLeg_f_poly {c : ℕ} (hc : 1 ≤ c) (r s : ℕ) :
    ∑ h ∈ Finset.range c,
      polyInt01 (shiftLeg r * f_poly c h) * polyInt01 (shiftLeg s * f_poly c h) =
    if r = s then F_val r c / ((2 * r + 1 : ℕ) : ℚ) else 0 := by
  have h1 : polyInt01 (shiftLeg s * K_op_poly c (shiftLeg r)) =
      ∑ h ∈ Finset.range c,
        polyInt01 (shiftLeg r * f_poly c h) * polyInt01 (shiftLeg s * f_poly c h) := by
    unfold K_op_poly
    rw [Finset.mul_sum, polyInt01_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hrew : shiftLeg s * (Polynomial.C (polyInt01 (shiftLeg r * f_poly c h)) * f_poly c h) =
        Polynomial.C (polyInt01 (shiftLeg r * f_poly c h)) * (shiftLeg s * f_poly c h) := by ring
    rw [hrew, polyInt01_C_mul]
  rw [← h1, K_op_poly_shiftLeg hc r]
  have h2 : shiftLeg s * (Polynomial.C (F_val r c) * shiftLeg r) =
      Polynomial.C (F_val r c) * (shiftLeg r * shiftLeg s) := by ring
  rw [h2, polyInt01_C_mul, polyInt01_shiftLeg_orth]
  by_cases hrs : r = s
  · subst hrs; rw [ite_eq_left rfl, ite_eq_left rfl]; push_cast; ring
  · rw [ite_eq_right hrs, ite_eq_right hrs, mul_zero]

/-! ## Section 2: Barycentric Monomials and Unified Placement Columns `colVec` -/

/-- Barycentric monomial `u^a (v - u)^b (1 - v)^e` in `BivPoly`. -/
noncomputable def baryMonom (a b e : ℕ) : BivPoly :=
  sepPoly (Polynomial.X ^ a) ((1 - Polynomial.X) ^ e) *
    (Polynomial.X - Polynomial.C Polynomial.X) ^ b

lemma bivTotalDegLe_baryMonom (a b e N : ℕ) (h : a + b + e ≤ N) :
    bivTotalDegLe N (baryMonom a b e) := by
  unfold baryMonom
  -- Expand `(v - u)^b = ∑_{t=0}^b C(b, t) (-u)^t v^{b-t}` and apply `bivTotalDegLe_sepPoly`.
  have hexp : sepPoly (Polynomial.X ^ a) ((1 - Polynomial.X) ^ e) *
      (Polynomial.X - Polynomial.C Polynomial.X) ^ b =
      ∑ t ∈ Finset.range (b + 1),
        Polynomial.C (Polynomial.C (((-1 : ℚ) ^ t) * ((b.choose t : ℕ) : ℚ))) *
          sepPoly (Polynomial.X ^ (a + t)) (Polynomial.X ^ (b - t) * (1 - Polynomial.X) ^ e) := by
    have hsub : (Polynomial.X - Polynomial.C (Polynomial.X : Polynomial ℚ) : BivPoly) =
        (-Polynomial.C (Polynomial.X : Polynomial ℚ) : BivPoly) + Polynomial.X := by ring
    rw [hsub, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h1 : (-Polynomial.C (Polynomial.X : Polynomial ℚ) : BivPoly) ^ t =
        Polynomial.C (Polynomial.C ((-1 : ℚ) ^ t)) * sepPoly (Polynomial.X ^ t) 1 := by
      have hneg1 : (-Polynomial.C (Polynomial.X : Polynomial ℚ) : BivPoly) = Polynomial.C (-Polynomial.X) := by simp
      rw [hneg1, ← Polynomial.C_pow]
      unfold sepPoly
      rw [Polynomial.map_one, mul_one, ← Polynomial.C_mul]
      congr 1
      rw [show (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1 : ℚ) * Polynomial.X by simp,
          mul_pow, ← Polynomial.C_pow]
    have h2 : (Polynomial.X : BivPoly) ^ (b - t) = sepPoly 1 (Polynomial.X ^ (b - t)) := by
      unfold sepPoly; simp
    have h3 : ((b.choose t : ℕ) : BivPoly) = Polynomial.C (Polynomial.C ((b.choose t : ℕ) : ℚ)) := by simp
    rw [h1, h2, h3]
    calc sepPoly (Polynomial.X ^ a) ((1 - Polynomial.X) ^ e) *
          (Polynomial.C (Polynomial.C ((-1 : ℚ) ^ t)) * sepPoly (Polynomial.X ^ t) 1 *
            sepPoly 1 (Polynomial.X ^ (b - t)) * Polynomial.C (Polynomial.C ((b.choose t : ℕ) : ℚ)))
        = Polynomial.C (Polynomial.C ((-1 : ℚ) ^ t * ((b.choose t : ℕ) : ℚ))) *
            (sepPoly (Polynomial.X ^ a) ((1 - Polynomial.X) ^ e) *
              sepPoly (Polynomial.X ^ t) 1 * sepPoly 1 (Polynomial.X ^ (b - t))) := by
            rw [map_mul, map_mul]; ring
      _ = _ := by rw [sepPoly_mul, sepPoly_mul, ← pow_add, mul_one, mul_one, mul_comm ((1 - Polynomial.X) ^ e)]
  rw [hexp]
  intro x y hxy
  rw [bivCoeff_sum]
  apply Finset.sum_eq_zero; intro t ht
  have ht_le : t ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [bivCoeff_smul]
  have hdeg_s : bivTotalDegLe N (sepPoly (Polynomial.X ^ (a + t)) (Polynomial.X ^ (b - t) * (1 - Polynomial.X) ^ e)) := by
    refine bivTotalDegLe_sepPoly (df := a + t) (dg := (b - t) + e) (by simp) ?_ (by omega)
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    have hd1 : (Polynomial.X ^ (b - t) : Polynomial ℚ).natDegree ≤ b - t := by simp
    have hd2 : ((1 - Polynomial.X : Polynomial ℚ) ^ e).natDegree ≤ e := by
      refine le_trans (Polynomial.natDegree_pow_le) ?_
      have hdeg1 : (1 - Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by
        rw [show (1 - Polynomial.X : Polynomial ℚ) = -(Polynomial.X - Polynomial.C 1) by simp,
            Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
      exact le_trans (Nat.mul_le_mul_left _ hdeg1) (by omega)
    omega
  rw [hdeg_s x y hxy, mul_zero]

/-- Monomial-degree index set `{(a, b) | a + b ≤ N}` in bijection with `simplexIdx N`. -/
def monomIdx (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun ab => ab.1 + ab.2 ≤ N)

def monomIdxEquivSimplexIdx (N : ℕ) : { ab // ab ∈ monomIdx N } ≃ { ik // ik ∈ simplexIdx N } where
  toFun := fun ⟨⟨a, b⟩, hab⟩ =>
    ⟨(a, a + b), by
      rcases Finset.mem_filter.mp hab with ⟨hprod, hsum⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩⟩
  invFun := fun ⟨⟨i, k⟩, hik⟩ =>
    ⟨(i, k - i), by
      rcases Finset.mem_filter.mp hik with ⟨hprod, hle⟩
      have hk : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hprod).2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩⟩
  left_inv := fun ⟨⟨a, b⟩, _⟩ => Subtype.ext (Prod.ext rfl (by dsimp only; omega))
  right_inv := fun ⟨⟨i, k⟩, hik⟩ => by
    have hle : i ≤ k := (Finset.mem_filter.mp hik).2
    exact Subtype.ext (Prod.ext rfl (by dsimp only; omega))

/-- Uniqueness of Bernstein coordinates: `bernsteinCoeffQ N` is left-inverse to `∑ v_{ik} bernBasisPoly N i k`! -/
lemma bernsteinCoeffQ_sum_bernBasisPoly (N : ℕ) (v : ℕ × ℕ → ℚ) {i k : ℕ} (hik : i ≤ k) (hkN : k ≤ N) :
    bernsteinCoeffQ N
      (∑ ik ∈ simplexIdx N, Polynomial.C (Polynomial.C (v ik)) * bernBasisPoly N ik.1 ik.2) i k =
    v (i, k) := by
  let e := monomIdxEquivSimplexIdx N
  -- Define square matrices `A` (reconstruct) and `B` (bernsteinCoeffQ) indexed by `SIdx := { ik // ik ∈ simplexIdx N }`.
  let SIdx := { ik // ik ∈ simplexIdx N }
  let A : Matrix SIdx SIdx ℚ := fun x y =>
    let ab := (e.symm x).1
    bivCoeff (bernBasisPoly N y.1.1 y.1.2) ab.1 ab.2
  let B : Matrix SIdx SIdx ℚ := fun y x =>
    let ab := (e.symm x).1
    bernsteinCoeffQ N (sepPoly (Polynomial.X ^ ab.1) (Polynomial.X ^ ab.2)) y.1.1 y.1.2
  have hAB : A * B = 1 := by
    ext x₁ x₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    let ab1 := (e.symm x₁).1
    let ab2 := (e.symm x₂).1
    have hdeg2 : bivTotalDegLe N (sepPoly (Polynomial.X ^ ab2.1) (Polynomial.X ^ ab2.2)) := by
      have hsum2 : ab2.1 + ab2.2 ≤ N := (Finset.mem_filter.mp (e.symm x₂).2).2
      exact bivTotalDegLe_sepPoly (df := ab2.1) (dg := ab2.2) (by simp) (by simp) hsum2
    have hrec := bernBasis_reconstruct hdeg2
    have hcoeff := congrArg (fun P => bivCoeff P ab1.1 ab1.2) hrec
    rw [bivCoeff_sum, bivCoeff_monom] at hcoeff
    have hlhs : (∑ y : SIdx, A x₁ y * B y x₂) =
        ∑ ik ∈ simplexIdx N,
          bivCoeff (Polynomial.C (Polynomial.C (bernsteinCoeffQ N (sepPoly (Polynomial.X ^ ab2.1) (Polynomial.X ^ ab2.2)) ik.1 ik.2)) *
            bernBasisPoly N ik.1 ik.2) ab1.1 ab1.2 := by
      rw [← Finset.sum_coe_sort (simplexIdx N)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [bivCoeff_smul]; dsimp only [A, B, ab1, ab2]; ring
    rw [hlhs, hcoeff]
    by_cases hx : x₁ = x₂
    · subst hx; rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩]
    · rw [ite_eq_right hx]
      have hne : ab1 ≠ ab2 := fun heq => hx (e.symm.injective (Subtype.ext heq))
      rw [ite_eq_right (fun hm => hne (Prod.ext hm.1 hm.2))]
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  -- Evaluate `bernsteinCoeffQ N (∑ v_{ik} bernBasisPoly N ik)` by expanding via `B * A = 1`!
  let x0 : SIdx := ⟨(i, k), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hik⟩⟩
  rw [bernsteinCoeffQ_sum]
  simp_rw [bernsteinCoeffQ_smul]
  have hstep : ∀ ik ∈ simplexIdx N,
      bernsteinCoeffQ N (bernBasisPoly N ik.1 ik.2) i k =
      ∑ x : SIdx, B x0 x * bivCoeff (bernBasisPoly N ik.1 ik.2) (e.symm x).1.1 (e.symm x).1.2 := by
    intro ik _
    unfold bernsteinCoeffQ
    have hsum_monom :
        (∑ h ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1 - h),
          bivCoeff (bernBasisPoly N ik.1 ik.2) h l *
            (((i.descFactorial h * (k - h).descFactorial l : ℕ) : ℚ) /
              ((N.descFactorial (h + l) : ℕ) : ℚ))) =
        ∑ ab ∈ monomIdx N,
          bivCoeff (bernBasisPoly N ik.1 ik.2) ab.1 ab.2 *
            bernsteinCoeffQ N (sepPoly (Polynomial.X ^ ab.1) (Polynomial.X ^ ab.2)) i k := by
      have hsig :
          (∑ h ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1 - h),
            bivCoeff (bernBasisPoly N ik.1 ik.2) h l *
              (((i.descFactorial h * (k - h).descFactorial l : ℕ) : ℚ) /
                ((N.descFactorial (h + l) : ℕ) : ℚ))) =
          ∑ hl ∈ (Finset.range (N + 1)).sigma (fun h => Finset.range (N + 1 - h)),
            bivCoeff (bernBasisPoly N ik.1 ik.2) hl.1 hl.2 *
              (((i.descFactorial hl.1 * (k - hl.1).descFactorial hl.2 : ℕ) : ℚ) /
                ((N.descFactorial (hl.1 + hl.2) : ℕ) : ℚ)) := by
        rw [Finset.sum_sigma]
      rw [hsig]
      refine Finset.sum_bij (fun hl _ => (hl.1, hl.2)) ?_ ?_ ?_ ?_
      · intro hl hmem
        rcases Finset.mem_sigma.mp hmem with ⟨hh, hl'⟩
        have h1 := Finset.mem_range.mp hh
        have h2 := Finset.mem_range.mp hl'
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
      · intro a _ b _ h
        exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
      · intro ab hab
        rcases Finset.mem_filter.mp hab with ⟨_, hsum⟩
        exact ⟨⟨ab.1, ab.2⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩, rfl⟩
      · intro hl hmem
        rcases Finset.mem_sigma.mp hmem with ⟨hh, hl'⟩
        have h1 := Finset.mem_range.mp hh
        have h2 := Finset.mem_range.mp hl'
        rw [bernsteinCoeffQ_monom (by omega)]
    rw [hsum_monom, ← Finset.sum_coe_sort (monomIdx N)]
    refine Fintype.sum_equiv e _ _ fun ab => ?_
    dsimp only [B, x0]
    rw [Equiv.symm_apply_apply, mul_comm]
  rw [Finset.sum_congr rfl fun ik hik => by rw [hstep ik hik]]
  rw [← Finset.sum_coe_sort (simplexIdx N)]
  have hswap : (∑ y : SIdx, v y.1 * ∑ x : SIdx, B x0 x * A x y) =
      ∑ y : SIdx, v y.1 * (B * A) x0 y := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_apply]
  change (∑ y : SIdx, v y.1 * ∑ x : SIdx, B x0 x * A x y) = v (i, k)
  rw [hswap, hBA]
  simp only [Matrix.one_apply]
  rw [Finset.sum_eq_single x0]
  · simp [x0]
  · intro y _ hy; rw [ite_eq_right (Ne.symm hy), mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ x0) hnot

/-- Exact simplex Bernstein coefficient of any barycentric monomial `u^a (v - u)^b (1 - v)^e` (`a + b + e ≤ N`)! -/
theorem bernsteinCoeffQ_baryMonom {N a b e : ℕ} (h : a + b + e ≤ N) {i k : ℕ}
    (hik : i ≤ k) (hkN : k ≤ N) :
    bernsteinCoeffQ N (baryMonom a b e) i k =
      ((a.factorial * b.factorial * e.factorial * i.choose a * (k - i).choose b * (N - k).choose e : ℕ) : ℚ) /
        ((N.descFactorial (a + b + e) : ℕ) : ℚ) := by
  let Rval : ℕ × ℕ → ℚ := fun ik =>
    ((a.factorial * b.factorial * e.factorial * ik.1.choose a * (ik.2 - ik.1).choose b * (N - ik.2).choose e : ℕ) : ℚ) /
      ((N.descFactorial (a + b + e) : ℕ) : ℚ)
  suffices hsum : ∑ ik ∈ simplexIdx N, Polynomial.C (Polynomial.C (Rval ik)) * bernBasisPoly N ik.1 ik.2 =
      baryMonom a b e by
    have hcoeff := bernsteinCoeffQ_sum_bernBasisPoly N Rval hik hkN
    rwa [hsum] at hcoeff
  -- Reindex nonvanishing terms `a ≤ i`, `b ≤ k - i`, `e ≤ N - k` onto `simplexIdx (N - a - b - e)`!
  let M := N - a - b - e
  have h1_rec : ∑ ik ∈ simplexIdx M, bernBasisPoly M ik.1 ik.2 = (1 : BivPoly) := by
    have h1 := bernBasis_reconstruct (N := M) (P := (1 : BivPoly)) (by
      rw [← sepPoly_one_one]; exact bivTotalDegLe_sepPoly (df := 0) (dg := 0) (by simp) (by simp) (by omega))
    have hc1 : ∀ ik ∈ simplexIdx M, bernsteinCoeffQ M (1 : BivPoly) ik.1 ik.2 = 1 := by
      intro ik _
      have hmon := bernsteinCoeffQ_monom (N := M) (h := 0) (l := 0) (by omega) ik.1 ik.2
      simp only [pow_zero, sepPoly_one_one, add_zero, Nat.descFactorial_zero, mul_one, Nat.cast_one, div_one] at hmon
      exact hmon
    have h1_term : ∀ ik ∈ simplexIdx M,
        Polynomial.C (Polynomial.C (bernsteinCoeffQ M (1 : BivPoly) ik.1 ik.2)) * bernBasisPoly M ik.1 ik.2 =
          bernBasisPoly M ik.1 ik.2 := fun ik hik => by
      rw [hc1 ik hik, map_one, map_one, one_mul]
    rw [Finset.sum_congr rfl h1_term] at h1
    exact h1
  have hfilt : (∑ ik ∈ simplexIdx N, Polynomial.C (Polynomial.C (Rval ik)) * bernBasisPoly N ik.1 ik.2) =
      ∑ ik ∈ (simplexIdx N).filter (fun ik => a ≤ ik.1 ∧ b ≤ ik.2 - ik.1 ∧ e ≤ N - ik.2),
        Polynomial.C (Polynomial.C (Rval ik)) * bernBasisPoly N ik.1 ik.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro ⟨i', k'⟩ _ hnot
    have h0 : i'.choose a * (k' - i').choose b * (N - k').choose e = 0 := by
      by_cases ha : a ≤ i'
      · by_cases hb : b ≤ k' - i'
        · have he : ¬ e ≤ N - k' := fun he => hnot (Finset.mem_filter.mpr ⟨‹_›, ha, hb, he⟩)
          rw [Nat.choose_eq_zero_of_lt (not_le.mp he)]; simp
        · rw [Nat.choose_eq_zero_of_lt (not_le.mp hb)]; simp
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp ha)]; simp
    have hR0 : Rval (i', k') = 0 := by
      dsimp only [Rval]
      have : a.factorial * b.factorial * e.factorial * i'.choose a * (k' - i').choose b * (N - k').choose e = 0 := by
        calc _ = a.factorial * b.factorial * e.factorial * (i'.choose a * (k' - i').choose b * (N - k').choose e) := by ring
          _ = 0 := by rw [h0, mul_zero]
      rw [this]; simp
    rw [hR0]; simp
  rw [hfilt, ← mul_one (baryMonom a b e), ← h1_rec, Finset.mul_sum]
  refine Finset.sum_bij (fun ik _ => (ik.1 - a, ik.2 - a - b)) ?_ ?_ ?_ ?_
  · intro ⟨i', k'⟩ hik
    rcases Finset.mem_filter.mp hik with ⟨hsimp, ha, hb, he⟩
    have hk' : k' ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hsimp).1).2)
    have hik' : i' ≤ k' := (Finset.mem_filter.mp hsimp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by dsimp only [M]; omega), Finset.mem_range.mpr (by dsimp only [M]; omega)⟩, by dsimp only; omega⟩
  · intro ⟨i₁, k₁⟩ h₁ ⟨i₂, k₂⟩ h₂ heq
    rcases Finset.mem_filter.mp h₁ with ⟨h1s, ha1, hb1, _⟩
    rcases Finset.mem_filter.mp h₂ with ⟨h2s, ha2, hb2, _⟩
    have hik1 : i₁ ≤ k₁ := (Finset.mem_filter.mp h1s).2
    have hik2 : i₂ ≤ k₂ := (Finset.mem_filter.mp h2s).2
    have hfst : i₁ - a = i₂ - a := congrArg Prod.fst heq
    have hsnd : k₁ - a - b = k₂ - a - b := congrArg Prod.snd heq
    exact Prod.ext (by omega) (by omega)
  · intro ⟨i', k'⟩ hik
    rcases Finset.mem_filter.mp hik with ⟨hprod, hik'⟩
    have hk' : k' ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hprod).2)
    refine ⟨(i' + a, k' + a + b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by dsimp only [M] at hk'; omega), Finset.mem_range.mpr (by dsimp only [M] at hk'; omega)⟩,
      by omega⟩, by omega, by omega, by dsimp only [M] at hk'; omega⟩, Prod.ext (by omega) (by omega)⟩
  · intro ⟨i', k'⟩ hik
    rcases Finset.mem_filter.mp hik with ⟨hsimp, ha, hb, he⟩
    have hk' : k' ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hsimp).1).2)
    have hik' : i' ≤ k' := (Finset.mem_filter.mp hsimp).2
    dsimp only [Rval, bernBasisPoly, baryMonom]
    rw [← mul_assoc, ← map_mul, ← map_mul]
    have hcoeff_eq :
        ((a.factorial * b.factorial * e.factorial * i'.choose a * (k' - i').choose b * (N - k').choose e : ℕ) : ℚ) /
            ((N.descFactorial (a + b + e) : ℕ) : ℚ) *
          (((N.factorial : ℕ) : ℚ) / (((i'.factorial * (k' - i').factorial * (N - k').factorial : ℕ) : ℚ))) =
        ((M.factorial : ℕ) : ℚ) /
          ((((i' - a).factorial * (k' - a - b - (i' - a)).factorial * (M - (k' - a - b)).factorial : ℕ) : ℚ)) := by
      have he1 : k' - a - b - (i' - a) = k' - i' - b := by omega
      have he2 : M - (k' - a - b) = N - k' - e := by dsimp only [M]; omega
      rw [he1, he2]
      have hfa : i'.choose a * a.factorial * (i' - a).factorial = i'.factorial :=
        Nat.choose_mul_factorial_mul_factorial ha
      have hfb : (k' - i').choose b * b.factorial * (k' - i' - b).factorial = (k' - i').factorial :=
        Nat.choose_mul_factorial_mul_factorial hb
      have hfe : (N - k').choose e * e.factorial * (N - k' - e).factorial = (N - k').factorial :=
        Nat.choose_mul_factorial_mul_factorial he
      have hfN : M.factorial * N.descFactorial (a + b + e) = N.factorial := by
        have := Nat.factorial_mul_descFactorial h
        rwa [show N - (a + b + e) = M by dsimp only [M]; omega] at this
      have hnat :
          (a.factorial * b.factorial * e.factorial * i'.choose a * (k' - i').choose b * (N - k').choose e) * N.factorial *
            ((i' - a).factorial * (k' - i' - b).factorial * (N - k' - e).factorial) =
          M.factorial * (N.descFactorial (a + b + e) * (i'.factorial * (k' - i').factorial * (N - k').factorial)) := by
        calc _ = (i'.choose a * a.factorial * (i' - a).factorial) *
                  ((k' - i').choose b * b.factorial * (k' - i' - b).factorial) *
                  ((N - k').choose e * e.factorial * (N - k' - e).factorial) * N.factorial := by ring
          _ = i'.factorial * (k' - i').factorial * (N - k').factorial * (M.factorial * N.descFactorial (a + b + e)) := by
                rw [hfa, hfb, hfe, ← hfN]
          _ = _ := by ring
      have hne1 : ((N.descFactorial (a + b + e) : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr h))
      have hne2 : (((i'.factorial * (k' - i').factorial * (N - k').factorial : ℕ) : ℚ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by positivity)
      have hne3 : ((((i' - a).factorial * (k' - i' - b).factorial * (N - k' - e).factorial : ℕ) : ℚ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by positivity)
      have hq :
          ((a.factorial * b.factorial * e.factorial * i'.choose a * (k' - i').choose b * (N - k').choose e : ℕ) : ℚ) *
            (N.factorial : ℚ) * (((i' - a).factorial * (k' - i' - b).factorial * (N - k' - e).factorial : ℕ) : ℚ) =
          (M.factorial : ℚ) * (((N.descFactorial (a + b + e) : ℕ) : ℚ) *
            (((i'.factorial * (k' - i').factorial * (N - k').factorial : ℕ) : ℚ))) := by
        exact_mod_cast hnat
      field_simp [hne1, hne2, hne3]
      linarith
    rw [hcoeff_eq]
    have hpoly_eq :
        sepPoly (Polynomial.X ^ i') ((1 - Polynomial.X) ^ (N - k')) * (Polynomial.X - Polynomial.C Polynomial.X) ^ (k' - i') =
        sepPoly (Polynomial.X ^ a) ((1 - Polynomial.X) ^ e) * (Polynomial.X - Polynomial.C Polynomial.X) ^ b *
          (sepPoly (Polynomial.X ^ (i' - a)) ((1 - Polynomial.X) ^ (M - (k' - a - b))) *
            (Polynomial.X - Polynomial.C Polynomial.X) ^ (k' - a - b - (i' - a))) := by
      have he1 : a + (i' - a) = i' := by omega
      have he2 : e + (M - (k' - a - b)) = N - k' := by dsimp only [M]; omega
      have he3 : b + (k' - a - b - (i' - a)) = k' - i' := by omega
      symm
      calc sepPoly (Polynomial.X ^ a) ((1 - Polynomial.X) ^ e) * (Polynomial.X - Polynomial.C Polynomial.X) ^ b *
            (sepPoly (Polynomial.X ^ (i' - a)) ((1 - Polynomial.X) ^ (M - (k' - a - b))) *
              (Polynomial.X - Polynomial.C Polynomial.X) ^ (k' - a - b - (i' - a)))
          = (sepPoly (Polynomial.X ^ a) ((1 - Polynomial.X) ^ e) *
              sepPoly (Polynomial.X ^ (i' - a)) ((1 - Polynomial.X) ^ (M - (k' - a - b)))) *
            ((Polynomial.X - Polynomial.C Polynomial.X) ^ b *
              (Polynomial.X - Polynomial.C Polynomial.X) ^ (k' - a - b - (i' - a))) := by ring
        _ = sepPoly (Polynomial.X ^ i') ((1 - Polynomial.X) ^ (N - k')) *
              (Polynomial.X - Polynomial.C Polynomial.X) ^ (k' - i') := by
            rw [sepPoly_mul, ← pow_add, ← pow_add, ← pow_add, he1, he2, he3]
    rw [hpoly_eq]; ring

/-- Barycentric expansion of `sepPoly (f_poly c h) (f_poly d k)` (`h < c`, `k < d`)! -/
lemma sepPoly_f_poly_eq_sum_baryMonom {c d h k : ℕ} (hh : h < c) (_hk : k < d) :
    sepPoly (f_poly c h) (f_poly d k) =
      ∑ l ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (c - h),
        Polynomial.C (Polynomial.C ((c : ℚ) * (((c - 1).choose h : ℕ) : ℚ) *
          (d : ℚ) * (((d - 1).choose k : ℕ) : ℚ) *
          ((k.choose l : ℕ) : ℚ) * (((c - 1 - h).choose r : ℕ) : ℚ))) *
          baryMonom (h + l) (r + (k - l)) ((c - 1 - h - r) + (d - 1 - k)) := by
  have h1u : (sepPoly ((1 - Polynomial.X) ^ (c - 1 - h)) 1 : BivPoly) =
      ∑ r ∈ Finset.range (c - h),
        Polynomial.C (Polynomial.C (((c - 1 - h).choose r : ℕ) : ℚ)) *
          ((Polynomial.X - Polynomial.C Polynomial.X) ^ r * sepPoly 1 ((1 - Polynomial.X) ^ (c - 1 - h - r))) := by
    have hsplit : (1 - Polynomial.C Polynomial.X : BivPoly) =
        (Polynomial.X - Polynomial.C Polynomial.X) + (1 - Polynomial.X) := by ring
    have hLHS : sepPoly ((1 - Polynomial.X) ^ (c - 1 - h)) 1 = (1 - Polynomial.C Polynomial.X : BivPoly) ^ (c - 1 - h) := by
      unfold sepPoly; simp
    rw [hLHS, hsplit, add_pow, show c - 1 - h + 1 = c - h by omega]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hR : sepPoly 1 ((1 - Polynomial.X) ^ (c - 1 - h - r)) = (1 - Polynomial.X : BivPoly) ^ (c - 1 - h - r) := by
      unfold sepPoly; simp
    have hC : (((c - 1 - h).choose r : ℕ) : BivPoly) = Polynomial.C (Polynomial.C (((c - 1 - h).choose r : ℕ) : ℚ)) := by simp
    rw [hR, hC]; ring
  have h2v : (sepPoly 1 (Polynomial.X ^ k) : BivPoly) =
      ∑ l ∈ Finset.range (k + 1),
        Polynomial.C (Polynomial.C ((k.choose l : ℕ) : ℚ)) *
          (sepPoly (Polynomial.X ^ l) 1 * (Polynomial.X - Polynomial.C Polynomial.X) ^ (k - l)) := by
    have hsplit : (Polynomial.X : BivPoly) = Polynomial.C Polynomial.X + (Polynomial.X - Polynomial.C Polynomial.X) := by ring
    have hLHS : sepPoly 1 (Polynomial.X ^ k) = (Polynomial.X : BivPoly) ^ k := by unfold sepPoly; simp
    rw [hLHS, hsplit, add_pow]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hL : sepPoly (Polynomial.X ^ l) 1 = (Polynomial.C Polynomial.X : BivPoly) ^ l := by unfold sepPoly; simp
    have hC : ((k.choose l : ℕ) : BivPoly) = Polynomial.C (Polynomial.C ((k.choose l : ℕ) : ℚ)) := by simp
    rw [hL, hC]; ring
  have hfac : sepPoly (f_poly c h) (f_poly d k) =
      Polynomial.C (Polynomial.C ((c : ℚ) * (((c - 1).choose h : ℕ) : ℚ) * (d : ℚ) * (((d - 1).choose k : ℕ) : ℚ))) *
        (sepPoly (Polynomial.X ^ h) ((1 - Polynomial.X) ^ (d - 1 - k)) *
          sepPoly 1 (Polynomial.X ^ k) * sepPoly ((1 - Polynomial.X) ^ (c - 1 - h)) 1) := by
    unfold f_poly
    rw [sepPoly_mul, sepPoly_mul]
    simp only [mul_one]
    have h1 : Polynomial.C ((c : ℚ) * (((c - 1).choose h : ℕ) : ℚ)) * Polynomial.X ^ h * (1 - Polynomial.X) ^ (c - 1 - h) =
        Polynomial.C ((c : ℚ) * (((c - 1).choose h : ℕ) : ℚ)) * (Polynomial.X ^ h * (1 - Polynomial.X) ^ (c - 1 - h)) := by ring
    have h2 : Polynomial.C ((d : ℚ) * (((d - 1).choose k : ℕ) : ℚ)) * Polynomial.X ^ k * (1 - Polynomial.X) ^ (d - 1 - k) =
        Polynomial.C ((d : ℚ) * (((d - 1).choose k : ℕ) : ℚ)) * ((1 - Polynomial.X) ^ (d - 1 - k) * Polynomial.X ^ k) := by ring
    rw [h1, h2, sepPoly_smul_left, sepPoly_smul_right, ← mul_assoc, ← map_mul, ← map_mul]
    congr 1; congr 1; congr 1; ring
  rw [hfac, h2v, h1u]
  conv_lhs =>
    arg 2
    arg 1
    rw [Finset.mul_sum]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold baryMonom
  have hprod : sepPoly (Polynomial.X ^ h) ((1 - Polynomial.X) ^ (d - 1 - k)) *
      sepPoly (Polynomial.X ^ l) 1 * sepPoly 1 ((1 - Polynomial.X) ^ (c - 1 - h - r)) =
      sepPoly (Polynomial.X ^ (h + l)) ((1 - Polynomial.X) ^ ((c - 1 - h - r) + (d - 1 - k))) := by
    rw [sepPoly_mul, sepPoly_mul, ← pow_add, mul_one, mul_one, mul_comm ((1 - Polynomial.X) ^ (d - 1 - k)), ← pow_add]
  have hpow : (Polynomial.X - Polynomial.C Polynomial.X : BivPoly) ^ (k - l) *
      (Polynomial.X - Polynomial.C Polynomial.X) ^ r =
      (Polynomial.X - Polynomial.C Polynomial.X) ^ (r + (k - l)) := by
    rw [← pow_add, add_comm]
  rw [← hprod, ← hpow]
  simp only [map_mul]
  ring

/-! ### Exact BlockColoring Counting Helpers -/

lemma card_remove_blocks_st {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (R : Finset (Fin L.length)) :
    let m := ∑ B ∈ R, L[B.val]
    let cnt' : Fin L.length → ℕ := fun C => if C ∈ R then 0 else L[C.val]
    Fintype.card (GenColoring (Fin (n - m)) cnt') * n.descFactorial m =
      Fintype.card (LabeledWord L hsum) * ∏ B ∈ R, (L[B.val]).factorial := by
  intro m cnt'
  have hsumL : (∑ C : Fin L.length, L[C.val]) = n := by
    simpa [Fin.sum_univ_def, List.sum_ofFn] using hsum
  have hm_le : m ≤ n := by
    have h1 := Finset.sum_le_sum_of_subset (f := fun C : Fin L.length => L[C.val]) (Finset.subset_univ R)
    omega
  have hsum_cnt' : (∑ C : Fin L.length, cnt' C) = Fintype.card (Fin (n - m)) := by
    rw [Fintype.card_fin]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun C : Fin L.length => C ∈ R) (fun C => L[C.val])).symm
    have h1 : (Finset.univ.filter (fun C : Fin L.length => C ∈ R)) = R := by ext C; simp
    rw [h1, hsumL] at hsplit
    have h2 : ∑ C : Fin L.length, cnt' C = ∑ C ∈ Finset.univ.filter (fun C => C ∉ R), L[C.val] := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun C => C ∈ R) cnt']
      have ha : ∑ C ∈ Finset.univ.filter (fun C => C ∈ R), cnt' C = 0 :=
        Finset.sum_eq_zero fun C hC => ite_eq_left (Finset.mem_filter.mp hC).2
      have hb : ∑ C ∈ Finset.univ.filter (fun C => C ∉ R), cnt' C =
          ∑ C ∈ Finset.univ.filter (fun C => C ∉ R), L[C.val] :=
        Finset.sum_congr rfl fun C hC => ite_eq_right (Finset.mem_filter.mp hC).2
      rw [ha, zero_add, hb]
    omega
  have hc1 := card_genColoring_mul_prod_fact (Fin (n - m)) cnt' hsum_cnt'
  rw [Fintype.card_fin] at hc1
  have hc2 := card_labeledWord_mul_prod_fact L hsum
  have hprod : (∏ C : Fin L.length, (L[C.val]).factorial) =
      (∏ B ∈ R, (L[B.val]).factorial) * ∏ C : Fin L.length, (cnt' C).factorial := by
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun C : Fin L.length => C ∈ R)
      (fun C => (L[C.val]).factorial)]
    have h1 : Finset.univ.filter (fun C : Fin L.length => C ∈ R) = R := by ext C; simp
    rw [h1]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun C : Fin L.length => C ∈ R)
      (fun C => (cnt' C).factorial)]
    have ha : ∏ C ∈ Finset.univ.filter (fun C : Fin L.length => C ∈ R), (cnt' C).factorial = 1 :=
      Finset.prod_eq_one fun C hC => by simp [cnt', (Finset.mem_filter.mp hC).2]
    have hb : ∏ C ∈ Finset.univ.filter (fun C : Fin L.length => C ∉ R), (cnt' C).factorial =
        ∏ C ∈ Finset.univ.filter (fun C : Fin L.length => C ∉ R), (L[C.val]).factorial :=
      Finset.prod_congr rfl fun C hC => by simp [cnt', (Finset.mem_filter.mp hC).2]
    rw [ha, one_mul, hb]
  have hpos : 0 < ∏ C : Fin L.length, (cnt' C).factorial := Finset.prod_pos fun C _ => Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hd := Nat.factorial_mul_descFactorial hm_le
  calc Fintype.card (GenColoring (Fin (n - m)) cnt') * n.descFactorial m * ∏ C, (cnt' C).factorial
      = (Fintype.card (GenColoring (Fin (n - m)) cnt') * ∏ C, (cnt' C).factorial) * n.descFactorial m := by ring
    _ = (n - m).factorial * n.descFactorial m := by rw [hc1]
    _ = n.factorial := hd
    _ = Fintype.card (LabeledWord L hsum) * ∏ C : Fin L.length, (L[C.val]).factorial := hc2.symm
    _ = Fintype.card (LabeledWord L hsum) * (∏ B ∈ R, (L[B.val]).factorial) * ∏ C, (cnt' C).factorial := by
        rw [hprod]; ring

lemma card_colorings_exact_blocks_st {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (R : Finset (Fin L.length)) (S : Finset (Fin n)) (f : S → Fin L.length)
    (hused : ∀ C : Fin L.length, (Finset.univ.filter (fun k : S => f k = C)).card = if C ∈ R then L[C.val] else 0) :
    let m := ∑ B ∈ R, L[B.val]
    let cnt' : Fin L.length → ℕ := fun C => if C ∈ R then 0 else L[C.val]
    ((Finset.univ : Finset (BlockColoring (n := n) L)).filter (fun c => ∀ k : S, c.1 k.1 = f k)).card =
      Fintype.card (GenColoring (Fin (n - m)) cnt') := by
  intro m cnt'
  have hsumL : (∑ C : Fin L.length, L[C.val]) = Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; simpa [Fin.sum_univ_def, List.sum_ofFn] using hsum
  have hle : ∀ C : Fin L.length, (Finset.univ.filter (fun k : S => f k = C)).card ≤ L[C.val] := by
    intro C; rw [hused C]; split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have hScard : S.card = m := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset S))
      (t := (Finset.univ : Finset (Fin L.length))) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_coe] at h1
    rw [h1, Finset.sum_congr rfl fun C _ => hused C, ← Finset.sum_filter]
    have h2 : Finset.univ.filter (fun C : Fin L.length => C ∈ R) = R := by ext C; simp
    rw [h2]
  have hcard_f : ((Finset.univ : Finset (BlockColoring (n := n) L)).filter (fun c => ∀ k : S, c.1 k.1 = f k)).card =
      Fintype.card { c : BlockColoring (n := n) L // ∀ k : S, c.1 k.1 = f k } := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨c, hc⟩ => ⟨c, (Finset.mem_filter.mp hc).2⟩
        invFun := fun ⟨c, hc⟩ => ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hcard_f]
  have hc1 := card_genColoring_restrict (fun C : Fin L.length => L[C.val]) hsumL S f hle
  rw [Fintype.card_fin, hScard] at hc1
  have hcnt_eq : ∀ C : Fin L.length, L[C.val] - (Finset.univ.filter (fun k : S => f k = C)).card = cnt' C := by
    intro C; rw [hused C]; dsimp only [cnt']; split_ifs <;> simp
  rw [Finset.prod_congr rfl fun C _ => by rw [hcnt_eq C]] at hc1
  have hsum_cnt' : (∑ C : Fin L.length, cnt' C) = Fintype.card (Fin (n - m)) := by
    rw [Fintype.card_fin]
    have hadd : (∑ C : Fin L.length, cnt' C) + S.card = n := by
      have h1 : (∑ C : Fin L.length, (Finset.univ.filter (fun k : S => f k = C)).card) = S.card := by
        have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset S))
          (t := (Finset.univ : Finset (Fin L.length))) (fun _ _ => Finset.mem_univ _)
        simpa [Fintype.card_coe] using h.symm
      rw [← h1, ← Finset.sum_add_distrib]
      have hall : ∀ C : Fin L.length, cnt' C + (Finset.univ.filter (fun k : S => f k = C)).card = L[C.val] := by
        intro C; rw [← hcnt_eq C]; exact Nat.sub_add_cancel (hle C)
      rw [Finset.sum_congr rfl fun C _ => hall C]
      simpa [Fintype.card_fin] using hsumL
    omega
  have hc2 := card_genColoring_mul_prod_fact (Fin (n - m)) cnt' hsum_cnt'
  rw [Fintype.card_fin] at hc2
  have hpos : 0 < ∏ C : Fin L.length, (cnt' C).factorial := Finset.prod_pos fun C _ => Nat.factorial_pos _
  exact Nat.eq_of_mul_eq_mul_right hpos (hc1.trans hc2.symm)

/-- Helper: `s.1 (blockElem A h) = x` iff the associated coloring `c = labeledWordEquivColoring s`
has `c x = A` and exactly `h` positions `< x` have color `A`. -/
lemma labeledWord_place_eq_iff {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (s : LabeledWord L hsum) (A : Fin L.length) (h : ℕ) (hh : h < L[A.val]) (x : Fin n) :
    s.1 (blockElem L hsum A h hh) = x ↔
      (labeledWordEquivColoring L hsum s).1 x = A ∧
      (Finset.univ.filter (fun m : Fin n => m < x ∧ (labeledWordEquivColoring L hsum s).1 m = A)).card = h := by
  let c := (labeledWordEquivColoring L hsum s).1
  rcases labeledWord_inv_eq_blockElem L hsum s x with ⟨hr, hinv⟩
  constructor
  · intro heq
    have hinv_eq : s.1⁻¹ x = blockElem L hsum A h hh := by
      rw [← heq]; exact s.1.symm_apply_apply _
    have hcA : c x = A := by
      change (labeledWordEquivColoring L hsum s).1 x = A
      rw [labeledWordEquivColoring_apply, hinv_eq, blockOf_blockElem]
    refine ⟨hcA, ?_⟩
    rw [hinv_eq] at hinv
    have hr' : (Finset.univ.filter (fun m : Fin n => m < x ∧ c m = A)).card < L[A.val] := by
      simpa [c, hcA] using hr
    have hbe : blockElem L hsum A h hh = blockElem L hsum A (Finset.univ.filter (fun m : Fin n => m < x ∧ c m = A)).card hr' := by
      rw [hinv]
      congr 1; simp [c, hcA]
    exact ((blockElem_eq_iff L hsum A hh hr').mp hbe).symm
  · rintro ⟨hcA, hcard⟩
    have hbe : blockElem L hsum (c x) (Finset.univ.filter (fun m : Fin n => m < x ∧ c m = c x)).card hr =
        blockElem L hsum A h hh := by
      have hcA' : c x = A := hcA
      have hcard' : (Finset.univ.filter (fun m : Fin n => m < x ∧ c m = c x)).card = h := by
        simpa only [c, hcA'] using hcard
      subst hcA'; congr 1
    rw [hbe] at hinv
    calc s.1 (blockElem L hsum A h hh) = s.1 (s.1⁻¹ x) := by rw [hinv]
      _ = x := s.1.apply_symm_apply x

/-- Helper: `n.descFactorial (2 + m) = n * (n - 1) * (n - 2).descFactorial m`. -/
lemma descFactorial_two_add (n m : ℕ) :
    n.descFactorial (2 + m) = n * (n - 1) * (n - 2).descFactorial m := by
  induction m with
  | zero =>
      rw [add_zero, show (2 : ℕ) = 1 + 1 by rfl, Nat.descFactorial_succ, Nat.descFactorial_one,
          Nat.descFactorial_zero]
      ring
  | succ m ih =>
      rw [show 2 + (m + 1) = (2 + m) + 1 by omega, Nat.descFactorial_succ, Nat.descFactorial_succ, ih,
          show n - (2 + m) = n - 2 - m by omega]
      ring

/-- Helper: counting disjoint subset pairs `(U, V)` inside a finite set `I` of given sizes `a, b`. -/
lemma card_disjoint_pairs_powersetCard {α : Type*} [DecidableEq α] (I : Finset α) (a b : ℕ) :
    ((I.powersetCard a ×ˢ I.powersetCard b).filter (fun UV => Disjoint UV.1 UV.2)).card =
      I.card.choose (a + b) * (a + b).choose a := by
  -- Bijection `(U, V) ↦ (U ∪ V, U)` onto `Σ W ∈ I.powersetCard (a + b), W.powersetCard a`!
  have h1 : ((I.powersetCard a ×ˢ I.powersetCard b).filter (fun UV => Disjoint UV.1 UV.2)).card =
      (I.powersetCard (a + b)).sum (fun W => (W.powersetCard a).card) := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun UV _ => ⟨UV.1 ∪ UV.2, UV.1⟩) ?_ ?_ ?_
    · intro ⟨U, V⟩ hUV
      rcases Finset.mem_filter.mp hUV with ⟨hprod, hdisj⟩
      rcases Finset.mem_product.mp hprod with ⟨hU, hV⟩
      rcases Finset.mem_powersetCard.mp hU with ⟨hUI, hUc⟩
      rcases Finset.mem_powersetCard.mp hV with ⟨hVI, hVc⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset hUI hVI, ?_⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, hUc⟩⟩
      rw [Finset.card_union_of_disjoint hdisj, hUc, hVc]
    · intro ⟨U₁, V₁⟩ h₁ ⟨U₂, V₂⟩ h₂ heq
      have hdisj1 : Disjoint U₁ V₁ := (Finset.mem_filter.mp h₁).2
      have hdisj2 : Disjoint U₂ V₂ := (Finset.mem_filter.mp h₂).2
      have hW : U₁ ∪ V₁ = U₂ ∪ V₂ := congrArg Sigma.fst heq
      have hU : U₁ = U₂ := by
        have := congrArg (fun x : Σ _ : Finset α, Finset α => x.2) heq; exact this
      have hV : V₁ = V₂ := by
        rw [← Finset.union_sdiff_cancel_left hdisj1, ← Finset.union_sdiff_cancel_left hdisj2, hW, hU]
      exact Prod.ext hU hV
    · intro ⟨W, U⟩ hWU
      rcases Finset.mem_sigma.mp hWU with ⟨hW, hU⟩
      rcases Finset.mem_powersetCard.mp hW with ⟨hWI, hWc⟩
      rcases Finset.mem_powersetCard.mp hU with ⟨hUW, hUc⟩
      refine ⟨(U, W \ U), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hUW.trans hWI, hUc⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans hWI, by rw [Finset.card_sdiff_of_subset hUW, hWc, hUc]; omega⟩⟩,
        Finset.disjoint_sdiff⟩, ?_⟩
      exact Sigma.ext (Finset.union_sdiff_of_subset hUW) HEq.rfl
  rw [h1]
  have h2 : ∀ W ∈ I.powersetCard (a + b), (W.powersetCard a).card = (a + b).choose a := by
    intro W hW
    rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp hW).2]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

/-- Exact count of labeled words placing `(A, h)` at `q.1.1` and `(A, k)` (`h < k`) at `q.1.2`! -/
lemma colVec_same_block_eq_bernsteinVec {n : ℕ} (hn : 2 ≤ n) (L : List ℕ) (hsum : L.sum = n)
    (eps : ℝ) (A : Fin L.length) {h k : ℕ} (hh : h < L[A.val]) (hk : k < L[A.val]) (hhk : h < k)
    (p : PairIdx n) (hp1 : p.1.1 = blockElem L hsum A h hh) (hp2 : p.1.2 = blockElem L hsum A k hk) :
    let c := L[A.val]
    let M := Fintype.card (LabeledWord L hsum)
    let P_same : BivPoly :=
      Polynomial.C (Polynomial.C (((c.factorial : ℕ) : ℚ) /
        (((h.factorial * (k - h - 1).factorial * (c - 1 - k).factorial : ℕ) : ℚ)))) *
        baryMonom h (k - h - 1) (c - 1 - k)
    colVec L hsum eps p = ((M : ℝ) / ((n * (n - 1) : ℕ) : ℝ)) • bernsteinVec hn P_same := by
  intro c M P_same
  have hc_le_n : c ≤ n := by
    have hsumL : (∑ C : Fin L.length, L[C.val]) = n := by simpa [Fin.sum_univ_def, List.sum_ofFn] using hsum
    have hle := Finset.single_le_sum (f := fun C : Fin L.length => L[C.val]) (fun _ _ => Nat.zero_le _) (Finset.mem_univ A)
    omega
  funext q
  -- Backward event `s p.1.1 = q.1.2 ∧ s p.1.2 = q.1.1` is empty because `s` is increasing on block `A`.
  have hcol_nat : colVec L hsum eps p q =
      (((Finset.univ : Finset (LabeledWord L hsum)).filter
        (fun s => s.1 p.1.1 = q.1.1 ∧ s.1 p.1.2 = q.1.2)).card : ℝ) := by
    unfold colVec
    have hterm : ∀ s : LabeledWord L hsum,
        (if s.1 p.1.1 = q.1.1 ∧ s.1 p.1.2 = q.1.2 then (1 : ℝ)
         else if s.1 p.1.1 = q.1.2 ∧ s.1 p.1.2 = q.1.1 then eps else 0) =
        if s.1 p.1.1 = q.1.1 ∧ s.1 p.1.2 = q.1.2 then (1 : ℝ) else 0 := by
      intro s
      split_ifs with h1 h2
      · rfl
      · exfalso
        have hblk : blockOf L hsum p.1.1 = blockOf L hsum p.1.2 := by
          rw [hp1, hp2, blockOf_blockElem, blockOf_blockElem]
        have hlt := s.2 p.1.1 p.1.2 hblk p.2
        rw [h2.1, h2.2] at hlt
        exact lt_asymm q.2 hlt
      · rfl
    rw [Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_boole]
  rw [hcol_nat]
  -- Count matching `BlockColoring`s via the three intervals `I0 = {m < q.1.1}`, `I1 = {q.1.1 < m < q.1.2}`, `I2 = {q.1.2 < m}`.
  let i := q.1.1.val
  let j := q.1.2.val
  let kpos := j - 1
  let N := n - 2
  have hik : i ≤ kpos := by have := q.2; omega
  have hkN : kpos ≤ N := by have := q.1.2.isLt; have := q.2; omega
  let I0 : Finset (Fin n) := Finset.univ.filter (fun m => m < q.1.1)
  let I1 : Finset (Fin n) := Finset.univ.filter (fun m => q.1.1 < m ∧ m < q.1.2)
  let I2 : Finset (Fin n) := Finset.univ.filter (fun m => q.1.2 < m)
  have hI0 : I0.card = i := by
    have heq : I0 = Finset.Iio q.1.1 := by ext m; simp [I0]
    rw [heq, Fin.card_Iio]
  have hI1 : I1.card = kpos - i := by
    have heq : I1 = Finset.Ioo q.1.1 q.1.2 := by ext m; simp [I1, Finset.mem_Ioo]
    rw [heq, Fin.card_Ioo]; dsimp only [kpos, i, j]; omega
  have hI2 : I2.card = N - kpos := by
    have heq : I2 = Finset.Ioi q.1.2 := by ext m; simp [I2]
    rw [heq, Fin.card_Ioi]; dsimp only [N, kpos, j]; have := q.2; omega
  -- Transfer to `BlockColoring` via `labeledWordEquivColoring` and fiber over `(S0, S1, S2)` = positions of color `A` in `I0, I1, I2`!
  let cnt' : Fin L.length → ℕ := fun C => if C = A then 0 else L[C.val]
  let remCard := Fintype.card (GenColoring (Fin (n - c)) cnt')
  have hcount : ((Finset.univ : Finset (LabeledWord L hsum)).filter
        (fun s => s.1 p.1.1 = q.1.1 ∧ s.1 p.1.2 = q.1.2)).card =
      i.choose h * (kpos - i).choose (k - h - 1) * (N - kpos).choose (c - 1 - k) * remCard := by
    let e := labeledWordEquivColoring L hsum
    let T_col := (Finset.univ : Finset (BlockColoring (n := n) L)).filter (fun col =>
      col.1 q.1.1 = A ∧ col.1 q.1.2 = A ∧
      (I0.filter (fun m => col.1 m = A)).card = h ∧
      (I1.filter (fun m => col.1 m = A)).card = k - h - 1)
    have hbij_e : ((Finset.univ : Finset (LabeledWord L hsum)).filter
        (fun s => s.1 p.1.1 = q.1.1 ∧ s.1 p.1.2 = q.1.2)).card = T_col.card := by
      refine Finset.card_bij (fun s _ => e s) ?_ ?_ ?_
      · intro s hs
        rcases (Finset.mem_filter.mp hs).2 with ⟨hs1, hs2⟩
        rw [hp1, labeledWord_place_eq_iff] at hs1
        rw [hp2, labeledWord_place_eq_iff] at hs2
        have hI0_eq : I0.filter (fun m => (e s).1 m = A) =
            Finset.univ.filter (fun m => m < q.1.1 ∧ (e s).1 m = A) := by
          ext m; simp [I0]
        have hsplit : (Finset.univ.filter (fun m : Fin n => m < q.1.2 ∧ (e s).1 m = A)) =
            (I0.filter (fun m => (e s).1 m = A)) ∪ {q.1.1} ∪ (I1.filter (fun m => (e s).1 m = A)) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_singleton, I0, I1]
          constructor
          · rintro ⟨hm2, hcm⟩
            rcases lt_trichotomy m q.1.1 with hlt | rfl | hgt
            · left; left; exact ⟨hlt, hcm⟩
            · left; right; rfl
            · right; exact ⟨⟨hgt, hm2⟩, hcm⟩
          · rintro ((⟨h1, hcm⟩ | rfl) | ⟨⟨_, h2⟩, hcm⟩)
            · exact ⟨lt_trans h1 q.2, hcm⟩
            · exact ⟨q.2, hs1.1⟩
            · exact ⟨h2, hcm⟩
        have hd1 : Disjoint (I0.filter (fun m => (e s).1 m = A)) ({q.1.1} : Finset (Fin n)) := by
          rw [Finset.disjoint_singleton_right]; simp [I0]
        have hd2 : Disjoint ((I0.filter (fun m => (e s).1 m = A)) ∪ {q.1.1})
            (I1.filter (fun m => (e s).1 m = A)) := by
          rw [Finset.disjoint_left]; intro m hm1 hm2
          have hgt := (Finset.mem_filter.mp (Finset.mem_filter.mp hm2).1).2.1
          rcases Finset.mem_union.mp hm1 with h1 | h1
          · exact lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 hgt
          · rw [Finset.mem_singleton.mp h1] at hgt; exact lt_irrefl _ hgt
        have hcard2 := hs2.2
        rw [hsplit, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
            Finset.card_singleton, hI0_eq, hs1.2] at hcard2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1.1, hs2.1, hI0_eq.symm ▸ hs1.2, by omega⟩
      · intro s₁ _ s₂ _ heq; exact e.injective heq
      · intro col hcol
        rcases (Finset.mem_filter.mp hcol).2 with ⟨hc1, hc2, hc0, hc1'⟩
        refine ⟨e.symm col, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply col⟩
        · rw [hp1, labeledWord_place_eq_iff, e.apply_symm_apply]
          refine ⟨hc1, ?_⟩
          have hI0_eq : Finset.univ.filter (fun m => m < q.1.1 ∧ col.1 m = A) = I0.filter (fun m => col.1 m = A) := by
            ext m; simp [I0]
          rw [hI0_eq, hc0]
        · rw [hp2, labeledWord_place_eq_iff, e.apply_symm_apply]
          refine ⟨hc2, ?_⟩
          have hsplit : (Finset.univ.filter (fun m : Fin n => m < q.1.2 ∧ col.1 m = A)) =
              (I0.filter (fun m => col.1 m = A)) ∪ {q.1.1} ∪ (I1.filter (fun m => col.1 m = A)) := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_singleton, I0, I1]
            constructor
            · rintro ⟨hm2, hcm⟩
              rcases lt_trichotomy m q.1.1 with hlt | rfl | hgt
              · left; left; exact ⟨hlt, hcm⟩
              · left; right; rfl
              · right; exact ⟨⟨hgt, hm2⟩, hcm⟩
            · rintro ((⟨h1, hcm⟩ | rfl) | ⟨⟨_, h2⟩, hcm⟩)
              · exact ⟨lt_trans h1 q.2, hcm⟩
              · exact ⟨q.2, hc1⟩
              · exact ⟨h2, hcm⟩
          have hd1 : Disjoint (I0.filter (fun m => col.1 m = A)) ({q.1.1} : Finset (Fin n)) := by
            rw [Finset.disjoint_singleton_right]; simp [I0]
          have hd2 : Disjoint ((I0.filter (fun m => col.1 m = A)) ∪ {q.1.1})
              (I1.filter (fun m => col.1 m = A)) := by
            rw [Finset.disjoint_left]; intro m hm1 hm2
            have hgt := (Finset.mem_filter.mp (Finset.mem_filter.mp hm2).1).2.1
            rcases Finset.mem_union.mp hm1 with h1 | h1
            · exact lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 hgt
            · rw [Finset.mem_singleton.mp h1] at hgt; exact lt_irrefl _ hgt
          rw [hsplit, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
              Finset.card_singleton, hc0, hc1']
          omega
    rw [hbij_e]
    -- Fiber `T_col` over triples `(S0, S1, S2) ∈ I0.powersetCard h × I1.powersetCard (k-h-1) × I2.powersetCard (c-1-k)`!
    let P_tri := (I0.powersetCard h ×ˢ I1.powersetCard (k - h - 1)) ×ˢ I2.powersetCard (c - 1 - k)
    have hfiber : T_col.card = ∑ tri ∈ P_tri,
        (T_col.filter (fun col =>
          I0.filter (fun m => col.1 m = A) = tri.1.1 ∧
          I1.filter (fun m => col.1 m = A) = tri.1.2 ∧
          I2.filter (fun m => col.1 m = A) = tri.2)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun col : BlockColoring (n := n) L =>
          ((I0.filter (fun m => col.1 m = A), I1.filter (fun m => col.1 m = A)), I2.filter (fun m => col.1 m = A)))
          (t := P_tri)]
      · refine Finset.sum_congr rfl fun tri _ => ?_
        congr 1; ext col; simp [Prod.ext_iff, and_assoc]
      · intro col hcol
        rcases (Finset.mem_filter.mp hcol).2 with ⟨hc1, hc2, hc0, hc1'⟩
        have hA_split : Finset.univ.filter (fun m : Fin n => col.1 m = A) =
            (I0.filter (fun m => col.1 m = A)) ∪ {q.1.1} ∪
            (I1.filter (fun m => col.1 m = A)) ∪ {q.1.2} ∪ (I2.filter (fun m => col.1 m = A)) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_singleton, I0, I1, I2]
          constructor
          · intro hcm
            rcases lt_trichotomy m q.1.1 with h1 | rfl | h1
            · left; left; left; left; exact ⟨h1, hcm⟩
            · left; left; left; right; rfl
            · rcases lt_trichotomy m q.1.2 with h2 | rfl | h2
              · left; left; right; exact ⟨⟨h1, h2⟩, hcm⟩
              · left; right; rfl
              · right; exact ⟨h2, hcm⟩
          · rintro ((((⟨_, hcm⟩ | rfl) | ⟨_, hcm⟩) | rfl) | ⟨_, hcm⟩) <;> assumption
        have htot : (Finset.univ.filter (fun m : Fin n => col.1 m = A)).card = c := col.2 A
        have hcard_sum : (Finset.univ.filter (fun m : Fin n => col.1 m = A)).card =
            (I0.filter (fun m => col.1 m = A)).card + 1 +
            (I1.filter (fun m => col.1 m = A)).card + 1 + (I2.filter (fun m => col.1 m = A)).card := by
          rw [hA_split]
          have d1 : Disjoint (I0.filter (fun m => col.1 m = A)) {q.1.1} := by
            rw [Finset.disjoint_singleton_right]; simp [I0]
          have d2 : Disjoint ((I0.filter (fun m => col.1 m = A)) ∪ {q.1.1}) (I1.filter (fun m => col.1 m = A)) := by
            rw [Finset.disjoint_left]; intro m h1 h2
            have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
            rcases Finset.mem_union.mp h1 with h1 | h1
            · exact lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 hm
            · rw [Finset.mem_singleton.mp h1] at hm; exact lt_irrefl _ hm
          have d3 : Disjoint ((I0.filter (fun m => col.1 m = A)) ∪ {q.1.1} ∪ (I1.filter (fun m => col.1 m = A))) {q.1.2} := by
            rw [Finset.disjoint_singleton_right]
            intro hm
            rcases Finset.mem_union.mp hm with hm | hm
            · rcases Finset.mem_union.mp hm with hm | hm
              · exact lt_asymm q.2 (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
              · exact ne_of_gt q.2 (Finset.mem_singleton.mp hm)
            · exact lt_irrefl _ (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.2
          have d4 : Disjoint ((I0.filter (fun m => col.1 m = A)) ∪ {q.1.1} ∪ (I1.filter (fun m => col.1 m = A)) ∪ {q.1.2})
              (I2.filter (fun m => col.1 m = A)) := by
            rw [Finset.disjoint_left]; intro m h1 h2
            have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
            rcases Finset.mem_union.mp h1 with h1 | h1
            · rcases Finset.mem_union.mp h1 with h1 | h1
              · rcases Finset.mem_union.mp h1 with h1 | h1
                · exact lt_asymm (lt_trans (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 q.2) hm
                · rw [Finset.mem_singleton.mp h1] at hm; exact lt_asymm q.2 hm
              · exact lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2 hm
            · rw [Finset.mem_singleton.mp h1] at hm; exact lt_irrefl _ hm
          rw [Finset.card_union_of_disjoint d4, Finset.card_union_of_disjoint d3,
              Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
              Finset.card_singleton, Finset.card_singleton]
        have hc2' : (I2.filter (fun m => col.1 m = A)).card = c - 1 - k := by omega
        exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hc0⟩,
           Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hc1'⟩⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hc2'⟩⟩
    rw [hfiber]
    have hconst : ∀ tri ∈ P_tri,
        (T_col.filter (fun col =>
          I0.filter (fun m => col.1 m = A) = tri.1.1 ∧
          I1.filter (fun m => col.1 m = A) = tri.1.2 ∧
          I2.filter (fun m => col.1 m = A) = tri.2)).card = remCard := by
      intro ⟨⟨S0, S1⟩, S2⟩ htri
      rcases Finset.mem_product.mp htri with ⟨h01, h2⟩
      rcases Finset.mem_product.mp h01 with ⟨h0, h1⟩
      rcases Finset.mem_powersetCard.mp h0 with ⟨hS0_sub, hS0_c⟩
      rcases Finset.mem_powersetCard.mp h1 with ⟨hS1_sub, hS1_c⟩
      rcases Finset.mem_powersetCard.mp h2 with ⟨hS2_sub, hS2_c⟩
      let S : Finset (Fin n) := S0 ∪ {q.1.1} ∪ S1 ∪ {q.1.2} ∪ S2
      have hScard : S.card = c := by
        have d1 : Disjoint S0 {q.1.1} := by
          rw [Finset.disjoint_singleton_right]; intro hm
          exact lt_irrefl _ (Finset.mem_filter.mp (hS0_sub hm)).2
        have d2 : Disjoint (S0 ∪ {q.1.1}) S1 := by
          rw [Finset.disjoint_left]; intro m hm1 hm2
          have hgt := (Finset.mem_filter.mp (hS1_sub hm2)).2.1
          rcases Finset.mem_union.mp hm1 with h1' | h1'
          · exact lt_asymm (Finset.mem_filter.mp (hS0_sub h1')).2 hgt
          · rw [Finset.mem_singleton.mp h1'] at hgt; exact lt_irrefl _ hgt
        have d3 : Disjoint (S0 ∪ {q.1.1} ∪ S1) {q.1.2} := by
          rw [Finset.disjoint_singleton_right]; intro hm
          rcases Finset.mem_union.mp hm with hm | hm
          · rcases Finset.mem_union.mp hm with hm | hm
            · exact lt_asymm q.2 (Finset.mem_filter.mp (hS0_sub hm)).2
            · exact ne_of_gt q.2 (Finset.mem_singleton.mp hm)
          · exact lt_irrefl _ (Finset.mem_filter.mp (hS1_sub hm)).2.2
        have d4 : Disjoint (S0 ∪ {q.1.1} ∪ S1 ∪ {q.1.2}) S2 := by
          rw [Finset.disjoint_left]; intro m hm1 hm2
          have hgt := (Finset.mem_filter.mp (hS2_sub hm2)).2
          rcases Finset.mem_union.mp hm1 with hm1 | hm1
          · rcases Finset.mem_union.mp hm1 with hm1 | hm1
            · rcases Finset.mem_union.mp hm1 with hm1 | hm1
              · exact lt_asymm (lt_trans (Finset.mem_filter.mp (hS0_sub hm1)).2 q.2) hgt
              · rw [Finset.mem_singleton.mp hm1] at hgt; exact lt_asymm q.2 hgt
            · exact lt_asymm (Finset.mem_filter.mp (hS1_sub hm1)).2.2 hgt
          · rw [Finset.mem_singleton.mp hm1] at hgt; exact lt_irrefl _ hgt
        dsimp only [S]
        rw [Finset.card_union_of_disjoint d4, Finset.card_union_of_disjoint d3,
            Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
            Finset.card_singleton, Finset.card_singleton, hS0_c, hS1_c, hS2_c]
        omega
      have heq_set : T_col.filter (fun col =>
            I0.filter (fun m => col.1 m = A) = S0 ∧
            I1.filter (fun m => col.1 m = A) = S1 ∧
            I2.filter (fun m => col.1 m = A) = S2) =
          (Finset.univ : Finset (BlockColoring (n := n) L)).filter (fun col => ∀ x : S, col.1 x.1 = A) := by
        ext col
        simp only [T_col, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hc1, hc2, _, _⟩, h0', h1', h2'⟩ ⟨x, hx⟩
          change col.1 x = A
          dsimp only [S] at hx
          rcases Finset.mem_union.mp hx with hx | hx
          · rcases Finset.mem_union.mp hx with hx | hx
            · rcases Finset.mem_union.mp hx with hx | hx
              · rcases Finset.mem_union.mp hx with hx | hx
                · rw [← h0'] at hx; exact (Finset.mem_filter.mp hx).2
                · rw [Finset.mem_singleton.mp hx]; exact hc1
              · rw [← h1'] at hx; exact (Finset.mem_filter.mp hx).2
            · rw [Finset.mem_singleton.mp hx]; exact hc2
          · rw [← h2'] at hx; exact (Finset.mem_filter.mp hx).2
        · intro hall
          have hsub : S ⊆ Finset.univ.filter (fun m => col.1 m = A) :=
            fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall ⟨m, hm⟩⟩
          have hfeq : S = Finset.univ.filter (fun m => col.1 m = A) :=
            Finset.eq_of_subset_of_card_le hsub (by rw [col.2 A, hScard])
          have hiff : ∀ m : Fin n, col.1 m = A ↔ m ∈ S := fun m => by
            rw [hfeq]; simp
          have h0' : I0.filter (fun m => col.1 m = A) = S0 := by
            ext m; simp only [Finset.mem_filter, hiff]
            constructor
            · rintro ⟨hm0, hmS⟩
              have hlt := (Finset.mem_filter.mp hm0).2
              dsimp only [S] at hmS
              rcases Finset.mem_union.mp hmS with h | h
              · rcases Finset.mem_union.mp h with h | h
                · rcases Finset.mem_union.mp h with h | h
                  · rcases Finset.mem_union.mp h with h | h
                    · exact h
                    · rw [Finset.mem_singleton.mp h] at hlt; exact absurd hlt (lt_irrefl _)
                  · exact absurd hlt (lt_asymm (Finset.mem_filter.mp (hS1_sub h)).2.1)
                · rw [Finset.mem_singleton.mp h] at hlt; exact absurd hlt (lt_asymm q.2)
              · exact absurd hlt (lt_asymm (lt_trans q.2 (Finset.mem_filter.mp (hS2_sub h)).2))
            · intro hm0; exact ⟨hS0_sub hm0, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm0)))⟩
          have h1' : I1.filter (fun m => col.1 m = A) = S1 := by
            ext m; simp only [Finset.mem_filter, hiff]
            constructor
            · rintro ⟨hm1, hmS⟩
              have ⟨hgt1, hlt2⟩ := (Finset.mem_filter.mp hm1).2
              dsimp only [S] at hmS
              rcases Finset.mem_union.mp hmS with h | h
              · rcases Finset.mem_union.mp h with h | h
                · rcases Finset.mem_union.mp h with h | h
                  · rcases Finset.mem_union.mp h with h | h
                    · exact absurd hgt1 (lt_asymm (Finset.mem_filter.mp (hS0_sub h)).2)
                    · rw [Finset.mem_singleton.mp h] at hgt1; exact absurd hgt1 (lt_irrefl _)
                  · exact h
                · rw [Finset.mem_singleton.mp h] at hlt2; exact absurd hlt2 (lt_irrefl _)
              · exact absurd hlt2 (lt_asymm (Finset.mem_filter.mp (hS2_sub h)).2)
            · intro hm1; exact ⟨hS1_sub hm1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm1))⟩
          have h2' : I2.filter (fun m => col.1 m = A) = S2 := by
            ext m; simp only [Finset.mem_filter, hiff]
            constructor
            · rintro ⟨hm2, hmS⟩
              have hgt2 := (Finset.mem_filter.mp hm2).2
              dsimp only [S] at hmS
              rcases Finset.mem_union.mp hmS with h | h
              · rcases Finset.mem_union.mp h with h | h
                · rcases Finset.mem_union.mp h with h | h
                  · rcases Finset.mem_union.mp h with h | h
                    · exact absurd hgt2 (lt_asymm (lt_trans (Finset.mem_filter.mp (hS0_sub h)).2 q.2))
                    · rw [Finset.mem_singleton.mp h] at hgt2; exact absurd hgt2 (lt_asymm q.2)
                  · exact absurd hgt2 (lt_asymm (Finset.mem_filter.mp (hS1_sub h)).2.2)
                · rw [Finset.mem_singleton.mp h] at hgt2; exact absurd hgt2 (lt_irrefl _)
              · exact h
            · intro hm2; exact ⟨hS2_sub hm2, Finset.mem_union_right _ hm2⟩
          refine ⟨⟨hall ⟨q.1.1, by simp [S]⟩, hall ⟨q.1.2, by simp [S]⟩, h0'.symm ▸ hS0_c, h1'.symm ▸ hS1_c⟩,
            h0', h1', h2'⟩
      rw [heq_set]
      have hcard_ex := card_colorings_exact_blocks_st L hsum {A} S (fun _ => A) (by
        intro C
        by_cases hCA : C = A
        · subst hCA; simp [hScard, c]
        · simp [hCA, Ne.symm hCA])
      dsimp only at hcard_ex
      rw [Finset.sum_singleton] at hcard_ex
      have hcnt_eq : (fun C : Fin L.length => if C ∈ ({A} : Finset (Fin L.length)) then 0 else L[C.val]) = cnt' := by
        funext C; simp [cnt']
      rw [hcnt_eq] at hcard_ex
      exact hcard_ex
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    simp only [P_tri, Finset.card_product, Finset.card_powersetCard, hI0, hI1, hI2]
  rw [hcount]
  -- Simplify RHS `bernsteinVec` via `bernsteinCoeffQ_baryMonom` and `card_remove_blocks_st`!
  simp only [Pi.smul_apply, smul_eq_mul, bernsteinVec, P_same]
  have hsum_exp : h + (k - h - 1) + (c - 1 - k) = c - 2 := by dsimp only [c]; omega
  rw [bernsteinCoeffQ_smul, bernsteinCoeffQ_baryMonom (by rw [hsum_exp]; omega) hik hkN, hsum_exp]
  have hrm := card_remove_blocks_st L hsum {A}
  dsimp only at hrm
  simp only [Finset.sum_singleton, Finset.prod_singleton, Finset.mem_singleton] at hrm
  have hdesc_split : n.descFactorial c = n * (n - 1) * (n - 2).descFactorial (c - 2) := by
    have h1 : c = 2 + (c - 2) := by dsimp only [c]; omega
    conv_lhs => rw [h1]
    exact descFactorial_two_add n (c - 2)
  have hrm' : remCard * n.descFactorial c = M * c.factorial := hrm
  rw [hdesc_split] at hrm'
  have hrmR : (remCard : ℝ) * (((n * (n - 1) : ℕ) : ℝ) * (((n - 2).descFactorial (c - 2) : ℕ) : ℝ)) =
      (M : ℝ) * ((c.factorial : ℕ) : ℝ) := by
    exact_mod_cast hrm'
  have hn1_pos : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have hne1 : ((n * (n - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn1_pos)
  have hne2 : (((n - 2).descFactorial (c - 2) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))
  have hne3 : (((h.factorial * (k - h - 1).factorial * (c - 1 - k).factorial : ℕ) : ℝ)) ≠ 0 := by positivity
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have h1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : (n - 1) + 1 = n)
    linarith
  have hne1' : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
    rw [← hcast]; simpa [Nat.cast_mul] using hne1
  have hrmR' : (remCard : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) * (((n - 2).descFactorial (c - 2) : ℕ) : ℝ)) =
      (M : ℝ) * ((c.factorial : ℕ) : ℝ) := by
    rw [← hcast]; simpa [Nat.cast_mul] using hrmR
  push_cast
  rw [hcast]
  have hne2' : (((N).descFactorial (c - 2) : ℕ) : ℝ) ≠ 0 := hne2
  have hne_n : (n : ℝ) ≠ 0 := by positivity
  have hne_nm1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  change ((i.choose h : ℕ) : ℝ) * (((kpos - i).choose (k - h - 1) : ℕ) : ℝ) *
      (((N - kpos).choose (c - 1 - k) : ℕ) : ℝ) * (remCard : ℝ) =
    (M : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) *
      (((c.factorial : ℕ) : ℝ) / (((h.factorial : ℕ) : ℝ) * (((k - h - 1).factorial : ℕ) : ℝ) *
        (((c - 1 - k).factorial : ℕ) : ℝ)) *
      (((h.factorial : ℕ) : ℝ) * (((k - h - 1).factorial : ℕ) : ℝ) * (((c - 1 - k).factorial : ℕ) : ℝ) *
        ((i.choose h : ℕ) : ℝ) * (((kpos - i).choose (k - h - 1) : ℕ) : ℝ) *
        (((N - kpos).choose (c - 1 - k) : ℕ) : ℝ) / ((N.descFactorial (c - 2) : ℕ) : ℝ)))
  field_simp [hne_n, hne_nm1, hne2', hne3]
  have hrmR'' : (remCard : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) * ((N.descFactorial (c - 2) : ℕ) : ℝ)) =
      (M : ℝ) * ((c.factorial : ℕ) : ℝ) := hrmR'
  linear_combination ((i.choose h : ℕ) : ℝ) * (((kpos - i).choose (k - h - 1) : ℕ) : ℝ) *
    (((N - kpos).choose (c - 1 - k) : ℕ) : ℝ) * hrmR''

/-- Exact ordered count of labeled words placing `(A, h)` at `q.1.1` and `(D, k)` (`A ≠ D`) at `q.1.2`! -/
lemma card_labeledWord_diff_block_ordered {n : ℕ} (hn : 2 ≤ n) (L : List ℕ) (hsum : L.sum = n)
    (A D : Fin L.length) (hAD : A ≠ D) {h k : ℕ} (hh : h < L[A.val]) (hk : k < L[D.val])
    (q : PairIdx n) :
    (((Finset.univ : Finset (LabeledWord L hsum)).filter
        (fun s => s.1 (blockElem L hsum A h hh) = q.1.1 ∧ s.1 (blockElem L hsum D k hk) = q.1.2)).card : ℝ) =
      ((Fintype.card (LabeledWord L hsum) : ℝ) / ((n * (n - 1) : ℕ) : ℝ)) *
        (bernsteinCoeffQ (n - 2) (sepPoly (f_poly L[A.val] h) (f_poly L[D.val] k)) q.1.1.val (q.1.2.val - 1) : ℝ) := by
  let c := L[A.val]
  let d := L[D.val]
  let M := Fintype.card (LabeledWord L hsum)
  have hcd_le_n : c + d ≤ n := by
    have hsumL : (∑ C : Fin L.length, L[C.val]) = n := by simpa [Fin.sum_univ_def, List.sum_ofFn] using hsum
    have hsub : ({A, D} : Finset (Fin L.length)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := fun C : Fin L.length => L[C.val]) hsub
    rw [Finset.sum_pair hAD] at hle; omega
  let i := q.1.1.val
  let j := q.1.2.val
  let kpos := j - 1
  let N := n - 2
  have hik : i ≤ kpos := by have := q.2; omega
  have hkN : kpos ≤ N := by have := q.1.2.isLt; have := q.2; omega
  let I0 : Finset (Fin n) := Finset.univ.filter (fun m => m < q.1.1)
  let I1 : Finset (Fin n) := Finset.univ.filter (fun m => q.1.1 < m ∧ m < q.1.2)
  let I2 : Finset (Fin n) := Finset.univ.filter (fun m => q.1.2 < m)
  have hI0 : I0.card = i := by
    have heq : I0 = Finset.Iio q.1.1 := by ext m; simp [I0]
    rw [heq, Fin.card_Iio]
  have hI1 : I1.card = kpos - i := by
    have heq : I1 = Finset.Ioo q.1.1 q.1.2 := by ext m; simp [I1, Finset.mem_Ioo]
    rw [heq, Fin.card_Ioo]; dsimp only [kpos, i, j]; omega
  have hI2 : I2.card = N - kpos := by
    have heq : I2 = Finset.Ioi q.1.2 := by ext m; simp [I2]
    rw [heq, Fin.card_Ioi]; dsimp only [N, kpos, j]; have := q.2; omega
  let cnt' : Fin L.length → ℕ := fun C => if C ∈ ({A, D} : Finset (Fin L.length)) then 0 else L[C.val]
  let remCard := Fintype.card (GenColoring (Fin (n - (c + d))) cnt')
  -- Count matching `BlockColoring`s by fibering over `(l, r)` where
  -- `l = |(I0 ∩ col⁻¹ D)| ∈ [0, k]` and `r = |(I1 ∩ col⁻¹ A)| ∈ [0, c - 1 - h]`!
  have hcount : ((Finset.univ : Finset (LabeledWord L hsum)).filter
        (fun s => s.1 (blockElem L hsum A h hh) = q.1.1 ∧ s.1 (blockElem L hsum D k hk) = q.1.2)).card =
      ∑ l ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (c - h),
        (i.choose (h + l) * (h + l).choose h) *
        ((kpos - i).choose (r + (k - l)) * (r + (k - l)).choose r) *
        ((N - kpos).choose ((c - 1 - h - r) + (d - 1 - k)) * ((c - 1 - h - r) + (d - 1 - k)).choose (c - 1 - h - r)) *
        remCard := by
    let e := labeledWordEquivColoring L hsum
    let T_col := (Finset.univ : Finset (BlockColoring (n := n) L)).filter (fun col =>
      col.1 q.1.1 = A ∧ col.1 q.1.2 = D ∧
      (I0.filter (fun m => col.1 m = A)).card = h ∧
      (I0.filter (fun m => col.1 m = D)).card + (I1.filter (fun m => col.1 m = D)).card = k)
    have hbij_e : ((Finset.univ : Finset (LabeledWord L hsum)).filter
        (fun s => s.1 (blockElem L hsum A h hh) = q.1.1 ∧ s.1 (blockElem L hsum D k hk) = q.1.2)).card =
        T_col.card := by
      refine Finset.card_bij (fun s _ => e s) ?_ ?_ ?_
      · intro s hs
        rcases (Finset.mem_filter.mp hs).2 with ⟨hs1, hs2⟩
        rw [labeledWord_place_eq_iff] at hs1 hs2
        have hI0A : I0.filter (fun m => (e s).1 m = A) =
            Finset.univ.filter (fun m => m < q.1.1 ∧ (e s).1 m = A) := by ext m; simp [I0]
        have hDsplit : Finset.univ.filter (fun m : Fin n => m < q.1.2 ∧ (e s).1 m = D) =
            (I0.filter (fun m => (e s).1 m = D)) ∪ (I1.filter (fun m => (e s).1 m = D)) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, I0, I1]
          constructor
          · rintro ⟨hm2, hcm⟩
            rcases lt_trichotomy m q.1.1 with hlt | rfl | hgt
            · left; exact ⟨hlt, hcm⟩
            · exact absurd (hs1.1.symm.trans hcm) hAD
            · right; exact ⟨⟨hgt, hm2⟩, hcm⟩
          · rintro (⟨h1, hcm⟩ | ⟨⟨_, h2⟩, hcm⟩)
            · exact ⟨lt_trans h1 q.2, hcm⟩
            · exact ⟨h2, hcm⟩
        have hdisj : Disjoint (I0.filter (fun m => (e s).1 m = D)) (I1.filter (fun m => (e s).1 m = D)) := by
          rw [Finset.disjoint_left]; intro m h1 h2
          exact lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
            (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
        have hDcard := hs2.2
        rw [hDsplit, Finset.card_union_of_disjoint hdisj] at hDcard
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1.1, hs2.1, hI0A.symm ▸ hs1.2, hDcard⟩
      · intro s₁ _ s₂ _ heq; exact e.injective heq
      · intro col hcol
        rcases (Finset.mem_filter.mp hcol).2 with ⟨hc1, hc2, hc0, hcD⟩
        refine ⟨e.symm col, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply col⟩
        · rw [labeledWord_place_eq_iff, e.apply_symm_apply]
          refine ⟨hc1, ?_⟩
          have hI0A : Finset.univ.filter (fun m => m < q.1.1 ∧ col.1 m = A) = I0.filter (fun m => col.1 m = A) := by
            ext m; simp [I0]
          rw [hI0A, hc0]
        · rw [labeledWord_place_eq_iff, e.apply_symm_apply]
          refine ⟨hc2, ?_⟩
          have hDsplit : Finset.univ.filter (fun m : Fin n => m < q.1.2 ∧ col.1 m = D) =
              (I0.filter (fun m => col.1 m = D)) ∪ (I1.filter (fun m => col.1 m = D)) := by
            ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, I0, I1]
            constructor
            · rintro ⟨hm2, hcm⟩
              rcases lt_trichotomy m q.1.1 with hlt | rfl | hgt
              · left; exact ⟨hlt, hcm⟩
              · exact absurd (hc1.symm.trans hcm) hAD
              · right; exact ⟨⟨hgt, hm2⟩, hcm⟩
            · rintro (⟨h1, hcm⟩ | ⟨⟨_, h2⟩, hcm⟩)
              · exact ⟨lt_trans h1 q.2, hcm⟩
              · exact ⟨h2, hcm⟩
          have hdisj : Disjoint (I0.filter (fun m => col.1 m = D)) (I1.filter (fun m => col.1 m = D)) := by
            rw [Finset.disjoint_left]; intro m h1 h2
            exact lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
              (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
          rw [hDsplit, Finset.card_union_of_disjoint hdisj, hcD]
    rw [hbij_e]
    -- Fiber `T_col` over `(l, r) ∈ range (k + 1) × range (c - h)`!
    have hlr_fiber : T_col.card = ∑ lr ∈ Finset.range (k + 1) ×ˢ Finset.range (c - h),
        (T_col.filter (fun col =>
          (I0.filter (fun m => col.1 m = D)).card = lr.1 ∧
          (I1.filter (fun m => col.1 m = A)).card = lr.2)).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun col : BlockColoring (n := n) L =>
          ((I0.filter (fun m => col.1 m = D)).card, (I1.filter (fun m => col.1 m = A)).card))
        (t := Finset.range (k + 1) ×ˢ Finset.range (c - h))]
      · refine Finset.sum_congr rfl fun lr _ => by congr 1
      · intro col hcol
        rcases (Finset.mem_filter.mp hcol).2 with ⟨hc1, hc2, hc0, hcD⟩
        have hAsum : (I0.filter (fun m => col.1 m = A)).card + 1 +
            (I1.filter (fun m => col.1 m = A)).card + (I2.filter (fun m => col.1 m = A)).card = c := by
          have hA_split : Finset.univ.filter (fun m : Fin n => col.1 m = A) =
              (I0.filter (fun m => col.1 m = A)) ∪ {q.1.1} ∪
              (I1.filter (fun m => col.1 m = A)) ∪ (I2.filter (fun m => col.1 m = A)) := by
            ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_singleton, I0, I1, I2]
            constructor
            · intro hcm
              rcases lt_trichotomy m q.1.1 with h1 | rfl | h1
              · left; left; left; exact ⟨h1, hcm⟩
              · left; left; right; rfl
              · rcases lt_trichotomy m q.1.2 with h2 | rfl | h2
                · left; right; exact ⟨⟨h1, h2⟩, hcm⟩
                · exact absurd (hcm.symm.trans hc2) hAD
                · right; exact ⟨h2, hcm⟩
            · rintro (((⟨_, hcm⟩ | rfl) | ⟨_, hcm⟩) | ⟨_, hcm⟩) <;> assumption
          have d1 : Disjoint (I0.filter (fun m => col.1 m = A)) {q.1.1} := by
            rw [Finset.disjoint_singleton_right]; simp [I0]
          have d2 : Disjoint ((I0.filter (fun m => col.1 m = A)) ∪ {q.1.1}) (I1.filter (fun m => col.1 m = A)) := by
            rw [Finset.disjoint_left]; intro m h1 h2
            have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
            rcases Finset.mem_union.mp h1 with h1 | h1
            · exact lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 hm
            · rw [Finset.mem_singleton.mp h1] at hm; exact lt_irrefl _ hm
          have d3 : Disjoint ((I0.filter (fun m => col.1 m = A)) ∪ {q.1.1} ∪ (I1.filter (fun m => col.1 m = A)))
              (I2.filter (fun m => col.1 m = A)) := by
            rw [Finset.disjoint_left]; intro m h1 h2
            have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
            rcases Finset.mem_union.mp h1 with h1 | h1
            · rcases Finset.mem_union.mp h1 with h1 | h1
              · exact lt_asymm (lt_trans (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 q.2) hm
              · rw [Finset.mem_singleton.mp h1] at hm; exact lt_asymm q.2 hm
            · exact lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2 hm
          have ht := col.2 A
          rw [hA_split, Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
              Finset.card_union_of_disjoint d1, Finset.card_singleton] at ht
          exact ht
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩
    rw [hlr_fiber, Finset.sum_product]
    refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun r hr => ?_
    have hl_le : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hr_le : r ≤ c - 1 - h := by have := Finset.mem_range.mp hr; omega
    -- Fiber fixed `(l, r)` over the 3 disjoint subset pairs `(A0, D0) ⊂ I0`, `(A1, D1) ⊂ I1`, `(A2, D2) ⊂ I2`!
    let P0 := (I0.powersetCard h ×ˢ I0.powersetCard l).filter (fun UV => Disjoint UV.1 UV.2)
    let P1 := (I1.powersetCard r ×ˢ I1.powersetCard (k - l)).filter (fun UV => Disjoint UV.1 UV.2)
    let P2 := (I2.powersetCard (c - 1 - h - r) ×ˢ I2.powersetCard (d - 1 - k)).filter (fun UV => Disjoint UV.1 UV.2)
    let Pall := (P0 ×ˢ P1) ×ˢ P2
    let T_lr := T_col.filter (fun col =>
      (I0.filter (fun m => col.1 m = D)).card = l ∧ (I1.filter (fun m => col.1 m = A)).card = r)
    have hP0_c : P0.card = i.choose (h + l) * (h + l).choose h := by
      rw [card_disjoint_pairs_powersetCard, hI0]
    have hP1_c : P1.card = (kpos - i).choose (r + (k - l)) * (r + (k - l)).choose r := by
      rw [card_disjoint_pairs_powersetCard, hI1]
    have hP2_c : P2.card = (N - kpos).choose ((c - 1 - h - r) + (d - 1 - k)) *
        ((c - 1 - h - r) + (d - 1 - k)).choose (c - 1 - h - r) := by
      rw [card_disjoint_pairs_powersetCard, hI2]
    have hfib2 : T_lr.card = ∑ cfg ∈ Pall,
        (T_lr.filter (fun col =>
          ((I0.filter (fun m => col.1 m = A), I0.filter (fun m => col.1 m = D)),
           (I1.filter (fun m => col.1 m = A), I1.filter (fun m => col.1 m = D))) = cfg.1 ∧
          (I2.filter (fun m => col.1 m = A), I2.filter (fun m => col.1 m = D)) = cfg.2)).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun col : BlockColoring (n := n) L =>
          (((I0.filter (fun m => col.1 m = A), I0.filter (fun m => col.1 m = D)),
            (I1.filter (fun m => col.1 m = A), I1.filter (fun m => col.1 m = D))),
           (I2.filter (fun m => col.1 m = A), I2.filter (fun m => col.1 m = D))))
        (t := Pall)]
      · refine Finset.sum_congr rfl fun cfg _ => by congr 1
      · intro col hcol
        rcases Finset.mem_filter.mp hcol with ⟨hT, hl', hr'⟩
        rcases (Finset.mem_filter.mp hT).2 with ⟨hc1, hc2, hc0, hcD⟩
        have hdisj_AD : ∀ (J : Finset (Fin n)), Disjoint (J.filter (fun m => col.1 m = A)) (J.filter (fun m => col.1 m = D)) := by
          intro J; rw [Finset.disjoint_left]; intro m h1 h2
          exact hAD ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        -- Compute sizes of `I2 ∩ A` and `I2 ∩ D` from `col.2 A = c` and `col.2 D = d`.
        have hA2_c : (I2.filter (fun m => col.1 m = A)).card = c - 1 - h - r := by
          have hA_split : Finset.univ.filter (fun m : Fin n => col.1 m = A) =
              (I0.filter (fun m => col.1 m = A)) ∪ {q.1.1} ∪
              (I1.filter (fun m => col.1 m = A)) ∪ (I2.filter (fun m => col.1 m = A)) := by
            ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_singleton, I0, I1, I2]
            constructor
            · intro hcm
              rcases lt_trichotomy m q.1.1 with h1 | rfl | h1
              · left; left; left; exact ⟨h1, hcm⟩
              · left; left; right; rfl
              · rcases lt_trichotomy m q.1.2 with h2 | rfl | h2
                · left; right; exact ⟨⟨h1, h2⟩, hcm⟩
                · exact absurd (hcm.symm.trans hc2) hAD
                · right; exact ⟨h2, hcm⟩
            · rintro (((⟨_, hcm⟩ | rfl) | ⟨_, hcm⟩) | ⟨_, hcm⟩) <;> assumption
          have d1 : Disjoint (I0.filter (fun m => col.1 m = A)) {q.1.1} := by rw [Finset.disjoint_singleton_right]; simp [I0]
          have d2 : Disjoint ((I0.filter (fun m => col.1 m = A)) ∪ {q.1.1}) (I1.filter (fun m => col.1 m = A)) := by
            rw [Finset.disjoint_left]; intro m h1 h2
            have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
            rcases Finset.mem_union.mp h1 with h1 | h1
            · exact lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 hm
            · rw [Finset.mem_singleton.mp h1] at hm; exact lt_irrefl _ hm
          have d3 : Disjoint ((I0.filter (fun m => col.1 m = A)) ∪ {q.1.1} ∪ (I1.filter (fun m => col.1 m = A)))
              (I2.filter (fun m => col.1 m = A)) := by
            rw [Finset.disjoint_left]; intro m h1 h2
            have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
            rcases Finset.mem_union.mp h1 with h1 | h1
            · rcases Finset.mem_union.mp h1 with h1 | h1
              · exact lt_asymm (lt_trans (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 q.2) hm
              · rw [Finset.mem_singleton.mp h1] at hm; exact lt_asymm q.2 hm
            · exact lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2 hm
          have ht := col.2 A
          rw [hA_split, Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
              Finset.card_union_of_disjoint d1, Finset.card_singleton, hc0, hr'] at ht
          change h + 1 + r + (I2.filter (fun m => col.1 m = A)).card = c at ht
          omega
        have hD2_c : (I2.filter (fun m => col.1 m = D)).card = d - 1 - k := by
          have hD_split : Finset.univ.filter (fun m : Fin n => col.1 m = D) =
              (I0.filter (fun m => col.1 m = D)) ∪ (I1.filter (fun m => col.1 m = D)) ∪
              {q.1.2} ∪ (I2.filter (fun m => col.1 m = D)) := by
            ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_singleton, I0, I1, I2]
            constructor
            · intro hcm
              rcases lt_trichotomy m q.1.1 with h1 | rfl | h1
              · left; left; left; exact ⟨h1, hcm⟩
              · exact absurd (hc1.symm.trans hcm) hAD
              · rcases lt_trichotomy m q.1.2 with h2 | rfl | h2
                · left; left; right; exact ⟨⟨h1, h2⟩, hcm⟩
                · left; right; rfl
                · right; exact ⟨h2, hcm⟩
            · rintro (((⟨_, hcm⟩ | ⟨_, hcm⟩) | rfl) | ⟨_, hcm⟩) <;> assumption
          have d1 : Disjoint (I0.filter (fun m => col.1 m = D)) (I1.filter (fun m => col.1 m = D)) := by
            rw [Finset.disjoint_left]; intro m h1 h2
            exact lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
              (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
          have d2 : Disjoint ((I0.filter (fun m => col.1 m = D)) ∪ (I1.filter (fun m => col.1 m = D))) {q.1.2} := by
            rw [Finset.disjoint_singleton_right]
            intro hm
            rcases Finset.mem_union.mp hm with hm | hm
            · exact lt_asymm q.2 (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
            · exact lt_irrefl _ (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.2
          have d3 : Disjoint ((I0.filter (fun m => col.1 m = D)) ∪ (I1.filter (fun m => col.1 m = D)) ∪ {q.1.2})
              (I2.filter (fun m => col.1 m = D)) := by
            rw [Finset.disjoint_left]; intro m h1 h2
            have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
            rcases Finset.mem_union.mp h1 with h1 | h1
            · rcases Finset.mem_union.mp h1 with h1 | h1
              · exact lt_asymm (lt_trans (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 q.2) hm
              · exact lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2 hm
            · rw [Finset.mem_singleton.mp h1] at hm; exact lt_irrefl _ hm
          have ht := col.2 D
          rw [hD_split, Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
              Finset.card_union_of_disjoint d1, Finset.card_singleton, hcD] at ht
          change k + 1 + (I2.filter (fun m => col.1 m = D)).card = d at ht
          omega
        refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hc0⟩,
             Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hl'⟩⟩, hdisj_AD I0⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hr'⟩,
             Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, by dsimp only; omega⟩⟩, hdisj_AD I1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hA2_c⟩,
             Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hD2_c⟩⟩, hdisj_AD I2⟩
    rw [hfib2]
    -- Every fiber has exact cardinality `remCard` via `card_colorings_exact_blocks_st` with `R = {A, D}`!
    have hconst : ∀ cfg ∈ Pall,
        (T_lr.filter (fun col =>
          ((I0.filter (fun m => col.1 m = A), I0.filter (fun m => col.1 m = D)),
           (I1.filter (fun m => col.1 m = A), I1.filter (fun m => col.1 m = D))) = cfg.1 ∧
          (I2.filter (fun m => col.1 m = A), I2.filter (fun m => col.1 m = D)) = cfg.2)).card = remCard := by
      intro ⟨⟨⟨A0, D0⟩, ⟨A1, D1⟩⟩, ⟨A2, D2⟩⟩ hcfg
      rcases Finset.mem_product.mp hcfg with ⟨h01, h2⟩
      rcases Finset.mem_product.mp h01 with ⟨h0, h1⟩
      rcases Finset.mem_filter.mp h0 with ⟨h0p, hd0⟩
      rcases Finset.mem_filter.mp h1 with ⟨h1p, hd1⟩
      rcases Finset.mem_filter.mp h2 with ⟨h2p, hd2⟩
      rcases Finset.mem_powersetCard.mp (Finset.mem_product.mp h0p).1 with ⟨hA0_s, hA0_c⟩
      rcases Finset.mem_powersetCard.mp (Finset.mem_product.mp h0p).2 with ⟨hD0_s, hD0_c⟩
      rcases Finset.mem_powersetCard.mp (Finset.mem_product.mp h1p).1 with ⟨hA1_s, hA1_c⟩
      rcases Finset.mem_powersetCard.mp (Finset.mem_product.mp h1p).2 with ⟨hD1_s, hD1_c⟩
      rcases Finset.mem_powersetCard.mp (Finset.mem_product.mp h2p).1 with ⟨hA2_s, hA2_c⟩
      rcases Finset.mem_powersetCard.mp (Finset.mem_product.mp h2p).2 with ⟨hD2_s, hD2_c⟩
      let SA : Finset (Fin n) := A0 ∪ {q.1.1} ∪ A1 ∪ A2
      let SD : Finset (Fin n) := D0 ∪ D1 ∪ {q.1.2} ∪ D2
      let S : Finset (Fin n) := SA ∪ SD
      have hSA_c : SA.card = c := by
        have e1 : Disjoint A0 {q.1.1} := by rw [Finset.disjoint_singleton_right]; intro hm; exact lt_irrefl _ (Finset.mem_filter.mp (hA0_s hm)).2
        have e2 : Disjoint (A0 ∪ {q.1.1}) A1 := by
          rw [Finset.disjoint_left]; intro m h1' h2'
          have hg := (Finset.mem_filter.mp (hA1_s h2')).2.1
          rcases Finset.mem_union.mp h1' with h1' | h1'
          · exact lt_asymm (Finset.mem_filter.mp (hA0_s h1')).2 hg
          · rw [Finset.mem_singleton.mp h1'] at hg; exact lt_irrefl _ hg
        have e3 : Disjoint (A0 ∪ {q.1.1} ∪ A1) A2 := by
          rw [Finset.disjoint_left]; intro m h1' h2'
          have hg := (Finset.mem_filter.mp (hA2_s h2')).2
          rcases Finset.mem_union.mp h1' with h1' | h1'
          · rcases Finset.mem_union.mp h1' with h1' | h1'
            · exact lt_asymm (lt_trans (Finset.mem_filter.mp (hA0_s h1')).2 q.2) hg
            · rw [Finset.mem_singleton.mp h1'] at hg; exact lt_asymm q.2 hg
          · exact lt_asymm (Finset.mem_filter.mp (hA1_s h1')).2.2 hg
        dsimp only [SA]
        rw [Finset.card_union_of_disjoint e3, Finset.card_union_of_disjoint e2,
            Finset.card_union_of_disjoint e1, Finset.card_singleton, hA0_c, hA1_c, hA2_c]; omega
      have hSD_c : SD.card = d := by
        have e1 : Disjoint D0 D1 := by
          rw [Finset.disjoint_left]; intro m h1' h2'
          exact lt_asymm (Finset.mem_filter.mp (hD0_s h1')).2 (Finset.mem_filter.mp (hD1_s h2')).2.1
        have e2 : Disjoint (D0 ∪ D1) {q.1.2} := by
          rw [Finset.disjoint_singleton_right]; intro hm
          rcases Finset.mem_union.mp hm with hm | hm
          · exact lt_asymm q.2 (Finset.mem_filter.mp (hD0_s hm)).2
          · exact lt_irrefl _ (Finset.mem_filter.mp (hD1_s hm)).2.2
        have e3 : Disjoint (D0 ∪ D1 ∪ {q.1.2}) D2 := by
          rw [Finset.disjoint_left]; intro m h1' h2'
          have hg := (Finset.mem_filter.mp (hD2_s h2')).2
          rcases Finset.mem_union.mp h1' with h1' | h1'
          · rcases Finset.mem_union.mp h1' with h1' | h1'
            · exact lt_asymm (lt_trans (Finset.mem_filter.mp (hD0_s h1')).2 q.2) hg
            · exact lt_asymm (Finset.mem_filter.mp (hD1_s h1')).2.2 hg
          · rw [Finset.mem_singleton.mp h1'] at hg; exact lt_irrefl _ hg
        dsimp only [SD]
        rw [Finset.card_union_of_disjoint e3, Finset.card_union_of_disjoint e2,
            Finset.card_union_of_disjoint e1, Finset.card_singleton, hD0_c, hD1_c, hD2_c]; omega
      have hdisj_SASD : Disjoint SA SD := by
        rw [Finset.disjoint_left]; intro m hA hD
        dsimp only [SA] at hA; dsimp only [SD] at hD
        rcases Finset.mem_union.mp hA with hA | hA
        · rcases Finset.mem_union.mp hA with hA | hA
          · rcases Finset.mem_union.mp hA with hA | hA
            · have hm0 := (Finset.mem_filter.mp (hA0_s hA)).2
              rcases Finset.mem_union.mp hD with hD | hD
              · rcases Finset.mem_union.mp hD with hD | hD
                · rcases Finset.mem_union.mp hD with hD | hD
                  · exact Finset.disjoint_left.mp hd0 hA hD
                  · exact lt_asymm hm0 (Finset.mem_filter.mp (hD1_s hD)).2.1
                · rw [Finset.mem_singleton.mp hD] at hm0; exact lt_asymm q.2 hm0
              · exact lt_asymm (lt_trans hm0 q.2) (Finset.mem_filter.mp (hD2_s hD)).2
            · rw [Finset.mem_singleton.mp hA] at hD
              rcases Finset.mem_union.mp hD with hD | hD
              · rcases Finset.mem_union.mp hD with hD | hD
                · rcases Finset.mem_union.mp hD with hD | hD
                  · exact lt_irrefl _ (Finset.mem_filter.mp (hD0_s hD)).2
                  · exact lt_irrefl _ (Finset.mem_filter.mp (hD1_s hD)).2.1
                · exact ne_of_lt q.2 (Finset.mem_singleton.mp hD)
              · exact lt_asymm q.2 (Finset.mem_filter.mp (hD2_s hD)).2
          · have ⟨hm1, hm2⟩ := (Finset.mem_filter.mp (hA1_s hA)).2
            rcases Finset.mem_union.mp hD with hD | hD
            · rcases Finset.mem_union.mp hD with hD | hD
              · rcases Finset.mem_union.mp hD with hD | hD
                · exact lt_asymm (Finset.mem_filter.mp (hD0_s hD)).2 hm1
                · exact Finset.disjoint_left.mp hd1 hA hD
              · rw [Finset.mem_singleton.mp hD] at hm2; exact lt_irrefl _ hm2
            · exact lt_asymm hm2 (Finset.mem_filter.mp (hD2_s hD)).2
        · have hm2 := (Finset.mem_filter.mp (hA2_s hA)).2
          rcases Finset.mem_union.mp hD with hD | hD
          · rcases Finset.mem_union.mp hD with hD | hD
            · rcases Finset.mem_union.mp hD with hD | hD
              · exact lt_asymm (lt_trans (Finset.mem_filter.mp (hD0_s hD)).2 q.2) hm2
              · exact lt_asymm (Finset.mem_filter.mp (hD1_s hD)).2.2 hm2
            · rw [Finset.mem_singleton.mp hD] at hm2; exact lt_irrefl _ hm2
          · exact Finset.disjoint_left.mp hd2 hA hD
      let f : S → Fin L.length := fun x => if x.1 ∈ SA then A else D
      have heq_set : T_lr.filter (fun col =>
            ((I0.filter (fun m => col.1 m = A), I0.filter (fun m => col.1 m = D)),
             (I1.filter (fun m => col.1 m = A), I1.filter (fun m => col.1 m = D))) = ((A0, D0), (A1, D1)) ∧
            (I2.filter (fun m => col.1 m = A), I2.filter (fun m => col.1 m = D)) = (A2, D2)) =
          (Finset.univ : Finset (BlockColoring (n := n) L)).filter (fun col => ∀ x : S, col.1 x.1 = f x) := by
        ext col
        simp only [T_lr, T_col, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hc1, hc2, _, _⟩, _, _⟩, ⟨⟨h0A, h0D⟩, ⟨h1A, h1D⟩⟩, ⟨h2A, h2D⟩⟩ ⟨x, hx⟩
          dsimp only [f]
          split_ifs with hxA
          · dsimp only [SA] at hxA
            rcases Finset.mem_union.mp hxA with hxA | hxA
            · rcases Finset.mem_union.mp hxA with hxA | hxA
              · rcases Finset.mem_union.mp hxA with hxA | hxA
                · rw [← h0A] at hxA; exact (Finset.mem_filter.mp hxA).2
                · rw [Finset.mem_singleton.mp hxA]; exact hc1
              · rw [← h1A] at hxA; exact (Finset.mem_filter.mp hxA).2
            · rw [← h2A] at hxA; exact (Finset.mem_filter.mp hxA).2
          · have hxD : x ∈ SD := (Finset.mem_union.mp hx).resolve_left hxA
            dsimp only [SD] at hxD
            rcases Finset.mem_union.mp hxD with hxD | hxD
            · rcases Finset.mem_union.mp hxD with hxD | hxD
              · rcases Finset.mem_union.mp hxD with hxD | hxD
                · rw [← h0D] at hxD; exact (Finset.mem_filter.mp hxD).2
                · rw [← h1D] at hxD; exact (Finset.mem_filter.mp hxD).2
              · rw [Finset.mem_singleton.mp hxD]; exact hc2
            · rw [← h2D] at hxD; exact (Finset.mem_filter.mp hxD).2
        · intro hall
          have hsubA : SA ⊆ Finset.univ.filter (fun m => col.1 m = A) := fun m hm =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := hall ⟨m, Finset.mem_union_left _ hm⟩; simpa [f, hm] using this⟩
          have hsubD : SD ⊆ Finset.univ.filter (fun m => col.1 m = D) := fun m hm =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hnotA : m ∉ SA := Finset.disjoint_right.mp hdisj_SASD hm
              have := hall ⟨m, Finset.mem_union_right _ hm⟩
              simpa [f, hnotA] using this⟩
          have hSA_eq : SA = Finset.univ.filter (fun m => col.1 m = A) :=
            Finset.eq_of_subset_of_card_le hsubA (by rw [col.2 A, hSA_c])
          have hSD_eq : SD = Finset.univ.filter (fun m => col.1 m = D) :=
            Finset.eq_of_subset_of_card_le hsubD (by rw [col.2 D, hSD_c])
          have hiffA : ∀ m, col.1 m = A ↔ m ∈ SA := fun m => by rw [hSA_eq]; simp
          have hiffD : ∀ m, col.1 m = D ↔ m ∈ SD := fun m => by rw [hSD_eq]; simp
          have h0A : I0.filter (fun m => col.1 m = A) = A0 := by
            ext m; simp only [Finset.mem_filter, hiffA]; constructor
            · rintro ⟨hm0, hmS⟩; have hlt := (Finset.mem_filter.mp hm0).2
              dsimp only [SA] at hmS
              rcases Finset.mem_union.mp hmS with h | h
              · rcases Finset.mem_union.mp h with h | h
                · rcases Finset.mem_union.mp h with h | h
                  · exact h
                  · rw [Finset.mem_singleton.mp h] at hlt; exact absurd hlt (lt_irrefl _)
                · exact absurd hlt (lt_asymm (Finset.mem_filter.mp (hA1_s h)).2.1)
              · exact absurd hlt (lt_asymm (lt_trans q.2 (Finset.mem_filter.mp (hA2_s h)).2))
            · intro h; exact ⟨hA0_s h, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩
          have h1A : I1.filter (fun m => col.1 m = A) = A1 := by
            ext m; simp only [Finset.mem_filter, hiffA]; constructor
            · rintro ⟨hm1, hmS⟩; have ⟨hg, hl'⟩ := (Finset.mem_filter.mp hm1).2
              dsimp only [SA] at hmS
              rcases Finset.mem_union.mp hmS with h | h
              · rcases Finset.mem_union.mp h with h | h
                · rcases Finset.mem_union.mp h with h | h
                  · exact absurd hg (lt_asymm (Finset.mem_filter.mp (hA0_s h)).2)
                  · rw [Finset.mem_singleton.mp h] at hg; exact absurd hg (lt_irrefl _)
                · exact h
              · exact absurd hl' (lt_asymm (Finset.mem_filter.mp (hA2_s h)).2)
            · intro h; exact ⟨hA1_s h, Finset.mem_union_left _ (Finset.mem_union_right _ h)⟩
          have h2A : I2.filter (fun m => col.1 m = A) = A2 := by
            ext m; simp only [Finset.mem_filter, hiffA]; constructor
            · rintro ⟨hm2, hmS⟩; have hg := (Finset.mem_filter.mp hm2).2
              dsimp only [SA] at hmS
              rcases Finset.mem_union.mp hmS with h | h
              · rcases Finset.mem_union.mp h with h | h
                · rcases Finset.mem_union.mp h with h | h
                  · exact absurd hg (lt_asymm (lt_trans (Finset.mem_filter.mp (hA0_s h)).2 q.2))
                  · rw [Finset.mem_singleton.mp h] at hg; exact absurd hg (lt_asymm q.2)
                · exact absurd hg (lt_asymm (Finset.mem_filter.mp (hA1_s h)).2.2)
              · exact h
            · intro h; exact ⟨hA2_s h, Finset.mem_union_right _ h⟩
          have h0D : I0.filter (fun m => col.1 m = D) = D0 := by
            ext m; simp only [Finset.mem_filter, hiffD]; constructor
            · rintro ⟨hm0, hmS⟩; have hlt := (Finset.mem_filter.mp hm0).2
              dsimp only [SD] at hmS
              rcases Finset.mem_union.mp hmS with h | h
              · rcases Finset.mem_union.mp h with h | h
                · rcases Finset.mem_union.mp h with h | h
                  · exact h
                  · exact absurd hlt (lt_asymm (Finset.mem_filter.mp (hD1_s h)).2.1)
                · rw [Finset.mem_singleton.mp h] at hlt; exact absurd hlt (lt_asymm q.2)
              · exact absurd hlt (lt_asymm (lt_trans q.2 (Finset.mem_filter.mp (hD2_s h)).2))
            · intro h; exact ⟨hD0_s h, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩
          have h1D : I1.filter (fun m => col.1 m = D) = D1 := by
            ext m; simp only [Finset.mem_filter, hiffD]; constructor
            · rintro ⟨hm1, hmS⟩; have ⟨hg, hl'⟩ := (Finset.mem_filter.mp hm1).2
              dsimp only [SD] at hmS
              rcases Finset.mem_union.mp hmS with h | h
              · rcases Finset.mem_union.mp h with h | h
                · rcases Finset.mem_union.mp h with h | h
                  · exact absurd hg (lt_asymm (Finset.mem_filter.mp (hD0_s h)).2)
                  · exact h
                · rw [Finset.mem_singleton.mp h] at hl'; exact absurd hl' (lt_irrefl _)
              · exact absurd hl' (lt_asymm (Finset.mem_filter.mp (hD2_s h)).2)
            · intro h; exact ⟨hD1_s h, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩
          have h2D : I2.filter (fun m => col.1 m = D) = D2 := by
            ext m; simp only [Finset.mem_filter, hiffD]; constructor
            · rintro ⟨hm2, hmS⟩; have hg := (Finset.mem_filter.mp hm2).2
              dsimp only [SD] at hmS
              rcases Finset.mem_union.mp hmS with h | h
              · rcases Finset.mem_union.mp h with h | h
                · rcases Finset.mem_union.mp h with h | h
                  · exact absurd hg (lt_asymm (lt_trans (Finset.mem_filter.mp (hD0_s h)).2 q.2))
                  · exact absurd hg (lt_asymm (Finset.mem_filter.mp (hD1_s h)).2.2)
                · rw [Finset.mem_singleton.mp h] at hg; exact absurd hg (lt_irrefl _)
              · exact h
            · intro h; exact ⟨hD2_s h, Finset.mem_union_right _ h⟩
          refine ⟨⟨⟨(hiffA _).mpr (by simp [SA]), (hiffD _).mpr (by simp [SD]),
            h0A.symm ▸ hA0_c, by rw [h0D, h1D, hD0_c, hD1_c]; omega⟩,
            h0D.symm ▸ hD0_c, h1A.symm ▸ hA1_c⟩, ⟨⟨h0A, h0D⟩, ⟨h1A, h1D⟩⟩, ⟨h2A, h2D⟩⟩
      rw [heq_set]
      have hcard_ex := card_colorings_exact_blocks_st L hsum {A, D} S f (by
        intro C
        have hbijA : (Finset.univ.filter (fun x : S => f x = A)).card = SA.card := by
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx; have hf := (Finset.mem_filter.mp hx).2
            dsimp only [f] at hf; split_ifs at hf with h'
            · exact h'
            · exact absurd hf.symm hAD
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro m hm; exact ⟨⟨m, Finset.mem_union_left _ hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f, hm]⟩, rfl⟩
        have hbijD : (Finset.univ.filter (fun x : S => f x = D)).card = SD.card := by
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx; have hf := (Finset.mem_filter.mp hx).2
            dsimp only [f] at hf; split_ifs at hf with h'
            · exact absurd hf hAD
            · exact (Finset.mem_union.mp x.2).resolve_left h'
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro m hm
            have hnot : m ∉ SA := Finset.disjoint_right.mp hdisj_SASD hm
            exact ⟨⟨m, Finset.mem_union_right _ hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f, hnot]⟩, rfl⟩
        by_cases hCA : C = A
        · subst hCA; rw [hbijA, hSA_c]; simp [c]
        · by_cases hCD : C = D
          · subst hCD; rw [hbijD, hSD_c]; simp [d]
          · rw [ite_eq_right (by simp [hCA, hCD])]
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x _; dsimp only [f]; split_ifs <;> simp [Ne.symm hCA, Ne.symm hCD])
      rw [Finset.sum_pair hAD] at hcard_ex
      exact hcard_ex
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    simp only [Pall, Finset.card_product, hP0_c, hP1_c, hP2_c]
  rw [hcount]
  -- Expand RHS via `sepPoly_f_poly_eq_sum_baryMonom` and `bernsteinCoeffQ_baryMonom`!
  rw [sepPoly_f_poly_eq_sum_baryMonom hh hk]
  simp_rw [bernsteinCoeffQ_sum, bernsteinCoeffQ_smul]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hl_le : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hr_le : r ≤ c - 1 - h := by have := Finset.mem_range.mp hr; omega
  have hsum_exp : (h + l) + (r + (k - l)) + ((c - 1 - h - r) + (d - 1 - k)) = c + d - 2 := by dsimp only [c, d]; omega
  rw [bernsteinCoeffQ_baryMonom (by rw [hsum_exp]; omega) hik hkN, hsum_exp]
  have hrm := card_remove_blocks_st L hsum {A, D}
  dsimp only at hrm
  rw [Finset.sum_pair hAD, Finset.prod_pair hAD] at hrm
  have hdesc_split : n.descFactorial (c + d) = n * (n - 1) * (n - 2).descFactorial (c + d - 2) := by
    have h1 : c + d = 2 + (c + d - 2) := by omega
    conv_lhs => rw [h1]
    exact descFactorial_two_add n (c + d - 2)
  change Fintype.card (GenColoring (Fin (n - (c + d))) cnt') * n.descFactorial (c + d) =
      M * (c.factorial * d.factorial) at hrm
  rw [hdesc_split] at hrm
  -- Exact factorial cancellation:
  -- `c * C(c-1, h) * C(c-1-h, r) * d * C(d-1, k) * C(k, l) * (h+l)! * (r+k-l)! * (c-1-h-r+d-1-k)!`
  -- `= c! * d! * C(h+l, h) * C(r+k-l, r) * C(c-1-h-r+d-1-k, c-1-h-r)`!
  have hfac_nat :
      c * (c - 1).choose h * d * (d - 1).choose k * k.choose l * (c - 1 - h).choose r *
        ((h + l).factorial * (r + (k - l)).factorial * ((c - 1 - h - r) + (d - 1 - k)).factorial) =
      c.factorial * d.factorial *
        ((h + l).choose h * (r + (k - l)).choose r * ((c - 1 - h - r) + (d - 1 - k)).choose (c - 1 - h - r)) := by
    have ha1 : (c - 1).choose h * h.factorial * (c - 1 - h).factorial = (c - 1).factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have ha2 : (c - 1 - h).choose r * r.factorial * (c - 1 - h - r).factorial = (c - 1 - h).factorial :=
      Nat.choose_mul_factorial_mul_factorial hr_le
    have ha3 : c * (c - 1).factorial = c.factorial := by
      cases hc' : c with
      | zero => omega
      | succ c' => exact (Nat.factorial_succ c').symm
    have hd1 : (d - 1).choose k * k.factorial * (d - 1 - k).factorial = (d - 1).factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have hd2 : k.choose l * l.factorial * (k - l).factorial = k.factorial :=
      Nat.choose_mul_factorial_mul_factorial hl_le
    have hd3 : d * (d - 1).factorial = d.factorial := by
      cases hd' : d with
      | zero => omega
      | succ d' => exact (Nat.factorial_succ d').symm
    have hb1 : (h + l).choose h * h.factorial * l.factorial = (h + l).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show h ≤ h + l by omega)
      rwa [show h + l - h = l by omega] at this
    have hb2 : (r + (k - l)).choose r * r.factorial * (k - l).factorial = (r + (k - l)).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show r ≤ r + (k - l) by omega)
      rwa [show r + (k - l) - r = k - l by omega] at this
    have hb3 : ((c - 1 - h - r) + (d - 1 - k)).choose (c - 1 - h - r) *
        (c - 1 - h - r).factorial * (d - 1 - k).factorial = ((c - 1 - h - r) + (d - 1 - k)).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show c - 1 - h - r ≤ (c - 1 - h - r) + (d - 1 - k) by omega)
      rwa [Nat.add_sub_cancel_left] at this
    have hpos : 0 < h.factorial * r.factorial * (c - 1 - h - r).factorial * l.factorial * (k - l).factorial * (d - 1 - k).factorial := by
      positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hA_id : c * (c - 1).choose h * (c - 1 - h).choose r * (h.factorial * r.factorial * (c - 1 - h - r).factorial) = c.factorial := by
      calc _ = c * ((c - 1).choose h * h.factorial * ((c - 1 - h).choose r * r.factorial * (c - 1 - h - r).factorial)) := by ring
        _ = c * ((c - 1).choose h * h.factorial * (c - 1 - h).factorial) := by rw [ha2]
        _ = c * (c - 1).factorial := by rw [ha1]
        _ = c.factorial := ha3
    have hD_id : d * (d - 1).choose k * k.choose l * (l.factorial * (k - l).factorial * (d - 1 - k).factorial) = d.factorial := by
      calc _ = d * ((d - 1).choose k * (k.choose l * l.factorial * (k - l).factorial) * (d - 1 - k).factorial) := by ring
        _ = d * ((d - 1).choose k * k.factorial * (d - 1 - k).factorial) := by rw [hd2]
        _ = d * (d - 1).factorial := by rw [hd1]
        _ = d.factorial := hd3
    calc c * (c - 1).choose h * d * (d - 1).choose k * k.choose l * (c - 1 - h).choose r *
            ((h + l).factorial * (r + (k - l)).factorial * ((c - 1 - h - r) + (d - 1 - k)).factorial) *
            (h.factorial * r.factorial * (c - 1 - h - r).factorial * l.factorial * (k - l).factorial * (d - 1 - k).factorial)
        = (c * (c - 1).choose h * (c - 1 - h).choose r * (h.factorial * r.factorial * (c - 1 - h - r).factorial)) *
          (d * (d - 1).choose k * k.choose l * (l.factorial * (k - l).factorial * (d - 1 - k).factorial)) *
          ((h + l).factorial * (r + (k - l)).factorial * ((c - 1 - h - r) + (d - 1 - k)).factorial) := by ring
      _ = c.factorial * d.factorial *
          (((h + l).choose h * h.factorial * l.factorial) *
           ((r + (k - l)).choose r * r.factorial * (k - l).factorial) *
           (((c - 1 - h - r) + (d - 1 - k)).choose (c - 1 - h - r) * (c - 1 - h - r).factorial * (d - 1 - k).factorial)) := by
          rw [hA_id, hD_id, hb1, hb2, hb3]
      _ = _ := by ring
  have hfacR :
      (c : ℝ) * (((c - 1).choose h : ℕ) : ℝ) * (d : ℝ) * (((d - 1).choose k : ℕ) : ℝ) *
        ((k.choose l : ℕ) : ℝ) * (((c - 1 - h).choose r : ℕ) : ℝ) *
        ((((h + l).factorial : ℕ) : ℝ) * (((r + (k - l)).factorial : ℕ) : ℝ) *
          ((((c - 1 - h - r) + (d - 1 - k)).factorial : ℕ) : ℝ)) =
      ((c.factorial : ℕ) : ℝ) * ((d.factorial : ℕ) : ℝ) *
        ((((h + l).choose h : ℕ) : ℝ) * (((r + (k - l)).choose r : ℕ) : ℝ) *
          ((((c - 1 - h - r) + (d - 1 - k)).choose (c - 1 - h - r) : ℕ) : ℝ)) := by
    exact_mod_cast hfac_nat
  have hrmR : (remCard : ℝ) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (((n - 2).descFactorial (c + d - 2) : ℕ) : ℝ)) =
      (M : ℝ) * (((c.factorial : ℕ) : ℝ) * ((d.factorial : ℕ) : ℝ)) := by
    have : remCard * (n * (n - 1) * (n - 2).descFactorial (c + d - 2)) = M * (c.factorial * d.factorial) := hrm
    exact_mod_cast this
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : (n - 1) + 1 = n)
    linarith
  rw [hcast] at hrmR
  have hne_n : (n : ℝ) ≠ 0 := by positivity
  have hne_nm1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  push_cast
  rw [hcast]
  have hne2' : ((N.descFactorial (c + d - 2) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by dsimp only [N, c, d]; omega)))
  field_simp [hne_n, hne_nm1, hne2']
  have hrmR'' : (remCard : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) * ((N.descFactorial (c + d - 2) : ℕ) : ℝ)) =
      (M : ℝ) * (((c.factorial : ℕ) : ℝ) * ((d.factorial : ℕ) : ℝ)) := hrmR
  calc ((i.choose (h + l) : ℕ) : ℝ) * (((h + l).choose h : ℕ) : ℝ) *
          (((kpos - i).choose (r + (k - l)) : ℕ) : ℝ) * (((r + (k - l)).choose r : ℕ) : ℝ) *
          (((N - kpos).choose ((c - 1 - h - r) + (d - 1 - k)) : ℕ) : ℝ) *
          ((((c - 1 - h - r) + (d - 1 - k)).choose (c - 1 - h - r) : ℕ) : ℝ) *
          (remCard : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ((N.descFactorial (c + d - 2) : ℕ) : ℝ)
      = (((i.choose (h + l) : ℕ) : ℝ) * (((kpos - i).choose (r + (k - l)) : ℕ) : ℝ) *
          (((N - kpos).choose ((c - 1 - h - r) + (d - 1 - k)) : ℕ) : ℝ)) *
        ((((h + l).choose h : ℕ) : ℝ) * (((r + (k - l)).choose r : ℕ) : ℝ) *
          ((((c - 1 - h - r) + (d - 1 - k)).choose (c - 1 - h - r) : ℕ) : ℝ)) *
        ((remCard : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) * ((N.descFactorial (c + d - 2) : ℕ) : ℝ))) := by ring
    _ = (((i.choose (h + l) : ℕ) : ℝ) * (((kpos - i).choose (r + (k - l)) : ℕ) : ℝ) *
          (((N - kpos).choose ((c - 1 - h - r) + (d - 1 - k)) : ℕ) : ℝ)) *
        (M : ℝ) * (((c.factorial : ℕ) : ℝ) * ((d.factorial : ℕ) : ℝ) *
          ((((h + l).choose h : ℕ) : ℝ) * (((r + (k - l)).choose r : ℕ) : ℝ) *
            ((((c - 1 - h - r) + (d - 1 - k)).choose (c - 1 - h - r) : ℕ) : ℝ))) := by rw [hrmR'']; ring
    _ = (((i.choose (h + l) : ℕ) : ℝ) * (((kpos - i).choose (r + (k - l)) : ℕ) : ℝ) *
          (((N - kpos).choose ((c - 1 - h - r) + (d - 1 - k)) : ℕ) : ℝ)) *
        (M : ℝ) * ((c : ℝ) * (((c - 1).choose h : ℕ) : ℝ) * (d : ℝ) * (((d - 1).choose k : ℕ) : ℝ) *
          ((k.choose l : ℕ) : ℝ) * (((c - 1 - h).choose r : ℕ) : ℝ) *
          ((((h + l).factorial : ℕ) : ℝ) * (((r + (k - l)).factorial : ℕ) : ℝ) *
            ((((c - 1 - h - r) + (d - 1 - k)).factorial : ℕ) : ℝ))) := by rw [← hfacR]
    _ = _ := by ring

/-- Unified distinct-block placement-column formula:
`colVec L hsum (epsQ : ℝ) p = (M / (n*(n-1))) • bernsteinVec hn (sepPoly f_{c,h} f_{d,k} + epsQ * sepPoly f_{d,k} f_{c,h})`. -/
lemma colVec_diff_block_eq_bernsteinVec {n : ℕ} (hn : 2 ≤ n) (L : List ℕ) (hsum : L.sum = n)
    (epsQ : ℚ) (A D : Fin L.length) (hAD : A ≠ D)
    {h k : ℕ} (hh : h < L[A.val]) (hk : k < L[D.val])
    (p : PairIdx n) (hp1 : p.1.1 = blockElem L hsum A h hh) (hp2 : p.1.2 = blockElem L hsum D k hk) :
    let M := Fintype.card (LabeledWord L hsum)
    colVec L hsum (epsQ : ℝ) p =
      ((M : ℝ) / ((n * (n - 1) : ℕ) : ℝ)) •
        bernsteinVec hn
          (sepPoly (f_poly L[A.val] h) (f_poly L[D.val] k) +
            Polynomial.C (Polynomial.C epsQ) * sepPoly (f_poly L[D.val] k) (f_poly L[A.val] h)) := by
  intro M
  funext q
  have hcol_split : colVec L hsum (epsQ : ℝ) p q =
      (((Finset.univ : Finset (LabeledWord L hsum)).filter
        (fun s => s.1 p.1.1 = q.1.1 ∧ s.1 p.1.2 = q.1.2)).card : ℝ) +
      (epsQ : ℝ) * (((Finset.univ : Finset (LabeledWord L hsum)).filter
        (fun s => s.1 p.1.1 = q.1.2 ∧ s.1 p.1.2 = q.1.1)).card : ℝ) := by
    unfold colVec
    have hrew : ∀ s : LabeledWord L hsum,
        (if s.1 p.1.1 = q.1.1 ∧ s.1 p.1.2 = q.1.2 then (1 : ℝ)
         else if s.1 p.1.1 = q.1.2 ∧ s.1 p.1.2 = q.1.1 then (epsQ : ℝ) else 0) =
        (if s.1 p.1.1 = q.1.1 ∧ s.1 p.1.2 = q.1.2 then (1 : ℝ) else 0) +
        (epsQ : ℝ) * (if s.1 p.1.1 = q.1.2 ∧ s.1 p.1.2 = q.1.1 then (1 : ℝ) else 0) := by
      intro s; split_ifs with h1 h2 h2'
      · exact absurd (h1.1.symm.trans h2.1) (ne_of_lt q.2)
      · ring
      · ring
      · ring
    rw [Finset.sum_congr rfl fun s _ => hrew s, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_boole, Finset.sum_boole]
  rw [hcol_split, hp1, hp2]
  have hswap_filt : (Finset.univ : Finset (LabeledWord L hsum)).filter
      (fun s => s.1 (blockElem L hsum A h hh) = q.1.2 ∧ s.1 (blockElem L hsum D k hk) = q.1.1) =
      (Finset.univ : Finset (LabeledWord L hsum)).filter
      (fun s => s.1 (blockElem L hsum D k hk) = q.1.1 ∧ s.1 (blockElem L hsum A h hh) = q.1.2) := by
    ext s; simp [and_comm]
  rw [hswap_filt,
      card_labeledWord_diff_block_ordered hn L hsum A D hAD hh hk q,
      card_labeledWord_diff_block_ordered hn L hsum D A hAD.symm hk hh q]
  simp only [Pi.smul_apply, smul_eq_mul, bernsteinVec, bernsteinCoeffQ_add, bernsteinCoeffQ_smul]
  push_cast
  ring

/-! ## Section 3: Folded Bernstein-Legendre Basis, Dual Vectors, and Ratio Criterion (`eq:L1`, `eq:L2`) -/

/-- Index set of the folded Bernstein-Legendre basis of degree `≤ N`:
`(true, r, s)` for symmetric `B^+_{r, s}` (`s ≤ r`, `r + s ≤ N`),
`(false, r, s)` for antisymmetric `B^-_{r, s}` (`s < r`, `r + s ≤ N`). -/
abbrev FoldedIdx (N : ℕ) :=
  { x : Bool × Fin (N + 1) × Fin (N + 1) //
      x.2.1.val + x.2.2.val ≤ N ∧ (if x.1 then x.2.2.val ≤ x.2.1.val else x.2.2.val < x.2.1.val) }

/-- Explicit bijection `FoldedIdx (n - 2) ≃ PairIdx n` (`2 ≤ n`). -/
def foldedIdxEquivPairIdx {n : ℕ} (hn : 2 ≤ n) : FoldedIdx (n - 2) ≃ PairIdx n where
  toFun := fun ⟨⟨b, r, s⟩, hsum, hord⟩ =>
    if b then
      ⟨(⟨r.val, by dsimp only at hsum; omega⟩, ⟨r.val + s.val + 1, by dsimp only at hsum; omega⟩), by simp [Fin.lt_def]⟩
    else
      ⟨(⟨s.val, by dsimp only at hsum; omega⟩, ⟨s.val + r.val + 1, by dsimp only at hsum; omega⟩), by simp [Fin.lt_def]⟩
  invFun := fun q =>
    let a := q.1.1.val
    let b := q.1.2.val - 1 - q.1.1.val
    have ha : a ≤ n - 2 := by have := q.1.2.isLt; have := q.2; omega
    have hb : b ≤ n - 2 := by have := q.1.2.isLt; have := q.2; omega
    have hab : a + b ≤ n - 2 := by have := q.1.2.isLt; have := q.2; omega
    if hba : b ≤ a then
      ⟨(true, ⟨a, by omega⟩, ⟨b, by omega⟩), hab, by simp [hba]⟩
    else
      ⟨(false, ⟨b, by omega⟩, ⟨a, by omega⟩), by dsimp only; omega, by simp; omega⟩
  left_inv := fun ⟨⟨b, r, s⟩, hsum, hord⟩ => by
    cases b with
    | true =>
        simp only [↓reduceIte] at hord ⊢
        have hsub : r.val + s.val + 1 - 1 - r.val = s.val := by omega
        simp only [hsub, hord, ↓reduceDIte]
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hord ⊢
        have hsub : s.val + r.val + 1 - 1 - s.val = r.val := by omega
        have hnot : ¬ r.val ≤ s.val := by omega
        simp only [hsub, hnot, ↓reduceDIte]
  right_inv := fun q => by
    dsimp only
    by_cases hba : q.1.2.val - 1 - q.1.1.val ≤ q.1.1.val
    · rw [dite_eq_left hba]; dsimp only; rw [ite_eq_left rfl]
      apply Subtype.ext; apply Prod.ext
      · exact Fin.ext rfl
      · apply Fin.ext; dsimp only; have h1 := q.2; have h2 := q.1.2.isLt; simp only [Fin.lt_def] at h1; omega
    · rw [dite_eq_right hba]; dsimp only; rw [ite_eq_right Bool.false_ne_true]
      apply Subtype.ext; apply Prod.ext
      · exact Fin.ext rfl
      · apply Fin.ext; dsimp only; have h1 := q.2; have h2 := q.1.2.isLt; simp only [Fin.lt_def] at h1; omega

/-- Basis polynomial `basisPoly idx = L_r(u) L_s(v) ± L_s(u) L_r(v)`. -/
noncomputable def basisPoly {N : ℕ} (idx : FoldedIdx N) : BivPoly :=
  foldedLegPoly (if idx.1.1 then 1 else -1) idx.1.2.1.val idx.1.2.2.val

/-- Basis vector `basisVec hn idx = bernsteinVec hn (basisPoly idx) ∈ PairVec n`. -/
noncomputable def basisVec {n : ℕ} (hn : 2 ≤ n) (idx : FoldedIdx (n - 2)) : PairVec n :=
  bernsteinVec hn (basisPoly idx)

/-- Squared `L^2([0, 1]^2)` norm of `basisPoly idx`. -/
noncomputable def basisNormSq {N : ℕ} (idx : FoldedIdx N) : ℚ :=
  (if idx.1.2.1.val = idx.1.2.2.val then (4 : ℚ) else 2) /
    (((2 * idx.1.2.1.val + 1) * (2 * idx.1.2.2.val + 1) : ℕ) : ℚ)

lemma basisNormSq_pos {N : ℕ} (idx : FoldedIdx N) : 0 < basisNormSq idx := by
  unfold basisNormSq
  split_ifs <;> positivity

lemma bivTotalDegLe_basisPoly {N : ℕ} (idx : FoldedIdx N) : bivTotalDegLe N (basisPoly idx) := by
  unfold basisPoly foldedLegPoly
  refine bivTotalDegLe_add
    (bivTotalDegLe_sepPoly (df := idx.1.2.1.val) (dg := idx.1.2.2.val)
      (by rw [shiftLeg_natDegree]) (by rw [shiftLeg_natDegree]) idx.2.1)
    (bivTotalDegLe_smul _ (bivTotalDegLe_sepPoly (df := idx.1.2.2.val) (dg := idx.1.2.1.val)
      (by rw [shiftLeg_natDegree]) (by rw [shiftLeg_natDegree]) (by have := idx.2.1; omega)))

lemma bivIntSq_add (P Q : BivPoly) : bivIntSq (P + Q) = bivIntSq P + bivIntSq Q := by
  have hdeg : ∀ (R : BivPoly) (M : ℕ), R.natDegree ≤ M →
      bivIntSq R = polyInt01 (∑ b ∈ Finset.range (M + 1), Polynomial.C (polyInt01 (R.coeff b)) * Polynomial.X ^ b) := by
    intro R M hM
    unfold bivIntSq; congr 1
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro b _ hb
    have hlt : R.natDegree < b := by simp only [Finset.mem_range] at hb; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, polyInt01_zero, map_zero, zero_mul]
  let M := max P.natDegree Q.natDegree
  rw [hdeg (P + Q) M (le_trans (Polynomial.natDegree_add_le P Q) le_rfl),
      hdeg P M (le_max_left _ _), hdeg Q M (le_max_right _ _),
      ← polyInt01_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Polynomial.coeff_add, polyInt01_add, map_add, add_mul]

lemma bivIntSq_smul (c : ℚ) (P : BivPoly) :
    bivIntSq (Polynomial.C (Polynomial.C c) * P) = c * bivIntSq P := by
  have hdeg : ∀ (R : BivPoly) (M : ℕ), R.natDegree ≤ M →
      bivIntSq R = polyInt01 (∑ b ∈ Finset.range (M + 1), Polynomial.C (polyInt01 (R.coeff b)) * Polynomial.X ^ b) := by
    intro R M hM
    unfold bivIntSq; congr 1
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro b _ hb
    have hlt : R.natDegree < b := by simp only [Finset.mem_range] at hb; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, polyInt01_zero, map_zero, zero_mul]
  let M := max (Polynomial.C (Polynomial.C c) * P).natDegree P.natDegree
  rw [hdeg _ M (le_max_left _ _), hdeg P M (le_max_right _ _), ← polyInt01_C_mul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Polynomial.coeff_C_mul, polyInt01_C_mul, map_mul, mul_assoc]

lemma bivIntSq_sum {ι : Type*} (s : Finset ι) (f : ι → BivPoly) :
    bivIntSq (∑ i ∈ s, f i) = ∑ i ∈ s, bivIntSq (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bivIntSq, polyInt01_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bivIntSq_add, ih]

/-- Exact `L^2([0, 1]^2)` orthogonality of the folded Legendre basis `basisPoly`. -/
lemma bivIntSq_basisPoly_orth {N : ℕ} (i j : FoldedIdx N) :
    bivIntSq (basisPoly i * basisPoly j) = if i = j then basisNormSq i else 0 := by
  unfold basisPoly foldedLegPoly
  set ei : ℚ := if i.1.1 then 1 else -1
  set ej : ℚ := if j.1.1 then 1 else -1
  set r1 := i.1.2.1.val
  set s1 := i.1.2.2.val
  set r2 := j.1.2.1.val
  set s2 := j.1.2.2.val
  have hexp :
      (sepPoly (shiftLeg r1) (shiftLeg s1) + Polynomial.C (Polynomial.C ei) * sepPoly (shiftLeg s1) (shiftLeg r1)) *
      (sepPoly (shiftLeg r2) (shiftLeg s2) + Polynomial.C (Polynomial.C ej) * sepPoly (shiftLeg s2) (shiftLeg r2)) =
      sepPoly (shiftLeg r1 * shiftLeg r2) (shiftLeg s1 * shiftLeg s2) +
      Polynomial.C (Polynomial.C ej) * sepPoly (shiftLeg r1 * shiftLeg s2) (shiftLeg s1 * shiftLeg r2) +
      Polynomial.C (Polynomial.C ei) * sepPoly (shiftLeg s1 * shiftLeg r2) (shiftLeg r1 * shiftLeg s2) +
      Polynomial.C (Polynomial.C (ei * ej)) * sepPoly (shiftLeg s1 * shiftLeg s2) (shiftLeg r1 * shiftLeg r2) := by
    calc (sepPoly (shiftLeg r1) (shiftLeg s1) + Polynomial.C (Polynomial.C ei) * sepPoly (shiftLeg s1) (shiftLeg r1)) *
          (sepPoly (shiftLeg r2) (shiftLeg s2) + Polynomial.C (Polynomial.C ej) * sepPoly (shiftLeg s2) (shiftLeg r2))
        = sepPoly (shiftLeg r1) (shiftLeg s1) * sepPoly (shiftLeg r2) (shiftLeg s2) +
          Polynomial.C (Polynomial.C ej) * (sepPoly (shiftLeg r1) (shiftLeg s1) * sepPoly (shiftLeg s2) (shiftLeg r2)) +
          Polynomial.C (Polynomial.C ei) * (sepPoly (shiftLeg s1) (shiftLeg r1) * sepPoly (shiftLeg r2) (shiftLeg s2)) +
          (Polynomial.C (Polynomial.C ei) * Polynomial.C (Polynomial.C ej)) *
            (sepPoly (shiftLeg s1) (shiftLeg r1) * sepPoly (shiftLeg s2) (shiftLeg r2)) := by ring
      _ = _ := by rw [sepPoly_mul, sepPoly_mul, sepPoly_mul, sepPoly_mul, ← map_mul, ← map_mul]
  rw [hexp, bivIntSq_add, bivIntSq_add, bivIntSq_add, bivIntSq_smul, bivIntSq_smul, bivIntSq_smul,
      bivIntSq_sepPoly, bivIntSq_sepPoly, bivIntSq_sepPoly, bivIntSq_sepPoly]
  simp only [polyInt01_shiftLeg_orth]
  have hs1_le : s1 ≤ r1 := by have h := i.2.2; cases hb : i.1.1 <;> simp [hb] at h <;> omega
  have hs2_le : s2 ≤ r2 := by have h := j.2.2; cases hb : j.1.1 <;> simp [hb] at h <;> omega
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    have hej : ej = ei := rfl
    have hr2 : r2 = r1 := rfl
    have hs2 : s2 = s1 := rfl
    rw [hej, hr2, hs2]
    have hei2 : ei * ei = 1 := by cases hb : i.1.1 <;> simp [ei, hb]
    have hnorm : basisNormSq i = (if r1 = s1 then (4 : ℚ) else 2) / (((2 * r1 + 1) * (2 * s1 + 1) : ℕ) : ℚ) := rfl
    rw [hnorm]
    by_cases hrs : r1 = s1
    · have hb_true : i.1.1 = true := by
        have h := i.2.2; cases hb : i.1.1
        · simp [hb] at h; omega
        · rfl
      have hei1 : ei = 1 := by simp [ei, hb_true]
      simp only [hrs, ↓reduceIte, hei1, one_mul]
      push_cast
      field_simp
      ring
    · have hsr : s1 ≠ r1 := Ne.symm hrs
      simp only [hrs, hsr, ↓reduceIte]
      push_cast
      rw [hei2]
      field_simp
      ring
  · rw [ite_eq_right hij]
    by_cases hbool : i.1.1 = j.1.1
    · have hne_pair : ¬ (r1 = r2 ∧ s1 = s2) := by
        rintro ⟨hr, hs⟩
        apply hij
        exact Subtype.ext (Prod.ext hbool (Prod.ext (Fin.ext hr) (Fin.ext hs)))
      have hne_swap : ¬ (r1 = s2 ∧ s1 = r2) := by
        rintro ⟨h1, h2⟩
        apply hne_pair; omega
      have h1 : (if r1 = r2 then 1 / (2 * (r2 : ℚ) + 1) else 0) *
          (if s1 = s2 then 1 / (2 * (s2 : ℚ) + 1) else 0) = 0 := by
        by_cases hr : r1 = r2
        · have hs : s1 ≠ s2 := fun hs => hne_pair ⟨hr, hs⟩
          simp [hr, hs]
        · simp [hr]
      have h2 : (if r1 = s2 then 1 / (2 * (s2 : ℚ) + 1) else 0) *
          (if s1 = r2 then 1 / (2 * (r2 : ℚ) + 1) else 0) = 0 := by
        by_cases hr : r1 = s2
        · have hs : s1 ≠ r2 := fun hs => hne_swap ⟨hr, hs⟩
          simp [hr, hs]
        · simp [hr]
      have h3 : (if s1 = r2 then 1 / (2 * (r2 : ℚ) + 1) else 0) *
          (if r1 = s2 then 1 / (2 * (s2 : ℚ) + 1) else 0) = 0 := by
        rw [mul_comm]; exact h2
      have h4 : (if s1 = s2 then 1 / (2 * (s2 : ℚ) + 1) else 0) *
          (if r1 = r2 then 1 / (2 * (r2 : ℚ) + 1) else 0) = 0 := by
        rw [mul_comm]; exact h1
      rw [h1, h2, h3, h4]; ring
    · have hprod_e : ei * ej = -1 := by
        cases h1 : i.1.1 <;> cases h2 : j.1.1 <;> simp [ei, ej, h1, h2] at hbool ⊢
      have hsum_e : ei + ej = 0 := by
        cases h1 : i.1.1 <;> cases h2 : j.1.1 <;> simp [ei, ej, h1, h2] at hbool ⊢
      rw [hprod_e]
      calc (if r1 = r2 then 1 / (2 * (r2 : ℚ) + 1) else 0) * (if s1 = s2 then 1 / (2 * (s2 : ℚ) + 1) else 0) +
            ej * ((if r1 = s2 then 1 / (2 * (s2 : ℚ) + 1) else 0) * (if s1 = r2 then 1 / (2 * (r2 : ℚ) + 1) else 0)) +
            ei * ((if s1 = r2 then 1 / (2 * (r2 : ℚ) + 1) else 0) * (if r1 = s2 then 1 / (2 * (s2 : ℚ) + 1) else 0)) +
            -1 * ((if s1 = s2 then 1 / (2 * (s2 : ℚ) + 1) else 0) * (if r1 = r2 then 1 / (2 * (r2 : ℚ) + 1) else 0))
          = (ei + ej) * ((if r1 = s2 then 1 / (2 * (s2 : ℚ) + 1) else 0) *
                (if s1 = r2 then 1 / (2 * (r2 : ℚ) + 1) else 0)) := by ring
        _ = 0 := by rw [hsum_e, zero_mul]

/-- Every bivariate polynomial `P` of total degree `≤ D ≤ N` expands uniquely in `{basisPoly idx}`
using only indices of degree `≤ D`! -/
lemma bivPoly_eq_sum_basisPoly {D N : ℕ} (hDN : D ≤ N) {P : BivPoly} (hP : bivTotalDegLe D P) :
    P = ∑ idx : FoldedIdx N,
      if idx.1.2.1.val + idx.1.2.2.val ≤ D then
        Polynomial.C (Polynomial.C (bivIntSq (P * basisPoly idx) / basisNormSq idx)) * basisPoly idx
      else 0 := by
  -- First show `P` is a linear combination of `basisPoly idx` with `r + s ≤ D`.
  have hspan : ∃ c : FoldedIdx N → ℚ,
      (∀ idx, D < idx.1.2.1.val + idx.1.2.2.val → c idx = 0) ∧
      P = ∑ idx : FoldedIdx N, Polynomial.C (Polynomial.C (c idx)) * basisPoly idx := by
    -- Express every `sepPoly (shiftLeg r) (shiftLeg s)` (`r + s ≤ D`) in `{basisPoly idx}`!
    have hsep_leg : ∀ r s : ℕ, r + s ≤ D →
        ∃ c : FoldedIdx N → ℚ,
          (∀ idx, D < idx.1.2.1.val + idx.1.2.2.val → c idx = 0) ∧
          sepPoly (shiftLeg r) (shiftLeg s) = ∑ idx : FoldedIdx N, Polynomial.C (Polynomial.C (c idx)) * basisPoly idx := by
      intro r s hrs
      by_cases hsr : s < r
      · let i1 : FoldedIdx N := ⟨(true, ⟨r, by omega⟩, ⟨s, by omega⟩), by dsimp only; omega, by simp; omega⟩
        let i2 : FoldedIdx N := ⟨(false, ⟨r, by omega⟩, ⟨s, by omega⟩), by dsimp only; omega, by simp; omega⟩
        refine ⟨fun idx => (if idx = i1 then 1 / 2 else 0) + (if idx = i2 then 1 / 2 else 0), ?_, ?_⟩
        · intro idx hdeg
          have h1 : idx ≠ i1 := fun h => by subst h; dsimp [i1] at hdeg; omega
          have h2 : idx ≠ i2 := fun h => by subst h; dsimp [i2] at hdeg; omega
          simp [h1, h2]
        · simp_rw [map_add, add_mul, Finset.sum_add_distrib]
          have hs1 : (∑ idx : FoldedIdx N, Polynomial.C (Polynomial.C (if idx = i1 then (1 / 2 : ℚ) else 0)) * basisPoly idx) =
              Polynomial.C (Polynomial.C (1 / 2 : ℚ)) * basisPoly i1 := by
            rw [Finset.sum_eq_single i1]
            · simp
            · intro idx _ hne; simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ i1) hnot
          have hs2 : (∑ idx : FoldedIdx N, Polynomial.C (Polynomial.C (if idx = i2 then (1 / 2 : ℚ) else 0)) * basisPoly idx) =
              Polynomial.C (Polynomial.C (1 / 2 : ℚ)) * basisPoly i2 := by
            rw [Finset.sum_eq_single i2]
            · simp
            · intro idx _ hne; simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ i2) hnot
          rw [hs1, hs2]
          unfold basisPoly foldedLegPoly; dsimp only [i1, i2]; simp only [↓reduceIte, Bool.false_eq_true]
          have hhalf : Polynomial.C (Polynomial.C (1 / 2 : ℚ)) + Polynomial.C (Polynomial.C (1 / 2 : ℚ)) = (1 : BivPoly) := by
            rw [← map_add, ← map_add]; norm_num
          have hhalf2 : Polynomial.C (Polynomial.C (1 / 2 : ℚ)) * Polynomial.C (Polynomial.C (1 : ℚ)) +
              Polynomial.C (Polynomial.C (1 / 2 : ℚ)) * Polynomial.C (Polynomial.C (-1 : ℚ)) = (0 : BivPoly) := by
            rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add]; norm_num
          calc sepPoly (shiftLeg r) (shiftLeg s)
              = 1 * sepPoly (shiftLeg r) (shiftLeg s) + 0 * sepPoly (shiftLeg s) (shiftLeg r) := by ring
            _ = _ := by rw [← hhalf, ← hhalf2]; ring
      · by_cases hrs_eq : r = s
        · subst hrs_eq
          let i1 : FoldedIdx N := ⟨(true, ⟨r, by omega⟩, ⟨r, by omega⟩), by dsimp only; omega, by simp⟩
          refine ⟨fun idx => if idx = i1 then 1 / 2 else 0, ?_, ?_⟩
          · intro idx hdeg
            have h1 : idx ≠ i1 := fun h => by subst h; dsimp [i1] at hdeg; omega
            simp [h1]
          · rw [Finset.sum_eq_single i1]
            · simp only [↓reduceIte]; unfold basisPoly foldedLegPoly; dsimp only [i1]; simp only [↓reduceIte]
              have hhalf : Polynomial.C (Polynomial.C (1 / 2 : ℚ)) * (1 + Polynomial.C (Polynomial.C (1 : ℚ))) = (1 : BivPoly) := by
                have h1 : (1 : BivPoly) = Polynomial.C (Polynomial.C 1) := by simp
                rw [h1, ← map_add, ← map_add, ← map_mul, ← map_mul]; norm_num
              calc sepPoly (shiftLeg r) (shiftLeg r) = 1 * sepPoly (shiftLeg r) (shiftLeg r) := by ring
                _ = _ := by rw [← hhalf]; ring
            · intro idx _ hne; simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ i1) hnot
        · have hrs_lt : r < s := by omega
          let i1 : FoldedIdx N := ⟨(true, ⟨s, by omega⟩, ⟨r, by omega⟩), by dsimp only; omega, by simp; omega⟩
          let i2 : FoldedIdx N := ⟨(false, ⟨s, by omega⟩, ⟨r, by omega⟩), by dsimp only; omega, by simp; omega⟩
          refine ⟨fun idx => (if idx = i1 then 1 / 2 else 0) + (if idx = i2 then -1 / 2 else 0), ?_, ?_⟩
          · intro idx hdeg
            have h1 : idx ≠ i1 := fun h => by subst h; dsimp [i1] at hdeg; omega
            have h2 : idx ≠ i2 := fun h => by subst h; dsimp [i2] at hdeg; omega
            simp [h1, h2]
          · simp_rw [map_add, add_mul, Finset.sum_add_distrib]
            have hs1 : (∑ idx : FoldedIdx N, Polynomial.C (Polynomial.C (if idx = i1 then (1 / 2 : ℚ) else 0)) * basisPoly idx) =
                Polynomial.C (Polynomial.C (1 / 2 : ℚ)) * basisPoly i1 := by
              rw [Finset.sum_eq_single i1]
              · simp
              · intro idx _ hne; simp [hne]
              · intro hnot; exact absurd (Finset.mem_univ i1) hnot
            have hs2 : (∑ idx : FoldedIdx N, Polynomial.C (Polynomial.C (if idx = i2 then (-1 / 2 : ℚ) else 0)) * basisPoly idx) =
                Polynomial.C (Polynomial.C (-1 / 2 : ℚ)) * basisPoly i2 := by
              rw [Finset.sum_eq_single i2]
              · simp
              · intro idx _ hne; simp [hne]
              · intro hnot; exact absurd (Finset.mem_univ i2) hnot
            rw [hs1, hs2]
            unfold basisPoly foldedLegPoly; dsimp only [i1, i2]; simp only [↓reduceIte, Bool.false_eq_true]
            have h0 : Polynomial.C (Polynomial.C (1 / 2 : ℚ)) + Polynomial.C (Polynomial.C (-1 / 2 : ℚ)) = (0 : BivPoly) := by
              rw [← map_add, ← map_add]; norm_num
            have h1 : Polynomial.C (Polynomial.C (1 / 2 : ℚ)) * Polynomial.C (Polynomial.C (1 : ℚ)) +
                Polynomial.C (Polynomial.C (-1 / 2 : ℚ)) * Polynomial.C (Polynomial.C (-1 : ℚ)) = (1 : BivPoly) := by
              rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add]; norm_num
            calc sepPoly (shiftLeg r) (shiftLeg s)
                = 0 * sepPoly (shiftLeg s) (shiftLeg r) + 1 * sepPoly (shiftLeg r) (shiftLeg s) := by ring
              _ = _ := by rw [← h0, ← h1]; ring
    -- Expand `P` in monomials `sepPoly X^h X^l`, each `X^h` / `X^l` in `shiftLeg`, then apply `hsep_leg`!
    have hmon_span : ∀ h l : ℕ, h + l ≤ D →
        ∃ c : FoldedIdx N → ℚ,
          (∀ idx, D < idx.1.2.1.val + idx.1.2.2.val → c idx = 0) ∧
          sepPoly (Polynomial.X ^ h) (Polynomial.X ^ l) = ∑ idx : FoldedIdx N, Polynomial.C (Polynomial.C (c idx)) * basisPoly idx := by
      intro h l hhl
      rcases exists_shiftLeg_expansion h (Polynomial.X ^ h) (by simp) with ⟨a, ha⟩
      rcases exists_shiftLeg_expansion l (Polynomial.X ^ l) (by simp) with ⟨b, hb⟩
      choose cf hcf_deg hcf_eq using hsep_leg
      refine ⟨fun idx => ∑ r : Fin (h + 1), ∑ s : Fin (l + 1),
          if hrs : r.val + s.val ≤ D then a r * b s * cf r.val s.val hrs idx else 0, ?_, ?_⟩
      · intro idx hdeg
        apply Finset.sum_eq_zero; intro r _
        apply Finset.sum_eq_zero; intro s _
        split_ifs with hrs
        · rw [hcf_deg r.val s.val hrs idx hdeg, mul_zero]
        · rfl
      · rw [ha, hb]
        have hsep_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Polynomial ℚ) (g : Polynomial ℚ),
            sepPoly (∑ x ∈ s, f x) g = ∑ x ∈ s, sepPoly (f x) g := by
          classical
          intro ι s f g
          induction s using Finset.induction_on with
          | empty => apply bivPoly_ext; intro x y; simp [bivCoeff_sepPoly, bivCoeff_zero]
          | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, sepPoly_add_left, ih]
        have hsep_sumR : ∀ {ι : Type} (s : Finset ι) (f : Polynomial ℚ) (g : ι → Polynomial ℚ),
            sepPoly f (∑ x ∈ s, g x) = ∑ x ∈ s, sepPoly f (g x) := by
          classical
          intro ι s f g
          induction s using Finset.induction_on with
          | empty => apply bivPoly_ext; intro x y; simp [bivCoeff_sepPoly, bivCoeff_zero]
          | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, sepPoly_add_right, ih]
        have hL_sum := hsep_sum Finset.univ
          (fun k : Fin (h + 1) => Polynomial.C (a k) * shiftLeg k.val)
          (∑ k : Fin (l + 1), Polynomial.C (b k) * shiftLeg k.val)
        have hR_sum : ∀ k : Fin (h + 1),
            sepPoly (Polynomial.C (a k) * shiftLeg k.val)
              (∑ j : Fin (l + 1), Polynomial.C (b j) * shiftLeg j.val) =
            ∑ j : Fin (l + 1), sepPoly (Polynomial.C (a k) * shiftLeg k.val) (Polynomial.C (b j) * shiftLeg j.val) :=
          fun k => hsep_sumR Finset.univ (Polynomial.C (a k) * shiftLeg k.val)
            (fun j : Fin (l + 1) => Polynomial.C (b j) * shiftLeg j.val)
        rw [hL_sum]
        simp_rw [hR_sum, sepPoly_smul_left, sepPoly_smul_right]
        simp_rw [map_sum, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hrs : r.val + s.val ≤ D := by have := r.isLt; have := s.isLt; omega
        rw [hcf_eq r.val s.val hrs, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [dite_eq_left hrs]; simp only [map_mul]; ring
    choose cm hcm_deg hcm_eq using hmon_span
    refine ⟨fun idx => ∑ h ∈ Finset.range (D + 1), ∑ l ∈ Finset.range (D + 1 - h),
        if hhl : h + l ≤ D then bivCoeff P h l * cm h l hhl idx else 0, ?_, ?_⟩
    · intro idx hdeg
      apply Finset.sum_eq_zero; intro h _
      apply Finset.sum_eq_zero; intro l _
      split_ifs with hhl
      · rw [hcm_deg h l hhl idx hdeg, mul_zero]
      · rfl
    · conv_lhs => rw [bivPoly_eq_sum_monom hP]
      simp_rw [map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hhl : h + l ≤ D := by
        have := Finset.mem_range.mp hh; have := Finset.mem_range.mp hl; omega
      rw [hcm_eq h l hhl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [dite_eq_left hhl]; simp only [map_mul]; ring
  rcases hspan with ⟨c, hc_deg, hP_eq⟩
  -- Compute each `c idx` by taking `bivIntSq (P * basisPoly idx)`!
  have hc_val : ∀ idx : FoldedIdx N, c idx = bivIntSq (P * basisPoly idx) / basisNormSq idx := by
    intro idx
    rw [hP_eq, Finset.sum_mul, bivIntSq_sum]
    rw [Finset.sum_eq_single idx]
    · rw [mul_assoc, bivIntSq_smul, bivIntSq_basisPoly_orth, ite_eq_left rfl]
      exact (mul_div_cancel_right₀ (c idx) (ne_of_gt (basisNormSq_pos idx))).symm
    · intro j _ hji
      rw [mul_assoc, bivIntSq_smul, bivIntSq_basisPoly_orth, ite_eq_right hji, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ idx) hnot
  conv_lhs => rw [hP_eq]
  refine Finset.sum_congr rfl fun idx _ => ?_
  by_cases hdeg : idx.1.2.1.val + idx.1.2.2.val ≤ D
  · rw [ite_eq_left hdeg, hc_val idx]
  · rw [ite_eq_right hdeg, hc_deg idx (by omega), map_zero, map_zero, zero_mul]

/-- Orthogonality of `basisPoly idx` against every bivariate polynomial of strictly lower total degree! -/
lemma bivIntSq_eq_zero_of_deg_lt {D N : ℕ} (hDN : D ≤ N) {P : BivPoly} (hP : bivTotalDegLe D P)
    (idx : FoldedIdx N) (hlt : D < idx.1.2.1.val + idx.1.2.2.val) :
    bivIntSq (P * basisPoly idx) = 0 := by
  rw [bivPoly_eq_sum_basisPoly hDN hP, Finset.sum_mul, bivIntSq_sum]
  apply Finset.sum_eq_zero; intro j _
  split_ifs with hj
  · have hne : j ≠ idx := fun h => by subst h; omega
    rw [mul_assoc, bivIntSq_smul, bivIntSq_basisPoly_orth, ite_eq_right hne, mul_zero]
  · rw [zero_mul]; simp [bivIntSq, polyInt01_zero]

/-- Rational change-of-basis matrix `B_mat q idx = bernsteinCoeffQ (n - 2) (basisPoly idx) q.1 (q.2 - 1)`. -/
noncomputable def B_mat {n : ℕ} (_hn : 2 ≤ n) : Matrix (PairIdx n) (FoldedIdx (n - 2)) ℚ :=
  fun q idx => bernsteinCoeffQ (n - 2) (basisPoly idx) q.1.1.val (q.1.2.val - 1)

/-- Square reindexed matrix `B_sq` on `FoldedIdx (n - 2)`! -/
noncomputable def B_sq {n : ℕ} (hn : 2 ≤ n) : Matrix (FoldedIdx (n - 2)) (FoldedIdx (n - 2)) ℚ :=
  fun i j => B_mat hn (foldedIdxEquivPairIdx hn i) j

lemma B_sq_isUnit_det {n : ℕ} (hn : 2 ≤ n) : IsUnit (B_sq hn).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet0
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨v, hv_ne, hv0⟩
  apply hv_ne
  -- Form `P = ∑ idx, v idx * basisPoly idx`; then `bernsteinCoeffQ (n - 2) P i k = 0` on all of `simplexIdx (n - 2)`!
  let P : BivPoly := ∑ idx : FoldedIdx (n - 2), Polynomial.C (Polynomial.C (v idx)) * basisPoly idx
  have hP_deg : bivTotalDegLe (n - 2) P := by
    intro a b hab
    rw [bivCoeff_sum]
    apply Finset.sum_eq_zero; intro idx _
    rw [bivCoeff_smul, bivTotalDegLe_basisPoly idx a b hab, mul_zero]
  have hP_zero : P = 0 := by
    apply bernsteinCoeffQ_injective hP_deg (fun _ _ _ => bivCoeff_zero _ _)
    intro i k hik hkN
    let q : PairIdx n := ⟨(⟨i, by omega⟩, ⟨k + 1, by omega⟩), by simp [Fin.lt_def]; omega⟩
    let idx0 := (foldedIdxEquivPairIdx hn).symm q
    have hrow := congrFun hv0 idx0
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, B_sq, B_mat] at hrow
    have hidx0 : (foldedIdxEquivPairIdx hn) idx0 = q := Equiv.apply_symm_apply _ q
    rw [hidx0] at hrow
    have hq1 : q.1.1.val = i := rfl
    have hq2 : q.1.2.val - 1 = k := by dsimp only [q]; omega
    rw [hq1, hq2] at hrow
    rw [bernsteinCoeffQ_zero]
    dsimp only [P]
    rw [bernsteinCoeffQ_sum]
    simp_rw [bernsteinCoeffQ_smul]
    simpa only [mul_comm] using hrow
  funext idx
  have hint := congrArg (fun Q => bivIntSq (Q * basisPoly idx)) hP_zero
  dsimp only [P] at hint
  rw [Finset.sum_mul, bivIntSq_sum, zero_mul] at hint
  have h0 : bivIntSq 0 = 0 := by simp [bivIntSq, polyInt01_zero]
  rw [h0] at hint
  rw [Finset.sum_eq_single idx] at hint
  · rw [mul_assoc, bivIntSq_smul, bivIntSq_basisPoly_orth, ite_eq_left rfl] at hint
    exact (mul_eq_zero.mp hint).resolve_right (ne_of_gt (basisNormSq_pos idx))
  · intro j _ hji
    rw [mul_assoc, bivIntSq_smul, bivIntSq_basisPoly_orth, ite_eq_right hji, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ idx) hnot

/-- Dual basis vector `dualVec hn idx ∈ PairVec n` biorthogonal to `basisVec hn`! -/
noncomputable def dualVec {n : ℕ} (hn : 2 ≤ n) (idx : FoldedIdx (n - 2)) : PairVec n :=
  fun q => (((B_sq hn)⁻¹ idx ((foldedIdxEquivPairIdx hn).symm q) : ℚ) : ℝ)

lemma pairDot_dualVec_basisVec {n : ℕ} (hn : 2 ≤ n) (i j : FoldedIdx (n - 2)) :
    pairDot (dualVec hn i) (basisVec hn j) = if i = j then 1 else 0 := by
  unfold pairDot dualVec basisVec bernsteinVec
  have hQ : ((∑ q : PairIdx n,
      (B_sq hn)⁻¹ i ((foldedIdxEquivPairIdx hn).symm q) *
        bernsteinCoeffQ (n - 2) (basisPoly j) q.1.1.val (q.1.2.val - 1)) : ℚ) =
      if i = j then 1 else 0 := by
    have hmul := Matrix.nonsing_inv_mul (B_sq hn) (B_sq_isUnit_det hn)
    have hij := congrArg (fun M : Matrix _ _ ℚ => M i j) hmul
    rw [Matrix.mul_apply, Matrix.one_apply] at hij
    rw [← hij]
    refine Fintype.sum_equiv (foldedIdxEquivPairIdx hn).symm _ _ fun q => ?_
    dsimp only [B_sq, B_mat]
    rw [Equiv.apply_symm_apply]
  have hR := congrArg (Rat.cast (K := ℝ)) hQ
  push_cast at hR
  split_ifs at hR ⊢ <;> simpa using hR

lemma eq_sum_pairDot_dualVec_smul_basisVec {n : ℕ} (hn : 2 ≤ n) (v : PairVec n) :
    v = ∑ idx : FoldedIdx (n - 2), pairDot (dualVec hn idx) v • basisVec hn idx := by
  funext q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pairDot, dualVec, basisVec, bernsteinVec]
  have hswap : (∑ idx : FoldedIdx (n - 2),
        (∑ q' : PairIdx n, (((B_sq hn)⁻¹ idx ((foldedIdxEquivPairIdx hn).symm q') : ℚ) : ℝ) * v q') *
        (bernsteinCoeffQ (n - 2) (basisPoly idx) q.1.1.val (q.1.2.val - 1) : ℝ)) =
      ∑ q' : PairIdx n,
        (∑ idx : FoldedIdx (n - 2),
          (bernsteinCoeffQ (n - 2) (basisPoly idx) q.1.1.val (q.1.2.val - 1) : ℝ) *
          (((B_sq hn)⁻¹ idx ((foldedIdxEquivPairIdx hn).symm q') : ℚ) : ℝ)) * v q' := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q' _ => ?_
    refine Finset.sum_congr rfl fun idx _ => by ring
  rw [hswap]
  have hdelta : ∀ q' : PairIdx n,
      (∑ idx : FoldedIdx (n - 2),
        (bernsteinCoeffQ (n - 2) (basisPoly idx) q.1.1.val (q.1.2.val - 1) : ℝ) *
        (((B_sq hn)⁻¹ idx ((foldedIdxEquivPairIdx hn).symm q') : ℚ) : ℝ)) =
      if q = q' then 1 else 0 := by
    intro q'
    have hmul := Matrix.mul_nonsing_inv (B_sq hn) (B_sq_isUnit_det hn)
    have hqq := congrArg (fun M : Matrix _ _ ℚ => M ((foldedIdxEquivPairIdx hn).symm q) ((foldedIdxEquivPairIdx hn).symm q')) hmul
    rw [Matrix.mul_apply, Matrix.one_apply] at hqq
    have hQ : (∑ idx : FoldedIdx (n - 2),
        bernsteinCoeffQ (n - 2) (basisPoly idx) q.1.1.val (q.1.2.val - 1) *
        (B_sq hn)⁻¹ idx ((foldedIdxEquivPairIdx hn).symm q')) =
        if q = q' then 1 else 0 := by
      convert hqq using 1
      · refine Finset.sum_congr rfl fun idx _ => ?_
        dsimp only [B_sq, B_mat]; rw [Equiv.apply_symm_apply]
      · by_cases h : q = q'
        · subst h; simp
        · have hne : (foldedIdxEquivPairIdx hn).symm q ≠ (foldedIdxEquivPairIdx hn).symm q' :=
            fun heq => h ((foldedIdxEquivPairIdx hn).symm.injective heq)
          simp [h, hne]
    have hR := congrArg (Rat.cast (K := ℝ)) hQ
    push_cast at hR
    split_ifs at hR ⊢ <;> simpa using hR
  rw [Finset.sum_congr rfl fun q' _ => by rw [hdelta q']]
  rw [Finset.sum_eq_single q]
  · simp
  · intro q' _ hq'; rw [ite_eq_right (Ne.symm hq'), zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ q) hnot

/-- Exact pairing of `dualVec hn idx` with `bernsteinVec hn P` for any `P` of degree `≤ n - 2`! -/
lemma pairDot_dualVec_bernsteinVec {n : ℕ} (hn : 2 ≤ n) (idx : FoldedIdx (n - 2))
    {P : BivPoly} (hP : bivTotalDegLe (n - 2) P) :
    pairDot (dualVec hn idx) (bernsteinVec hn P) =
      ((bivIntSq (P * basisPoly idx) / basisNormSq idx : ℚ) : ℝ) := by
  have hexp := bivPoly_eq_sum_basisPoly (D := n - 2) (N := n - 2) le_rfl hP
  have hbern : bernsteinVec hn P =
      ∑ j : FoldedIdx (n - 2), ((bivIntSq (P * basisPoly j) / basisNormSq j : ℚ) : ℝ) • basisVec hn j := by
    funext q
    simp only [bernsteinVec, basisVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [hexp]
    rw [bernsteinCoeffQ_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_left j.2.1, bernsteinCoeffQ_smul]
    push_cast; rfl
  rw [hbern]
  have hsum : ∀ (S : Finset (FoldedIdx (n - 2))) (f : FoldedIdx (n - 2) → PairVec n),
      pairDot (dualVec hn idx) (∑ j ∈ S, f j) = ∑ j ∈ S, pairDot (dualVec hn idx) (f j) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp [pairDot]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pairDot_add_right, ih]
  rw [hsum]
  rw [Finset.sum_eq_single idx]
  · rw [pairDot_smul_right, pairDot_dualVec_basisVec, ite_eq_left rfl, mul_one]
  · intro j _ hji
    rw [pairDot_smul_right, pairDot_dualVec_basisVec, ite_eq_right (Ne.symm hji), mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ idx) hnot

/-- Exact `bivIntSq` pairing of a folded separable density with `basisPoly idx`! -/
lemma bivIntSq_folded_sep_basisPoly {N : ℕ} (epsB : Bool) (f g : Polynomial ℚ) (idx : FoldedIdx N) :
    let epsQ : ℚ := if epsB then 1 else -1
    bivIntSq ((sepPoly f g + Polynomial.C (Polynomial.C epsQ) * sepPoly g f) * basisPoly idx) =
      if idx.1.1 = epsB then
        2 * (polyInt01 (f * shiftLeg idx.1.2.1.val) * polyInt01 (g * shiftLeg idx.1.2.2.val) +
          epsQ * (polyInt01 (f * shiftLeg idx.1.2.2.val) * polyInt01 (g * shiftLeg idx.1.2.1.val)))
      else 0 := by
  intro epsQ
  unfold basisPoly foldedLegPoly
  set eIdx : ℚ := if idx.1.1 then 1 else -1
  set r := idx.1.2.1.val
  set s := idx.1.2.2.val
  have hexp :
      (sepPoly f g + Polynomial.C (Polynomial.C epsQ) * sepPoly g f) *
      (sepPoly (shiftLeg r) (shiftLeg s) + Polynomial.C (Polynomial.C eIdx) * sepPoly (shiftLeg s) (shiftLeg r)) =
      sepPoly (f * shiftLeg r) (g * shiftLeg s) +
      Polynomial.C (Polynomial.C eIdx) * sepPoly (f * shiftLeg s) (g * shiftLeg r) +
      Polynomial.C (Polynomial.C epsQ) * sepPoly (g * shiftLeg r) (f * shiftLeg s) +
      Polynomial.C (Polynomial.C (epsQ * eIdx)) * sepPoly (g * shiftLeg s) (f * shiftLeg r) := by
    calc (sepPoly f g + Polynomial.C (Polynomial.C epsQ) * sepPoly g f) *
          (sepPoly (shiftLeg r) (shiftLeg s) + Polynomial.C (Polynomial.C eIdx) * sepPoly (shiftLeg s) (shiftLeg r))
        = sepPoly f g * sepPoly (shiftLeg r) (shiftLeg s) +
          Polynomial.C (Polynomial.C eIdx) * (sepPoly f g * sepPoly (shiftLeg s) (shiftLeg r)) +
          Polynomial.C (Polynomial.C epsQ) * (sepPoly g f * sepPoly (shiftLeg r) (shiftLeg s)) +
          (Polynomial.C (Polynomial.C epsQ) * Polynomial.C (Polynomial.C eIdx)) *
            (sepPoly g f * sepPoly (shiftLeg s) (shiftLeg r)) := by ring
      _ = _ := by rw [sepPoly_mul, sepPoly_mul, sepPoly_mul, sepPoly_mul, ← map_mul, ← map_mul]
  rw [hexp, bivIntSq_add, bivIntSq_add, bivIntSq_add, bivIntSq_smul, bivIntSq_smul, bivIntSq_smul,
      bivIntSq_sepPoly, bivIntSq_sepPoly, bivIntSq_sepPoly, bivIntSq_sepPoly]
  by_cases hbe : idx.1.1 = epsB
  · rw [ite_eq_left hbe]
    have heq : eIdx = epsQ := by simp [eIdx, epsQ, hbe]
    have he2 : epsQ * epsQ = 1 := by cases epsB <;> simp [epsQ]
    rw [heq, he2]
    ring
  · rw [ite_eq_right hbe]
    have hprod : epsQ * eIdx = -1 := by
      cases h1 : idx.1.1 <;> cases h2 : epsB <;> simp [eIdx, epsQ, h1, h2] at hbe ⊢
    have hsum : epsQ + eIdx = 0 := by
      cases h1 : idx.1.1 <;> cases h2 : epsB <;> simp [eIdx, epsQ, h1, h2] at hbe ⊢
    rw [hprod]
    calc _ = (epsQ + eIdx) * (polyInt01 (f * shiftLeg s) * polyInt01 (g * shiftLeg r)) := by ring
      _ = 0 := by rw [hsum, zero_mul]

/-- Distinct-block pair weight `W_{r, s}(η) = ∑_{A ≠ D} F_r(|A|) F_s(|D|)` (`eq:L1`). -/
noncomputable def W_weight {n : ℕ} (lam : Nat.Partition n) (r s : ℕ) : ℚ :=
  let L := sortedParts lam
  ∑ A : Fin L.length, ∑ D : Fin L.length,
    if A ≠ D then F_val r L[A.val] * F_val s L[D.val] else 0

lemma W_weight_symm {n : ℕ} (lam : Nat.Partition n) (r s : ℕ) :
    W_weight lam r s = W_weight lam s r := by
  unfold W_weight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun A _ => ?_
  by_cases h : A = D
  · simp [h]
  · rw [ite_eq_left h, ite_eq_left (Ne.symm h), mul_comm]

/-- Positive normalization scalar `scaleLam lam = (|LabeledWord| / (n*(n-1)))^2 / D_lam`. -/
noncomputable def scaleLam {n : ℕ} (lam : Nat.Partition n) : ℝ :=
  ((Fintype.card (LabeledWord (sortedParts lam) (sortedParts_sum lam)) : ℝ) / ((n * (n - 1) : ℕ) : ℝ)) ^ 2 /
    (D_factor lam : ℝ)

lemma scaleLam_pos {n : ℕ} (hn : 2 ≤ n) (lam : Nat.Partition n) : 0 < scaleLam lam := by
  unfold scaleLam
  have h1 : (0 : ℝ) < (Fintype.card (LabeledWord (sortedParts lam) (sortedParts_sum lam)) : ℝ) :=
    Nat.cast_pos.mpr (card_labeledWord_pos _ _)
  have h2 : (0 : ℝ) < ((n * (n - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have h3 : (0 : ℝ) < (D_factor lam : ℝ) := Nat.cast_pos.mpr (D_factor_pos lam)
  positivity

/-- Helper: every `x : Fin n` equals `blockElem L hsum (blockOf L hsum x) r hr` for a unique `r < L[blockOf x]`. -/
lemma exists_blockElem_eq {n : ℕ} (L : List ℕ) (hsum : L.sum = n) (x : Fin n) :
    ∃ (r : ℕ) (hr : r < L[(blockOf L hsum x).val]), x = blockElem L hsum (blockOf L hsum x) r hr := by
  let b := blockOf L hsum x
  have hmem : x ∈ refBlock L hsum b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  let e := Finset.orderIsoOfFin (refBlock L hsum b) (card_refBlock L hsum b)
  let r0 := e.symm ⟨x, hmem⟩
  refine ⟨r0.val, r0.isLt, ?_⟩
  unfold blockElem
  have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨x, hmem⟩)
  exact h1.symm

/-- Helper: `blockOfAux` is weakly monotone in `i`! -/
lemma blockOfAux_mono : ∀ (M : List ℕ) (off i j : ℕ), i ≤ j → blockOfAux M off i ≤ blockOfAux M off j
  | [], _, _, _, _ => le_rfl
  | b :: rest, off, i, j, hij => by
      simp only [blockOfAux]
      split_ifs with h1 h2 h2'
      · exact le_rfl
      · exact Nat.zero_le _
      · omega
      · exact Nat.add_le_add_left (blockOfAux_mono rest (off + b) i j hij) 1

lemma blockOf_lt_of_ne_of_lt {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    {i j : Fin n} (hij : i < j) (hne : blockOf L hsum i ≠ blockOf L hsum j) :
    blockOf L hsum i < blockOf L hsum j := by
  have hle : (blockOf L hsum i).val ≤ (blockOf L hsum j).val :=
    blockOfAux_mono L 0 i.val j.val (le_of_lt hij)
  have hne' : (blockOf L hsum i).val ≠ (blockOf L hsum j).val := fun h => hne (Fin.ext h)
  exact Fin.lt_def.mpr (by omega)

/-- Helper: every part in `sortedParts lam` is at most `part1 lam`! -/
lemma getElem_sortedParts_le_part1 {n : ℕ} (lam : Nat.Partition n) (A : Fin (sortedParts lam).length) :
    (sortedParts lam)[A.val] ≤ part1 lam := by
  have hpair := sortedParts_pairwise lam
  set c0 := (sortedParts lam)[A.val]
  have hmem0 : c0 ∈ sortedParts lam := List.getElem_mem A.isLt
  have hne : sortedParts lam ≠ [] := List.ne_nil_of_mem hmem0
  rcases List.exists_cons_of_ne_nil hne with ⟨x, rest, hL⟩
  have hp1 : part1 lam = x := by unfold part1; rw [hL]; rfl
  rw [hp1]
  rw [hL] at hmem0 hpair
  rcases List.mem_cons.mp hmem0 with heq | hmem'
  · omega
  · rw [List.pairwise_cons] at hpair
    exact hpair.1 _ hmem'

/-- Rational pairing factor `phiFactor` for an ordered block-rank pair `(A, h), (D, k)`. -/
noncomputable def phiFactor {n : ℕ} (epsB : Bool) (L : List ℕ)
    (j : FoldedIdx (n - 2)) (A : Fin L.length) (h : ℕ) (D : Fin L.length) (k : ℕ) : ℚ :=
  let epsQ : ℚ := if epsB then 1 else -1
  if j.1.1 = epsB then
    (2 / basisNormSq j) *
      (polyInt01 (f_poly L[A.val] h * shiftLeg j.1.2.1.val) * polyInt01 (f_poly L[D.val] k * shiftLeg j.1.2.2.val) +
       epsQ * (polyInt01 (f_poly L[A.val] h * shiftLeg j.1.2.2.val) * polyInt01 (f_poly L[D.val] k * shiftLeg j.1.2.1.val)))
  else 0

lemma phiFactor_mul_swap {n : ℕ} (epsB : Bool) (L : List ℕ)
    (idx idx₁ : FoldedIdx (n - 2)) (A D : Fin L.length) (h k : ℕ) :
    phiFactor epsB L idx D k A h * phiFactor epsB L idx₁ D k A h =
    phiFactor epsB L idx A h D k * phiFactor epsB L idx₁ A h D k := by
  set epsQ : ℚ := if epsB then 1 else -1
  have he2 : epsQ * epsQ = 1 := by cases epsB <;> simp [epsQ]
  unfold phiFactor
  dsimp only
  change (if idx.1.1 = epsB then (2 / basisNormSq idx) *
      (polyInt01 (f_poly L[D.val] k * shiftLeg idx.1.2.1.val) * polyInt01 (f_poly L[A.val] h * shiftLeg idx.1.2.2.val) +
       epsQ * (polyInt01 (f_poly L[D.val] k * shiftLeg idx.1.2.2.val) * polyInt01 (f_poly L[A.val] h * shiftLeg idx.1.2.1.val))) else 0) *
    (if idx₁.1.1 = epsB then (2 / basisNormSq idx₁) *
      (polyInt01 (f_poly L[D.val] k * shiftLeg idx₁.1.2.1.val) * polyInt01 (f_poly L[A.val] h * shiftLeg idx₁.1.2.2.val) +
       epsQ * (polyInt01 (f_poly L[D.val] k * shiftLeg idx₁.1.2.2.val) * polyInt01 (f_poly L[A.val] h * shiftLeg idx₁.1.2.1.val))) else 0) =
    (if idx.1.1 = epsB then (2 / basisNormSq idx) *
      (polyInt01 (f_poly L[A.val] h * shiftLeg idx.1.2.1.val) * polyInt01 (f_poly L[D.val] k * shiftLeg idx.1.2.2.val) +
       epsQ * (polyInt01 (f_poly L[A.val] h * shiftLeg idx.1.2.2.val) * polyInt01 (f_poly L[D.val] k * shiftLeg idx.1.2.1.val))) else 0) *
    (if idx₁.1.1 = epsB then (2 / basisNormSq idx₁) *
      (polyInt01 (f_poly L[A.val] h * shiftLeg idx₁.1.2.1.val) * polyInt01 (f_poly L[D.val] k * shiftLeg idx₁.1.2.2.val) +
       epsQ * (polyInt01 (f_poly L[A.val] h * shiftLeg idx₁.1.2.2.val) * polyInt01 (f_poly L[D.val] k * shiftLeg idx₁.1.2.1.val))) else 0)
  split_ifs with h1 h2
  · have hA1 : ∀ x y : ℚ, y + epsQ * x = epsQ * (x + epsQ * y) := fun x y => by
      calc y + epsQ * x = (epsQ * epsQ) * y + epsQ * x := by rw [he2, one_mul]
        _ = epsQ * (x + epsQ * y) := by ring
    set a1 := polyInt01 (f_poly L[A.val] h * shiftLeg idx.1.2.1.val) * polyInt01 (f_poly L[D.val] k * shiftLeg idx.1.2.2.val)
    set b1 := polyInt01 (f_poly L[A.val] h * shiftLeg idx.1.2.2.val) * polyInt01 (f_poly L[D.val] k * shiftLeg idx.1.2.1.val)
    set a2 := polyInt01 (f_poly L[A.val] h * shiftLeg idx₁.1.2.1.val) * polyInt01 (f_poly L[D.val] k * shiftLeg idx₁.1.2.2.val)
    set b2 := polyInt01 (f_poly L[A.val] h * shiftLeg idx₁.1.2.2.val) * polyInt01 (f_poly L[D.val] k * shiftLeg idx₁.1.2.1.val)
    have s1 : polyInt01 (f_poly L[D.val] k * shiftLeg idx.1.2.1.val) * polyInt01 (f_poly L[A.val] h * shiftLeg idx.1.2.2.val) +
        epsQ * (polyInt01 (f_poly L[D.val] k * shiftLeg idx.1.2.2.val) * polyInt01 (f_poly L[A.val] h * shiftLeg idx.1.2.1.val)) =
        epsQ * (a1 + epsQ * b1) := by
      have := hA1 a1 b1
      simpa only [a1, b1, mul_comm] using this
    have s2 : polyInt01 (f_poly L[D.val] k * shiftLeg idx₁.1.2.1.val) * polyInt01 (f_poly L[A.val] h * shiftLeg idx₁.1.2.2.val) +
        epsQ * (polyInt01 (f_poly L[D.val] k * shiftLeg idx₁.1.2.2.val) * polyInt01 (f_poly L[A.val] h * shiftLeg idx₁.1.2.1.val)) =
        epsQ * (a2 + epsQ * b2) := by
      have := hA1 a2 b2
      simpa only [a2, b2, mul_comm] using this
    rw [s1, s2]
    calc (2 / basisNormSq idx) * (epsQ * (a1 + epsQ * b1)) * ((2 / basisNormSq idx₁) * (epsQ * (a2 + epsQ * b2)))
        = (epsQ * epsQ) * ((2 / basisNormSq idx) * (a1 + epsQ * b1) * ((2 / basisNormSq idx₁) * (a2 + epsQ * b2))) := by ring
      _ = _ := by rw [he2, one_mul]
  · simp
  · simp
  · simp

/-- Helper: reindex distinct-block columns of `colVec` into `(1/2) * cScale^2 * ∑_{A ≠ D} ∑_h ∑_k phiFactor * phiFactor`. -/
lemma sum_colVec_diff_blocks_eq_sum_phi {n : ℕ} (hn : 2 ≤ n) (epsB : Bool)
    (lam : Nat.Partition n) (idx idx₁ : FoldedIdx (n - 2)) :
    let L := sortedParts lam
    let hsum := sortedParts_sum lam
    let epsQ : ℚ := if epsB then 1 else -1
    let cScale : ℝ := (Fintype.card (LabeledWord L hsum) : ℝ) / ((n * (n - 1) : ℕ) : ℝ)
    (∑ p ∈ (Finset.univ : Finset (PairIdx n)).filter (fun p => blockOf L hsum p.1.1 ≠ blockOf L hsum p.1.2),
      pairDot (colVec L hsum (epsQ : ℝ) p) (dualVec hn idx) *
      pairDot (colVec L hsum (epsQ : ℝ) p) (dualVec hn idx₁)) =
    cScale ^ 2 * (((1 / 2 : ℚ) * ∑ A : Fin L.length, ∑ D : Fin L.length,
      if A ≠ D then ∑ h ∈ Finset.range L[A.val], ∑ k ∈ Finset.range L[D.val],
        phiFactor epsB L idx A h D k * phiFactor epsB L idx₁ A h D k
      else 0 : ℚ) : ℝ) := by
  intro L hsum epsQ cScale
  have hdiff_eval : ∀ (A D : Fin L.length) (hAD : A ≠ D) (h k : ℕ) (hh : h < L[A.val]) (hk : k < L[D.val])
      (p : PairIdx n), p.1.1 = blockElem L hsum A h hh → p.1.2 = blockElem L hsum D k hk →
      ∀ j : FoldedIdx (n - 2),
        pairDot (colVec L hsum (epsQ : ℝ) p) (dualVec hn j) = cScale * (phiFactor epsB L j A h D k : ℝ) := by
    intro A D hAD h k hh hk p hp1 hp2 j
    rw [colVec_diff_block_eq_bernsteinVec hn L hsum epsQ A D hAD hh hk p hp1 hp2,
        pairDot_comm, pairDot_smul_right]
    have hcd_le : L[A.val] + L[D.val] ≤ n := by
      have hsumL : (∑ C : Fin L.length, L[C.val]) = n := by simpa [Fin.sum_univ_def, List.sum_ofFn] using hsum
      have hle := Finset.sum_le_sum_of_subset (f := fun C : Fin L.length => L[C.val]) (Finset.subset_univ {A, D})
      rw [Finset.sum_pair hAD] at hle; omega
    have hdeg_sep : bivTotalDegLe (n - 2)
        (sepPoly (f_poly L[A.val] h) (f_poly L[D.val] k) +
          Polynomial.C (Polynomial.C epsQ) * sepPoly (f_poly L[D.val] k) (f_poly L[A.val] h)) := by
      refine bivTotalDegLe_add
        (bivTotalDegLe_sepPoly (f_poly_natDegree_le (by omega) hh) (f_poly_natDegree_le (by omega) hk) (by omega))
        (bivTotalDegLe_smul _
          (bivTotalDegLe_sepPoly (f_poly_natDegree_le (by omega) hk) (f_poly_natDegree_le (by omega) hh) (by omega)))
    rw [pairDot_dualVec_bernsteinVec hn j hdeg_sep, bivIntSq_folded_sep_basisPoly]
    unfold phiFactor
    by_cases hjb : j.1.1 = epsB
    · rw [ite_eq_left hjb, ite_eq_left hjb]; dsimp only [cScale, epsQ]; push_cast; ring
    · rw [ite_eq_right hjb, ite_eq_right hjb]; simp
  let S_AD := (Finset.univ : Finset (Fin L.length × Fin L.length)).filter (fun AD => AD.1 < AD.2)
  let S_all := S_AD.sigma (fun AD => Finset.range L[AD.1.val] ×ˢ Finset.range L[AD.2.val])
  have hlt_sum :
      (∑ p ∈ (Finset.univ : Finset (PairIdx n)).filter (fun p => blockOf L hsum p.1.1 ≠ blockOf L hsum p.1.2),
        pairDot (colVec L hsum (epsQ : ℝ) p) (dualVec hn idx) *
        pairDot (colVec L hsum (epsQ : ℝ) p) (dualVec hn idx₁)) =
      cScale ^ 2 * ((∑ A : Fin L.length, ∑ D : Fin L.length,
        if A < D then ∑ h ∈ Finset.range L[A.val], ∑ k ∈ Finset.range L[D.val],
          phiFactor epsB L idx A h D k * phiFactor epsB L idx₁ A h D k
        else 0 : ℚ) : ℝ) := by
    have hS_rhs :
        (∑ A : Fin L.length, ∑ D : Fin L.length,
          if A < D then ∑ h ∈ Finset.range L[A.val], ∑ k ∈ Finset.range L[D.val],
            phiFactor epsB L idx A h D k * phiFactor epsB L idx₁ A h D k
          else 0) =
        ∑ x ∈ S_all, phiFactor epsB L idx x.1.1 x.2.1 x.1.2 x.2.2 * phiFactor epsB L idx₁ x.1.1 x.2.1 x.1.2 x.2.2 := by
      rw [Finset.sum_sigma]
      have h1 : (∑ A : Fin L.length, ∑ D : Fin L.length,
          if A < D then ∑ h ∈ Finset.range L[A.val], ∑ k ∈ Finset.range L[D.val],
            phiFactor epsB L idx A h D k * phiFactor epsB L idx₁ A h D k else 0) =
          ∑ AD ∈ S_AD, ∑ h ∈ Finset.range L[AD.1.val], ∑ k ∈ Finset.range L[AD.2.val],
            phiFactor epsB L idx AD.1 h AD.2 k * phiFactor epsB L idx₁ AD.1 h AD.2 k := by
        rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      rw [h1]
      refine Finset.sum_congr rfl fun AD _ => (Finset.sum_product' ..).symm
    rw [hS_rhs, Rat.cast_sum, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun x hx =>
      ⟨(blockElem L hsum x.1.1 x.2.1 (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx).2).1),
        blockElem L hsum x.1.2 x.2.2 (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx).2).2)), by
        have hAD_lt : x.1.1 < x.1.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2
        have hh := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx).2).1
        have hk := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx).2).2
        by_contra hnot
        have hle : blockElem L hsum x.1.2 x.2.2 hk ≤ blockElem L hsum x.1.1 x.2.1 hh := not_lt.mp hnot
        have hmono := blockOfAux_mono L 0 (blockElem L hsum x.1.2 x.2.2 hk).val (blockElem L hsum x.1.1 x.2.1 hh).val hle
        have hb1 := congrArg Fin.val (blockOf_blockElem L hsum x.1.1 x.2.1 hh)
        have hb2 := congrArg Fin.val (blockOf_blockElem L hsum x.1.2 x.2.2 hk)
        change blockOfAux L 0 (blockElem L hsum x.1.1 x.2.1 hh).val = x.1.1.val at hb1
        change blockOfAux L 0 (blockElem L hsum x.1.2 x.2.2 hk).val = x.1.2.val at hb2
        have : x.1.2.val ≤ x.1.1.val := by omega
        exact not_lt_of_ge this hAD_lt⟩) ?_ ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [blockOf_blockElem]
      exact ne_of_lt (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := congrArg (fun p : PairIdx n => p.1.1) heq
      have h2 := congrArg (fun p : PairIdx n => p.1.2) heq
      dsimp only at h1 h2
      have hA : x₁.1.1 = x₂.1.1 := by
        have := congrArg (blockOf L hsum) h1; simpa only [blockOf_blockElem] using this
      have hD : x₁.1.2 = x₂.1.2 := by
        have := congrArg (blockOf L hsum) h2; simpa only [blockOf_blockElem] using this
      rcases x₁ with ⟨⟨A1, D1⟩, ⟨h1', k1'⟩⟩
      rcases x₂ with ⟨⟨A2, D2⟩, ⟨h2', k2'⟩⟩
      dsimp only at hA hD h1 h2
      subst hA; subst hD
      have hh_eq : h1' = h2' := (blockElem_eq_iff L hsum A1 _ _).mp h1
      have hk_eq : k1' = k2' := (blockElem_eq_iff L hsum D1 _ _).mp h2
      subst hh_eq; subst hk_eq; rfl
    · intro p hp
      have hne : blockOf L hsum p.1.1 ≠ blockOf L hsum p.1.2 := (Finset.mem_filter.mp hp).2
      have hlt : blockOf L hsum p.1.1 < blockOf L hsum p.1.2 := blockOf_lt_of_ne_of_lt L hsum p.2 hne
      rcases exists_blockElem_eq L hsum p.1.1 with ⟨h, hh, hp1⟩
      rcases exists_blockElem_eq L hsum p.1.2 with ⟨k, hk, hp2⟩
      refine ⟨⟨(blockOf L hsum p.1.1, blockOf L hsum p.1.2), (h, k)⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hh, Finset.mem_range.mpr hk⟩⟩, ?_⟩
      apply Subtype.ext; exact Prod.ext hp1.symm hp2.symm
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hAD, hhk⟩
      have hAD_lt : x.1.1 < x.1.2 := (Finset.mem_filter.mp hAD).2
      have hh : x.2.1 < L[x.1.1.val] := Finset.mem_range.mp (Finset.mem_product.mp hhk).1
      have hk : x.2.2 < L[x.1.2.val] := Finset.mem_range.mp (Finset.mem_product.mp hhk).2
      rw [hdiff_eval x.1.1 x.1.2 (ne_of_lt hAD_lt) x.2.1 x.2.2 hh hk _ rfl rfl idx,
          hdiff_eval x.1.1 x.1.2 (ne_of_lt hAD_lt) x.2.1 x.2.2 hh hk _ rfl rfl idx₁]
      push_cast; ring
  rw [hlt_sum]
  congr 1
  suffices h2 : (∑ A : Fin L.length, ∑ D : Fin L.length,
        if A < D then ∑ h ∈ Finset.range L[A.val], ∑ k ∈ Finset.range L[D.val],
          phiFactor epsB L idx A h D k * phiFactor epsB L idx₁ A h D k
        else 0) =
      (1 / 2 : ℚ) * ∑ A : Fin L.length, ∑ D : Fin L.length,
        if A ≠ D then ∑ h ∈ Finset.range L[A.val], ∑ k ∈ Finset.range L[D.val],
          phiFactor epsB L idx A h D k * phiFactor epsB L idx₁ A h D k
        else 0 by
    exact_mod_cast h2
  let F : Fin L.length → Fin L.length → ℚ := fun A D =>
    ∑ h ∈ Finset.range L[A.val], ∑ k ∈ Finset.range L[D.val],
      phiFactor epsB L idx A h D k * phiFactor epsB L idx₁ A h D k
  have hF_symm : ∀ A D, F D A = F A D := fun A D => by
    dsimp only [F]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => phiFactor_mul_swap epsB L idx idx₁ A D h k
  have hsplit : (∑ A : Fin L.length, ∑ D : Fin L.length, if A ≠ D then F A D else 0) =
      (∑ A : Fin L.length, ∑ D : Fin L.length, if A < D then F A D else 0) +
      (∑ A : Fin L.length, ∑ D : Fin L.length, if D < A then F A D else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun D _ => ?_
    rcases lt_trichotomy A D with h1 | rfl | h2
    · rw [ite_eq_left (ne_of_lt h1), ite_eq_left h1, ite_eq_right (not_lt_of_gt h1), add_zero]
    · simp
    · rw [ite_eq_left (ne_of_gt h2), ite_eq_right (not_lt_of_gt h2), ite_eq_left h2, zero_add]
  have hswap : (∑ A : Fin L.length, ∑ D : Fin L.length, if D < A then F A D else 0) =
      ∑ A : Fin L.length, ∑ D : Fin L.length, if A < D then F A D else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun D _ => ?_
    by_cases h : A < D <;> simp [h, hF_symm]
  change (∑ A : Fin L.length, ∑ D : Fin L.length, if A < D then F A D else 0) =
    (1 / 2 : ℚ) * ∑ A : Fin L.length, ∑ D : Fin L.length, if A ≠ D then F A D else 0
  rw [hsplit, hswap]; ring

/-- Helper: single-block pair `(A, D)` kernel sum evaluation for `phiFactor * phiFactor`. -/
lemma sum_phi_block_eval {n : ℕ} (epsB : Bool) (lam : Nat.Partition n)
    (idx idx₁ : FoldedIdx (n - 2)) (hb0 : idx.1.1 = epsB) (hb1 : idx₁.1.1 = epsB)
    (A D : Fin (sortedParts lam).length) :
    let L := sortedParts lam
    let epsQ : ℚ := if epsB then 1 else -1
    let r := idx.1.2.1.val
    let s := idx.1.2.2.val
    let r₁ := idx₁.1.2.1.val
    let s₁ := idx₁.1.2.2.val
    (∑ h ∈ Finset.range L[A.val], ∑ k ∈ Finset.range L[D.val],
      phiFactor epsB L idx A h D k * phiFactor epsB L idx₁ A h D k) =
    (4 / (basisNormSq idx * basisNormSq idx₁)) *
      ((if r = r₁ ∧ s = s₁ then F_val r L[A.val] * F_val s L[D.val] / (((2 * r + 1) * (2 * s + 1) : ℕ) : ℚ) else 0) +
       epsQ * (if r = s₁ ∧ s = r₁ then F_val r L[A.val] * F_val s L[D.val] / (((2 * r + 1) * (2 * s + 1) : ℕ) : ℚ) else 0) +
       epsQ * (if s = r₁ ∧ r = s₁ then F_val s L[A.val] * F_val r L[D.val] / (((2 * s + 1) * (2 * r + 1) : ℕ) : ℚ) else 0) +
       (if s = s₁ ∧ r = r₁ then F_val s L[A.val] * F_val r L[D.val] / (((2 * s + 1) * (2 * r + 1) : ℕ) : ℚ) else 0)) := by
  intro L epsQ r s r₁ s₁
  have he2 : epsQ * epsQ = 1 := by cases epsB <;> simp [epsQ]
  have hApos : 1 ≤ L[A.val] := sortedParts_pos lam (List.getElem_mem A.isLt)
  have hDpos : 1 ≤ L[D.val] := sortedParts_pos lam (List.getElem_mem D.isLt)
  have hterm : ∀ h k, phiFactor epsB L idx A h D k * phiFactor epsB L idx₁ A h D k =
      (4 / (basisNormSq idx * basisNormSq idx₁)) *
        ((polyInt01 (shiftLeg r * f_poly L[A.val] h) * polyInt01 (shiftLeg r₁ * f_poly L[A.val] h)) *
         (polyInt01 (shiftLeg s * f_poly L[D.val] k) * polyInt01 (shiftLeg s₁ * f_poly L[D.val] k)) +
         epsQ * ((polyInt01 (shiftLeg r * f_poly L[A.val] h) * polyInt01 (shiftLeg s₁ * f_poly L[A.val] h)) *
                 (polyInt01 (shiftLeg s * f_poly L[D.val] k) * polyInt01 (shiftLeg r₁ * f_poly L[D.val] k))) +
         epsQ * ((polyInt01 (shiftLeg s * f_poly L[A.val] h) * polyInt01 (shiftLeg r₁ * f_poly L[A.val] h)) *
                 (polyInt01 (shiftLeg r * f_poly L[D.val] k) * polyInt01 (shiftLeg s₁ * f_poly L[D.val] k))) +
         (polyInt01 (shiftLeg s * f_poly L[A.val] h) * polyInt01 (shiftLeg s₁ * f_poly L[A.val] h)) *
         (polyInt01 (shiftLeg r * f_poly L[D.val] k) * polyInt01 (shiftLeg r₁ * f_poly L[D.val] k))) := by
    intro h k
    unfold phiFactor
    rw [ite_eq_left hb0, ite_eq_left hb1]
    simp only [mul_comm (f_poly _ _)]
    have h4 : (2 / basisNormSq idx) * (2 / basisNormSq idx₁) = 4 / (basisNormSq idx * basisNormSq idx₁) := by ring
    calc (2 / basisNormSq idx) * (polyInt01 (shiftLeg r * f_poly L[A.val] h) * polyInt01 (shiftLeg s * f_poly L[D.val] k) +
            epsQ * (polyInt01 (shiftLeg s * f_poly L[A.val] h) * polyInt01 (shiftLeg r * f_poly L[D.val] k))) *
          ((2 / basisNormSq idx₁) * (polyInt01 (shiftLeg r₁ * f_poly L[A.val] h) * polyInt01 (shiftLeg s₁ * f_poly L[D.val] k) +
            epsQ * (polyInt01 (shiftLeg s₁ * f_poly L[A.val] h) * polyInt01 (shiftLeg r₁ * f_poly L[D.val] k))))
        = ((2 / basisNormSq idx) * (2 / basisNormSq idx₁)) *
          ((polyInt01 (shiftLeg r * f_poly L[A.val] h) * polyInt01 (shiftLeg r₁ * f_poly L[A.val] h)) *
           (polyInt01 (shiftLeg s * f_poly L[D.val] k) * polyInt01 (shiftLeg s₁ * f_poly L[D.val] k)) +
           epsQ * ((polyInt01 (shiftLeg r * f_poly L[A.val] h) * polyInt01 (shiftLeg s₁ * f_poly L[A.val] h)) *
                   (polyInt01 (shiftLeg s * f_poly L[D.val] k) * polyInt01 (shiftLeg r₁ * f_poly L[D.val] k))) +
           epsQ * ((polyInt01 (shiftLeg s * f_poly L[A.val] h) * polyInt01 (shiftLeg r₁ * f_poly L[A.val] h)) *
                   (polyInt01 (shiftLeg r * f_poly L[D.val] k) * polyInt01 (shiftLeg s₁ * f_poly L[D.val] k))) +
           (epsQ * epsQ) * ((polyInt01 (shiftLeg s * f_poly L[A.val] h) * polyInt01 (shiftLeg s₁ * f_poly L[A.val] h)) *
                   (polyInt01 (shiftLeg r * f_poly L[D.val] k) * polyInt01 (shiftLeg r₁ * f_poly L[D.val] k)))) := by ring
      _ = _ := by rw [h4, he2, one_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hfact : ∀ (a1 a2 b1 b2 : ℕ),
      (∑ h ∈ Finset.range L[A.val], ∑ k ∈ Finset.range L[D.val],
        (polyInt01 (shiftLeg a1 * f_poly L[A.val] h) * polyInt01 (shiftLeg a2 * f_poly L[A.val] h)) *
        (polyInt01 (shiftLeg b1 * f_poly L[D.val] k) * polyInt01 (shiftLeg b2 * f_poly L[D.val] k))) =
      if a1 = a2 ∧ b1 = b2 then
        F_val a1 L[A.val] * F_val b1 L[D.val] / (((2 * a1 + 1) * (2 * b1 + 1) : ℕ) : ℚ)
      else 0 := by
    intro a1 a2 b1 b2
    have h1 : (∑ h ∈ Finset.range L[A.val], ∑ k ∈ Finset.range L[D.val],
        (polyInt01 (shiftLeg a1 * f_poly L[A.val] h) * polyInt01 (shiftLeg a2 * f_poly L[A.val] h)) *
        (polyInt01 (shiftLeg b1 * f_poly L[D.val] k) * polyInt01 (shiftLeg b2 * f_poly L[D.val] k))) =
        (∑ h ∈ Finset.range L[A.val], polyInt01 (shiftLeg a1 * f_poly L[A.val] h) * polyInt01 (shiftLeg a2 * f_poly L[A.val] h)) *
        (∑ k ∈ Finset.range L[D.val], polyInt01 (shiftLeg b1 * f_poly L[D.val] k) * polyInt01 (shiftLeg b2 * f_poly L[D.val] k)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun h _ => by rw [Finset.mul_sum]
    rw [h1, sum_polyInt01_shiftLeg_f_poly hApos, sum_polyInt01_shiftLeg_f_poly hDpos]
    by_cases ha : a1 = a2 <;> by_cases hb' : b1 = b2
    · subst ha; subst hb'; simp only [↓reduceIte, and_self, Nat.cast_mul]; ring
    · simp [ha, hb']
    · simp [ha, hb']
    · simp [ha, hb']
  have hrew_sum :
      (∑ h ∈ Finset.range L[A.val], ∑ k ∈ Finset.range L[D.val],
        ((polyInt01 (shiftLeg r * f_poly L[A.val] h) * polyInt01 (shiftLeg r₁ * f_poly L[A.val] h)) *
         (polyInt01 (shiftLeg s * f_poly L[D.val] k) * polyInt01 (shiftLeg s₁ * f_poly L[D.val] k)) +
         epsQ * ((polyInt01 (shiftLeg r * f_poly L[A.val] h) * polyInt01 (shiftLeg s₁ * f_poly L[A.val] h)) *
                 (polyInt01 (shiftLeg s * f_poly L[D.val] k) * polyInt01 (shiftLeg r₁ * f_poly L[D.val] k))) +
         epsQ * ((polyInt01 (shiftLeg s * f_poly L[A.val] h) * polyInt01 (shiftLeg r₁ * f_poly L[A.val] h)) *
                 (polyInt01 (shiftLeg r * f_poly L[D.val] k) * polyInt01 (shiftLeg s₁ * f_poly L[D.val] k))) +
         (polyInt01 (shiftLeg s * f_poly L[A.val] h) * polyInt01 (shiftLeg s₁ * f_poly L[A.val] h)) *
         (polyInt01 (shiftLeg r * f_poly L[D.val] k) * polyInt01 (shiftLeg r₁ * f_poly L[D.val] k)))) =
      (∑ h ∈ Finset.range L[A.val], ∑ k ∈ Finset.range L[D.val],
        (polyInt01 (shiftLeg r * f_poly L[A.val] h) * polyInt01 (shiftLeg r₁ * f_poly L[A.val] h)) *
        (polyInt01 (shiftLeg s * f_poly L[D.val] k) * polyInt01 (shiftLeg s₁ * f_poly L[D.val] k))) +
      epsQ * (∑ h ∈ Finset.range L[A.val], ∑ k ∈ Finset.range L[D.val],
        (polyInt01 (shiftLeg r * f_poly L[A.val] h) * polyInt01 (shiftLeg s₁ * f_poly L[A.val] h)) *
        (polyInt01 (shiftLeg s * f_poly L[D.val] k) * polyInt01 (shiftLeg r₁ * f_poly L[D.val] k))) +
      epsQ * (∑ h ∈ Finset.range L[A.val], ∑ k ∈ Finset.range L[D.val],
        (polyInt01 (shiftLeg s * f_poly L[A.val] h) * polyInt01 (shiftLeg r₁ * f_poly L[A.val] h)) *
        (polyInt01 (shiftLeg r * f_poly L[D.val] k) * polyInt01 (shiftLeg s₁ * f_poly L[D.val] k))) +
      (∑ h ∈ Finset.range L[A.val], ∑ k ∈ Finset.range L[D.val],
        (polyInt01 (shiftLeg s * f_poly L[A.val] h) * polyInt01 (shiftLeg s₁ * f_poly L[A.val] h)) *
        (polyInt01 (shiftLeg r * f_poly L[D.val] k) * polyInt01 (shiftLeg r₁ * f_poly L[D.val] k))) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hrew_sum, hfact r r₁ s s₁, hfact r s₁ s r₁, hfact s r₁ r s₁, hfact s s₁ r r₁]

/-- Helper: evaluate `(1/2) * ∑_{A ≠ D} ∑_h ∑_k phiFactor * phiFactor` via the Kernel Sum Identity! -/
lemma sum_phi_mul_phi_eq_W_weight {n : ℕ} (epsB : Bool)
    (lam : Nat.Partition n) (idx idx₁ : FoldedIdx (n - 2)) :
    let L := sortedParts lam
    (1 / 2 : ℚ) * ∑ A : Fin L.length, ∑ D : Fin L.length,
      (if A ≠ D then ∑ h ∈ Finset.range L[A.val], ∑ k ∈ Finset.range L[D.val],
        phiFactor epsB L idx A h D k * phiFactor epsB L idx₁ A h D k
       else 0) =
    if idx = idx₁ ∧ idx₁.1.1 = epsB then
      (2 / basisNormSq idx₁) * W_weight lam idx₁.1.2.1.val idx₁.1.2.2.val
    else 0 := by
  intro L
  let epsQ : ℚ := if epsB then 1 else -1
  by_cases hb : idx.1.1 = epsB ∧ idx₁.1.1 = epsB
  · rcases hb with ⟨hb0, hb1⟩
    set r := idx.1.2.1.val
    set s := idx.1.2.2.val
    set r₁ := idx₁.1.2.1.val
    set s₁ := idx₁.1.2.2.val
    have hs_le : s ≤ r := by have h := idx.2.2; cases h' : idx.1.1 <;> simp [h'] at h <;> omega
    have hs1_le : s₁ ≤ r₁ := by have h := idx₁.2.2; cases h' : idx₁.1.1 <;> simp [h'] at h <;> omega
    have hblock := fun A D => sum_phi_block_eval epsB lam idx idx₁ hb0 hb1 A D
    by_cases hij : idx = idx₁
    · subst hij
      rw [ite_eq_left ⟨rfl, hb1⟩]
      have hnorm : basisNormSq idx =
          (if r = s then (4 : ℚ) else 2) / (((2 * r + 1) * (2 * s + 1) : ℕ) : ℚ) := rfl
      have hterm_eq : ∀ A D : Fin L.length,
          (if A ≠ D then ∑ h ∈ Finset.range L[A.val], ∑ k ∈ Finset.range L[D.val],
            phiFactor epsB L idx A h D k * phiFactor epsB L idx A h D k else 0) =
          (2 / basisNormSq idx) *
            ((if A ≠ D then F_val r L[A.val] * F_val s L[D.val] else 0) +
             (if A ≠ D then F_val s L[A.val] * F_val r L[D.val] else 0)) := by
        intro A D
        by_cases hAD : A ≠ D
        · rw [ite_eq_left hAD, ite_eq_left hAD, ite_eq_left hAD, hblock A D]
          by_cases hrs : r = s
          · have htrue : idx.1.1 = true := by
              have h := idx.2.2; cases h' : idx.1.1
              · simp [h'] at h; omega
              · rfl
            have he1 : epsQ = 1 := by
              have : epsB = true := hb0.symm.trans htrue
              simp [epsQ, this]
            have hrs' : idx.1.2.1.val = idx.1.2.2.val := hrs
            have he1' : (if epsB = true then (1 : ℚ) else -1) = 1 := he1
            rw [hnorm]
            simp only [hrs, hrs', and_self, ↓reduceIte, he1', one_mul]
            change 4 / ((4 / (((2 * s + 1) * (2 * s + 1) : ℕ) : ℚ)) * (4 / (((2 * s + 1) * (2 * s + 1) : ℕ) : ℚ))) *
                (F_val s L[A.val] * F_val s L[D.val] / (((2 * s + 1) * (2 * s + 1) : ℕ) : ℚ) +
                 F_val s L[A.val] * F_val s L[D.val] / (((2 * s + 1) * (2 * s + 1) : ℕ) : ℚ) +
                 F_val s L[A.val] * F_val s L[D.val] / (((2 * s + 1) * (2 * s + 1) : ℕ) : ℚ) +
                 F_val s L[A.val] * F_val s L[D.val] / (((2 * s + 1) * (2 * s + 1) : ℕ) : ℚ)) =
              2 / (4 / (((2 * s + 1) * (2 * s + 1) : ℕ) : ℚ)) *
                (F_val s L[A.val] * F_val s L[D.val] + F_val s L[A.val] * F_val s L[D.val])
            have hd : (((2 * s + 1) * (2 * s + 1) : ℕ) : ℚ) ≠ 0 := by positivity
            field_simp [hd]; ring
          · have hrs' : idx.1.2.1.val ≠ idx.1.2.2.val := hrs
            have hsr' : idx.1.2.2.val ≠ idx.1.2.1.val := Ne.symm hrs
            rw [hnorm]
            simp only [hrs, hrs', hsr', and_self, ↓reduceIte]
            change 4 / ((2 / (((2 * r + 1) * (2 * s + 1) : ℕ) : ℚ)) * (2 / (((2 * r + 1) * (2 * s + 1) : ℕ) : ℚ))) *
                (F_val r L[A.val] * F_val s L[D.val] / (((2 * r + 1) * (2 * s + 1) : ℕ) : ℚ) +
                 epsQ * 0 + epsQ * 0 +
                 F_val s L[A.val] * F_val r L[D.val] / (((2 * s + 1) * (2 * r + 1) : ℕ) : ℚ)) =
              2 / (2 / (((2 * r + 1) * (2 * s + 1) : ℕ) : ℚ)) *
                (F_val r L[A.val] * F_val s L[D.val] + F_val s L[A.val] * F_val r L[D.val])
            have hd : (((2 * r + 1) * (2 * s + 1) : ℕ) : ℚ) ≠ 0 := by positivity
            have hcomm : (((2 * s + 1) * (2 * r + 1) : ℕ) : ℚ) = (((2 * r + 1) * (2 * s + 1) : ℕ) : ℚ) := by
              push_cast; ring
            rw [hcomm]
            field_simp [hd]; ring
        · simp [hAD]
      simp_rw [hterm_eq, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hW1 : (∑ A : Fin L.length, ∑ D : Fin L.length, if A ≠ D then F_val r L[A.val] * F_val s L[D.val] else 0) =
          W_weight lam r s := rfl
      have hW2 : (∑ A : Fin L.length, ∑ D : Fin L.length, if A ≠ D then F_val s L[A.val] * F_val r L[D.val] else 0) =
          W_weight lam r s := (W_weight_symm lam r s).symm
      rw [hW1, hW2]; ring
    · rw [ite_eq_right (fun h => hij h.1)]
      have hne_pair : ¬ (r = r₁ ∧ s = s₁) := by
        rintro ⟨hr, hs⟩
        apply hij
        exact Subtype.ext (Prod.ext (hb0.trans hb1.symm) (Prod.ext (Fin.ext hr) (Fin.ext hs)))
      have hne_swap : ¬ (r = s₁ ∧ s = r₁) := by rintro ⟨h1, h2⟩; apply hne_pair; omega
      have hne_swap' : ¬ (s = r₁ ∧ r = s₁) := by rintro ⟨h1, h2⟩; apply hne_pair; omega
      have hne_pair' : ¬ (s = s₁ ∧ r = r₁) := by rintro ⟨h1, h2⟩; apply hne_pair; exact ⟨h2, h1⟩
      have h0 : ∀ A D : Fin L.length,
          (if A ≠ D then ∑ h ∈ Finset.range L[A.val], ∑ k ∈ Finset.range L[D.val],
            phiFactor epsB L idx A h D k * phiFactor epsB L idx₁ A h D k else 0) = 0 := by
        intro A D; split_ifs with hAD
        · rw [hblock A D, ite_eq_right hne_pair, ite_eq_right hne_swap, ite_eq_right hne_swap', ite_eq_right hne_pair']; ring
        · rfl
      simp_rw [h0]; simp
  · have hrhs : (if idx = idx₁ ∧ idx₁.1.1 = epsB then
        (2 / basisNormSq idx₁) * W_weight lam idx₁.1.2.1.val idx₁.1.2.2.val else 0) = 0 := by
      rw [ite_eq_right]; rintro ⟨rfl, h1⟩; exact hb ⟨h1, h1⟩
    rw [hrhs]
    have h0 : ∀ A D h k, phiFactor epsB L idx A h D k * phiFactor epsB L idx₁ A h D k = 0 := by
      intro A D h k
      by_cases h1 : idx.1.1 = epsB
      · have h2 : idx₁.1.1 ≠ epsB := fun h2 => hb ⟨h1, h2⟩
        simp [phiFactor, h2]
      · simp [phiFactor, h1]
    simp [h0]

/-- **High-Degree Diagonal Action of `A_op` (`eq:L1`)**:
For `epsB : Bool`, `eps = if epsB then 1 else -1`, and ANY `idx₁ : FoldedIdx (n - 2)` with
`part1 lam - 1 ≤ idx₁.1.2.1.val + idx₁.1.2.2.val`:
`A_op lam (dualVec idx₁)` is an exact scalar multiple of `basisVec idx₁` (when `idx₁.1.1 = epsB`)
or `0` (when `idx₁.1.1 ≠ epsB`)! -/
theorem A_op_dualVec_high_deg {n : ℕ} (hn : 2 ≤ n) (epsB : Bool)
    (lam : Nat.Partition n) (idx₁ : FoldedIdx (n - 2))
    (hdeg : part1 lam - 1 ≤ idx₁.1.2.1.val + idx₁.1.2.2.val) :
    let epsQ : ℚ := if epsB then 1 else -1
    let heps : (epsQ : ℝ) * (epsQ : ℝ) = 1 := by cases epsB <;> norm_num [epsQ]
    A_op n (epsQ : ℝ) heps lam (dualVec hn idx₁) =
      if idx₁.1.1 = epsB then
        (scaleLam lam * (2 / (basisNormSq idx₁ : ℝ)) * (W_weight lam idx₁.1.2.1.val idx₁.1.2.2.val : ℝ)) •
          basisVec hn idx₁
      else 0 := by
  intro epsQ heps
  let L := sortedParts lam
  let hsum := sortedParts_sum lam
  let M := Fintype.card (LabeledWord L hsum)
  let cScale : ℝ := (M : ℝ) / ((n * (n - 1) : ℕ) : ℝ)
  have hpair : ∀ idx : FoldedIdx (n - 2),
      pairDot (dualVec hn idx) (A_op n (epsQ : ℝ) heps lam (dualVec hn idx₁)) =
        if idx = idx₁ ∧ idx₁.1.1 = epsB then
          scaleLam lam * (2 / (basisNormSq idx₁ : ℝ)) * (W_weight lam idx₁.1.2.1.val idx₁.1.2.2.val : ℝ)
        else 0 := by
    intro idx
    have hD_pos : (0 : ℝ) < (D_factor lam : ℝ) := Nat.cast_pos.mpr (D_factor_pos lam)
    have hgram := pairDot_A_op_eq_sum_colVec (n := n) heps lam (dualVec hn idx) (dualVec hn idx₁)
    have hsame_zero : ∀ p : PairIdx n, blockOf L hsum p.1.1 = blockOf L hsum p.1.2 →
        pairDot (colVec L hsum (epsQ : ℝ) p) (dualVec hn idx₁) = 0 := by
      intro p hblk
      rcases exists_blockElem_eq L hsum p.1.1 with ⟨h, hh, hp1⟩
      rcases exists_blockElem_eq L hsum p.1.2 with ⟨k, hk, hp2⟩
      have hAux : ∀ (A B : Fin L.length) (hAB : A = B) (hhA : h < L[A.val]) (hkB : k < L[B.val]),
          p.1.1 = blockElem L hsum A h hhA → p.1.2 = blockElem L hsum B k hkB →
          pairDot (colVec L hsum (epsQ : ℝ) p) (dualVec hn idx₁) = 0 := by
        intro A B hAB hhA hkB h1 h2
        subst hAB
        have hhk : h < k := (blockElem_lt_iff L hsum A hhA hkB).mp (h1 ▸ h2 ▸ p.2)
        rw [colVec_same_block_eq_bernsteinVec hn L hsum (epsQ : ℝ) A hhA hkB hhk p h1 h2,
            pairDot_comm, pairDot_smul_right]
        have hc_le : L[A.val] ≤ part1 lam := getElem_sortedParts_le_part1 lam A
        have hsumL : (∑ C : Fin L.length, L[C.val]) = n := by simpa [Fin.sum_univ_def, List.sum_ofFn] using hsum
        have hle_n := Finset.single_le_sum (f := fun C : Fin L.length => L[C.val]) (fun _ _ => Nat.zero_le _) (Finset.mem_univ A)
        have hc2 : 2 ≤ L[A.val] := by omega
        have hP_deg_c : bivTotalDegLe (L[A.val] - 2)
            (Polynomial.C (Polynomial.C (((L[A.val].factorial : ℕ) : ℚ) /
              (((h.factorial * (k - h - 1).factorial * (L[A.val] - 1 - k).factorial : ℕ) : ℚ)))) *
              baryMonom h (k - h - 1) (L[A.val] - 1 - k)) :=
          bivTotalDegLe_smul _ (bivTotalDegLe_baryMonom _ _ _ _ (by omega))
        have hP_deg_N : bivTotalDegLe (n - 2)
            (Polynomial.C (Polynomial.C (((L[A.val].factorial : ℕ) : ℚ) /
              (((h.factorial * (k - h - 1).factorial * (L[A.val] - 1 - k).factorial : ℕ) : ℚ)))) *
              baryMonom h (k - h - 1) (L[A.val] - 1 - k)) :=
          fun a b hab => hP_deg_c a b (by omega)
        rw [pairDot_dualVec_bernsteinVec hn idx₁ hP_deg_N,
            bivIntSq_eq_zero_of_deg_lt (by omega : L[A.val] - 2 ≤ n - 2) hP_deg_c idx₁ (by omega)]
        simp
      exact hAux (blockOf L hsum p.1.1) (blockOf L hsum p.1.2) hblk hh hk hp1 hp2
    have hsum_diff :
        (∑ p : PairIdx n,
          pairDot (colVec L hsum (epsQ : ℝ) p) (dualVec hn idx) *
          pairDot (colVec L hsum (epsQ : ℝ) p) (dualVec hn idx₁)) =
        ∑ p ∈ (Finset.univ : Finset (PairIdx n)).filter (fun p => blockOf L hsum p.1.1 ≠ blockOf L hsum p.1.2),
          pairDot (colVec L hsum (epsQ : ℝ) p) (dualVec hn idx) *
          pairDot (colVec L hsum (epsQ : ℝ) p) (dualVec hn idx₁) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro p _ hnot
      have hblk : blockOf L hsum p.1.1 = blockOf L hsum p.1.2 := by simpa [Finset.mem_filter] using hnot
      rw [hsame_zero p hblk, mul_zero]
    rw [hsum_diff, sum_colVec_diff_blocks_eq_sum_phi hn epsB lam idx idx₁,
        sum_phi_mul_phi_eq_W_weight epsB lam idx idx₁] at hgram
    have hD_ne : (D_factor lam : ℝ) ≠ 0 := ne_of_gt hD_pos
    apply mul_left_cancel₀ hD_ne
    rw [hgram]
    split_ifs
    · unfold scaleLam; push_cast; field_simp [hD_ne]
    · simp
  rw [eq_sum_pairDot_dualVec_smul_basisVec hn (A_op n (epsQ : ℝ) heps lam (dualVec hn idx₁))]
  simp_rw [hpair]
  by_cases hb : idx₁.1.1 = epsB
  · rw [ite_eq_left hb, Finset.sum_eq_single idx₁]
    · simp [hb]
    · intro idx _ hne; rw [ite_eq_right (fun h => hne h.1), zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ idx₁) hnot
  · rw [ite_eq_right hb]
    apply Finset.sum_eq_zero; intro idx _
    rw [ite_eq_right (fun h => hb h.2), zero_smul]

/-- **Weight-Ratio Criterion (`eq:L2`)**:
If `A_op (+1)` and `A_op (-1)` both commute for `lam, gam : Nat.Partition n` (`2 ≤ n`),
and `(r₁, s₁)`, `(r₂, s₂)` have `r₁ + s₁ ≤ n - 2`, `r₂ + s₂ ≤ n - 2`,
`max (part1 lam) (part1 gam) - 1 ≤ r₁ + s₁`, `max (part1 lam) (part1 gam) - 1 ≤ r₂ + s₂`,
and `J_N (n - 2) (sepPoly L_{r₁} L_{s₁}) (sepPoly L_{r₂} L_{s₂}) ≠ 0`,
then `W_weight lam r₁ s₁ * W_weight gam r₂ s₂ = W_weight gam r₁ s₁ * W_weight lam r₂ s₂`! -/
theorem ratio_criterion_of_J_N_ne_zero {n : ℕ} (hn : 2 ≤ n)
    (lam gam : Nat.Partition n)
    (hcommP : A_op n 1 (by norm_num) lam * A_op n 1 (by norm_num) gam =
              A_op n 1 (by norm_num) gam * A_op n 1 (by norm_num) lam)
    (hcommM : A_op n (-1) (by norm_num) lam * A_op n (-1) (by norm_num) gam =
              A_op n (-1) (by norm_num) gam * A_op n (-1) (by norm_num) lam)
    {r₁ s₁ r₂ s₂ : ℕ}
    (hsum1 : r₁ + s₁ ≤ n - 2) (hsum2 : r₂ + s₂ ≤ n - 2)
    (hdeg1_l : part1 lam - 1 ≤ r₁ + s₁) (hdeg1_g : part1 gam - 1 ≤ r₁ + s₁)
    (hdeg2_l : part1 lam - 1 ≤ r₂ + s₂) (hdeg2_g : part1 gam - 1 ≤ r₂ + s₂)
    (hJ : J_N (n - 2) (sepPoly (shiftLeg r₁) (shiftLeg s₁)) (sepPoly (shiftLeg r₂) (shiftLeg s₂)) ≠ 0) :
    W_weight lam r₁ s₁ * W_weight gam r₂ s₂ = W_weight gam r₁ s₁ * W_weight lam r₂ s₂ := by
  -- Helper: given a single parity `epsB` and two indices `i, j` of parity `epsB` with `pairDot (basisVec i) (basisVec j) ≠ 0`,
  -- commutativity of `A_op` gives `W(lam, i) * W(gam, j) = W(gam, i) * W(lam, j)`!
  have hsingle : ∀ (epsB : Bool) (i j : FoldedIdx (n - 2)),
      i.1.1 = epsB → j.1.1 = epsB →
      part1 lam - 1 ≤ i.1.2.1.val + i.1.2.2.val →
      part1 gam - 1 ≤ i.1.2.1.val + i.1.2.2.val →
      part1 lam - 1 ≤ j.1.2.1.val + j.1.2.2.val →
      part1 gam - 1 ≤ j.1.2.1.val + j.1.2.2.val →
      pairDot (basisVec hn i) (basisVec hn j) ≠ 0 →
      W_weight lam i.1.2.1.val i.1.2.2.val * W_weight gam j.1.2.1.val j.1.2.2.val =
      W_weight gam i.1.2.1.val i.1.2.2.val * W_weight lam j.1.2.1.val j.1.2.2.val := by
    intro epsB i j hi hj hil hig hjl hjg hdot_ne
    let epsQ : ℚ := if epsB then 1 else -1
    have heps : (epsQ : ℝ) * (epsQ : ℝ) = 1 := by cases epsB <;> norm_num [epsQ]
    have hcomm : A_op n (epsQ : ℝ) heps lam * A_op n (epsQ : ℝ) heps gam =
        A_op n (epsQ : ℝ) heps gam * A_op n (epsQ : ℝ) heps lam := by
      cases epsB
      · simpa [epsQ] using hcommM
      · simpa [epsQ] using hcommP
    have hsymm : pairDot (A_op n (epsQ : ℝ) heps lam (dualVec hn i)) (A_op n (epsQ : ℝ) heps gam (dualVec hn j)) =
        pairDot (A_op n (epsQ : ℝ) heps gam (dualVec hn i)) (A_op n (epsQ : ℝ) heps lam (dualVec hn j)) := by
      calc pairDot (A_op n (epsQ : ℝ) heps lam (dualVec hn i)) (A_op n (epsQ : ℝ) heps gam (dualVec hn j))
          = pairDot (dualVec hn i) ((A_op n (epsQ : ℝ) heps lam * A_op n (epsQ : ℝ) heps gam) (dualVec hn j)) := by
              rw [pairDot_A_op_symm]; rfl
        _ = pairDot (dualVec hn i) ((A_op n (epsQ : ℝ) heps gam * A_op n (epsQ : ℝ) heps lam) (dualVec hn j)) := by
              rw [hcomm]
        _ = pairDot (A_op n (epsQ : ℝ) heps gam (dualVec hn i)) (A_op n (epsQ : ℝ) heps lam (dualVec hn j)) := by
              exact (pairDot_A_op_symm n heps gam (dualVec hn i) (A_op n (epsQ : ℝ) heps lam (dualVec hn j))).symm
    rw [A_op_dualVec_high_deg hn epsB lam i hil, A_op_dualVec_high_deg hn epsB gam j hjg,
        A_op_dualVec_high_deg hn epsB gam i hig, A_op_dualVec_high_deg hn epsB lam j hjl] at hsymm
    simp only [hi, hj, ↓reduceIte, pairDot_smul_left, pairDot_smul_right] at hsymm
    have hscale_pos : 0 < scaleLam lam * scaleLam gam * (2 / (basisNormSq i : ℝ)) * (2 / (basisNormSq j : ℝ)) := by
      have h1 := scaleLam_pos hn lam
      have h2 := scaleLam_pos hn gam
      have h3 : (0 : ℝ) < (basisNormSq i : ℝ) := Rat.cast_pos.mpr (basisNormSq_pos i)
      have h4 : (0 : ℝ) < (basisNormSq j : ℝ) := Rat.cast_pos.mpr (basisNormSq_pos j)
      positivity
    have hfact :
        (scaleLam lam * scaleLam gam * (2 / (basisNormSq i : ℝ)) * (2 / (basisNormSq j : ℝ)) *
          pairDot (basisVec hn i) (basisVec hn j)) *
        ((W_weight lam i.1.2.1.val i.1.2.2.val : ℝ) * (W_weight gam j.1.2.1.val j.1.2.2.val : ℝ) -
         (W_weight gam i.1.2.1.val i.1.2.2.val : ℝ) * (W_weight lam j.1.2.1.val j.1.2.2.val : ℝ)) = 0 := by
      linear_combination hsymm
    have hpre_ne : scaleLam lam * scaleLam gam * (2 / (basisNormSq i : ℝ)) * (2 / (basisNormSq j : ℝ)) *
        pairDot (basisVec hn i) (basisVec hn j) ≠ 0 :=
      mul_ne_zero (ne_of_gt hscale_pos) hdot_ne
    have hsub0 := (mul_eq_zero.mp hfact).resolve_left hpre_ne
    have hR : ((W_weight lam i.1.2.1.val i.1.2.2.val * W_weight gam j.1.2.1.val j.1.2.2.val : ℚ) : ℝ) =
        ((W_weight gam i.1.2.1.val i.1.2.2.val * W_weight lam j.1.2.1.val j.1.2.2.val : ℚ) : ℝ) := by
      push_cast; linarith
    exact Rat.cast_injective hR
  -- By `J_N_parallelogram`, at least one of the `+1` or `-1` pairDots is nonzero!
  have hpara := J_N_parallelogram hn r₁ s₁ r₂ s₂
  have hLHS_ne : 4 * (((n : ℕ).choose 2 : ℕ) : ℝ) *
      (J_N (n - 2) (sepPoly (shiftLeg r₁) (shiftLeg s₁)) (sepPoly (shiftLeg r₂) (shiftLeg s₂)) : ℝ) ≠ 0 := by
    have hch : (0 : ℝ) < (((n : ℕ).choose 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
    have hJR : (J_N (n - 2) (sepPoly (shiftLeg r₁) (shiftLeg s₁)) (sepPoly (shiftLeg r₂) (shiftLeg s₂)) : ℝ) ≠ 0 :=
      Rat.cast_ne_zero.mpr hJ
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hch)) hJR
  have hsum_ne :
      pairDot (foldedLegVec hn 1 r₁ s₁) (foldedLegVec hn 1 r₂ s₂) ≠ 0 ∨
      pairDot (foldedLegVec hn (-1) r₁ s₁) (foldedLegVec hn (-1) r₂ s₂) ≠ 0 := by
    by_contra hboth; push Not at hboth
    rw [hboth.1, hboth.2, add_zero] at hpara
    exact hLHS_ne hpara
  -- Map `(r, s)` to sorted pair `(max r s, min r s)`!
  let iP : FoldedIdx (n - 2) := ⟨(true, ⟨max r₁ s₁, by omega⟩, ⟨min r₁ s₁, by omega⟩), by dsimp only; omega, by simp⟩
  let jP : FoldedIdx (n - 2) := ⟨(true, ⟨max r₂ s₂, by omega⟩, ⟨min r₂ s₂, by omega⟩), by dsimp only; omega, by simp⟩
  have hW_maxmin : ∀ (eta : Nat.Partition n) (r s : ℕ), W_weight eta (max r s) (min r s) = W_weight eta r s := by
    intro eta r s
    rcases le_total r s with h | h
    · rw [max_eq_right h, min_eq_left h, W_weight_symm]
    · rw [max_eq_left h, min_eq_right h]
  rcases hsum_ne with hP_ne | hM_ne
  · -- `+1` overlap nonzero: `foldedLegVec hn 1 r s = basisVec hn (true, max r s, min r s)`!
    have hfoldP' : ∀ (r s : ℕ) (hsum : r + s ≤ n - 2),
        foldedLegVec hn 1 r s = basisVec hn ⟨(true, ⟨max r s, by omega⟩, ⟨min r s, by omega⟩), by dsimp only; omega, by simp⟩ := by
      intro r s hsum; funext q; unfold foldedLegVec basisVec bernsteinVec basisPoly foldedLegPoly
      simp only [↓reduceIte]
      have hpoly : sepPoly (shiftLeg r) (shiftLeg s) + Polynomial.C (Polynomial.C 1) * sepPoly (shiftLeg s) (shiftLeg r) =
          sepPoly (shiftLeg (max r s)) (shiftLeg (min r s)) +
            Polynomial.C (Polynomial.C 1) * sepPoly (shiftLeg (min r s)) (shiftLeg (max r s)) := by
        have hc1 : (Polynomial.C (Polynomial.C (1 : ℚ)) : BivPoly) = 1 := by simp
        rw [hc1, one_mul, one_mul]
        rcases le_total r s with h | h
        · rw [max_eq_right h, min_eq_left h, add_comm]
        · rw [max_eq_left h, min_eq_right h]
      rw [hpoly]
    rw [hfoldP' r₁ s₁ hsum1, hfoldP' r₂ s₂ hsum2] at hP_ne
    have hres := hsingle true iP jP rfl rfl (by dsimp [iP]; omega) (by dsimp [iP]; omega)
      (by dsimp [jP]; omega) (by dsimp [jP]; omega) hP_ne
    simpa only [iP, jP, hW_maxmin] using hres
  · -- `-1` overlap nonzero: necessarily `r₁ ≠ s₁` and `r₂ ≠ s₂`!
    have hne1 : r₁ ≠ s₁ := by
      intro heq; subst heq
      have h0 : foldedLegVec hn (-1) r₁ r₁ = 0 := by
        funext q; unfold foldedLegVec bernsteinVec foldedLegPoly
        have hp0 : sepPoly (shiftLeg r₁) (shiftLeg r₁) +
            Polynomial.C (Polynomial.C (-1 : ℚ)) * sepPoly (shiftLeg r₁) (shiftLeg r₁) = 0 := by
          have hc : (Polynomial.C (Polynomial.C (-1 : ℚ)) : BivPoly) = -1 := by simp
          rw [hc]; ring
        rw [hp0, bernsteinCoeffQ_zero]; simp
      rw [h0] at hM_ne; exact hM_ne (by simp [pairDot])
    have hne2 : r₂ ≠ s₂ := by
      intro heq; subst heq
      have h0 : foldedLegVec hn (-1) r₂ r₂ = 0 := by
        funext q; unfold foldedLegVec bernsteinVec foldedLegPoly
        have hp0 : sepPoly (shiftLeg r₂) (shiftLeg r₂) +
            Polynomial.C (Polynomial.C (-1 : ℚ)) * sepPoly (shiftLeg r₂) (shiftLeg r₂) = 0 := by
          have hc : (Polynomial.C (Polynomial.C (-1 : ℚ)) : BivPoly) = -1 := by simp
          rw [hc]; ring
        rw [hp0, bernsteinCoeffQ_zero]; simp
      rw [h0] at hM_ne; exact hM_ne (by simp [pairDot])
    let iM : FoldedIdx (n - 2) := ⟨(false, ⟨max r₁ s₁, by omega⟩, ⟨min r₁ s₁, by omega⟩), by dsimp only; omega, by simp; omega⟩
    let jM : FoldedIdx (n - 2) := ⟨(false, ⟨max r₂ s₂, by omega⟩, ⟨min r₂ s₂, by omega⟩), by dsimp only; omega, by simp; omega⟩
    have hfoldM : ∀ (r s : ℕ) (hsum : r + s ≤ n - 2) (hne : r ≠ s),
        ∃ c : ℝ, c ≠ 0 ∧ foldedLegVec hn (-1) r s =
          c • basisVec hn ⟨(false, ⟨max r s, by omega⟩, ⟨min r s, by omega⟩), by dsimp only; omega, by simp; omega⟩ := by
      intro r s hsum hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨-1, by norm_num, ?_⟩
        funext q; simp only [Pi.smul_apply, smul_eq_mul, foldedLegVec, basisVec, bernsteinVec, basisPoly, foldedLegPoly,
          Bool.false_eq_true, ↓reduceIte]
        rw [max_eq_right (le_of_lt hlt), min_eq_left (le_of_lt hlt)]
        have hneg : sepPoly (shiftLeg r) (shiftLeg s) + Polynomial.C (Polynomial.C (-1 : ℚ)) * sepPoly (shiftLeg s) (shiftLeg r) =
            Polynomial.C (Polynomial.C (-1 : ℚ)) *
              (sepPoly (shiftLeg s) (shiftLeg r) + Polynomial.C (Polynomial.C (-1 : ℚ)) * sepPoly (shiftLeg r) (shiftLeg s)) := by
          have hc : (Polynomial.C (Polynomial.C (-1 : ℚ)) : BivPoly) = -1 := by simp
          rw [hc]; ring
        rw [hneg, bernsteinCoeffQ_smul]; push_cast; ring
      · refine ⟨1, by norm_num, ?_⟩
        funext q; simp only [one_smul, foldedLegVec, basisVec, bernsteinVec, basisPoly, foldedLegPoly,
          Bool.false_eq_true, ↓reduceIte]
        rw [max_eq_left (le_of_lt hgt), min_eq_right (le_of_lt hgt)]
    rcases hfoldM r₁ s₁ hsum1 hne1 with ⟨c1, hc1, heq1⟩
    rcases hfoldM r₂ s₂ hsum2 hne2 with ⟨c2, hc2, heq2⟩
    rw [heq1, heq2, pairDot_smul_left, pairDot_smul_right] at hM_ne
    have hdot_ne : pairDot (basisVec hn iM) (basisVec hn jM) ≠ 0 := by
      intro h0; rw [h0, mul_zero, mul_zero] at hM_ne; exact hM_ne rfl
    have hres := hsingle false iM jM rfl rfl (by dsimp [iM]; omega) (by dsimp [iM]; omega)
      (by dsimp [jM]; omega) (by dsimp [jM]; omega) hdot_ne
    simpa only [iM, jM, hW_maxmin] using hres

/-! ## Section 4: Recovering Block Multiplicities (`prop_same_top_noncomm`) & Theorem 1 -/

/-- Sum of `F_q(c)` over all parts `c ∈ eta.parts`. -/
noncomputable def S_val {n : ℕ} (eta : Nat.Partition n) (q : ℕ) : ℚ :=
  (eta.parts.map (F_val q)).sum

/-- Remaining-parts `F_q`-sum `Z_q(eta) = S_q(eta) - F_q(a)` (`eq:L9`). -/
noncomputable def Z_val {n : ℕ} (eta : Nat.Partition n) (a q : ℕ) : ℚ :=
  S_val eta q - F_val q a

/-- Helper: `∑ A : Fin (sortedParts eta).length, f (sortedParts eta)[A] = (eta.parts.map f).sum`. -/
lemma sum_fin_sortedParts {n : ℕ} (eta : Nat.Partition n) (f : ℕ → ℚ) :
    (∑ A : Fin (sortedParts eta).length, f (sortedParts eta)[A.val]) = (eta.parts.map f).sum := by
  have h1 : (∑ A : Fin (sortedParts eta).length, f (sortedParts eta)[A.val]) =
      ((sortedParts eta).map f).sum := by
    rw [Fin.sum_univ_def]
    congr 1
    have hmap := List.map_getElem_finRange (l := sortedParts eta)
    conv_rhs => rw [← hmap, List.map_map]
    rfl
  rw [h1, ← Multiset.sum_coe, ← Multiset.map_coe, sortedParts_coe]

/-- Exact formula `W_weight eta r s = S_val eta r * S_val eta s - (eta.parts.map (fun c => F_val r c * F_val s c)).sum`! -/
lemma W_weight_eq_S_mul_S_sub {n : ℕ} (eta : Nat.Partition n) (r s : ℕ) :
    W_weight eta r s = S_val eta r * S_val eta s -
      (eta.parts.map (fun c => F_val r c * F_val s c)).sum := by
  unfold W_weight S_val
  rw [← sum_fin_sortedParts eta (F_val r), ← sum_fin_sortedParts eta (F_val s),
      ← sum_fin_sortedParts eta (fun c => F_val r c * F_val s c)]
  have hprod : (∑ A : Fin (sortedParts eta).length, F_val r (sortedParts eta)[A.val]) *
      (∑ D : Fin (sortedParts eta).length, F_val s (sortedParts eta)[D.val]) =
      ∑ A : Fin (sortedParts eta).length, ∑ D : Fin (sortedParts eta).length,
        F_val r (sortedParts eta)[A.val] * F_val s (sortedParts eta)[D.val] := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun A _ => Finset.mul_sum _ _ _
  rw [hprod, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hsplit : (∑ D : Fin (sortedParts eta).length, F_val r (sortedParts eta)[A.val] * F_val s (sortedParts eta)[D.val]) =
      (∑ D : Fin (sortedParts eta).length, if A ≠ D then F_val r (sortedParts eta)[A.val] * F_val s (sortedParts eta)[D.val] else 0) +
      F_val r (sortedParts eta)[A.val] * F_val s (sortedParts eta)[A.val] := by
    have hdiag : F_val r (sortedParts eta)[A.val] * F_val s (sortedParts eta)[A.val] =
        ∑ D : Fin (sortedParts eta).length, if A = D then F_val r (sortedParts eta)[A.val] * F_val s (sortedParts eta)[D.val] else 0 := by
      rw [Finset.sum_eq_single A]
      · simp
      · intro D _ hDA; rw [ite_eq_right (Ne.symm hDA)]
      · intro hnot; exact absurd (Finset.mem_univ A) hnot
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun D _ => by by_cases h : A = D <;> simp [h]
  linarith

/-- Helper: `((eta.parts.map f).sum)` splits when `f c = 0` outside `{a}` or `{a, a - 1}`! -/
lemma multiset_map_sum_support_singleton (M : Multiset ℕ) (a : ℕ) (f : ℕ → ℚ)
    (hzero : ∀ c ∈ M, c ≠ a → f c = 0) :
    (M.map f).sum = (M.count a : ℚ) * f a := by
  have hrew : M.map f = M.map (fun c => if c = a then f a else 0) :=
    Multiset.map_congr rfl fun c hc => by
      by_cases hca : c = a
      · subst hca; simp
      · rw [ite_eq_right hca, hzero c hc hca]
  rw [hrew]
  clear hrew hzero
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons, ih]
      by_cases hxa : x = a
      · subst hxa; simp; ring
      · simp [hxa, Ne.symm hxa]

lemma multiset_map_sum_support_pair (M : Multiset ℕ) {a b : ℕ} (hab : a ≠ b) (f : ℕ → ℚ)
    (hzero : ∀ c ∈ M, c ≠ a → c ≠ b → f c = 0) :
    (M.map f).sum = (M.count a : ℚ) * f a + (M.count b : ℚ) * f b := by
  have hrew : M.map f = M.map (fun c => (if c = a then f a else 0) + (if c = b then f b else 0)) :=
    Multiset.map_congr rfl fun c hc => by
      by_cases hca : c = a
      · subst hca; simp [hab]
      · by_cases hcb : c = b
        · subst hcb; simp [Ne.symm hab]
        · rw [ite_eq_right hca, ite_eq_right hcb, add_zero, hzero c hc hca hcb]
  rw [hrew]
  clear hrew hzero
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons, ih]
      by_cases hxa : x = a
      · subst hxa; simp [hab, Ne.symm hab]; ring
      · by_cases hxb : x = b
        · subst hxb; simp [hab, Ne.symm hab]; ring
        · simp [hxa, Ne.symm hxa, hxb, Ne.symm hxb]

lemma multiset_map_natCast_sum (M : Multiset ℕ) :
    (M.map (fun c : ℕ => (c : ℚ))).sum = (M.sum : ℚ) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, ih]

lemma sortedParts_head_tail {n : ℕ} (eta : Nat.Partition n) (hb : 1 ≤ part2 eta) :
    ∃ rest : List ℕ, sortedParts eta = part1 eta :: part2 eta :: rest := by
  unfold part2 at hb
  unfold part1 part2
  match hL : sortedParts eta with
  | [] => simp [hL] at hb
  | [x] => simp [hL] at hb
  | x :: y :: rest => exact ⟨rest, rfl⟩

/-- **Proposition `prop:same-top` (`prop_same_top_noncomm`)**:
If `lam, gam : Nat.Partition n` are distinct mixed partitions with `part1 lam = part1 gam ≥ 3`
and `part2 lam = part2 gam ≥ 3`, then `nu lam` and `nu gam` fail to commute on `rhoOrd n`
and in `ℂ[S_n]`. -/
theorem prop_same_top_noncomm {n : ℕ} (lam gam : Nat.Partition n)
    (hne : lam ≠ gam)
    (h1 : part1 lam = part1 gam) (ha3 : 3 ≤ part1 lam)
    (h2 : part2 lam = part2 gam) (hb3 : 3 ≤ part2 lam) :
    evalRep (rhoOrd n) (nu ℝ lam) * evalRep (rhoOrd n) (nu ℝ gam) ≠
      evalRep (rhoOrd n) (nu ℝ gam) * evalRep (rhoOrd n) (nu ℝ lam) ∧
    nu ℂ lam * nu ℂ gam ≠ nu ℂ gam * nu ℂ lam := by
  -- Proof by contradiction: assume `A_op (+1)` and `A_op (-1)` both commute!
  by_contra hnot
  have hcomm_pair :
      A_op n 1 (by norm_num) lam * A_op n 1 (by norm_num) gam =
        A_op n 1 (by norm_num) gam * A_op n 1 (by norm_num) lam ∧
      A_op n (-1) (by norm_num) lam * A_op n (-1) (by norm_num) gam =
        A_op n (-1) (by norm_num) gam * A_op n (-1) (by norm_num) lam := by
    constructor
    · by_contra hncP
      exact hnot (noncomm_ord_and_complex_of_pair (by norm_num : (1 : ℝ) * 1 = 1) lam gam hncP)
    · by_contra hncM
      exact hnot (noncomm_ord_and_complex_of_pair (by norm_num : (-1 : ℝ) * (-1) = 1) lam gam hncM)
  rcases hcomm_pair with ⟨hcommP, hcommM⟩
  set a := part1 lam
  set b := part2 lam
  have ha_g : part1 gam = a := h1.symm
  have hb_g : part2 gam = b := h2.symm
  -- Extract `sortedParts lam = a :: b :: rest_l` and `sortedParts gam = a :: b :: rest_g`!
  rcases sortedParts_head_tail lam (by omega) with ⟨rest_l, hLl⟩
  change sortedParts lam = a :: b :: rest_l at hLl
  rcases sortedParts_head_tail gam (by omega) with ⟨rest_g, hLg⟩
  rw [ha_g, hb_g] at hLg
  have hb_le_a : b ≤ a := by
    have hp := sortedParts_pairwise lam
    rw [hLl, List.pairwise_cons] at hp
    exact hp.1 b (List.mem_cons_self ..)
  have hnab : a + b ≤ n := by
    have hs := sortedParts_sum lam
    rw [hLl, List.sum_cons, List.sum_cons] at hs
    omega
  have hn2 : 2 ≤ n := by omega
  set p := a - 1
  have hp2 : 2 ≤ p := by omega
  -- Helper properties of `eta ∈ {lam, gam}`:
  have hparts_props : ∀ (eta : Nat.Partition n) (rest : List ℕ),
      sortedParts eta = a :: b :: rest →
      1 ≤ eta.parts.count a ∧
      (∀ c ∈ eta.parts, c ≤ a) ∧
      (∀ c ∈ eta.parts.erase a, c ≤ b) ∧
      Z_val eta a 0 = ((n - a : ℕ) : ℚ) ∧
      (∀ q : ℕ, q < b → 0 < Z_val eta a q) ∧
      (∀ q : ℕ, W_weight eta p q = (eta.parts.count a : ℚ) * F_val p a * Z_val eta a q) ∧
      (∀ q : ℕ, W_weight eta (p - 1) q =
        (eta.parts.count a : ℚ) *
          ((F_val (p - 1) a + F_val (p - 1) (a - 1) * ((eta.parts.count (a - 1) : ℚ) / (eta.parts.count a : ℚ))) *
            Z_val eta a q +
           (F_val (p - 1) (a - 1) * ((eta.parts.count (a - 1) : ℚ) / (eta.parts.count a : ℚ))) *
            (F_val q a - F_val q (a - 1)))) := by
    intro eta rest hL
    have heta_parts : eta.parts = a ::ₘ (b ::ₘ (rest : Multiset ℕ)) := by
      rw [← sortedParts_coe, hL]; rfl
    have hcount_pos : 1 ≤ eta.parts.count a := by
      rw [heta_parts, Multiset.count_cons_self]; omega
    have hle_a : ∀ c ∈ eta.parts, c ≤ a := by
      intro c hc
      have hpair := sortedParts_pairwise eta
      rw [hL, List.pairwise_cons] at hpair
      have hc' : c ∈ a :: b :: rest := by rw [← hL, ← Multiset.mem_coe, sortedParts_coe]; exact hc
      rcases List.mem_cons.mp hc' with rfl | hc''
      · exact le_rfl
      · exact hpair.1 c hc''
    have herase : eta.parts.erase a = b ::ₘ (rest : Multiset ℕ) := by
      rw [heta_parts, Multiset.erase_cons_head]
    have hle_b : ∀ c ∈ eta.parts.erase a, c ≤ b := by
      intro c hc
      rw [herase] at hc
      have hpair := sortedParts_pairwise eta
      rw [hL, List.pairwise_cons, List.pairwise_cons] at hpair
      rcases Multiset.mem_cons.mp hc with rfl | hc'
      · exact le_rfl
      · exact hpair.2.1 c (Multiset.mem_coe.mp hc')
    have hZ_erase : ∀ q : ℕ, Z_val eta a q = ((eta.parts.erase a).map (F_val q)).sum := by
      intro q
      unfold Z_val S_val
      rw [herase, heta_parts, Multiset.map_cons, Multiset.sum_cons]; ring
    have hZ0 : Z_val eta a 0 = ((n - a : ℕ) : ℚ) := by
      have hS0 : S_val eta 0 = (n : ℚ) := by
        unfold S_val
        have hmap : eta.parts.map (F_val 0) = eta.parts.map (fun c : ℕ => (c : ℚ)) :=
          Multiset.map_congr rfl fun c hc => F_val_zero (eta.parts_pos hc)
        rw [hmap, multiset_map_natCast_sum, eta.parts_sum]
      unfold Z_val
      rw [hS0, F_val_zero (by omega)]
      have hle : a ≤ n := by omega
      rw [Nat.cast_sub hle]
    have hZpos : ∀ q : ℕ, q < b → 0 < Z_val eta a q := by
      intro q hqb
      rw [hZ_erase q, herase, Multiset.map_cons, Multiset.sum_cons]
      have h1 : 0 < F_val q b := F_val_pos hqb
      have h2 : 0 ≤ ((rest : Multiset ℕ).map (F_val q)).sum :=
        Multiset.sum_nonneg fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨c, _, rfl⟩
          exact F_val_nonneg q c
      linarith
    have hWp : ∀ q : ℕ, W_weight eta p q = (eta.parts.count a : ℚ) * F_val p a * Z_val eta a q := by
      intro q
      rw [W_weight_eq_S_mul_S_sub]
      have hSp : S_val eta p = (eta.parts.count a : ℚ) * F_val p a :=
        multiset_map_sum_support_singleton eta.parts a (F_val p) fun c hc hca =>
          F_val_eq_zero_of_le (by have := hle_a c hc; omega)
      have hdiag : (eta.parts.map (fun c => F_val p c * F_val q c)).sum =
          (eta.parts.count a : ℚ) * (F_val p a * F_val q a) :=
        multiset_map_sum_support_singleton eta.parts a (fun c => F_val p c * F_val q c) fun c hc hca => by
          rw [F_val_eq_zero_of_le (by have := hle_a c hc; omega), zero_mul]
      rw [hSp, hdiag]
      unfold Z_val; ring
    have hWpm1 : ∀ q : ℕ, W_weight eta (p - 1) q =
        (eta.parts.count a : ℚ) *
          ((F_val (p - 1) a + F_val (p - 1) (a - 1) * ((eta.parts.count (a - 1) : ℚ) / (eta.parts.count a : ℚ))) *
            Z_val eta a q +
           (F_val (p - 1) (a - 1) * ((eta.parts.count (a - 1) : ℚ) / (eta.parts.count a : ℚ))) *
            (F_val q a - F_val q (a - 1))) := by
      intro q
      rw [W_weight_eq_S_mul_S_sub]
      have hne_aa1 : a ≠ a - 1 := by omega
      have hSpm1 : S_val eta (p - 1) =
          (eta.parts.count a : ℚ) * F_val (p - 1) a +
          (eta.parts.count (a - 1) : ℚ) * F_val (p - 1) (a - 1) :=
        multiset_map_sum_support_pair eta.parts hne_aa1 (F_val (p - 1)) fun c hc h1 h2 =>
          F_val_eq_zero_of_le (by have := hle_a c hc; omega)
      have hdiag : (eta.parts.map (fun c => F_val (p - 1) c * F_val q c)).sum =
          (eta.parts.count a : ℚ) * (F_val (p - 1) a * F_val q a) +
          (eta.parts.count (a - 1) : ℚ) * (F_val (p - 1) (a - 1) * F_val q (a - 1)) :=
        multiset_map_sum_support_pair eta.parts hne_aa1 (fun c => F_val (p - 1) c * F_val q c) fun c hc h1 h2 => by
          rw [F_val_eq_zero_of_le (by have := hle_a c hc; omega), zero_mul]
      rw [hSpm1, hdiag]
      unfold Z_val
      have hm_ne : (eta.parts.count a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm_ne]; ring
    exact ⟨hcount_pos, hle_a, hle_b, hZ0, hZpos, hWp, hWpm1⟩
  rcases hparts_props lam rest_l hLl with ⟨hml_pos, _, hle_b_l, hZl0, hZl_pos, hWpl, hWpm1l⟩
  rcases hparts_props gam rest_g hLg with ⟨hmg_pos, _, hle_b_g, hZg0, hZg_pos, hWpg, hWpm1g⟩
  set ml : ℚ := (lam.parts.count a : ℚ)
  set mg : ℚ := (gam.parts.count a : ℚ)
  set alpha : ℚ := F_val (p - 1) a
  set Hl : ℚ := F_val (p - 1) (a - 1) * ((lam.parts.count (a - 1) : ℚ) / ml)
  set Hg : ℚ := F_val (p - 1) (a - 1) * ((gam.parts.count (a - 1) : ℚ) / mg)
  have hml_posQ : 0 < ml := Nat.cast_pos.mpr (by omega)
  have hmg_posQ : 0 < mg := Nat.cast_pos.mpr (by omega)
  have hFp_pos : 0 < F_val p a := F_val_pos (by omega)
  have halpha_pos : 0 < alpha := F_val_pos (by omega)
  have hHl_nonneg : 0 ≤ Hl := mul_nonneg (F_val_nonneg _ _) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hml_posQ))
  have hHg_nonneg : 0 ≤ Hg := mul_nonneg (F_val_nonneg _ _) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hmg_posQ))
  have hna_pos : (0 : ℚ) < ((n - a : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  -- Anchor `(p, 0)` ratio equalities for all `1 ≤ q < b` via `lem_anchor_pos`!
  have hanchor_even : ∀ q : ℕ, 1 ≤ q → q < b → Even q → Z_val lam a q = Z_val gam a q := by
    intro q hq1 hqb hqev
    have hJ := lem_anchor_pos (p := p) (s := q) (N := n - 2) hp2 hq1 (by omega : q ≤ p)
      p (by rw [ite_eq_left hqev]) (by omega)
    have hrat := ratio_criterion_of_J_N_ne_zero hn2 lam gam hcommP hcommM
      (r₁ := p) (s₁ := 0) (r₂ := p) (s₂ := q)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ne_of_gt hJ)
    rw [hWpl 0, hWpg 0, hZl0, hZg0, hWpl q, hWpg q] at hrat
    have hfac_ne : ml * mg * F_val p a * F_val p a * ((n - a : ℕ) : ℚ) ≠ 0 := by positivity
    have hsub : (ml * mg * F_val p a * F_val p a * ((n - a : ℕ) : ℚ)) * (Z_val gam a q - Z_val lam a q) = 0 := by
      linear_combination hrat
    have h0 := (mul_eq_zero.mp hsub).resolve_left hfac_ne
    exact (sub_eq_zero.mp h0).symm
  have hanchor_odd : ∀ q : ℕ, 1 ≤ q → q < b → ¬ Even q →
      (alpha + Hl) * Z_val lam a q + Hl * (F_val q a - F_val q (a - 1)) =
      (alpha + Hg) * Z_val gam a q + Hg * (F_val q a - F_val q (a - 1)) := by
    intro q hq1 hqb hqodd
    have hJ := lem_anchor_pos (p := p) (s := q) (N := n - 2) hp2 hq1 (by omega : q ≤ p)
      (p - 1) (by rw [ite_eq_right hqodd]) (by omega)
    have hrat := ratio_criterion_of_J_N_ne_zero hn2 lam gam hcommP hcommM
      (r₁ := p) (s₁ := 0) (r₂ := p - 1) (s₂ := q)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ne_of_gt hJ)
    rw [hWpl 0, hWpg 0, hZl0, hZg0, hWpm1l q, hWpm1g q] at hrat
    have hfac_ne : ml * mg * F_val p a * ((n - a : ℕ) : ℚ) ≠ 0 := by positivity
    have hsub : (ml * mg * F_val p a * ((n - a : ℕ) : ℚ)) *
        (((alpha + Hg) * Z_val gam a q + Hg * (F_val q a - F_val q (a - 1))) -
         ((alpha + Hl) * Z_val lam a q + Hl * (F_val q a - F_val q (a - 1)))) = 0 := by
      linear_combination hrat
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hfac_ne)).symm
  -- Particular instances `q = 2` (even) and `q = 1` (odd):
  have hZ2 : Z_val lam a 2 = Z_val gam a 2 := hanchor_even 2 (by omega) (by omega) ⟨1, rfl⟩
  have hodd1 : (alpha + Hl) * Z_val lam a 1 + Hl * (F_val 1 a - F_val 1 (a - 1)) =
      (alpha + Hg) * Z_val gam a 1 + Hg * (F_val 1 a - F_val 1 (a - 1)) :=
    hanchor_odd 1 (by omega) (by omega) (by rintro ⟨k, hk⟩; omega)
  -- Neighbor `(p, 1) ↔ (p - 1, 2)` ratio equality!
  have hneighbor : W_weight lam p 1 * W_weight gam (p - 1) 2 = W_weight gam p 1 * W_weight lam (p - 1) 2 := by
    by_cases hp3 : 3 ≤ p
    · have hJ := lem_neighbor_pos hp3 (N := n - 2) (by omega)
      exact ratio_criterion_of_J_N_ne_zero hn2 lam gam hcommP hcommM
        (r₁ := p) (s₁ := 1) (r₂ := p - 1) (s₂ := 2)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ne_of_gt hJ)
    · have hp_eq : p = 2 := by omega
      rw [hp_eq, show (2 : ℕ) - 1 = 1 by rfl, W_weight_symm lam 1 2, W_weight_symm gam 1 2]
      ring
  rw [hWpl 1, hWpg 1, hWpm1l 2, hWpm1g 2, hZ2] at hneighbor
  have hfac_ne2 : ml * mg * F_val p a ≠ 0 := by positivity
  have hneigh_eq :
      Z_val lam a 1 * ((alpha + Hg) * Z_val gam a 2 + Hg * (F_val 2 a - F_val 2 (a - 1))) =
      Z_val gam a 1 * ((alpha + Hl) * Z_val gam a 2 + Hl * (F_val 2 a - F_val 2 (a - 1))) := by
    have hsub : (ml * mg * F_val p a) *
        (Z_val lam a 1 * ((alpha + Hg) * Z_val gam a 2 + Hg * (F_val 2 a - F_val 2 (a - 1))) -
         Z_val gam a 1 * ((alpha + Hl) * Z_val gam a 2 + Hl * (F_val 2 a - F_val 2 (a - 1)))) = 0 := by
      linear_combination hneighbor
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hfac_ne2)
  -- Deduce `Hl = Hg` and `Z_val lam a 1 = Z_val gam a 1` by sign contradiction!
  have hD1_pos : 0 < F_val 1 a - F_val 1 (a - 1) := by
    have hlt := F_val_lt_succ (r := 1) (c := a - 1) (by omega)
    rw [show a - 1 + 1 = a by omega] at hlt
    exact sub_pos.mpr hlt
  have hD2_pos : 0 < F_val 2 a - F_val 2 (a - 1) := by
    have hlt := F_val_lt_succ (r := 2) (c := a - 1) (by omega)
    rw [show a - 1 + 1 = a by omega] at hlt
    exact sub_pos.mpr hlt
  have hZg1_pos : 0 < Z_val gam a 1 := hZg_pos 1 (by omega)
  have hZg2_pos : 0 < Z_val gam a 2 := hZg_pos 2 (by omega)
  set D1 := F_val 1 a - F_val 1 (a - 1)
  set D2 := F_val 2 a - F_val 2 (a - 1)
  set Zl1 := Z_val lam a 1
  set Zg1 := Z_val gam a 1
  set Z2 := Z_val gam a 2
  have heq1 : (Zl1 - Zg1) * (alpha + Hl) = (Hg - Hl) * (Zg1 + D1) := by
    linear_combination hodd1
  have heq2 : (Zl1 - Zg1) * ((alpha + Hg) * Z2 + Hg * D2) = (Hl - Hg) * (Zg1 * (Z2 + D2)) := by
    linear_combination hneigh_eq
  have hH_eq : Hl = Hg := by
    have hprod : (Hg - Hl) *
        ((Zg1 + D1) * ((alpha + Hg) * Z2 + Hg * D2) + (alpha + Hl) * (Zg1 * (Z2 + D2))) = 0 := by
      calc (Hg - Hl) * ((Zg1 + D1) * ((alpha + Hg) * Z2 + Hg * D2) + (alpha + Hl) * (Zg1 * (Z2 + D2)))
          = ((Hg - Hl) * (Zg1 + D1)) * ((alpha + Hg) * Z2 + Hg * D2) -
            (alpha + Hl) * ((Hl - Hg) * (Zg1 * (Z2 + D2))) := by ring
        _ = ((Zl1 - Zg1) * (alpha + Hl)) * ((alpha + Hg) * Z2 + Hg * D2) -
            (alpha + Hl) * ((Zl1 - Zg1) * ((alpha + Hg) * Z2 + Hg * D2)) := by rw [← heq1, ← heq2]
        _ = 0 := by ring
    have hpos_sum : 0 < (Zg1 + D1) * ((alpha + Hg) * Z2 + Hg * D2) + (alpha + Hl) * (Zg1 * (Z2 + D2)) := by
      have hA : 0 < Zg1 + D1 := add_pos hZg1_pos hD1_pos
      have hB : 0 < (alpha + Hg) * Z2 + Hg * D2 :=
        add_pos_of_pos_of_nonneg (mul_pos (add_pos_of_pos_of_nonneg halpha_pos hHg_nonneg) hZg2_pos)
          (mul_nonneg hHg_nonneg (le_of_lt hD2_pos))
      have hC : 0 < alpha + Hl := add_pos_of_pos_of_nonneg halpha_pos hHl_nonneg
      have hD : 0 < Zg1 * (Z2 + D2) := mul_pos hZg1_pos (add_pos hZg2_pos hD2_pos)
      exact add_pos (mul_pos hA hB) (mul_pos hC hD)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (ne_of_gt hpos_sum))).symm
  -- Hence `Z_val lam a q = Z_val gam a q` for ALL `0 ≤ q < b`!
  have hZ_all : ∀ q : ℕ, q < b → Z_val lam a q = Z_val gam a q := by
    intro q hqb
    by_cases hq0 : q = 0
    · rw [hq0, hZl0, hZg0]
    · by_cases hqev : Even q
      · exact hanchor_even q (by omega) hqb hqev
      · have ho := hanchor_odd q (by omega) hqb hqev
        rw [hH_eq] at ho
        have hpos : 0 < alpha + Hg := add_pos_of_pos_of_nonneg halpha_pos hHg_nonneg
        have hsub : (alpha + Hg) * (Z_val lam a q - Z_val gam a q) = 0 := by linear_combination ho
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (ne_of_gt hpos))
  -- Downward induction on `rem_l = lam.parts.erase a` and `rem_g = gam.parts.erase a`:
  -- `rem_l.count c = rem_g.count c` for every `c : ℕ`, contradicting `lam ≠ gam`!
  let rem_l := lam.parts.erase a
  let rem_g := gam.parts.erase a
  have hZ_rem : ∀ q : ℕ, q < b →
      (∑ c ∈ Finset.Icc (q + 1) b, (rem_l.count c : ℚ) * F_val q c) =
      (∑ c ∈ Finset.Icc (q + 1) b, (rem_g.count c : ℚ) * F_val q c) := by
    have hrem_sum : ∀ (eta : Nat.Partition n) (rest : List ℕ),
        sortedParts eta = a :: b :: rest →
        (∀ c ∈ eta.parts.erase a, c ≤ b) →
        ∀ q : ℕ, Z_val eta a q = ∑ c ∈ Finset.Icc (q + 1) b, ((eta.parts.erase a).count c : ℚ) * F_val q c := by
      intro eta rest hL hleb q
      have heta_parts : eta.parts = a ::ₘ (b ::ₘ (rest : Multiset ℕ)) := by
        rw [← sortedParts_coe, hL]; rfl
      have hZe : Z_val eta a q = ((eta.parts.erase a).map (F_val q)).sum := by
        unfold Z_val S_val; rw [heta_parts, Multiset.erase_cons_head, Multiset.map_cons, Multiset.sum_cons]; ring
      rw [hZe]
      -- Expand `((M.map (F_val q)).sum) = ∑ c ∈ Icc (q + 1) b, M.count c * F_val q c` for any `M` with `∀ c ∈ M, c ≤ b`!
      suffices hM : ∀ (M : Multiset ℕ), (∀ c ∈ M, c ≤ b) →
          (M.map (F_val q)).sum = ∑ c ∈ Finset.Icc (q + 1) b, (M.count c : ℚ) * F_val q c from
        hM (eta.parts.erase a) hleb
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | cons x s ih =>
          intro hle
          simp only [Multiset.map_cons, Multiset.sum_cons]
          rw [ih (fun c hc => hle c (Multiset.mem_cons_of_mem hc))]
          have hxb : x ≤ b := hle x (Multiset.mem_cons_self x s)
          have hcount_rew : ∀ c : ℕ, (((x ::ₘ s).count c : ℕ) : ℚ) =
              (if x = c then (1 : ℚ) else 0) + (s.count c : ℚ) := by
            intro c
            rw [Multiset.count_cons]
            by_cases h : x = c
            · subst h; simp [add_comm]
            · simp [h, Ne.symm h]
          have hsplit : (∑ c ∈ Finset.Icc (q + 1) b, (((x ::ₘ s).count c : ℕ) : ℚ) * F_val q c) =
              (∑ c ∈ Finset.Icc (q + 1) b, (if x = c then F_val q c else 0)) +
              (∑ c ∈ Finset.Icc (q + 1) b, (s.count c : ℚ) * F_val q c) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => by rw [hcount_rew c]; split_ifs <;> ring
          rw [hsplit]
          congr 1
          by_cases hxq : q < x
          · rw [Finset.sum_eq_single x]
            · simp
            · intro c _ hcx; rw [ite_eq_right (Ne.symm hcx)]
            · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hxb⟩) hnot
          · rw [F_val_eq_zero_of_le (by omega)]
            symm; apply Finset.sum_eq_zero; intro c hc
            have hc1 := (Finset.mem_Icc.mp hc).1
            rw [ite_eq_right (by omega)]
    intro q hqb
    rw [← hrem_sum lam rest_l hLl hle_b_l q, ← hrem_sum gam rest_g hLg hle_b_g q, hZ_all q hqb]
  have hcount_down : ∀ d : ℕ, d < b → rem_l.count (b - d) = rem_g.count (b - d) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
        intro hdb
        set c0 := b - d
        have hc0_pos : 1 ≤ c0 := by omega
        have hq_lt : c0 - 1 < b := by omega
        have hsum_eq := hZ_rem (c0 - 1) hq_lt
        rw [show c0 - 1 + 1 = c0 by omega] at hsum_eq
        -- Split off the bottom term `c = c0`; all `c ∈ Icc (c0 + 1) b` match by `ih`!
        have hsplit : ∀ (M : Multiset ℕ),
            (∑ c ∈ Finset.Icc c0 b, (M.count c : ℚ) * F_val (c0 - 1) c) =
            (M.count c0 : ℚ) * F_val (c0 - 1) c0 +
            ∑ c ∈ Finset.Icc (c0 + 1) b, (M.count c : ℚ) * F_val (c0 - 1) c := by
          intro M
          have hunion : Finset.Icc c0 b = insert c0 (Finset.Icc (c0 + 1) b) := by
            ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hunion, Finset.sum_insert (by simp)]
        rw [hsplit rem_l, hsplit rem_g] at hsum_eq
        have htail : (∑ c ∈ Finset.Icc (c0 + 1) b, (rem_l.count c : ℚ) * F_val (c0 - 1) c) =
            (∑ c ∈ Finset.Icc (c0 + 1) b, (rem_g.count c : ℚ) * F_val (c0 - 1) c) := by
          refine Finset.sum_congr rfl fun c hc => ?_
          rcases Finset.mem_Icc.mp hc with ⟨hc1, hcb⟩
          have hd' : b - c < d := by omega
          have hceq := ih (b - c) hd' (by omega)
          rw [show b - (b - c) = c by omega] at hceq
          rw [hceq]
        rw [htail] at hsum_eq
        have hmul : (rem_l.count c0 : ℚ) * F_val (c0 - 1) c0 = (rem_g.count c0 : ℚ) * F_val (c0 - 1) c0 := by
          linarith
        have hF_pos : 0 < F_val (c0 - 1) c0 := F_val_pos (by omega)
        have hQ : (rem_l.count c0 : ℚ) = (rem_g.count c0 : ℚ) :=
          mul_right_cancel₀ (ne_of_gt hF_pos) hmul
        exact Nat.cast_injective hQ
  have hrem_eq : rem_l = rem_g := by
    ext c
    by_cases hc0 : c = 0
    · subst hc0
      have h0l : 0 ∉ rem_l := fun h => by
        have hmem : 0 ∈ lam.parts := Multiset.mem_of_mem_erase h
        exact absurd (lam.parts_pos hmem) (lt_irrefl _)
      have h0g : 0 ∉ rem_g := fun h => by
        have hmem : 0 ∈ gam.parts := Multiset.mem_of_mem_erase h
        exact absurd (gam.parts_pos hmem) (lt_irrefl _)
      rw [Multiset.count_eq_zero.mpr h0l, Multiset.count_eq_zero.mpr h0g]
    · by_cases hcb : c ≤ b
      · have hres := hcount_down (b - c) (by omega)
        rwa [show b - (b - c) = c by omega] at hres
      · have h0l : c ∉ rem_l := fun h => hcb (hle_b_l c h)
        have h0g : c ∉ rem_g := fun h => hcb (hle_b_g c h)
        rw [Multiset.count_eq_zero.mpr h0l, Multiset.count_eq_zero.mpr h0g]
  apply hne
  apply Nat.Partition.ext
  have h1l : lam.parts = a ::ₘ rem_l := by
    have ha_mem : a ∈ lam.parts := Multiset.count_pos.mp (by omega)
    exact (Multiset.cons_erase ha_mem).symm
  have h1g : gam.parts = a ::ₘ rem_g := by
    have ha_mem : a ∈ gam.parts := Multiset.count_pos.mp (by omega)
    exact (Multiset.cons_erase ha_mem).symm
  rw [h1l, h1g, hrem_eq]

/-- **Theorem 1 (`thm:comm`, `theorem_1_commutativity_classification`)**:
Complete all-degree commutativity classification settling Conjecture 1.7 of
Reiner-Saliola-Welker (2014) and Conjecture 140 of Lafreniere (2019).
For all `n ≥ 1` and distinct nontrivial partitions `lam, gam : Nat.Partition n`:
1. `nu ℂ lam * nu ℂ gam = nu ℂ gam * nu ℂ lam ↔ (IsHook lam ∧ IsHook gam) ∨ (HasPartsLeTwo lam ∧ HasPartsLeTwo gam)`.
2. In every noncommuting case, `nu ℝ lam` and `nu ℝ gam` already fail to commute on the
   ordered-pair representation `rhoOrd n` (i.e., `V^+ ⊕ V^-`). -/
theorem theorem_1_commutativity_classification {n : ℕ} (_hn : 1 ≤ n)
    (lam gam : Nat.Partition n)
    (hne : lam ≠ gam) (hlam : IsNontrivial lam) (hgam : IsNontrivial gam) :
    (nu ℂ lam * nu ℂ gam = nu ℂ gam * nu ℂ lam ↔
      (IsHook lam ∧ IsHook gam) ∨ (HasPartsLeTwo lam ∧ HasPartsLeTwo gam)) ∧
    (¬ ((IsHook lam ∧ IsHook gam) ∨ (HasPartsLeTwo lam ∧ HasPartsLeTwo gam)) →
      evalRep (rhoOrd n) (nu ℝ lam) * evalRep (rhoOrd n) (nu ℝ gam) ≠
        evalRep (rhoOrd n) (nu ℝ gam) * evalRep (rhoOrd n) (nu ℝ lam)) := by
  -- First prove the noncommuting direction uniformly for both parts!
  have hnoncomm : ¬ ((IsHook lam ∧ IsHook gam) ∨ (HasPartsLeTwo lam ∧ HasPartsLeTwo gam)) →
      evalRep (rhoOrd n) (nu ℝ lam) * evalRep (rhoOrd n) (nu ℝ gam) ≠
        evalRep (rhoOrd n) (nu ℝ gam) * evalRep (rhoOrd n) (nu ℝ lam) ∧
      nu ℂ lam * nu ℂ gam ≠ nu ℂ gam * nu ℂ lam := by
    intro hnot
    have hnotHook : ¬ (IsHook lam ∧ IsHook gam) := fun h => hnot (Or.inl h)
    have hnotLe2 : ¬ (HasPartsLeTwo lam ∧ HasPartsLeTwo gam) := fun h => hnot (Or.inr h)
    by_cases hHl : IsHook lam
    · exact noncomm_of_hook_left lam gam hlam hgam hHl hnotHook hnotLe2
    · by_cases hHg : IsHook gam
      · have h := noncomm_of_hook_left gam lam hgam hlam hHg
          (fun ⟨a, b⟩ => hnotHook ⟨b, a⟩) (fun ⟨a, b⟩ => hnotLe2 ⟨b, a⟩)
        exact ⟨Ne.symm h.1, Ne.symm h.2⟩
      · -- Neither `lam` nor `gam` is a hook!
        by_cases h2l : HasPartsLeTwo lam
        · have hng2 : ¬ HasPartsLeTwo gam := fun h => hnotLe2 ⟨h2l, h⟩
          exact prop_mixed_noncomm lam gam hne hlam hgam (Or.inl ⟨h2l, ⟨hHg, hng2⟩⟩)
        · have hml : IsMixed lam := ⟨hHl, h2l⟩
          by_cases h2g : HasPartsLeTwo gam
          · exact prop_mixed_noncomm lam gam hne hlam hgam (Or.inr (Or.inl ⟨hml, h2g⟩))
          · have hmg : IsMixed gam := ⟨hHg, h2g⟩
            by_cases h12 : part1 lam ≠ part1 gam ∨ part2 lam ≠ part2 gam
            · exact prop_mixed_noncomm lam gam hne hlam hgam (Or.inr (Or.inr (Or.inl ⟨hml, hmg, h12⟩)))
            · push Not at h12
              rcases h12 with ⟨h1, h2⟩
              have hml_p := (isMixed_iff_parts lam).mp hml
              by_cases hb2 : part2 lam = 2
              · exact prop_mixed_noncomm lam gam hne hlam hgam
                  (Or.inr (Or.inr (Or.inr ⟨hml, hmg, h1, hb2, h2.symm.trans hb2⟩)))
              · exact prop_same_top_noncomm lam gam hne h1 hml_p.1 h2 (by omega)
  refine ⟨⟨?_, ?_⟩, fun hnot => (hnoncomm hnot).1⟩
  · intro hcomm
    by_contra hnot
    exact (hnoncomm hnot).2 hcomm
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hooks_commute ℂ lam gam h1 h2
    · exact matchings_commute ℂ lam gam h1 h2

end RSWShuffling
