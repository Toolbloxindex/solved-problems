module

public import MatsuiMultistateASEP.PositivityCone
public import MatsuiMultistateASEP.TASEPLimit

@[expose] public section

namespace MatsuiMultistateASEP

open Finset Matrix Asymptotics Filter Topology

/-!
# Concrete Non-Vacuity Controls and Combined Resolution Theorem

Certifies four concrete verified controls reproducing all explicit examples and remarks in
the paper (Matsui Proposition 2 at `l = 2`, Remark 3.1 exact rational counterexamples at
`q = 1/2` for `l = 2, 3`, Remark 5.3 explicit `l = 3` simplicial cone and lower-facet
redundancy, and Conjecture 2 TASEP controllability witnesses at `l = 2, 3`), followed by the
bundled headline theorem `matsui_conjectures_1_and_2_resolution`.
-/

/-! ### Control 1: Exact reproduction of Matsui Proposition 2 (`l = 2`) -/

/-- Control 1 (Matsui Proposition 2, Eq. 1.4): At `l = 2`, `combM 2 q c` is a strictly positive
Markov generator iff `c_0 > 0` and `0 < c_1 / c_0 < min(q, q⁻¹)^2`, equivalently
`-min(q, q⁻¹)^2 / (q + q⁻¹) < β < 0` with `β = -c_1 / ((q + q⁻¹) c_0)`. -/
theorem control_l2_matsui_prop2 (q : ℝ) (hq : 0 < q) (c : Fin 2 → ℝ) :
    let qt := min q q⁻¹
    (IsStrictlyPosGen (combM 2 q c) ↔ 0 < c 0 ∧ 0 < c 1 / c 0 ∧ c 1 / c 0 < qt ^ 2) ∧
    (IsStrictlyPosGen (combM 2 q c) ↔
      0 < c 0 ∧ -(qt ^ 2) / (q + q⁻¹) < -c 1 / ((q + q⁻¹) * c 0) ∧
        -c 1 / ((q + q⁻¹) * c 0) < 0) := by
  dsimp only
  set qt := min q q⁻¹
  have hqt : 0 < qt := lt_min hq (inv_pos.mpr hq)
  have hqt2 : 0 < qt ^ 2 := sq_pos_of_pos hqt
  have hsum : 0 < q + q⁻¹ := add_pos hq (inv_pos.mpr hq)
  have hL0 : L_top 2 0 c qt = c 0 - (qt ^ 2)⁻¹ * c 1 := by
    unfold L_top L_si
    have h2 : (2 : ℕ) - 1 - (0 : Fin 2).val = 1 := rfl
    rw [h2, Finset.sum_range_succ, Finset.sum_range_one]
    have hlt0 : (0 : Fin 2).val + 0 < 2 := by decide
    have hlt1 : (0 : Fin 2).val + 1 < 2 := by decide
    rw [dite_eq_left hlt0, dite_eq_left hlt1, qBinom_zero_right hqt, qBinom_self hqt]
    simp only [Fin.val_zero, pow_zero, pow_one, mul_zero, mul_one, Nat.cast_zero, neg_zero,
      zpow_zero, one_mul]
    have hexp : qt ^ (-(((2 - 1 + 1 : ℕ) : ℤ))) = (qt ^ 2)⁻¹ := by
      rw [show (2 - 1 + 1 : ℕ) = 2 by rfl, zpow_neg, zpow_natCast]
    rw [hexp]
    change c 0 + -1 * (qt ^ 2)⁻¹ * c 1 = c 0 - (qt ^ 2)⁻¹ * c 1
    ring
  have hL1 : L_top 2 1 c qt = c 1 := by
    unfold L_top L_si
    have h0 : (2 : ℕ) - 1 - (1 : Fin 2).val = 0 := rfl
    rw [h0, Finset.sum_range_one]
    have hlt : (1 : Fin 2).val + 0 < 2 := by decide
    rw [dite_eq_left hlt, qBinom_zero_right hqt]
    simp
  have hcone := (theorem3_simplicial_positivity_cone 2 (by omega) q hq c).2.1
  have hpart1 : IsStrictlyPosGen (combM 2 q c) ↔ 0 < c 0 ∧ 0 < c 1 / c 0 ∧ c 1 / c 0 < qt ^ 2 := by
    rw [hcone]
    constructor
    · intro h
      have h0 := h 0; rw [hL0] at h0
      have h1 := h 1; rw [hL1] at h1
      have hc0 : 0 < c 0 := by
        have hpos : 0 < (qt ^ 2)⁻¹ * c 1 := mul_pos (inv_pos.mpr hqt2) h1
        linarith
      refine ⟨hc0, div_pos h1 hc0, ?_⟩
      rw [div_lt_iff₀ hc0]
      have hmul : c 1 < qt ^ 2 * c 0 := by
        have := mul_lt_mul_of_pos_left (show (qt ^ 2)⁻¹ * c 1 < c 0 by linarith) hqt2
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hqt2), one_mul] at this
      linarith
    · rintro ⟨hc0, hdiv_pos, hdiv_lt⟩
      have hc1 : 0 < c 1 := by
        have := (lt_div_iff₀ hc0).mp hdiv_pos
        linarith
      have hc1_lt : c 1 < qt ^ 2 * c 0 := (div_lt_iff₀ hc0).mp hdiv_lt
      intro i
      fin_cases i
      · dsimp only
        change 0 < L_top 2 0 c qt
        rw [hL0]
        have : (qt ^ 2)⁻¹ * c 1 < c 0 := by
          calc (qt ^ 2)⁻¹ * c 1 < (qt ^ 2)⁻¹ * (qt ^ 2 * c 0) :=
                mul_lt_mul_of_pos_left hc1_lt (inv_pos.mpr hqt2)
            _ = c 0 := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hqt2), one_mul]
        linarith
      · dsimp only
        change 0 < L_top 2 1 c qt
        rw [hL1]; exact hc1
  refine ⟨hpart1, hpart1.trans ?_⟩
  constructor
  · rintro ⟨hc0, hpos, hlt⟩
    refine ⟨hc0, ?_, ?_⟩
    · have h1 : c 1 / ((q + q⁻¹) * c 0) < qt ^ 2 / (q + q⁻¹) := by
        rw [show c 1 / ((q + q⁻¹) * c 0) = (c 1 / c 0) / (q + q⁻¹) by rw [div_div, mul_comm]]
        exact div_lt_div_of_pos_right hlt hsum
      have hneg : -c 1 / ((q + q⁻¹) * c 0) = -(c 1 / ((q + q⁻¹) * c 0)) := neg_div _ _
      have hneg2 : -(qt ^ 2) / (q + q⁻¹) = -(qt ^ 2 / (q + q⁻¹)) := neg_div _ _
      linarith
    · have h1 : 0 < c 1 / ((q + q⁻¹) * c 0) := by
        rw [show c 1 / ((q + q⁻¹) * c 0) = (c 1 / c 0) / (q + q⁻¹) by rw [div_div, mul_comm]]
        exact div_pos hpos hsum
      have hneg : -c 1 / ((q + q⁻¹) * c 0) = -(c 1 / ((q + q⁻¹) * c 0)) := neg_div _ _
      linarith
  · rintro ⟨hc0, hlo, hhi⟩
    refine ⟨hc0, ?_, ?_⟩
    · have hneg : -c 1 / ((q + q⁻¹) * c 0) = -(c 1 / c 0) / (q + q⁻¹) := by
        rw [neg_div, neg_div, div_div, mul_comm]
      rw [hneg] at hhi
      have h1 : -(c 1 / c 0) < 0 := by
        have := mul_lt_mul_of_pos_right hhi hsum
        rw [div_mul_cancel₀ _ (ne_of_gt hsum), zero_mul] at this
        exact this
      linarith
    · have hneg : -c 1 / ((q + q⁻¹) * c 0) = -(c 1 / c 0) / (q + q⁻¹) := by
        rw [neg_div, neg_div, div_div, mul_comm]
      rw [hneg] at hlo
      have h1 : -(qt ^ 2) < -(c 1 / c 0) := by
        have := mul_lt_mul_of_pos_right hlo hsum
        rw [div_mul_cancel₀ _ (ne_of_gt hsum), div_mul_cancel₀ _ (ne_of_gt hsum)] at this
        exact this
      linarith

/-! ### Control 2: Remark 3.1 exact rational counterexamples at `q = 1/2` (`l = 2, 3`) -/

/-- Control 2(a) (Remark 3.1, `l = 2`, `q = 1/2`, `γ = 5/8`): exact negative rate `-3/40`. -/
theorem control_ce_l2_half :
    let c : Fin 2 → ℝ := fun r => ((5 : ℝ) / 8) ^ r.val
    matsuiConj1Ineqs 2 (1 / 2) c ∧
    combM 2 (1 / 2) c (⟨0, by omega⟩, ⟨2, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩) = -3 / 40 ∧
    ¬ IsMarkovGen (combM 2 (1 / 2) c) := by
  intro c
  have hthm := theorem1b_disproof_conj1 2 le_rfl (1 / 2) (5 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hthm.1, ?_, hthm.2.2⟩
  have hbd := theorem1a_exact_boundary 2 (by omega) (1 / 2) (by norm_num) c 1 (by omega)
    ⟨0, by omega⟩ (by dsimp; omega)
  dsimp only at hbd
  rw [hbd]
  have hL : L_si 2 1 0 c (1 / 2) = 1 - ((1 : ℝ) / 2) ^ (-(2 : ℤ)) * (5 / 8) := by
    unfold L_si
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    rw [dite_eq_left (by omega : 0 + 0 < 2), dite_eq_left (by omega : 0 + 1 < 2),
      qBinom_zero_right (by norm_num : (0 : ℝ) < 1 / 2),
      qBinom_self (by norm_num : (0 : ℝ) < 1 / 2)]
    simp only [c, pow_zero, pow_one, mul_zero, mul_one, Nat.cast_zero, neg_zero, zpow_zero]
    ring
  rw [hL, qBinom_one_right (by norm_num : (0 : ℝ) < 1 / 2) (by omega : 1 ≤ 2 - 1),
    qBinom_one_right (by norm_num : (0 : ℝ) < 1 / 2) (by omega : 1 ≤ 2)]
  have hq1 : qIntNat (1 / 2 : ℝ) 1 = 1 := qIntNat_one _
  have hq2 : qIntNat (1 / 2 : ℝ) 2 = 5 / 2 := by
    unfold qIntNat; rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  rw [hq1, hq2]
  norm_num

/-- Control 2(b) (Remark 3.1, `l = 3`, `q = 1/2`, `γ = 9/16`): all three Matsui Eq. (1.6)
LHS values equal `7/16`, `63/256`, `385/1024 > 0`, while `⟨0, 2 | M | 1, 1⟩ = -5/48 < 0`. -/
theorem control_ce_l3_half :
    let c : Fin 3 → ℝ := fun r => ((9 : ℝ) / 16) ^ r.val
    matsuiConj1Ineqs 3 (1 / 2) c ∧
    (∑ k ∈ Finset.range 2, (1 / 2 : ℝ) ^ (0 * k) * qBinom (1 / 2) 1 k *
      (if h : 0 + k < 3 then bTilde c ⟨0 + k, h⟩ else 0) * (-1 : ℝ) ^ 0 = 7 / 16) ∧
    (∑ k ∈ Finset.range 2, (1 / 2 : ℝ) ^ (0 * k) * qBinom (1 / 2) 1 k *
      (if h : 1 + k < 3 then bTilde c ⟨1 + k, h⟩ else 0) * (-1 : ℝ) ^ 1 = 63 / 256) ∧
    (∑ k ∈ Finset.range 3, (1 / 2 : ℝ) ^ (1 * k) * qBinom (1 / 2) 2 k *
      (if h : 0 + k < 3 then bTilde c ⟨0 + k, h⟩ else 0) * (-1 : ℝ) ^ 0 = 385 / 1024) ∧
    combM 3 (1 / 2) c (⟨0, by omega⟩, ⟨2, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩) = -5 / 48 ∧
    ¬ IsMarkovGen (combM 3 (1 / 2) c) := by
  intro c
  have hthm := theorem1b_disproof_conj1 3 (by omega) (1 / 2) (9 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hthm.1, ?_, ?_, ?_, ?_, hthm.2.2⟩
  · have h := matsui_eq35_geom_eval 3 (1 / 2) (9 / 16) (by norm_num) 1 (by omega)
      ⟨0, by omega⟩ (by dsimp; omega)
    dsimp only at h
    rw [h, Finset.prod_range_one]
    norm_num
  · have h := matsui_eq35_geom_eval 3 (1 / 2) (9 / 16) (by norm_num) 1 (by omega)
      ⟨1, by omega⟩ (by dsimp; omega)
    dsimp only at h
    rw [h, Finset.prod_range_one]
    norm_num
  · have h := matsui_eq35_geom_eval 3 (1 / 2) (9 / 16) (by norm_num) 2 (by omega)
      ⟨0, by omega⟩ (by dsimp; omega)
    dsimp only at h
    rw [h, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  · have hbd := theorem1a_exact_boundary 3 (by omega) (1 / 2) (by norm_num) c 1 (by omega)
      ⟨0, by omega⟩ (by dsimp; omega)
    dsimp only at hbd
    rw [hbd]
    have hL : L_si 3 1 0 c (1 / 2) = 1 - ((1 : ℝ) / 2) ^ (-(3 : ℤ)) * (9 / 16) := by
      unfold L_si
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      rw [dite_eq_left (by omega : 0 + 0 < 3), dite_eq_left (by omega : 0 + 1 < 3),
        qBinom_zero_right (by norm_num : (0 : ℝ) < 1 / 2),
        qBinom_self (by norm_num : (0 : ℝ) < 1 / 2)]
      simp only [c, pow_zero, pow_one, mul_zero, mul_one, Nat.cast_zero, neg_zero, zpow_zero]
      ring
    rw [hL, qBinom_one_right (by norm_num : (0 : ℝ) < 1 / 2) (by omega : 1 ≤ 3 - 1),
      qBinom_one_right (by norm_num : (0 : ℝ) < 1 / 2) (by omega : 1 ≤ 3)]
    have hq2 : qIntNat (1 / 2 : ℝ) 2 = 5 / 2 := by
      unfold qIntNat; rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    have hq3 : qIntNat (1 / 2 : ℝ) 3 = 21 / 4 := by
      unfold qIntNat
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [hq2, hq3]
    norm_num

/-! ### Control 3: Remark 5.3 explicit `l = 3` simplicial cone -/

/-- Control 3 (Remark 5.3): Explicit extreme rays `c^{(1)}, c^{(2)}, c^{(3)}` for the four-state
ASEP (`l = 3`) and explicit lower-facet redundancy identity `L_{1,0} = L_{top,0} + q⁻¹ L_{top,1}`. -/
theorem control_l3_simplicial_cone (q : ℝ) (hq : 0 < q) (c : Fin 3 → ℝ) :
    extremeRay 3 q ⟨0, by omega⟩ = ![(1 : ℝ), 0, 0] ∧
    extremeRay 3 q ⟨1, by omega⟩ = ![q ^ (-2 : ℤ) * qIntNat q 2, 1, 0] ∧
    extremeRay 3 q ⟨2, by omega⟩ = ![q ^ (-6 : ℤ), q ^ (-3 : ℤ), 1] ∧
    L_si 3 1 0 c q = L_top 3 ⟨0, by omega⟩ c q + q⁻¹ * L_top 3 ⟨1, by omega⟩ c q := by
  have hqne : q ≠ 0 := ne_of_gt hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [extremeRay, qBinom_zero_right hq]
  · ext i; fin_cases i
    · simp [extremeRay, qBinom_one_right hq (by omega : 1 ≤ 2)]
    · simp [extremeRay, qBinom_zero_right hq]
    · simp [extremeRay]
  · ext i; fin_cases i
    · simp [extremeRay, qBinom_self hq]
    · simp [extremeRay, qBinom_self hq]
    · simp [extremeRay, qBinom_zero_right hq]
  · -- Expand L_si 3 1 0, L_top 3 0 (= L_si 3 2 0), and L_top 3 1 (= L_si 3 1 1)
    have hL10 : L_si 3 1 0 c q = c 0 - q ^ (-3 : ℤ) * c 1 := by
      unfold L_si
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      rw [dite_eq_left (by omega : 0 + 0 < 3), dite_eq_left (by omega : 0 + 1 < 3),
        qBinom_zero_right hq, qBinom_self hq]
      simp only [pow_zero, pow_one, mul_zero, mul_one, Nat.cast_zero, neg_zero, zpow_zero]
      change 1 * c 0 + -1 * q ^ (-3 : ℤ) * c 1 = c 0 - q ^ (-3 : ℤ) * c 1
      ring
    have hLtop0 : L_top 3 ⟨0, by omega⟩ c q =
        c 0 - q ^ (-2 : ℤ) * qIntNat q 2 * c 1 + q ^ (-4 : ℤ) * c 2 := by
      unfold L_top L_si
      have hs : (3 : ℕ) - 1 - 0 = 2 := rfl
      rw [hs, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      rw [dite_eq_left (by omega : 0 + 0 < 3), dite_eq_left (by omega : 0 + 1 < 3),
        dite_eq_left (by omega : 0 + 2 < 3), qBinom_zero_right hq,
        qBinom_one_right hq (by omega : 1 ≤ 2), qBinom_self hq]
      simp only [pow_zero, pow_one, mul_zero, mul_one, Nat.cast_zero, neg_zero, zpow_zero]
      have hsq : (-1 : ℝ) ^ 2 = 1 := by norm_num
      rw [hsq]
      change 1 * c 0 + -1 * q ^ (-2 : ℤ) * qIntNat q 2 * c 1 + 1 * q ^ (-4 : ℤ) * c 2 =
        c 0 - q ^ (-2 : ℤ) * qIntNat q 2 * c 1 + q ^ (-4 : ℤ) * c 2
      ring
    have hLtop1 : L_top 3 ⟨1, by omega⟩ c q = c 1 - q ^ (-3 : ℤ) * c 2 := by
      unfold L_top L_si
      have hs : (3 : ℕ) - 1 - 1 = 1 := rfl
      rw [hs, Finset.sum_range_succ, Finset.sum_range_one]
      rw [dite_eq_left (by omega : 1 + 0 < 3), dite_eq_left (by omega : 1 + 1 < 3),
        qBinom_zero_right hq, qBinom_self hq]
      simp only [pow_zero, pow_one, mul_zero, mul_one, Nat.cast_zero, neg_zero, zpow_zero]
      change 1 * c 1 + -1 * q ^ (-3 : ℤ) * c 2 = c 1 - q ^ (-3 : ℤ) * c 2
      ring
    have hq2 : qIntNat q 2 = q⁻¹ + q := by
      unfold qIntNat
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp
    have hp1 : q ^ (-2 : ℤ) * q⁻¹ = q ^ (-3 : ℤ) := by
      rw [← zpow_neg_one, ← zpow_add₀ hqne]; norm_num
    have hp2 : q ^ (-2 : ℤ) * q = q⁻¹ := by
      rw [show q ^ (-2 : ℤ) = (q ^ 2)⁻¹ by rw [zpow_neg, zpow_ofNat]]
      field_simp
    have hp3 : q⁻¹ * q ^ (-3 : ℤ) = q ^ (-4 : ℤ) := by
      rw [← zpow_neg_one, ← zpow_add₀ hqne]; norm_num
    rw [hL10, hLtop0, hLtop1, hq2]
    calc
      c 0 - q ^ (-3 : ℤ) * c 1
          = c 0 - (q ^ (-2 : ℤ) * q⁻¹ + q ^ (-2 : ℤ) * q) * c 1 + q ^ (-4 : ℤ) * c 2 +
              q⁻¹ * c 1 - (q⁻¹ * q ^ (-3 : ℤ)) * c 2 := by rw [hp1, hp2, hp3]; ring
      _ = c 0 - q ^ (-2 : ℤ) * (q⁻¹ + q) * c 1 + q ^ (-4 : ℤ) * c 2 +
            q⁻¹ * (c 1 - q ^ (-3 : ℤ) * c 2) := by ring

/-! ### Control 4: Conjecture 2 TASEP controllability witnesses (`l = 2, 3`) -/

/-- Control 4 (Conjecture 2 TASEP witnesses):
1. At `l = 2`, `a = (1/3, 1/2)` gives `tasepLimitM 2 a (1, 1) (0, 2) = -1/6 < 0`.
2. At `l = 3`, normalized `a = (1, 1/3, 1/2)` gives `tasepLimitM 3 a (2, 1) (0, 3) = -1/6 < 0`.
3. At `l = 3`, strictly decreasing `a = (1, 1/2, 1/4)` satisfies `IsStrictLeftTASEP`. -/
theorem control_tasep_witnesses :
    let a2 : Fin 2 → ℝ := ![(1 : ℝ) / 3, 1 / 2]
    let a3bad : Fin 3 → ℝ := ![(1 : ℝ), 1 / 3, 1 / 2]
    let a3good : Fin 3 → ℝ := ![(1 : ℝ), 1 / 2, 1 / 4]
    tasepLimitM 2 a2 (⟨1, by omega⟩, ⟨1, by omega⟩) (⟨0, by omega⟩, ⟨2, by omega⟩) = -1 / 6 ∧
    ¬ IsMarkovGen (tasepLimitM 2 a2) ∧
    tasepLimitM 3 a3bad (⟨2, by omega⟩, ⟨1, by omega⟩) (⟨0, by omega⟩, ⟨3, by omega⟩) = -1 / 6 ∧
    ¬ IsMarkovGen (tasepLimitM 3 a3bad) ∧
    IsStrictLeftTASEP (tasepLimitM 3 a3good) := by
  intro a2 a3bad a3good
  have hv2 : tasepLimitM 2 a2 (⟨1, by omega⟩, ⟨1, by omega⟩) (⟨0, by omega⟩, ⟨2, by omega⟩) = -1 / 6 := by
    unfold tasepLimitM localCap
    simp only [Matrix.of_apply]
    have hne : ((⟨1, by omega⟩, ⟨1, by omega⟩) : TwoSite 2) ≠ (⟨0, by omega⟩, ⟨2, by omega⟩) := by
      intro h; have := congrArg (fun p : TwoSite 2 => p.1.val) h; dsimp at this; omega
    rw [ite_eq_left trivial, ite_eq_right hne, ite_eq_left (by omega), ite_eq_left (by omega),
      dite_eq_left (by omega), dite_eq_left (by omega)]
    norm_num [a2]
  have hv3 : tasepLimitM 3 a3bad (⟨2, by omega⟩, ⟨1, by omega⟩) (⟨0, by omega⟩, ⟨3, by omega⟩) = -1 / 6 := by
    unfold tasepLimitM localCap
    simp only [Matrix.of_apply]
    have hne : ((⟨2, by omega⟩, ⟨1, by omega⟩) : TwoSite 3) ≠ (⟨0, by omega⟩, ⟨3, by omega⟩) := by
      intro h; have := congrArg (fun p : TwoSite 3 => p.1.val) h; dsimp at this; omega
    rw [ite_eq_left trivial, ite_eq_right hne, ite_eq_left (by omega), ite_eq_left (by omega),
      dite_eq_left (by omega), dite_eq_left (by omega)]
    norm_num [a3bad]
  refine ⟨hv2, ?_, hv3, ?_, ?_⟩
  · intro hM
    have hne : ((⟨1, by omega⟩, ⟨1, by omega⟩) : TwoSite 2) ≠ (⟨0, by omega⟩, ⟨2, by omega⟩) := by
      intro h; have := congrArg (fun p : TwoSite 2 => p.1.val) h; dsimp at this; omega
    have := hM.2.1 _ _ hne
    linarith
  · intro hM
    have hne : ((⟨2, by omega⟩, ⟨1, by omega⟩) : TwoSite 3) ≠ (⟨0, by omega⟩, ⟨3, by omega⟩) := by
      intro h; have := congrArg (fun p : TwoSite 3 => p.1.val) h; dsimp at this; omega
    have := hM.2.1 _ _ hne
    linarith
  · rw [(theorem4b_tasep_monotone_simplex 3 (by omega) a3good).2]
    refine ⟨?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [a3good]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [a3good] <;> norm_num

/-! ### Headline Combined Resolution Theorem -/

/-- Complete machine-checked resolution of Conjectures 1 and 2 of Chihiro Matsui,
*Multi-state asymmetric simple exclusion processes*, J. Stat. Phys. 158(1) (2015), 158-191:
1. Refutation of Conjecture 1 for every `l ≥ 2` and every `0 < q < 1` (Theorem 1).
2. Exact Braid-Fusion Identity for every `l ≥ 1`, `1 ≤ m ≤ l`, and `q > 0` (Theorem 2).
3. Exact simplicial positivity cone characterization for every `l ≥ 1` and `q > 0`, with
   `l` irredundant top-row facets and `m²`-crossing Hecke braid extreme rays (Theorem 3).
4. Exact `q → 0⁺` TASEP limit theorem (`O(q²)` convergence, sharp monotone simplex
   `a₁ > ... > a_l > 0`, refutation of Conjecture 2 controllability for `l ≥ 3`, and
   mirror `q → +∞` rightward-hopping TASEP limit) (Theorem 4 & Corollary 6.2). -/
theorem matsui_conjectures_1_and_2_resolution :
    (∀ (l : ℕ) (hl : 2 ≤ l), ∀ (q γ : ℝ), 0 < q → q < 1 → q ^ l < γ → γ < 1 →
      let c : Fin l → ℝ := fun r => γ ^ r.val
      matsuiConj1Ineqs l q c ∧
      combM l q c (⟨0, by omega⟩, ⟨2, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩) < 0 ∧
      ¬ IsMarkovGen (combM l q c)) ∧
    (∀ (l m : ℕ), 1 ≤ l → 1 ≤ m → m ≤ l → ∀ (q : ℝ), 0 < q →
      fusedBraid l m q =
        ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ k * q ^ (-((m * (m - k) : ℕ) : ℤ)) * qBinom q m k) • fusedE l k q) ∧
    (∀ (l : ℕ), 1 ≤ l → ∀ (q : ℝ), 0 < q → ∀ (c : Fin l → ℝ),
      let qt := min q q⁻¹
      (IsMarkovGen (combM l q c) ↔ ∀ i : Fin l, 0 ≤ L_top l i c qt) ∧
      (IsStrictlyPosGen (combM l q c) ↔ ∀ i : Fin l, 0 < L_top l i c qt) ∧
      (c = ∑ m : Fin l, L_top l m c qt • extremeRay l qt m)) ∧
    (∀ (l : ℕ), 1 ≤ l → ∀ (a : Fin l → ℝ) (row col : TwoSite l),
      (fun q : ℝ => combM l q (fun r => q ^ ((r.val + 1) * l) * a r) row col -
        tasepLimitM l a row col) =O[nhdsWithin 0 (Set.Ioi 0)] (fun q : ℝ => q ^ 2)) ∧
    (∀ (l : ℕ), 1 ≤ l → ∀ (a : Fin l → ℝ),
      (IsMarkovGen (tasepLimitM l a) ↔
        (∀ i : Fin l, 0 ≤ a i) ∧ ∀ i j : Fin l, i ≤ j → a j ≤ a i) ∧
      (IsStrictLeftTASEP (tasepLimitM l a) ↔
        (∀ i : Fin l, 0 < a i) ∧ ∀ i j : Fin l, i < j → a j < a i)) ∧
    (∀ (l : ℕ) (hl : 3 ≤ l),
      ∃ a : Fin l → ℝ, a ⟨0, by omega⟩ = 1 ∧ (∀ i : Fin l, 0 < i.val → 0 < a i ∧ a i < 1) ∧
        ¬ IsMarkovGen (tasepLimitM l a)) ∧
    (∀ (l : ℕ), 1 ≤ l → ∀ (a : Fin l → ℝ) (row col : TwoSite l),
      Filter.Tendsto
        (fun q : ℝ => combM l q (fun r => q ^ (-(((r.val + 1) * l : ℕ) : ℤ)) * a r) row col)
        Filter.atTop (nhds (tasepLimitM l a (row.2, row.1) (col.2, col.1)))) :=
  ⟨fun l hl q γ hq0 hq1 hγ0 hγ1 => theorem1b_disproof_conj1 l hl q γ hq0 hq1 hγ0 hγ1,
   fun l m hl hm1 hml q hq => theorem2_braid_fusion_identity l m hl hm1 hml q hq,
   fun l hl q hq c => theorem3_simplicial_positivity_cone l hl q hq c,
   fun l hl a row col => theorem4a_tasep_convergence l hl a row col,
   fun l hl a => theorem4b_tasep_monotone_simplex l hl a,
   fun l hl => theorem4b_disproof_conj2_controllability l hl,
   fun l hl a row col => cor6_2_mirror_tasep l hl a row col⟩

end MatsuiMultistateASEP
