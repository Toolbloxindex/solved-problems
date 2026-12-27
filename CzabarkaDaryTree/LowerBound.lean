module

public import CzabarkaDaryTree.UpperBound
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Complete Ternary Closed Form, Asymptotics, and Strictly `d`-ary Lower Bounds

This module defines:
- Complete ternary trees `completeTernary h` (`T_h^(3)`), proves Theorem 1(b) Eq. (2)
  (`completeTernary_copyCount_exact`), Theorem 1(b) Eq. (3) (`completeTernary_density_asymp`),
  and convergence `gamma(E_6^3, T_h^(3)) -> 15/121` (`completeTernary_density_tendsto`).
- Strictly `d`-ary augmentations `augTree d hd h` for every `d >= 3`, proves the uniform
  inductive lower bound `gamma(E_6^3, augTree d hd h) >= 15/121 - 1440 / 3^h`
  (`augTree_density_lower`) and leaf-count divergence.
- Complete binary trees `completeBinary h` (used for sharpness at `d = 2`).
-/

@[expose] public section

namespace CzabarkaDaryTree

open TopoTree

/-! ### Complete binary and ternary trees -/

/-- Complete binary tree of height `h` (`2^h` leaves). -/
def completeBinary : ℕ → TopoTree
  | 0 => .leaf
  | h + 1 => .node 2 (by omega) (fun _ => completeBinary h)

theorem completeBinary_leafCount : (h : ℕ) → (completeBinary h).leafCount = 2 ^ h
  | 0 => rfl
  | h + 1 => by
    simp [completeBinary, leafCount, completeBinary_leafCount h, pow_succ]
    omega

theorem completeBinary_isStrictlyDAry : (h : ℕ) → (completeBinary h).IsStrictlyDAry 2
  | 0 => trivial
  | h + 1 => ⟨rfl, fun _ => completeBinary_isStrictlyDAry h⟩

/-- Complete ternary tree `T_h^(3)` of height `h` (`3^h` leaves). -/
def completeTernary (h : ℕ) : TopoTree :=
  Nat.rec .leaf (fun _ t => .node 3 TopoTree.two_le_three (fun _ => t)) h

theorem completeTernary_leafCount : (h : ℕ) → (completeTernary h).leafCount = 3 ^ h
  | 0 => rfl
  | h + 1 => by
    change ∑ _ : Fin 3, (completeTernary h).leafCount = 3 ^ (h + 1)
    simp [completeTernary_leafCount h, pow_succ]
    omega

theorem completeTernary_isStrictlyDAry : (h : ℕ) → (completeTernary h).IsStrictlyDAry 3
  | 0 => trivial
  | h + 1 => ⟨rfl, fun _ => completeTernary_isStrictlyDAry h⟩

theorem completeTernary_copyCount_rec (h : ℕ) :
    copyCount .E63 (completeTernary (h + 1)) =
      3 * copyCount .E63 (completeTernary h) + (Nat.choose (3 ^ h) 2) ^ 3 := by
  change copyCount .E63 (.node 3 (by omega) (fun _ => completeTernary h)) = _
  rw [copyCount_E63_node]
  have h1 : ∑ _i : Fin 3, copyCount .E63 (completeTernary h) =
      3 * copyCount .E63 (completeTernary h) := by simp
  have hp3 : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hcard
      exact Finset.eq_univ_of_card s (by simpa using hcard)
    · rintro rfl
      simp
  rw [h1, hp3, Finset.sum_singleton]
  simp [completeTernary_leafCount h]

private theorem choose_two_real (k : ℕ) :
    (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  cases k with
  | zero => simp
  | succ m =>
    have hnat : 2 * (m + 1).choose 2 = (m + 1) * m := by
      have h := Nat.descFactorial_eq_factorial_mul_choose (m + 1) 2
      simpa [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, mul_comm] using h.symm
    have hreal : (2 : ℝ) * ((m + 1).choose 2 : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
      exact_mod_cast hnat
    have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
    rw [hsub]
    linarith

/-- **Theorem 1(b), Equation (2)**: exact closed-form copy count of `E_6^3` in the
complete ternary tree `T_h^(3)` of height `h` (`n = 3^h` leaves). -/
theorem completeTernary_copyCount_exact (h : ℕ) :
    let n : ℝ := (3 : ℝ) ^ h
    (copyCount .E63 (completeTernary h) : ℝ) =
      (n ^ 6 - n) / 5808 - (n ^ 5 - n) / 640 + (n ^ 4 - n) / 208 - (n ^ 3 - n) / 192 := by
  induction h with
  | zero =>
    change (copyCount .E63 .leaf : ℝ) = _
    rw [copyCount_E63_leaf]
    norm_num
  | succ h ih =>
    dsimp only at ih ⊢
    rw [completeTernary_copyCount_rec]
    push_cast
    rw [ih, choose_two_real (3 ^ h)]
    push_cast
    set n : ℝ := (3 : ℝ) ^ h
    have hsucc : (3 : ℝ) ^ (h + 1) = 3 * n := by rw [pow_succ]; ring
    rw [hsucc]
    ring

/-- **Theorem 1(b), Equation (3)**: exact `O(3^(-2h))` asymptotic density expansion of
`gamma(E_6^3, T_h^(3))` around `15/121 + (711/968) * 3^(-h)`. -/
theorem completeTernary_density_asymp :
    (fun h : ℕ => density .E63 (completeTernary h) -
      (15 / 121 + (711 / 968) * (3 : ℝ) ^ (-(h : ℤ))))
      =O[Filter.atTop] (fun h : ℕ => (3 : ℝ) ^ (-(2 * (h : ℤ)))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨20000, Filter.eventually_atTop.mpr ⟨3, fun h hh => ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  set n : ℝ := (3 : ℝ) ^ h
  have hn_pos : 0 < n := by positivity
  have hn_ge27 : (27 : ℝ) ≤ n := by
    have hnat : 3 ^ 3 ≤ 3 ^ h := Nat.pow_le_pow_right (by omega) hh
    have hreal : ((3 ^ 3 : ℕ) : ℝ) ≤ ((3 ^ h : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [n] using hreal
  have hleaf6 : 6 ≤ (completeTernary h).leafCount := by
    rw [completeTernary_leafCount]
    have hnat : 3 ^ 3 ≤ 3 ^ h := Nat.pow_le_pow_right (by omega) hh
    omega
  have hz1 : (3 : ℝ) ^ (-(h : ℤ)) = n⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hz2 : (3 : ℝ) ^ (-(2 * (h : ℤ))) = (n ^ 2)⁻¹ := by
    rw [zpow_neg, show (2 * (h : ℤ)) = ((2 * h : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, pow_mul']
  rw [hz1, hz2, abs_of_pos (by positivity : 0 < (n ^ 2)⁻¹)]
  unfold density
  rw [E63_leafCount, completeTernary_copyCount_exact h, choose_six_real hleaf6]
  rw [completeTernary_leafCount]
  push_cast
  set D : ℝ := n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5)
  have hD_lower : n ^ 6 / 32 ≤ D := by
    have h1 : n / 2 ≤ n - 1 := by linarith
    have h2 : n / 2 ≤ n - 2 := by linarith
    have h3 : n / 2 ≤ n - 3 := by linarith
    have h4 : n / 2 ≤ n - 4 := by linarith
    have h5 : n / 2 ≤ n - 5 := by linarith
    have hhalf : 0 ≤ n / 2 := by linarith
    have hn1_nn : 0 ≤ n - 1 := by linarith
    have hn2_nn : 0 ≤ n - 2 := by linarith
    have hn3_nn : 0 ≤ n - 3 := by linarith
    have hn4_nn : 0 ≤ n - 4 := by linarith
    have hprod : n * (n / 2) * (n / 2) * (n / 2) * (n / 2) * (n / 2) ≤ D := by
      dsimp only [D]
      have p1 : n * (n / 2) ≤ n * (n - 1) := mul_le_mul_of_nonneg_left h1 (le_of_lt hn_pos)
      have p2 : n * (n / 2) * (n / 2) ≤ n * (n - 1) * (n - 2) :=
        mul_le_mul p1 h2 hhalf (by positivity)
      have p3 : n * (n / 2) * (n / 2) * (n / 2) ≤ n * (n - 1) * (n - 2) * (n - 3) :=
        mul_le_mul p2 h3 hhalf (by positivity)
      have p4 : n * (n / 2) * (n / 2) * (n / 2) * (n / 2) ≤
          n * (n - 1) * (n - 2) * (n - 3) * (n - 4) :=
        mul_le_mul p3 h4 hhalf (by positivity)
      exact mul_le_mul p4 h5 hhalf (by positivity)
    have hpow : n * (n / 2) * (n / 2) * (n / 2) * (n / 2) * (n / 2) = n ^ 6 / 32 := by ring
    linarith
  have hD_pos : 0 < D := by
    have : 0 < n ^ 6 / 32 := by positivity
    linarith
  have hdiff_eq :
      ((n ^ 6 - n) / 5808 - (n ^ 5 - n) / 640 + (n ^ 4 - n) / 208 - (n ^ 3 - n) / 192) / (D / 720) -
        (15 / 121 + (711 / 968) * n⁻¹) =
      (49605 * n ^ 5 - 481845 * n ^ 4 + 1652235 * n ^ 3 - 2329155 * n ^ 2 + 1109160 * n) /
        (12584 * n * D) := by
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have hn_ne : n ≠ 0 := ne_of_gt hn_pos
    field_simp
    dsimp only [D]
    ring
  rw [hdiff_eq, abs_div, abs_of_pos (by positivity : 0 < 12584 * n * D)]
  have hP_le : |49605 * n ^ 5 - 481845 * n ^ 4 + 1652235 * n ^ 3 - 2329155 * n ^ 2 + 1109160 * n| ≤
      5622000 * n ^ 5 := by
    have hn1 : 1 ≤ n := by linarith
    have h4 : n ^ 4 ≤ n ^ 5 := by
      calc n ^ 4 = n ^ 4 * 1 := (mul_one _).symm
        _ ≤ n ^ 4 * n := mul_le_mul_of_nonneg_left hn1 (by positivity)
        _ = n ^ 5 := by ring
    have h3 : n ^ 3 ≤ n ^ 5 := by
      calc n ^ 3 = n ^ 3 * 1 := (mul_one _).symm
        _ ≤ n ^ 3 * n ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = n ^ 5 := by ring
    have h2 : n ^ 2 ≤ n ^ 5 := by
      calc n ^ 2 = n ^ 2 * 1 := (mul_one _).symm
        _ ≤ n ^ 2 * n ^ 3 := mul_le_mul_of_nonneg_left (by
            have : (1 : ℝ) ^ 3 ≤ n ^ 3 := pow_le_pow_left₀ (by norm_num) hn1 3
            simpa using this) (by positivity)
        _ = n ^ 5 := by ring
    have h1' : n ≤ n ^ 5 := by
      calc n = n * 1 := (mul_one _).symm
        _ ≤ n * n ^ 4 := mul_le_mul_of_nonneg_left (by
            have : (1 : ℝ) ^ 4 ≤ n ^ 4 := pow_le_pow_left₀ (by norm_num) hn1 4
            simpa using this) (by positivity)
        _ = n ^ 5 := by ring
    have htri :
        |49605 * n ^ 5 - 481845 * n ^ 4 + 1652235 * n ^ 3 - 2329155 * n ^ 2 + 1109160 * n| ≤
          |49605 * n ^ 5| + |481845 * n ^ 4| + |1652235 * n ^ 3| + |2329155 * n ^ 2| + |1109160 * n| := by
      have t1 := abs_add_le (49605 * n ^ 5 - 481845 * n ^ 4 + 1652235 * n ^ 3 - 2329155 * n ^ 2) (1109160 * n)
      have t2 := abs_sub (49605 * n ^ 5 - 481845 * n ^ 4 + 1652235 * n ^ 3) (2329155 * n ^ 2)
      have t3 := abs_add_le (49605 * n ^ 5 - 481845 * n ^ 4) (1652235 * n ^ 3)
      have t4 := abs_sub (49605 * n ^ 5) (481845 * n ^ 4)
      linarith
    have a5 : |49605 * n ^ 5| = 49605 * n ^ 5 := abs_of_nonneg (by positivity)
    have a4 : |481845 * n ^ 4| = 481845 * n ^ 4 := abs_of_nonneg (by positivity)
    have a3 : |1652235 * n ^ 3| = 1652235 * n ^ 3 := abs_of_nonneg (by positivity)
    have a2 : |2329155 * n ^ 2| = 2329155 * n ^ 2 := abs_of_nonneg (by positivity)
    have a1 : |1109160 * n| = 1109160 * n := abs_of_nonneg (by positivity)
    rw [a5, a4, a3, a2, a1] at htri
    linarith
  have hdenom : 12584 * n * (n ^ 6 / 32) ≤ 12584 * n * D :=
    mul_le_mul_of_nonneg_left hD_lower (by positivity)
  have hstep1 :
      |49605 * n ^ 5 - 481845 * n ^ 4 + 1652235 * n ^ 3 - 2329155 * n ^ 2 + 1109160 * n| /
        (12584 * n * D) ≤
      (5622000 * n ^ 5) / (12584 * n * (n ^ 6 / 32)) := by
    calc
      _ ≤ (5622000 * n ^ 5) / (12584 * n * D) :=
        div_le_div_of_nonneg_right hP_le (by positivity)
      _ ≤ (5622000 * n ^ 5) / (12584 * n * (n ^ 6 / 32)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom
  have hstep2 : (5622000 * n ^ 5) / (12584 * n * (n ^ 6 / 32)) ≤ 20000 * (n ^ 2)⁻¹ := by
    have heq : (5622000 * n ^ 5) / (12584 * n * (n ^ 6 / 32)) =
        (5622000 * 32 / 12584 : ℝ) * (n ^ 2)⁻¹ := by
      have hn_ne : n ≠ 0 := ne_of_gt hn_pos
      field_simp
    rw [heq]
    have hconst : (5622000 * 32 / 12584 : ℝ) ≤ 20000 := by norm_num
    exact mul_le_mul_of_nonneg_right hconst (by positivity)
  exact le_trans hstep1 hstep2

/-- Convergence `gamma(E_6^3, T_h^(3)) -> 15/121` as `h -> infinity`. -/
theorem completeTernary_density_tendsto :
    Filter.Tendsto (fun h : ℕ => density .E63 (completeTernary h))
      Filter.atTop (nhds (15 / 121)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC⟩ := (Asymptotics.isBigO_iff).mp completeTernary_density_asymp
  rw [Filter.eventually_atTop] at hC
  rcases hC with ⟨H0, hH0⟩
  have hC_nn : 0 ≤ max C 1 := le_trans (by norm_num) (le_max_right C 1)
  obtain ⟨N, hN⟩ := exists_nat_gt ((max C 1 + 1) / ε)
  refine ⟨max H0 (max 1 N), fun h hh => ?_⟩
  rw [Real.dist_eq]
  have hh0 : H0 ≤ h := le_trans (le_max_left _ _) hh
  have hh1 : 1 ≤ h := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hh
  have hhN : N ≤ h := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hh
  have hbound := hH0 h hh0
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbound
  set n : ℝ := (3 : ℝ) ^ h
  have hn_pos : 0 < n := by positivity
  have hz1 : (3 : ℝ) ^ (-(h : ℤ)) = n⁻¹ := by rw [zpow_neg, zpow_natCast]
  have hz2 : (3 : ℝ) ^ (-(2 * (h : ℤ))) = (n ^ 2)⁻¹ := by
    rw [zpow_neg, show (2 * (h : ℤ)) = ((2 * h : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, pow_mul']
  rw [hz1, hz2, abs_of_pos (by positivity : 0 < (n ^ 2)⁻¹)] at hbound
  have hn_ge_h : (h : ℝ) ≤ n := by
    have hnat : h ≤ 3 ^ h := by
      have := Nat.lt_two_pow_self (n := h)
      have h23 : 2 ^ h ≤ 3 ^ h := Nat.pow_le_pow_left (by omega) h
      omega
    change (h : ℝ) ≤ (3 : ℝ) ^ h
    exact_mod_cast hnat
  have hn_ge_1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    linarith
  have hinv2_le : (n ^ 2)⁻¹ ≤ n⁻¹ := by
    rw [inv_le_inv₀ (by positivity) hn_pos]
    nlinarith
  have hCbound : C * (n ^ 2)⁻¹ ≤ max C 1 * n⁻¹ := by
    calc
      C * (n ^ 2)⁻¹ ≤ max C 1 * (n ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
      _ ≤ max C 1 * n⁻¹ :=
        mul_le_mul_of_nonneg_left hinv2_le hC_nn
  have htri : |density .E63 (completeTernary h) - 15 / 121| ≤
      |density .E63 (completeTernary h) - (15 / 121 + (711 / 968) * n⁻¹)| + |(711 / 968) * n⁻¹| := by
    have hEq : density .E63 (completeTernary h) - 15 / 121 =
        (density .E63 (completeTernary h) - (15 / 121 + (711 / 968) * n⁻¹)) + (711 / 968) * n⁻¹ := by
      ring
    rw [hEq]
    exact abs_add_le _ _
  have habs_lin : |(711 / 968) * n⁻¹| ≤ 1 * n⁻¹ := by
    rw [abs_of_pos (by positivity)]
    have : (711 / 968 : ℝ) ≤ 1 := by norm_num
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have htot : |density .E63 (completeTernary h) - 15 / 121| ≤ (max C 1 + 1) * n⁻¹ := by
    linarith
  have hN_lt_n : (max C 1 + 1) / ε < n := by
    have hNh : (N : ℝ) ≤ (h : ℝ) := by exact_mod_cast hhN
    linarith
  have hfinal : (max C 1 + 1) * n⁻¹ < ε := by
    rw [mul_inv_lt_iff₀ hn_pos]
    have := (div_lt_iff₀ hε).mp hN_lt_n
    linarith
  exact lt_of_le_of_lt htot hfinal

/-! ### Strictly `d`-ary augmentations `augTree d hd h` (`d >= 3`) -/

/-- Explicit strictly `d`-ary tree of height `h` (`d >= 3`) whose root has 3 recursive
subtrees and `d - 3` leaf children. -/
def augTree (d : ℕ) (hd : 3 ≤ d) : ℕ → TopoTree
  | 0 => .leaf
  | h + 1 => .node d (by omega) (fun i => if i.val < 3 then augTree d hd h else .leaf)

theorem augTree_isStrictlyDAry (d : ℕ) (hd : 3 ≤ d) :
    (h : ℕ) → (augTree d hd h).IsStrictlyDAry d
  | 0 => trivial
  | h + 1 => by
    refine ⟨rfl, fun i => ?_⟩
    dsimp only
    split_ifs
    · exact augTree_isStrictlyDAry d hd h
    · trivial

private theorem card_filter_lt_three {d : ℕ} (hd : 3 ≤ d) :
    ((Finset.univ : Finset (Fin d)).filter (fun i : Fin d => i.val < 3)).card = 3 := by
  have hbij : ((Finset.univ : Finset (Fin d)).filter (fun i : Fin d => i.val < 3)).card =
      (Finset.univ : Finset (Fin 3)).card := by
    refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin 3))
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ hEq => Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) hEq))
      (fun j _ => ⟨⟨j.val, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
  simpa using hbij

theorem augTree_leafCount_rec (d : ℕ) (hd : 3 ≤ d) (h : ℕ) :
    (augTree d hd (h + 1)).leafCount = 3 * (augTree d hd h).leafCount + (d - 3) := by
  change ∑ i : Fin d, (if i.val < 3 then augTree d hd h else .leaf).leafCount = _
  let T3 : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => i.val < 3)
  have hT3 : T3.card = 3 := card_filter_lt_three hd
  have hsplit :
      ∑ i : Fin d, (if i.val < 3 then augTree d hd h else .leaf).leafCount =
        ∑ i ∈ T3, (augTree d hd h).leafCount +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.val < 3), (TopoTree.leaf).leafCount := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => i.val < 3)]
    congr 1
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      have hlt : i.val < 3 := (Finset.mem_filter.mp hi).2
      simp [hlt]
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      have hlt : ¬ i.val < 3 := (Finset.mem_filter.mp hi).2
      simp [hlt]
  rw [hsplit]
  have hcard_compl : (Finset.univ.filter (fun i : Fin d => ¬ i.val < 3)).card = d - 3 := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (p := fun i : Fin d => i.val < 3)
    have hcard_univ : (Finset.univ : Finset (Fin d)).card = d := Finset.card_fin d
    change T3.card + (Finset.univ.filter (fun i : Fin d => ¬ i.val < 3)).card =
      (Finset.univ : Finset (Fin d)).card at hadd
    omega
  simp only [Finset.sum_const, smul_eq_mul, leafCount, mul_one, hT3, hcard_compl]

theorem augTree_leafCount_ge (d : ℕ) (hd : 3 ≤ d) :
    (h : ℕ) → 3 ^ h ≤ (augTree d hd h).leafCount
  | 0 => by simp [augTree, leafCount]
  | h + 1 => by
    rw [augTree_leafCount_rec, pow_succ']
    have := augTree_leafCount_ge d hd h
    omega

theorem augTree_leafCount_real (d : ℕ) (hd : 3 ≤ d) (h : ℕ) :
    ((augTree d hd h).leafCount : ℝ) =
      ((d - 1 : ℝ) / 2) * (3 : ℝ) ^ h - ((d - 3 : ℝ) / 2) := by
  induction h with
  | zero =>
    change (TopoTree.leaf.leafCount : ℝ) = _
    simp only [leafCount, Nat.cast_one, pow_zero, mul_one]
    ring
  | succ h ih =>
    rw [augTree_leafCount_rec]
    have hd3 : ((d - 3 : ℕ) : ℝ) = (d : ℝ) - 3 := Nat.cast_sub hd
    push_cast
    rw [ih, hd3, pow_succ]
    ring

theorem augTree_copyCount_rec (d : ℕ) (hd : 3 ≤ d) (h : ℕ) :
    copyCount .E63 (augTree d hd (h + 1)) =
      3 * copyCount .E63 (augTree d hd h) + (Nat.choose (augTree d hd h).leafCount 2) ^ 3 := by
  let ch : Fin d → TopoTree := fun i => if i.val < 3 then augTree d hd h else .leaf
  change copyCount .E63 (.node d (by omega) ch) = _
  rw [copyCount_E63_node]
  let T3 : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => i.val < 3)
  have hT3_card : T3.card = 3 := card_filter_lt_three hd
  have hT3_mem : T3 ∈ (Finset.univ : Finset (Fin d)).powersetCard 3 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT3_card⟩
  have hpart1 : ∑ i : Fin d, copyCount .E63 (ch i) = 3 * copyCount .E63 (augTree d hd h) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => i.val < 3)]
    have hA : ∑ i ∈ T3, copyCount .E63 (ch i) = 3 * copyCount .E63 (augTree d hd h) := by
      calc
        ∑ i ∈ T3, copyCount .E63 (ch i)
            = ∑ _i ∈ T3, copyCount .E63 (augTree d hd h) :=
              Finset.sum_congr rfl (fun i hi => by
                have hlt : i.val < 3 := (Finset.mem_filter.mp hi).2
                simp [ch, hlt])
        _ = 3 * copyCount .E63 (augTree d hd h) := by simp [hT3_card]
    have hB : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.val < 3), copyCount .E63 (ch i) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hlt : ¬ i.val < 3 := (Finset.mem_filter.mp hi).2
      simp [ch, hlt, copyCount_E63_leaf]
    change ∑ i ∈ T3, copyCount .E63 (ch i) + _ = _
    rw [hA, hB, add_zero]
  have hpart2 :
      ∑ s ∈ (Finset.univ : Finset (Fin d)).powersetCard 3,
        ∏ i ∈ s, Nat.choose (ch i).leafCount 2 =
      (Nat.choose (augTree d hd h).leafCount 2) ^ 3 := by
    rw [Finset.sum_eq_single T3]
    · calc
        ∏ i ∈ T3, Nat.choose (ch i).leafCount 2
            = ∏ _i ∈ T3, Nat.choose (augTree d hd h).leafCount 2 :=
              Finset.prod_congr rfl (fun i hi => by
                have hlt : i.val < 3 := (Finset.mem_filter.mp hi).2
                simp [ch, hlt])
        _ = (Nat.choose (augTree d hd h).leafCount 2) ^ 3 := by simp [hT3_card]
    · intro s hs hne
      have hs_card : s.card = 3 := (Finset.mem_powersetCard.mp hs).2
      have hnot_sub : ¬ s ⊆ T3 := by
        intro hsub
        exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
      obtain ⟨i, his, hiT3⟩ := Finset.not_subset.mp hnot_sub
      have hlt : ¬ i.val < 3 := by
        intro hlt
        exact hiT3 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
      refine Finset.prod_eq_zero his ?_
      simp [ch, hlt, leafCount]
    · intro hnot
      exact (hnot hT3_mem).elim
  rw [hpart1, hpart2]

theorem augTree_copyCount_lower (d : ℕ) (hd : 3 ≤ d) (h : ℕ) :
    let α : ℝ := ((d : ℝ) - 1) / 2
    (α ^ 6 * (3 : ℝ) ^ (6 * h)) / 5808 - 2 * α ^ 6 * (3 : ℝ) ^ (5 * h) ≤
      (copyCount .E63 (augTree d hd h) : ℝ) := by
  dsimp only
  set α : ℝ := ((d : ℝ) - 1) / 2
  have hα : 1 ≤ α := by
    have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [α]
    linarith
  have hbase : ∀ h0 : ℕ, h0 ≤ 1 →
      (α ^ 6 * (3 : ℝ) ^ (6 * h0)) / 5808 - 2 * α ^ 6 * (3 : ℝ) ^ (5 * h0) ≤
        (copyCount .E63 (augTree d hd h0) : ℝ) := by
    intro h0 hh0
    have hnn : (0 : ℝ) ≤ (copyCount .E63 (augTree d hd h0) : ℝ) := Nat.cast_nonneg _
    have hα6 : 0 < α ^ 6 := by positivity
    cases h0 with
    | zero =>
      norm_num
      nlinarith
    | succ k =>
      have hk0 : k = 0 := by omega
      subst hk0
      norm_num
      nlinarith
  induction h with
  | zero => exact hbase 0 (by omega)
  | succ h ih =>
    by_cases hh0 : h = 0
    · subst hh0
      exact hbase 1 (by omega)
    · have hh1 : 1 ≤ h := by omega
      rw [augTree_copyCount_rec]
      push_cast
      rw [choose_two_real]
      have hN : ((augTree d hd h).leafCount : ℝ) = α * (3 : ℝ) ^ h - (α - 1) := by
        rw [augTree_leafCount_real d hd h]
        dsimp only [α]
        ring
      rw [hN]
      set t : ℝ := (3 : ℝ) ^ h
      have ht3 : 3 ≤ t := by
        have hnat : 3 ^ 1 ≤ 3 ^ h := Nat.pow_le_pow_right (by omega) hh1
        have hreal : ((3 ^ 1 : ℕ) : ℝ) ≤ ((3 ^ h : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [t] using hreal
      set A : ℝ := α ^ 2 * t ^ 2
      set B : ℝ := (2 * α - 1) * α * t
      have hB_nn : 0 ≤ B := by
        have : 0 < 2 * α - 1 := by linarith
        positivity
      have hAB : B ≤ A := by
        have hdiff : A - B = α * t * (α * t - (2 * α - 1)) := by dsimp only [A, B]; ring
        have hinner : 0 ≤ α * t - (2 * α - 1) := by nlinarith
        have : 0 ≤ A - B := by rw [hdiff]; positivity
        linarith
      have hprod_ge : A - B ≤ (α * t - (α - 1)) * (α * t - (α - 1) - 1) := by
        have hdiff : (α * t - (α - 1)) * (α * t - (α - 1) - 1) - (A - B) = α * (α - 1) := by
          dsimp only [A, B]; ring
        have : 0 ≤ α * (α - 1) := by nlinarith
        linarith
      have hcube_mono : ((A - B) / 2) ^ 3 ≤ ((α * t - (α - 1)) * (α * t - (α - 1) - 1) / 2) ^ 3 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 3
      have hcube_exp : (A ^ 3 - 3 * A ^ 2 * B) / 8 ≤ ((A - B) / 2) ^ 3 := by
        have hdiff : ((A - B) / 2) ^ 3 - (A ^ 3 - 3 * A ^ 2 * B) / 8 = B ^ 2 * (3 * A - B) / 8 := by
          ring
        have : 0 ≤ 3 * A - B := by linarith
        have : 0 ≤ B ^ 2 * (3 * A - B) / 8 := by positivity
        linarith
      have hterm_ge : α ^ 6 * t ^ 6 / 8 - (3 / 4) * α ^ 6 * t ^ 5 ≤ (A ^ 3 - 3 * A ^ 2 * B) / 8 := by
        have hdiff : (A ^ 3 - 3 * A ^ 2 * B) / 8 - (α ^ 6 * t ^ 6 / 8 - (3 / 4) * α ^ 6 * t ^ 5) =
            (3 / 8) * α ^ 5 * t ^ 5 := by
          dsimp only [A, B]; ring
        have : 0 ≤ (3 / 8) * α ^ 5 * t ^ 5 := by positivity
        linarith
      have hterm : α ^ 6 * t ^ 6 / 8 - (3 / 4) * α ^ 6 * t ^ 5 ≤
          ((α * t - (α - 1)) * (α * t - (α - 1) - 1) / 2) ^ 3 :=
        le_trans hterm_ge (le_trans hcube_exp hcube_mono)
      have hpow6 : (3 : ℝ) ^ (6 * (h + 1)) = 729 * t ^ 6 := by
        rw [show 6 * (h + 1) = 6 * h + 6 by omega, pow_add, pow_mul']
        norm_num [t]
        ring
      have hpow5 : (3 : ℝ) ^ (5 * (h + 1)) = 243 * t ^ 5 := by
        rw [show 5 * (h + 1) = 5 * h + 5 by omega, pow_add, pow_mul']
        norm_num [t]
        ring
      have hpow6' : (3 : ℝ) ^ (6 * h) = t ^ 6 := by rw [pow_mul']
      have hpow5' : (3 : ℝ) ^ (5 * h) = t ^ 5 := by rw [pow_mul']
      rw [hpow6, hpow5]
      rw [hpow6', hpow5'] at ih
      have hα6t5 : 0 ≤ α ^ 6 * t ^ 5 := by positivity
      linarith

/-- Uniform strictly `d`-ary density lower bound for every `d >= 3` and `h >= 2`:
`gamma(E_6^3, augTree d hd h) >= 15/121 - 1440 / 3^h`. -/
theorem augTree_density_lower (d : ℕ) (hd : 3 ≤ d) {h : ℕ} (hh : 2 ≤ h) :
    15 / 121 - 1440 / (3 : ℝ) ^ h ≤ density .E63 (augTree d hd h) := by
  set α : ℝ := ((d : ℝ) - 1) / 2
  have hα : 1 ≤ α := by
    have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [α]; linarith
  set t : ℝ := (3 : ℝ) ^ h
  have ht_pos : 0 < t := by positivity
  have hN_ge6 : 6 ≤ (augTree d hd h).leafCount := by
    have hge := augTree_leafCount_ge d hd h
    have h3 : 3 ^ 2 ≤ 3 ^ h := Nat.pow_le_pow_right (by omega) hh
    omega
  have hN_le : ((augTree d hd h).leafCount : ℝ) ≤ α * t := by
    rw [augTree_leafCount_real d hd h]
    have : 0 ≤ ((d : ℝ) - 3) / 2 := by
      have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    dsimp only [α, t]
    linarith
  have hch_pos : (0 : ℝ) < (Nat.choose (augTree d hd h).leafCount 6 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hN_ge6)
  have hch_le : (Nat.choose (augTree d hd h).leafCount 6 : ℝ) ≤ (α ^ 6 * t ^ 6) / 720 := by
    have hdesc : 720 * (augTree d hd h).leafCount.choose 6 ≤ (augTree d hd h).leafCount ^ 6 := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose (augTree d hd h).leafCount 6
      have h2 := Nat.descFactorial_le_pow (augTree d hd h).leafCount 6
      have hfac : Nat.factorial 6 = 720 := by decide
      rw [hfac] at h1
      omega
    have hdesc_r : (720 : ℝ) * ((augTree d hd h).leafCount.choose 6 : ℝ) ≤
        ((augTree d hd h).leafCount : ℝ) ^ 6 := by exact_mod_cast hdesc
    have hpow_le : ((augTree d hd h).leafCount : ℝ) ^ 6 ≤ (α * t) ^ 6 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le 6
    have heq : (α * t) ^ 6 = α ^ 6 * t ^ 6 := by ring
    linarith
  set L : ℝ := (α ^ 6 * (3 : ℝ) ^ (6 * h)) / 5808 - 2 * α ^ 6 * (3 : ℝ) ^ (5 * h)
  set U : ℝ := (α ^ 6 * t ^ 6) / 720
  have hU_pos : 0 < U := by positivity
  have hLU : L / U = 15 / 121 - 1440 / t := by
    dsimp only [L, U]
    rw [show (3 : ℝ) ^ (6 * h) = t ^ 6 by rw [pow_mul'],
      show (3 : ℝ) ^ (5 * h) = t ^ 5 by rw [pow_mul']]
    have hα_ne : α ≠ 0 := by linarith
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    field_simp
    ring
  rw [← hLU]
  unfold density
  rw [E63_leafCount]
  have hc_ge : L ≤ (copyCount .E63 (augTree d hd h) : ℝ) := augTree_copyCount_lower d hd h
  have hc_nn : (0 : ℝ) ≤ (copyCount .E63 (augTree d hd h) : ℝ) := Nat.cast_nonneg _
  by_cases hL : 0 ≤ L
  · calc
      L / U ≤ L / (Nat.choose (augTree d hd h).leafCount 6 : ℝ) :=
        div_le_div_of_nonneg_left hL hch_pos hch_le
      _ ≤ (copyCount .E63 (augTree d hd h) : ℝ) / (Nat.choose (augTree d hd h).leafCount 6 : ℝ) :=
        div_le_div_of_nonneg_right hc_ge (le_of_lt hch_pos)
  · have hL_neg : L ≤ 0 := le_of_not_ge hL
    have hLU_le0 : L / U ≤ 0 := div_nonpos_of_nonpos_of_nonneg hL_neg (le_of_lt hU_pos)
    have hdens_nn : 0 ≤ (copyCount .E63 (augTree d hd h) : ℝ) /
        (Nat.choose (augTree d hd h).leafCount 6 : ℝ) := by positivity
    exact le_trans hLU_le0 hdens_nn

/-- For every `d >= 3`, the strictly `d`-ary augmentation sequence `augTree d hd h`
satisfies `gamma(E_6^3, augTree d hd h) -> 15/121` as `h -> infinity`. -/
theorem augTree_density_tendsto (d : ℕ) (hd : 3 ≤ d) :
    Filter.Tendsto (fun h : ℕ => density .E63 (augTree d hd h))
      Filter.atTop (nhds (15 / 121)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1440 / ε)
  refine ⟨max 4 N, fun h hh => ?_⟩
  rw [Real.dist_eq]
  have hh4 : 4 ≤ h := le_trans (le_max_left 4 N) hh
  have hhN : N ≤ h := le_trans (le_max_right 4 N) hh
  have hleaf30 : 30 ≤ (augTree d hd h).leafCount := by
    have hge := augTree_leafCount_ge d hd h
    have h3 : 3 ^ 4 ≤ 3 ^ h := Nat.pow_le_pow_right (by omega) hh4
    omega
  have hlow := augTree_density_lower d hd (by omega : 2 ≤ h)
  have hup := density_E63_le_explicit hleaf30
  have h3h_le_leaf : (3 : ℝ) ^ h ≤ ((augTree d hd h).leafCount : ℝ) := by
    exact_mod_cast augTree_leafCount_ge d hd h
  have h3h_pos : (0 : ℝ) < (3 : ℝ) ^ h := by positivity
  have hup' : density .E63 (augTree d hd h) ≤ 15 / 121 + 1440 / (3 : ℝ) ^ h := by
    have h1 : 4 / ((augTree d hd h).leafCount : ℝ) ≤ 4 / (3 : ℝ) ^ h :=
      div_le_div_of_nonneg_left (by norm_num) h3h_pos h3h_le_leaf
    have h2 : 4 / (3 : ℝ) ^ h ≤ 1440 / (3 : ℝ) ^ h :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt h3h_pos)
    linarith
  have h3h_ge_h : (h : ℝ) ≤ (3 : ℝ) ^ h := by
    have hnat : h ≤ 3 ^ h := by
      have := Nat.lt_two_pow_self (n := h)
      have h23 : 2 ^ h ≤ 3 ^ h := Nat.pow_le_pow_left (by omega) h
      omega
    exact_mod_cast hnat
  have hN_lt : 1440 / ε < (3 : ℝ) ^ h := by
    have : (N : ℝ) ≤ (h : ℝ) := by exact_mod_cast hhN
    linarith
  have hdiv_lt : 1440 / (3 : ℝ) ^ h < ε := by
    rw [div_lt_iff₀ h3h_pos]
    have := (div_lt_iff₀ hε).mp hN_lt
    linarith
  rw [abs_lt]
  constructor <;> linarith

end CzabarkaDaryTree
