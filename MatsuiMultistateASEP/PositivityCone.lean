module

public import MatsuiMultistateASEP.Conj1Disproof
public import MatsuiMultistateASEP.BraidFusion

@[expose] public section

namespace MatsuiMultistateASEP

open Finset Matrix

/-!
# Section 5: The Exact Simplicial Positivity Cone Theorem and Isotropic `q = 1` Kernel

Establishes Theorem 3 (exact simplicial positivity cone characterization for every `l ≥ 1` and
every `q > 0`, including extreme-ray braid realization, irredundancy of the `l` top-row facets,
and automatic redundancy of all lower facets) and Corollary 5.2 (isotropic `q = 1` hypergeometric
block-swap kernel).
-/

/-! ### Extreme-ray braid realization (Theorem 3(c)) -/

/-- Theorem 3(c) (Eq. 1.15): Exact realization of the `m`-th extreme ray via the fused Hecke braid
operator `B̂_{m+1}` (0-based `m : Fin l`). -/
theorem theorem3c_extreme_ray_braid (l : ℕ) (hl : 1 ≤ l) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (m : Fin l) :
    combM l q (extremeRay l q m) =
      qBinom q l (m.val + 1) •
        (simConj l q (fusedBraid l (m.val + 1) q) - q ^ (-(((m.val + 1) ^ 2 : ℕ) : ℤ)) • 1) := by
  have _ := hq1
  have hbf := theorem2_braid_fusion_identity l (m.val + 1) hl (Nat.succ_pos m.val) m.isLt q hq0
  rw [Finset.sum_range_succ'] at hbf
  have hk0 :
      ((-1 : ℝ) ^ 0 * q ^ (-(((m.val + 1) * (m.val + 1 - 0) : ℕ) : ℤ)) *
          qBinom q (m.val + 1) 0) • fusedE l 0 q =
        q ^ (-(((m.val + 1) ^ 2 : ℕ) : ℤ)) • (1 : Matrix (TwoSite l) (TwoSite l) ℝ) := by
    rw [fusedE_zero l hq0, qBinom_zero_right hq0]
    simp only [pow_zero, one_mul, mul_one, Nat.sub_zero, sq]
  rw [hk0] at hbf
  have hsub :
      fusedBraid l (m.val + 1) q - q ^ (-(((m.val + 1) ^ 2 : ℕ) : ℤ)) • 1 =
        ∑ r ∈ Finset.range (m.val + 1),
          ((-1 : ℝ) ^ (r + 1) * q ^ (-(((m.val + 1) * (m.val - r) : ℕ) : ℤ)) *
            qBinom q (m.val + 1) (r + 1)) • fusedE l (r + 1) q := by
    rw [hbf, add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro r _
    have hsub' : m.val + 1 - (r + 1) = m.val - r := Nat.succ_sub_succ_eq_sub m.val r
    rw [hsub']
  have hconj :
      simConj l q (fusedBraid l (m.val + 1) q) - q ^ (-(((m.val + 1) ^ 2 : ℕ) : ℤ)) • 1 =
        ∑ r ∈ Finset.range (m.val + 1),
          ((-1 : ℝ) ^ r * q ^ (-(((m.val + 1) * (m.val - r) : ℕ) : ℤ)) *
            qBinom q (m.val + 1) (r + 1)) • fusedM l (r + 1) q := by
    have hlin :
        simConj l q (fusedBraid l (m.val + 1) q - q ^ (-(((m.val + 1) ^ 2 : ℕ) : ℤ)) • 1) =
          simConj l q (fusedBraid l (m.val + 1) q) - q ^ (-(((m.val + 1) ^ 2 : ℕ) : ℤ)) • 1 := by
      rw [sub_eq_add_neg, ← neg_smul, simConj_add, simConj_smul, simConj_one, neg_smul,
        ← sub_eq_add_neg]
    rw [← hlin, hsub, simConj_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [simConj_smul]
    unfold fusedM
    rw [smul_neg, ← neg_smul]
    congr 1
    rw [pow_succ]
    ring
  rw [hconj, Finset.smul_sum]
  unfold combM
  have hfil :
      ∑ r : Fin l, (qBinom q l (r.val + 1) * (-1 : ℝ) ^ r.val * extremeRay l q m r) •
          fusedM l (r.val + 1) q =
        ∑ r ∈ Finset.univ.filter (fun r : Fin l => r.val ≤ m.val),
          (qBinom q l (r.val + 1) * (-1 : ℝ) ^ r.val * extremeRay l q m r) •
            fusedM l (r.val + 1) q := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r _ hr
    rw [Finset.mem_filter] at hr
    have hnot : ¬ (r.val ≤ m.val) := fun h => hr ⟨Finset.mem_univ r, h⟩
    simp [extremeRay, hnot]
  rw [hfil]
  refine Finset.sum_bij (fun r _ => r.val) ?_ ?_ ?_ ?_
  · intro r hr
    have hrm : r.val ≤ m.val := (Finset.mem_filter.mp hr).2
    rw [Finset.mem_range]; omega
  · intro r1 _ r2 _ h; exact Fin.ext h
  · intro r hr
    have hrm : r ≤ m.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩, rfl⟩
  · intro r hr
    have hrm : r.val ≤ m.val := (Finset.mem_filter.mp hr).2
    rw [smul_smul]
    congr 1
    unfold extremeRay
    rw [ite_eq_left hrm]
    have hqb := qBinom_mul_qBinom hq0 (by omega : r.val + 1 ≤ m.val + 1) m.isLt
    have hsub1 : l - (r.val + 1) = l - 1 - r.val := by omega
    have hsub2 : m.val + 1 - (r.val + 1) = m.val - r.val := Nat.succ_sub_succ_eq_sub m.val r.val
    rw [hsub1, hsub2] at hqb
    calc
      qBinom q l (r.val + 1) * (-1 : ℝ) ^ r.val *
          (q ^ (-(((m.val + 1) * (m.val - r.val) : ℕ) : ℤ)) *
            qBinom q (l - 1 - r.val) (m.val - r.val))
          = (-1 : ℝ) ^ r.val * q ^ (-(((m.val + 1) * (m.val - r.val) : ℕ) : ℤ)) *
              (qBinom q l (r.val + 1) * qBinom q (l - 1 - r.val) (m.val - r.val)) := by ring
      _ = (-1 : ℝ) ^ r.val * q ^ (-(((m.val + 1) * (m.val - r.val) : ℕ) : ℤ)) *
            (qBinom q l (m.val + 1) * qBinom q (m.val + 1) (r.val + 1)) := by rw [hqb]
      _ = _ := by ring

/-! ### Pure-swap path on `rectBraid` (positivity for `0 < q ≤ 1` and exact permutation at `q = 1`) -/

/-- Adjacent coordinate transposition `(p, p + 1)` on `SpinBasis M`. -/
private def swapStep (M : ℕ) (p : Fin (M - 1)) (w : SpinBasis M) : SpinBasis M :=
  fun i =>
    if i = ⟨p.val, by omega⟩ then w ⟨p.val + 1, by omega⟩
    else if i = ⟨p.val + 1, by omega⟩ then w ⟨p.val, by omega⟩
    else w i

/-- Inner `m`-block swap on `SpinBasis (2 * l)` exchanging `[l - m, l)` with `[l, l + m)`. -/
private def blockSwap (l m : ℕ) (hml : m ≤ l) (w : SpinBasis (2 * l)) : SpinBasis (2 * l) :=
  fun i =>
    if h1 : l - m ≤ i.val ∧ i.val < l then w ⟨i.val + m, by omega⟩
    else if h2 : l ≤ i.val ∧ i.val < l + m then w ⟨i.val - m, by omega⟩
    else w i

/-- Intermediate state after `a` sweeps of pure swaps (`0 ≤ a ≤ m ≤ l`). -/
private def outerSwapState (l m a : ℕ) (hml : m ≤ l) (ha : a ≤ m) (w : SpinBasis (2 * l)) :
    SpinBasis (2 * l) :=
  fun i =>
    if h1 : l - a ≤ i.val ∧ i.val < l - a + m then w ⟨i.val + a, by omega⟩
    else if h2 : l - a + m ≤ i.val ∧ i.val < l + m then w ⟨i.val - m, by omega⟩
    else w i

/-- Intermediate state during sweep `a`, after `b` crossings (`0 ≤ a < m`, `0 ≤ b ≤ m`). -/
private def innerSwapState (l m a b : ℕ) (hml : m ≤ l) (ha : a < m) (hb : b ≤ m)
    (w : SpinBasis (2 * l)) : SpinBasis (2 * l) :=
  fun i =>
    if h1 : l - 1 - a ≤ i.val ∧ i.val < l - 1 - a + b then w ⟨i.val + a + 1, by omega⟩
    else if h2 : i.val = l - 1 - a + b then w ⟨l - 1 - a, by omega⟩
    else if h3 : l - a + b ≤ i.val ∧ i.val < l - a + m then w ⟨i.val + a, by omega⟩
    else if h4 : l - a + m ≤ i.val ∧ i.val < l + m then w ⟨i.val - m, by omega⟩
    else w i

private theorem outerSwapState_zero {l m : ℕ} (hml : m ≤ l) (w : SpinBasis (2 * l)) :
    outerSwapState l m 0 hml (Nat.zero_le m) w = w := by
  ext i
  unfold outerSwapState
  by_cases h1 : l - 0 ≤ i.val ∧ i.val < l - 0 + m
  · rw [dite_eq_left h1]
    exact congrArg w (Fin.ext (by dsimp))
  · rw [dite_eq_right h1, dite_eq_right (by omega)]

private theorem outerSwapState_end {l m : ℕ} (hml : m ≤ l) (w : SpinBasis (2 * l)) :
    outerSwapState l m m hml le_rfl w = blockSwap l m hml w := by
  ext i
  unfold outerSwapState blockSwap
  have h1iff : (l - m ≤ i.val ∧ i.val < l - m + m) ↔ (l - m ≤ i.val ∧ i.val < l) := by omega
  have h2iff : (l - m + m ≤ i.val ∧ i.val < l + m) ↔ (l ≤ i.val ∧ i.val < l + m) := by omega
  by_cases h1 : l - m ≤ i.val ∧ i.val < l
  · rw [dite_eq_left (h1iff.mpr h1), dite_eq_left h1]
  · rw [dite_eq_right (mt h1iff.mp h1), dite_eq_right h1]
    by_cases h2 : l ≤ i.val ∧ i.val < l + m
    · rw [dite_eq_left (h2iff.mpr h2), dite_eq_left h2]
    · rw [dite_eq_right (mt h2iff.mp h2), dite_eq_right h2]

private theorem innerSwapState_zero {l m a : ℕ} (hml : m ≤ l) (ha : a < m)
    (w : SpinBasis (2 * l)) :
    innerSwapState l m a 0 hml ha (Nat.zero_le m) w = outerSwapState l m a hml (le_of_lt ha) w := by
  ext i
  unfold innerSwapState outerSwapState
  rw [dite_eq_right (by omega)]
  by_cases h2 : i.val = l - 1 - a + 0
  · rw [dite_eq_left h2, dite_eq_right (by omega), dite_eq_right (by omega)]
    exact congrArg w (Fin.ext (by dsimp; omega))
  · rw [dite_eq_right h2]
    by_cases h3 : l - a + 0 ≤ i.val ∧ i.val < l - a + m
    · rw [dite_eq_left h3, dite_eq_left (by omega)]
    · have h3R : ¬ (l - a ≤ i.val ∧ i.val < l - a + m) := by omega
      rw [dite_eq_right h3, dite_eq_right h3R]

private theorem innerSwapState_end {l m a : ℕ} (hml : m ≤ l) (ha : a < m)
    (w : SpinBasis (2 * l)) :
    innerSwapState l m a m hml ha le_rfl w = outerSwapState l m (a + 1) hml ha w := by
  ext i
  unfold innerSwapState outerSwapState
  by_cases h1 : l - 1 - a ≤ i.val ∧ i.val < l - 1 - a + m
  · rw [dite_eq_left h1, dite_eq_left (by omega)]
    exact congrArg w (Fin.ext (by dsimp; omega))
  · rw [dite_eq_right h1]
    by_cases h2 : i.val = l - 1 - a + m
    · rw [dite_eq_left h2, dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg w (Fin.ext (by dsimp; omega))
    · rw [dite_eq_right h2, dite_eq_right (by omega)]
      by_cases h4 : l - a + m ≤ i.val ∧ i.val < l + m
      · rw [dite_eq_left h4, dite_eq_right (by omega), dite_eq_left (by omega)]
      · rw [dite_eq_right h4, dite_eq_right (by omega), dite_eq_right (by omega)]

private theorem swapStep_innerSwapState {l m a b : ℕ} (hml : m ≤ l) (ha : a < m) (hb : b < m)
    (w : SpinBasis (2 * l)) :
    swapStep (2 * l) ⟨l - 1 - a + b, by omega⟩ (innerSwapState l m a b hml ha (le_of_lt hb) w) =
      innerSwapState l m a (b + 1) hml ha hb w := by
  ext i
  unfold swapStep innerSwapState
  by_cases hi0 : i = ⟨l - 1 - a + b, by omega⟩
  · subst hi0
    rw [ite_eq_left rfl]
    dsimp only
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
    exact congrArg w (Fin.ext (by dsimp; omega))
  · rw [ite_eq_right hi0]
    by_cases hi1 : i = ⟨l - 1 - a + b + 1, by omega⟩
    · subst hi1
      rw [ite_eq_left rfl]
      dsimp only
      rw [dite_eq_right (by omega), dite_eq_left rfl, dite_eq_right (by omega), dite_eq_left (by omega)]
    · rw [ite_eq_right hi1]
      have hne0 : i.val ≠ l - 1 - a + b := fun h => hi0 (Fin.ext h)
      have hne1 : i.val ≠ l - 1 - a + b + 1 := fun h => hi1 (Fin.ext h)
      have hne1R : i.val ≠ l - 1 - a + (b + 1) := by omega
      by_cases c1 : l - 1 - a ≤ i.val ∧ i.val < l - 1 - a + b
      · rw [dite_eq_left c1, dite_eq_left (by omega)]
      · have hc1R : ¬ (l - 1 - a ≤ i.val ∧ i.val < l - 1 - a + (b + 1)) := by omega
        rw [dite_eq_right c1, dite_eq_right hc1R, dite_eq_right hne0, dite_eq_right hne1R]
        by_cases c3 : l - a + b ≤ i.val ∧ i.val < l - a + m
        · have hc3R : l - a + (b + 1) ≤ i.val ∧ i.val < l - a + m := by omega
          rw [dite_eq_left c3, dite_eq_left hc3R]
        · have hc3R : ¬ (l - a + (b + 1) ≤ i.val ∧ i.val < l - a + m) := by omega
          rw [dite_eq_right c3, dite_eq_right hc3R]

private theorem heckeT_swapStep_pos {M : ℕ} {q : ℝ} (hq0 : 0 < q) (p : Fin (M - 1))
    (w : SpinBasis M) : 0 < heckeT M q p (swapStep M p w) w := by
  let p0 : Fin M := ⟨p.val, by omega⟩
  let p1 : Fin M := ⟨p.val + 1, by omega⟩
  have hp01 : p0 ≠ p1 := by simp [p0, p1, Fin.ext_iff]
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsq_ne : Real.sqrt q ≠ 0 := ne_of_gt hsq_pos
  have hout : ∀ k : Fin M, k ≠ p0 → k ≠ p1 → swapStep M p w k = w k := by
    intro k hk0 hk1; simp [swapStep, p0, p1, hk0, hk1]
  have hs0 : swapStep M p w p0 = w p1 := by simp [swapStep, p0, p1]
  have hs1 : swapStep M p w p1 = w p0 := by simp [swapStep, p0, p1, hp01.symm]
  simp only [heckeT, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    eOp, ePair, twoSiteOp, Matrix.of_apply]
  change 0 < (if swapStep M p w = w then q⁻¹ * 1 else q⁻¹ * 0) -
      (if ∀ k : Fin M, k ≠ p0 → k ≠ p1 → swapStep M p w k = w k then
        psiVec q (swapStep M p w p0) (swapStep M p w p1) * psiVec q (w p0) (w p1) else 0)
  rw [ite_eq_left hout, hs0, hs1]
  cases h0 : w p0 <;> cases h1 : w p1
  · have heq : swapStep M p w = w := by
      ext k; by_cases hk0 : k = p0; · subst hk0; rw [hs0, h0, h1]
      by_cases hk1 : k = p1; · subst hk1; rw [hs1, h0, h1]
      exact hout k hk0 hk1
    rw [ite_eq_left heq]; simp only [psiVec, mul_one, mul_zero, sub_zero]; exact inv_pos.mpr hq0
  · have hne : swapStep M p w ≠ w := fun h => by
      have := congrFun h p0; rw [hs0, h0, h1] at this; cases this
    rw [ite_eq_right hne]; simp only [psiVec, mul_zero, zero_sub]
    have hmul : -Real.sqrt q * (Real.sqrt q)⁻¹ = -1 := by field_simp
    rw [hmul]; norm_num
  · have hne : swapStep M p w ≠ w := fun h => by
      have := congrFun h p0; rw [hs0, h0, h1] at this; cases this
    rw [ite_eq_right hne]; simp only [psiVec, mul_zero, zero_sub]
    have hmul : (Real.sqrt q)⁻¹ * -Real.sqrt q = -1 := by field_simp
    rw [hmul]; norm_num
  · have heq : swapStep M p w = w := by
      ext k; by_cases hk0 : k = p0; · subst hk0; rw [hs0, h0, h1]
      by_cases hk1 : k = p1; · subst hk1; rw [hs1, h0, h1]
      exact hout k hk0 hk1
    rw [ite_eq_left heq]; simp only [psiVec, mul_one, mul_zero, sub_zero]; exact inv_pos.mpr hq0

private theorem heckeT_at_one {M : ℕ} (p : Fin (M - 1)) (w' w : SpinBasis M) :
    heckeT M 1 p w' w = if w' = swapStep M p w then 1 else 0 := by
  let p0 : Fin M := ⟨p.val, by omega⟩
  let p1 : Fin M := ⟨p.val + 1, by omega⟩
  have hp01 : p0 ≠ p1 := by simp [p0, p1, Fin.ext_iff]
  simp only [heckeT, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    inv_one, one_mul, mul_zero, eOp, ePair, twoSiteOp, Matrix.of_apply]
  change (if w' = w then (1 : ℝ) else 0) -
      (if ∀ k : Fin M, k ≠ p0 → k ≠ p1 → w' k = w k then
        psiVec 1 (w' p0) (w' p1) * psiVec 1 (w p0) (w p1) else 0) =
      if w' = swapStep M p w then 1 else 0
  by_cases hout : ∀ k : Fin M, k ≠ p0 → k ≠ p1 → w' k = w k
  · rw [ite_eq_left hout]
    have hsw_iff : w' = swapStep M p w ↔ w' p0 = w p1 ∧ w' p1 = w p0 := by
      constructor
      · intro h; subst h; simp [swapStep, p0, p1, hp01.symm]
      · rintro ⟨ha, hb⟩; ext k
        by_cases hk0 : k = p0; · subst hk0; simp [swapStep, p0, p1, ha]
        by_cases hk1 : k = p1; · subst hk1; simp [swapStep, p0, p1, hp01.symm, hb]
        simp [swapStep, p0, p1, hk0, hk1, hout k hk0 hk1]
    have heq_iff : w' = w ↔ w' p0 = w p0 ∧ w' p1 = w p1 := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨ha, hb⟩; ext k
        by_cases hk0 : k = p0; · subst hk0; exact ha
        by_cases hk1 : k = p1; · subst hk1; exact hb
        exact hout k hk0 hk1
    rw [if_congr heq_iff rfl rfl, if_congr hsw_iff rfl rfl]
    cases hw'0 : w' p0 <;> cases hw'1 : w' p1 <;> cases hw0 : w p0 <;> cases hw1 : w p1 <;>
      simp [psiVec]
  · rw [ite_eq_right hout]
    have hne1 : w' ≠ w := fun h => hout (fun k _ _ => congrFun h k)
    have hne2 : w' ≠ swapStep M p w := fun h => hout (fun k hk0 hk1 => by
      have := congrFun h k; simp [swapStep, p0, p1, hk0, hk1] at this; exact this)
    rw [ite_eq_right hne1, ite_eq_right hne2, sub_self]

private theorem foldl_finRange_mat_pos {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (f : Fin n → Matrix α α ℝ) (s : ℕ → α)
    (hnn : ∀ k : Fin n, ∀ i j, 0 ≤ f k i j)
    (hpos : ∀ k : Fin n, 0 < f k (s (k.val + 1)) (s k.val)) :
    0 < ((List.finRange n).foldl (fun acc k => f k * acc) (1 : Matrix α α ℝ)) (s n) (s 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_map, Matrix.mul_apply]
    set P : Matrix α α ℝ :=
      (List.finRange n).foldl (fun acc k => f k.castSucc * acc) (1 : Matrix α α ℝ)
    have hP_nn : ∀ i j, 0 ≤ P i j := by
      have hgen : ∀ (xs : List (Fin n)) (A : Matrix α α ℝ), (∀ i j, 0 ≤ A i j) →
          ∀ i j, 0 ≤ (xs.foldl (fun acc k => f k.castSucc * acc) A) i j := by
        intro xs
        induction xs with
        | nil => intro A hA; exact hA
        | cons k tl ihtl =>
          intro A hA
          simp only [List.foldl_cons]
          exact ihtl _ (fun i j => by
            rw [Matrix.mul_apply]
            exact Finset.sum_nonneg (fun u _ => mul_nonneg (hnn k.castSucc i u) (hA u j)))
      exact hgen (List.finRange n) 1 (fun i j => by simp only [Matrix.one_apply]; split_ifs <;> norm_num)
    have hterm_pos : 0 < f (Fin.last n) (s (n + 1)) (s n) * P (s n) (s 0) :=
      mul_pos (hpos (Fin.last n)) (ih (fun k => f k.castSucc) (fun k => hnn k.castSucc)
        (fun k => hpos k.castSucc))
    calc 0 < f (Fin.last n) (s (n + 1)) (s n) * P (s n) (s 0) := hterm_pos
      _ ≤ ∑ u : α, f (Fin.last n) (s (n + 1)) u * P u (s 0) :=
        Finset.single_le_sum (fun u _ => mul_nonneg (hnn (Fin.last n) _ u) (hP_nn u _))
          (Finset.mem_univ (s n))

private theorem foldl_finRange_perm {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (f : Fin n → Matrix α α ℝ) (g : Fin n → α → α)
    (hfg : ∀ k : Fin n, ∀ w' w, f k w' w = if w' = g k w then 1 else 0) :
    ∀ w' w,
      ((List.finRange n).foldl (fun acc k => f k * acc) (1 : Matrix α α ℝ)) w' w =
        if w' = (List.finRange n).foldl (fun acc k => g k acc) w then 1 else 0 := by
  induction n with
  | zero => intro w' w; simp [Matrix.one_apply]
  | succ n ih =>
    intro w' w
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_map, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map,
      Matrix.mul_apply]
    have hih := ih (fun k => f k.castSucc) (fun k => g k.castSucc) (fun k => hfg k.castSucc)
    simp_rw [hih, hfg (Fin.last n), mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp

private theorem rectBraid_blockSwap_pos {l m : ℕ} (hml : m ≤ l) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (w : SpinBasis (2 * l)) :
    0 < rectBraid l m q (blockSwap l m hml w) w := by
  unfold rectBraid
  rw [ite_eq_left hml]
  let outer : ℕ → SpinBasis (2 * l) := fun a =>
    if ha : a ≤ m then outerSwapState l m a hml ha w else w
  have hout0 : outer 0 = w := by simp [outer, outerSwapState_zero hml w]
  have houtm : outer m = blockSwap l m hml w := by simp [outer, outerSwapState_end hml w]
  have hgoal :
      ((List.finRange m).foldl (fun acc a => sweepOp l m a.val q * acc) (1 : Matrix _ _ ℝ))
          (blockSwap l m hml w) w =
        ((List.finRange m).foldl (fun acc a => sweepOp l m a.val q * acc) (1 : Matrix _ _ ℝ))
          (outer m) (outer 0) := by
    rw [houtm, hout0]
  rw [hgoal]
  have hsweep_nn : ∀ a : Fin m, ∀ i j, 0 ≤ sweepOp l m a.val q i j := by
    intro a i j; unfold sweepOp; rw [dite_eq_left ⟨hml, a.isLt⟩]
    have hgen : ∀ (xs : List (Fin m)) (A : Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ),
        (∀ u v, 0 ≤ A u v) →
        ∀ u v, 0 ≤ (xs.foldl (fun acc b => heckeT (2 * l) q ⟨l - 1 - a.val + b.val, by omega⟩ * acc) A) u v := by
      intro xs
      induction xs with
      | nil => intro A hA; exact hA
      | cons b tl ihtl =>
        intro A hA; simp only [List.foldl_cons]
        exact ihtl _ (fun u v => by
          rw [Matrix.mul_apply]
          exact Finset.sum_nonneg (fun z _ => mul_nonneg (heckeT_nonneg hq0 hq1 _ u z) (hA z v)))
    exact hgen (List.finRange m) 1 (fun u v => by simp only [Matrix.one_apply]; split_ifs <;> norm_num) i j
  refine foldl_finRange_mat_pos m (fun a => sweepOp l m a.val q) outer hsweep_nn ?_
  intro a
  unfold sweepOp
  rw [dite_eq_left ⟨hml, a.isLt⟩]
  let inner : ℕ → SpinBasis (2 * l) := fun b =>
    if hb : b ≤ m then innerSwapState l m a.val b hml a.isLt hb w else w
  have hin0 : inner 0 = outer a.val := by
    simp [inner, outer, le_of_lt a.isLt, innerSwapState_zero hml a.isLt w]
  have hinm : inner m = outer (a.val + 1) := by
    simp [inner, outer, a.isLt, innerSwapState_end hml a.isLt w]
  rw [← hinm, ← hin0]
  refine foldl_finRange_mat_pos m
    (fun b => heckeT (2 * l) q ⟨l - 1 - a.val + b.val, by omega⟩)
    inner (fun b => heckeT_nonneg hq0 hq1 _) ?_
  intro b
  have hst : swapStep (2 * l) ⟨l - 1 - a.val + b.val, by omega⟩ (inner b.val) = inner (b.val + 1) := by
    simp only [inner, dite_eq_left (le_of_lt b.isLt), dite_eq_left (Nat.succ_le_of_lt b.isLt)]
    exact swapStep_innerSwapState hml a.isLt b.isLt w
  rw [← hst]
  exact heckeT_swapStep_pos hq0 _ _

private theorem rectBraid_at_one {l m : ℕ} (hml : m ≤ l) (w' w : SpinBasis (2 * l)) :
    rectBraid l m 1 w' w = if w' = blockSwap l m hml w then 1 else 0 := by
  have hsweep_perm : ∀ (a : Fin m) (u' u : SpinBasis (2 * l)),
      sweepOp l m a.val 1 u' u =
        if u' = (List.finRange m).foldl
          (fun acc b => swapStep (2 * l) ⟨l - 1 - a.val + b.val, by omega⟩ acc) u
        then 1 else 0 := by
    intro a u' u
    unfold sweepOp
    rw [dite_eq_left ⟨hml, a.isLt⟩]
    exact foldl_finRange_perm m
      (fun b => heckeT (2 * l) 1 ⟨l - 1 - a.val + b.val, by omega⟩)
      (fun b => swapStep (2 * l) ⟨l - 1 - a.val + b.val, by omega⟩)
      (fun b => heckeT_at_one _) u' u
  have hsweep_eval : ∀ (a : Fin m) (u : SpinBasis (2 * l)),
      (List.finRange m).foldl
        (fun acc b => swapStep (2 * l) ⟨l - 1 - a.val + b.val, by omega⟩ acc)
        (outerSwapState l m a.val hml (le_of_lt a.isLt) u) =
      outerSwapState l m (a.val + 1) hml a.isLt u := by
    intro a u
    have hfold : ∀ (n : ℕ) (hn : n ≤ m),
        (List.finRange n).foldl
          (fun acc b => swapStep (2 * l) ⟨l - 1 - a.val + b.val, by omega⟩ acc)
          (innerSwapState l m a.val 0 hml a.isLt (Nat.zero_le m) u) =
        innerSwapState l m a.val n hml a.isLt hn u := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_map]
        have hstep := ih (by omega)
        simp only [Fin.val_castSucc] at hstep ⊢
        rw [hstep]
        simp only [Fin.val_last]
        exact swapStep_innerSwapState hml a.isLt (by omega) u
    rw [← innerSwapState_zero hml a.isLt u, hfold m le_rfl, innerSwapState_end hml a.isLt u]
  unfold rectBraid
  rw [ite_eq_left hml]
  rw [foldl_finRange_perm m (fun a => sweepOp l m a.val 1)
    (fun a u => (List.finRange m).foldl
      (fun acc b => swapStep (2 * l) ⟨l - 1 - a.val + b.val, by omega⟩ acc) u)
    hsweep_perm w' w]
  have houter : ∀ (n : ℕ) (hn : n ≤ m),
      (List.finRange n).foldl
        (fun acc a => (List.finRange m).foldl
          (fun acc2 b => swapStep (2 * l) ⟨l - 1 - a.val + b.val, by omega⟩ acc2) acc)
        (outerSwapState l m 0 hml (Nat.zero_le m) w) =
      outerSwapState l m n hml hn w := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_map]
      have hstep := ih (by omega)
      simp only [Fin.val_castSucc] at hstep ⊢
      rw [hstep]
      simpa [Fin.val_last] using hsweep_eval ⟨n, hn⟩ w
  have hfinal := houter m le_rfl
  rw [outerSwapState_zero hml, outerSwapState_end hml] at hfinal
  rw [hfinal]

/-! ### Helper nonnegativity and witness lemmas for Theorem 3 -/

private theorem twoKet_nonneg_pos {l : ℕ} {q : ℝ} (hq : 0 < q) (p : TwoSite l)
    (w : SpinBasis (2 * l)) : 0 ≤ twoKet l q p w := by
  unfold twoKet ketCoeff
  apply mul_nonneg <;>
  · split_ifs
    · exact le_of_lt (zpow_pos (Real.sqrt_pos.mpr hq) _)
    · exact le_refl 0

private theorem twoKetNorm_nonneg_pos {l : ℕ} {q : ℝ} (hq : 0 < q) (p : TwoSite l)
    (w : SpinBasis (2 * l)) : 0 ≤ twoKetNorm l q p w := by
  unfold twoKetNorm ketNormCoeff ketCoeff
  apply mul_nonneg <;>
  · apply mul_nonneg (inv_nonneg.mpr (qBinom_nonneg hq _ _))
    split_ifs
    · exact le_of_lt (zpow_pos (Real.sqrt_pos.mpr hq) _)
    · exact le_refl 0

private theorem twoKet_pos_of_weights {l : ℕ} {q : ℝ} (hq : 0 < q) (p : TwoSite l)
    (w : SpinBasis (2 * l))
    (hL : hammingWeight (splitLeft w) = p.1.val) (hR : hammingWeight (splitRight w) = p.2.val) :
    0 < twoKet l q p w := by
  unfold twoKet ketCoeff
  rw [ite_eq_left hL, ite_eq_left hR]
  exact mul_pos (zpow_pos (Real.sqrt_pos.mpr hq) _) (zpow_pos (Real.sqrt_pos.mpr hq) _)

private theorem twoKetNorm_pos_of_weights {l : ℕ} {q : ℝ} (hq : 0 < q) (p : TwoSite l)
    (w : SpinBasis (2 * l))
    (hL : hammingWeight (splitLeft w) = p.1.val) (hR : hammingWeight (splitRight w) = p.2.val) :
    0 < twoKetNorm l q p w := by
  unfold twoKetNorm ketNormCoeff ketCoeff
  rw [ite_eq_left hL, ite_eq_left hR]
  exact mul_pos
    (mul_pos (inv_pos.mpr (qBinom_pos hq (Nat.lt_succ_iff.mp p.1.isLt)))
      (zpow_pos (Real.sqrt_pos.mpr hq) _))
    (mul_pos (inv_pos.mpr (qBinom_pos hq (Nat.lt_succ_iff.mp p.2.isLt)))
      (zpow_pos (Real.sqrt_pos.mpr hq) _))

private theorem extremeRay_offdiag_nonneg (l : ℕ) (hl : 1 ≤ l) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (m : Fin l) (row col : TwoSite l) (hne : row ≠ col) :
    0 ≤ combM l q (extremeRay l q m) row col := by
  rw [theorem3c_extreme_ray_braid l hl q hq0 hq1 m]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, ite_eq_right hne, smul_eq_mul,
    mul_zero, sub_zero, simConj, Matrix.of_apply, fusedBraid, fusedMatEl]
  apply mul_nonneg (qBinom_nonneg hq0 _ _)
  apply mul_nonneg (le_of_lt (zpow_pos hq0 _))
  apply Finset.sum_nonneg; intro w' _
  apply Finset.sum_nonneg; intro w _
  exact mul_nonneg (mul_nonneg (twoKet_nonneg_pos hq0 row w') (rectBraid_nonneg hq0 hq1 w' w))
    (twoKetNorm_nonneg_pos hq0 col w)

/-- Explicit pure-swap bitstring witness showing `fusedBraid l x q row col > 0` for
`x = |row.1 - col.1|` on any particle-conserving off-diagonal pair `(row, col)`. -/
private theorem extremeRay_offdiag_pos_witness (l : ℕ) (hl : 1 ≤ l) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) (row col : TwoSite l) (hoff : IsParticleConservingOffDiag row col) :
    ∃ m : Fin l, 0 < combM l q (extremeRay l q m) row col := by
  rcases hoff with ⟨hcons, hne⟩
  have h1ne : row.1.val ≠ col.1.val := by
    intro heq; apply hne; exact Prod.ext (Fin.ext heq) (Fin.ext (by omega))
  -- Case split: either col.1 > row.1 (rightward hop) or row.1 > col.1 (leftward hop)
  have hcard_lt : ∀ (n k : ℕ), k ≤ n →
      hammingWeight (fun i : Fin n => decide (i.val < k)) = k := by
    intro n k hkn
    unfold hammingWeight
    trans (Finset.range k).card
    · refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range]
        simpa [decide_eq_true_eq] using (Finset.mem_filter.mp hi).2
      · intro i1 _ i2 _ h; exact Fin.ext h
      · intro a ha; rw [Finset.mem_range] at ha
        exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha]⟩, rfl⟩
    · exact Finset.card_range k
  by_cases hdir : row.1.val < col.1.val
  · -- x = col.1 - row.1 ≥ 1; place 1^x in [l - x, l) and 0^x in [l, l + x)
    let x := col.1.val - row.1.val
    have hx1 : 1 ≤ x := by dsimp [x]; omega
    have hxl : x ≤ l := by have := col.1.isLt; dsimp [x]; omega
    have hrow1_le : row.1.val ≤ l - x := by have := col.1.isLt; dsimp [x]; omega
    have hcol2_le : col.2.val ≤ l - x := by have := row.2.isLt; dsimp [x]; omega
    let m : Fin l := ⟨x - 1, by omega⟩
    have hm_val : m.val + 1 = x := by dsimp [m]; omega
    -- Witness w: [0, row.1) = 1, [row.1, l - x) = 0, [l - x, l) = 1, [l, l + x) = 0, [l + x, l + x + col.2) = 1, rest 0
    let w : SpinBasis (2 * l) := fun i =>
      decide (i.val < row.1.val ∨ (l - x ≤ i.val ∧ i.val < l) ∨
        (l + x ≤ i.val ∧ i.val < l + x + col.2.val))
    have hwtL : hammingWeight (splitLeft w) = col.1.val := by
      unfold hammingWeight
      have hdisj :
          Disjoint (Finset.univ.filter (fun k : Fin l => k.val < row.1.val))
            (Finset.univ.filter (fun k : Fin l => l - x ≤ k.val)) := by
        rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
      have hunion :
          Finset.univ.filter (fun k : Fin l => splitLeft w k = true) =
            Finset.univ.filter (fun k : Fin l => k.val < row.1.val) ∪
            Finset.univ.filter (fun k : Fin l => l - x ≤ k.val) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          splitLeft, w, decide_eq_true_eq]
        have := k.isLt; omega
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hc1 : (Finset.univ.filter (fun k : Fin l => k.val < row.1.val)).card = row.1.val := by
        simpa [hammingWeight, decide_eq_true_eq] using hcard_lt l row.1.val (by omega)
      have hc2 : (Finset.univ.filter (fun k : Fin l => l - x ≤ k.val)).card = x := by
        trans (Finset.range x).card
        · refine Finset.card_bij (fun k _ => k.val - (l - x)) ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hk).2; omega
          · intro k1 hk1 k2 hk2 h
            have h1 := (Finset.mem_filter.mp hk1).2; have h2 := (Finset.mem_filter.mp hk2).2
            exact Fin.ext (by omega)
          · intro n hn; rw [Finset.mem_range] at hn
            exact ⟨⟨l - x + n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
        · exact Finset.card_range x
      rw [hc1, hc2]; dsimp [x]; omega
    have hwtR : hammingWeight (splitRight w) = col.2.val := by
      unfold hammingWeight
      trans (Finset.range col.2.val).card
      · refine Finset.card_bij (fun k _ => k.val - x) ?_ ?_ ?_
        · intro k hk
          have h := (Finset.mem_filter.mp hk).2
          simp only [splitRight, w, decide_eq_true_eq] at h
          rw [Finset.mem_range]; omega
        · intro k1 hk1 k2 hk2 h
          have h1 := (Finset.mem_filter.mp hk1).2; have h2 := (Finset.mem_filter.mp hk2).2
          simp only [splitRight, w, decide_eq_true_eq] at h1 h2
          exact Fin.ext (by omega)
        · intro n hn; rw [Finset.mem_range] at hn
          refine ⟨⟨x + n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
          simp only [splitRight, w, decide_eq_true_eq]; omega
      · exact Finset.card_range col.2.val
    have hwtL' : hammingWeight (splitLeft (blockSwap l x hxl w)) = row.1.val := by
      unfold hammingWeight
      have hfil : Finset.univ.filter (fun k : Fin l => splitLeft (blockSwap l x hxl w) k = true) =
          Finset.univ.filter (fun k : Fin l => k.val < row.1.val) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitLeft, blockSwap]
        by_cases h1 : l - x ≤ k.val ∧ k.val < l
        · rw [dite_eq_left h1]; simp only [w, decide_eq_true_eq]; omega
        · rw [dite_eq_right h1, dite_eq_right (by have := k.isLt; omega)]
          simp only [w, decide_eq_true_eq]; have := k.isLt; omega
      rw [hfil]
      simpa [hammingWeight, decide_eq_true_eq] using hcard_lt l row.1.val (by omega)
    have hwtR' : hammingWeight (splitRight (blockSwap l x hxl w)) = row.2.val := by
      unfold hammingWeight
      have hdisj :
          Disjoint (Finset.univ.filter (fun k : Fin l => k.val < x))
            (Finset.univ.filter (fun k : Fin l => x ≤ k.val ∧ k.val < x + col.2.val)) := by
        rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
      have hunion :
          Finset.univ.filter (fun k : Fin l => splitRight (blockSwap l x hxl w) k = true) =
            Finset.univ.filter (fun k : Fin l => k.val < x) ∪
            Finset.univ.filter (fun k : Fin l => x ≤ k.val ∧ k.val < x + col.2.val) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          splitRight, blockSwap]
        rw [dite_eq_right (by omega)]
        by_cases h2 : l ≤ l + k.val ∧ l + k.val < l + x
        · rw [dite_eq_left h2]; simp only [w, decide_eq_true_eq]; omega
        · rw [dite_eq_right h2]; simp only [w, decide_eq_true_eq]; omega
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hc1 : (Finset.univ.filter (fun k : Fin l => k.val < x)).card = x := by
        simpa [hammingWeight, decide_eq_true_eq] using hcard_lt l x hxl
      have hc2 : (Finset.univ.filter (fun k : Fin l => x ≤ k.val ∧ k.val < x + col.2.val)).card =
          col.2.val := by
        trans (Finset.range col.2.val).card
        · refine Finset.card_bij (fun k _ => k.val - x) ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hk).2; omega
          · intro k1 hk1 k2 hk2 h
            have h1 := (Finset.mem_filter.mp hk1).2; have h2 := (Finset.mem_filter.mp hk2).2
            exact Fin.ext (by omega)
          · intro n hn; rw [Finset.mem_range] at hn
            exact ⟨⟨x + n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
        · exact Finset.card_range col.2.val
      rw [hc1, hc2]; dsimp [x]; omega
    refine ⟨m, ?_⟩
    rw [theorem3c_extreme_ray_braid l hl q hq0 hq1 m]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, ite_eq_right hne, smul_eq_mul,
      mul_zero, sub_zero, simConj, Matrix.of_apply, fusedBraid, fusedMatEl, hm_val]
    apply mul_pos (qBinom_pos hq0 hxl)
    apply mul_pos (zpow_pos hq0 _)
    have hterm_pos :
        0 < twoKet l q row (blockSwap l x hxl w) * rectBraid l x q (blockSwap l x hxl w) w *
          twoKetNorm l q col w :=
      mul_pos (mul_pos (twoKet_pos_of_weights hq0 row _ hwtL' hwtR')
        (rectBraid_blockSwap_pos hxl hq0 hq1 w))
        (twoKetNorm_pos_of_weights hq0 col w hwtL hwtR)
    have hle1 :
        twoKet l q row (blockSwap l x hxl w) * rectBraid l x q (blockSwap l x hxl w) w *
            twoKetNorm l q col w ≤
          ∑ u : SpinBasis (2 * l),
            twoKet l q row (blockSwap l x hxl w) * rectBraid l x q (blockSwap l x hxl w) u *
              twoKetNorm l q col u :=
      Finset.single_le_sum
        (f := fun u => twoKet l q row (blockSwap l x hxl w) * rectBraid l x q (blockSwap l x hxl w) u *
          twoKetNorm l q col u)
        (fun u _ =>
          mul_nonneg (mul_nonneg (twoKet_nonneg_pos hq0 row _) (rectBraid_nonneg hq0 hq1 _ u))
            (twoKetNorm_nonneg_pos hq0 col u)) (Finset.mem_univ w)
    have hle2 :
        (∑ u : SpinBasis (2 * l),
            twoKet l q row (blockSwap l x hxl w) * rectBraid l x q (blockSwap l x hxl w) u *
              twoKetNorm l q col u) ≤
          ∑ u' : SpinBasis (2 * l), ∑ u : SpinBasis (2 * l),
            twoKet l q row u' * rectBraid l x q u' u * twoKetNorm l q col u :=
      Finset.single_le_sum
        (f := fun u' => ∑ u : SpinBasis (2 * l),
          twoKet l q row u' * rectBraid l x q u' u * twoKetNorm l q col u)
        (fun u' _ => Finset.sum_nonneg (fun u _ =>
          mul_nonneg (mul_nonneg (twoKet_nonneg_pos hq0 row u') (rectBraid_nonneg hq0 hq1 u' u))
            (twoKetNorm_nonneg_pos hq0 col u))) (Finset.mem_univ (blockSwap l x hxl w))
    linarith
  · -- x = row.1 - col.1 ≥ 1; place 0^x in [l - x, l) and 1^x in [l, l + x)
    let x := row.1.val - col.1.val
    have hx1 : 1 ≤ x := by dsimp [x]; omega
    have hxl : x ≤ l := by have := row.1.isLt; dsimp [x]; omega
    have hcol1_le : col.1.val ≤ l - x := by have := row.1.isLt; dsimp [x]; omega
    have hrow2_le : row.2.val ≤ l - x := by have := col.2.isLt; dsimp [x]; omega
    let m : Fin l := ⟨x - 1, by omega⟩
    have hm_val : m.val + 1 = x := by dsimp [m]; omega
    let w : SpinBasis (2 * l) := fun i =>
      decide (i.val < col.1.val ∨ (l ≤ i.val ∧ i.val < l + x) ∨
        (l + x ≤ i.val ∧ i.val < l + x + row.2.val))
    have hwtL : hammingWeight (splitLeft w) = col.1.val := by
      unfold hammingWeight
      have hfil : Finset.univ.filter (fun k : Fin l => splitLeft w k = true) =
          Finset.univ.filter (fun k : Fin l => k.val < col.1.val) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitLeft, w,
          decide_eq_true_eq]
        have := k.isLt; omega
      rw [hfil]
      simpa [hammingWeight, decide_eq_true_eq] using hcard_lt l col.1.val (by omega)
    have hwtR : hammingWeight (splitRight w) = col.2.val := by
      unfold hammingWeight
      have hfil : Finset.univ.filter (fun k : Fin l => splitRight w k = true) =
          Finset.univ.filter (fun k : Fin l => k.val < x + row.2.val) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitRight, w,
          decide_eq_true_eq]
        omega
      rw [hfil]
      have hsum_eq : x + row.2.val = col.2.val := by dsimp [x]; omega
      rw [hsum_eq]
      simpa [hammingWeight, decide_eq_true_eq] using hcard_lt l col.2.val (by omega)
    have hwtL' : hammingWeight (splitLeft (blockSwap l x hxl w)) = row.1.val := by
      unfold hammingWeight
      have hdisj :
          Disjoint (Finset.univ.filter (fun k : Fin l => k.val < col.1.val))
            (Finset.univ.filter (fun k : Fin l => l - x ≤ k.val)) := by
        rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
      have hunion :
          Finset.univ.filter (fun k : Fin l => splitLeft (blockSwap l x hxl w) k = true) =
            Finset.univ.filter (fun k : Fin l => k.val < col.1.val) ∪
            Finset.univ.filter (fun k : Fin l => l - x ≤ k.val) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          splitLeft, blockSwap]
        by_cases h1 : l - x ≤ k.val ∧ k.val < l
        · rw [dite_eq_left h1]; simp only [w, decide_eq_true_eq]; omega
        · rw [dite_eq_right h1, dite_eq_right (by have := k.isLt; omega)]
          simp only [w, decide_eq_true_eq]; have := k.isLt; omega
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hc1 : (Finset.univ.filter (fun k : Fin l => k.val < col.1.val)).card = col.1.val := by
        simpa [hammingWeight, decide_eq_true_eq] using hcard_lt l col.1.val (by omega)
      have hc2 : (Finset.univ.filter (fun k : Fin l => l - x ≤ k.val)).card = x := by
        trans (Finset.range x).card
        · refine Finset.card_bij (fun k _ => k.val - (l - x)) ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hk).2; omega
          · intro k1 hk1 k2 hk2 h
            have h1 := (Finset.mem_filter.mp hk1).2; have h2 := (Finset.mem_filter.mp hk2).2
            exact Fin.ext (by omega)
          · intro n hn; rw [Finset.mem_range] at hn
            exact ⟨⟨l - x + n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
        · exact Finset.card_range x
      rw [hc1, hc2]; dsimp [x]; omega
    have hwtR' : hammingWeight (splitRight (blockSwap l x hxl w)) = row.2.val := by
      unfold hammingWeight
      trans (Finset.range row.2.val).card
      · refine Finset.card_bij (fun k _ => k.val - x) ?_ ?_ ?_
        · intro k hk
          have h := (Finset.mem_filter.mp hk).2
          simp only [splitRight, blockSwap] at h
          rw [dite_eq_right (by omega)] at h
          by_cases h2 : l ≤ l + k.val ∧ l + k.val < l + x
          · rw [dite_eq_left h2] at h; simp only [w, decide_eq_true_eq] at h; omega
          · rw [dite_eq_right h2] at h; simp only [w, decide_eq_true_eq] at h
            rw [Finset.mem_range]; omega
        · intro k1 hk1 k2 hk2 h
          have h1 := (Finset.mem_filter.mp hk1).2; have h2 := (Finset.mem_filter.mp hk2).2
          simp only [splitRight, blockSwap] at h1 h2
          rw [dite_eq_right (by omega)] at h1 h2
          have hk1x : x ≤ k1.val := by
            by_contra hlt; rw [dite_eq_left (by omega)] at h1; simp only [w, decide_eq_true_eq] at h1; omega
          have hk2x : x ≤ k2.val := by
            by_contra hlt; rw [dite_eq_left (by omega)] at h2; simp only [w, decide_eq_true_eq] at h2; omega
          exact Fin.ext (by omega)
        · intro n hn; rw [Finset.mem_range] at hn
          refine ⟨⟨x + n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
          simp only [splitRight, blockSwap]
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          simp only [w, decide_eq_true_eq]; omega
      · exact Finset.card_range row.2.val
    refine ⟨m, ?_⟩
    rw [theorem3c_extreme_ray_braid l hl q hq0 hq1 m]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, ite_eq_right hne, smul_eq_mul,
      mul_zero, sub_zero, simConj, Matrix.of_apply, fusedBraid, fusedMatEl, hm_val]
    apply mul_pos (qBinom_pos hq0 hxl)
    apply mul_pos (zpow_pos hq0 _)
    have hterm_pos :
        0 < twoKet l q row (blockSwap l x hxl w) * rectBraid l x q (blockSwap l x hxl w) w *
          twoKetNorm l q col w :=
      mul_pos (mul_pos (twoKet_pos_of_weights hq0 row _ hwtL' hwtR')
        (rectBraid_blockSwap_pos hxl hq0 hq1 w))
        (twoKetNorm_pos_of_weights hq0 col w hwtL hwtR)
    have hle1 :
        twoKet l q row (blockSwap l x hxl w) * rectBraid l x q (blockSwap l x hxl w) w *
            twoKetNorm l q col w ≤
          ∑ u : SpinBasis (2 * l),
            twoKet l q row (blockSwap l x hxl w) * rectBraid l x q (blockSwap l x hxl w) u *
              twoKetNorm l q col u :=
      Finset.single_le_sum
        (f := fun u => twoKet l q row (blockSwap l x hxl w) * rectBraid l x q (blockSwap l x hxl w) u *
          twoKetNorm l q col u)
        (fun u _ =>
          mul_nonneg (mul_nonneg (twoKet_nonneg_pos hq0 row _) (rectBraid_nonneg hq0 hq1 _ u))
            (twoKetNorm_nonneg_pos hq0 col u)) (Finset.mem_univ w)
    have hle2 :
        (∑ u : SpinBasis (2 * l),
            twoKet l q row (blockSwap l x hxl w) * rectBraid l x q (blockSwap l x hxl w) u *
              twoKetNorm l q col u) ≤
          ∑ u' : SpinBasis (2 * l), ∑ u : SpinBasis (2 * l),
            twoKet l q row u' * rectBraid l x q u' u * twoKetNorm l q col u :=
      Finset.single_le_sum
        (f := fun u' => ∑ u : SpinBasis (2 * l),
          twoKet l q row u' * rectBraid l x q u' u * twoKetNorm l q col u)
        (fun u' _ => Finset.sum_nonneg (fun u _ =>
          mul_nonneg (mul_nonneg (twoKet_nonneg_pos hq0 row u') (rectBraid_nonneg hq0 hq1 u' u))
            (twoKetNorm_nonneg_pos hq0 col u))) (Finset.mem_univ (blockSwap l x hxl w))
    linarith

/-! ### Theorem 3: Exact Simplicial Positivity Cone Theorem -/

private theorem theorem3_q_le_one (l : ℕ) (hl : 1 ≤ l) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (c : Fin l → ℝ) :
    (IsMarkovGen (combM l q c) ↔ ∀ i : Fin l, 0 ≤ L_top l i c q) ∧
    (IsStrictlyPosGen (combM l q c) ↔ ∀ i : Fin l, 0 < L_top l i c q) ∧
    (c = ∑ m : Fin l, L_top l m c q • extremeRay l q m) := by
  have hexp : c = ∑ m : Fin l, L_top l m c q • extremeRay l q m :=
    conical_expansion_of_L_top l hl q hq0 c
  have hMexp : combM l q c = ∑ m : Fin l, L_top l m c q • combM l q (extremeRay l q m) := by
    conv_lhs => rw [hexp]
    rw [combM_sum]
    apply Finset.sum_congr rfl; intro m _; exact combM_smul l q _ _
  have hmarkov : IsMarkovGen (combM l q c) ↔ ∀ i : Fin l, 0 ≤ L_top l i c q := by
    constructor
    · intro hM i
      have hbd := exact_top_row_boundary l hl q hq0 c i
      have hne : ((⟨0, by omega⟩, ⟨l, by omega⟩) : TwoSite l) ≠
          (⟨i.val + 1, by omega⟩, ⟨l - 1 - i.val, by omega⟩) := by
        intro h; have := congrArg (fun p : TwoSite l => p.1.val) h; dsimp at this; omega
      have hge := hM.2.1 _ _ hne
      rw [hbd] at hge
      have hpref : 0 < q ^ ((i.val + 1) * (2 * l - 1 - i.val)) / qBinom q l (i.val + 1) :=
        div_pos (pow_pos hq0 _) (qBinom_pos hq0 i.isLt)
      exact nonneg_of_mul_nonneg_right hge hpref
    · intro hL
      have hcol : ∀ col : TwoSite l, ∑ row : TwoSite l, combM l q c row col = 0 :=
        combM_zero_col_sum l hl q hq0 c
      have hoff : ∀ row col : TwoSite l, row ≠ col → 0 ≤ combM l q c row col := by
        intro row col hne
        rw [hMexp]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        exact Finset.sum_nonneg (fun m _ =>
          mul_nonneg (hL m) (extremeRay_offdiag_nonneg l hl hq0 hq1 m row col hne))
      have hdiag : ∀ col : TwoSite l, combM l q c col col ≤ 0 := by
        intro col
        have hsum := hcol col
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ col)] at hsum
        have hrest : 0 ≤ ∑ row ∈ Finset.univ.erase col, combM l q c row col :=
          Finset.sum_nonneg (fun row hr => hoff row col (Finset.mem_erase.mp hr).1)
        linarith
      exact ⟨hcol, hoff, hdiag⟩
  have hstrict : IsStrictlyPosGen (combM l q c) ↔ ∀ i : Fin l, 0 < L_top l i c q := by
    constructor
    · intro hS i
      have hbd := exact_top_row_boundary l hl q hq0 c i
      have hpc : IsParticleConservingOffDiag ((⟨0, by omega⟩, ⟨l, by omega⟩) : TwoSite l)
          (⟨i.val + 1, by omega⟩, ⟨l - 1 - i.val, by omega⟩) := by
        refine ⟨by dsimp; omega, ?_⟩
        intro h; have := congrArg (fun p : TwoSite l => p.1.val) h; dsimp at this; omega
      have hpos := hS.2.1 _ _ hpc
      rw [hbd] at hpos
      have hpref : 0 < q ^ ((i.val + 1) * (2 * l - 1 - i.val)) / qBinom q l (i.val + 1) :=
        div_pos (pow_pos hq0 _) (qBinom_pos hq0 i.isLt)
      exact pos_of_mul_pos_right hpos (le_of_lt hpref)
    · intro hL
      have hM : IsMarkovGen (combM l q c) := hmarkov.mpr (fun i => le_of_lt (hL i))
      have hoff_pos : ∀ row col : TwoSite l, IsParticleConservingOffDiag row col →
          0 < combM l q c row col := by
        intro row col hpc
        obtain ⟨m₀, hm₀⟩ := extremeRay_offdiag_pos_witness l hl hq0 hq1 row col hpc
        rw [hMexp]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        calc 0 < L_top l m₀ c q * combM l q (extremeRay l q m₀) row col := mul_pos (hL m₀) hm₀
          _ ≤ ∑ m : Fin l, L_top l m c q * combM l q (extremeRay l q m) row col :=
            Finset.single_le_sum (fun m _ =>
              mul_nonneg (le_of_lt (hL m))
                (extremeRay_offdiag_nonneg l hl hq0 hq1 m row col hpc.2))
              (Finset.mem_univ m₀)
      have hdiag_neg : ∀ col : TwoSite l,
          (col.1.val, col.2.val) ≠ (0, 0) →
          (col.1.val, col.2.val) ≠ (l, l) →
          combM l q c col col < 0 := by
        intro col h0 hl'
        have hsum := hM.1 col
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ col)] at hsum
        have hex : ∃ row₀ : TwoSite l, IsParticleConservingOffDiag row₀ col := by
          by_cases h1 : col.1.val < l ∧ 0 < col.2.val
          · refine ⟨(⟨col.1.val + 1, by omega⟩, ⟨col.2.val - 1, by omega⟩), by dsimp; omega, ?_⟩
            intro h; have := congrArg (fun p : TwoSite l => p.1.val) h; dsimp at this; omega
          · by_cases h2 : 0 < col.1.val ∧ col.2.val < l
            · refine ⟨(⟨col.1.val - 1, by omega⟩, ⟨col.2.val + 1, by omega⟩), by dsimp; omega, ?_⟩
              intro h; have := congrArg (fun p : TwoSite l => p.1.val) h; dsimp at this; omega
            · exfalso
              have hc1 : col.1.val ≤ l := Nat.lt_succ_iff.mp col.1.isLt
              have hc2 : col.2.val ≤ l := Nat.lt_succ_iff.mp col.2.isLt
              by_cases hz1 : col.1.val = 0
              · have hz2 : col.2.val = 0 := by omega
                apply h0; exact Prod.ext hz1 hz2
              · have hl1 : col.1.val = l := by omega
                have hl2 : col.2.val = l := by omega
                apply hl'; exact Prod.ext hl1 hl2
        obtain ⟨row₀, hpc₀⟩ := hex
        have hmem : row₀ ∈ Finset.univ.erase col :=
          Finset.mem_erase.mpr ⟨hpc₀.2, Finset.mem_univ row₀⟩
        have hrest_pos : 0 < ∑ row ∈ Finset.univ.erase col, combM l q c row col :=
          lt_of_lt_of_le (hoff_pos row₀ col hpc₀)
            (Finset.single_le_sum (fun row hr => hM.2.1 row col (Finset.mem_erase.mp hr).1) hmem)
        linarith
      exact ⟨hM, hoff_pos, hdiag_neg⟩
  exact ⟨hmarkov, hstrict, hexp⟩

/-- Theorem 3 (Exact Simplicial Positivity Cone Theorem, uniform for all `l ≥ 1` and `q > 0`). -/
theorem theorem3_simplicial_positivity_cone (l : ℕ) (hl : 1 ≤ l) (q : ℝ) (hq : 0 < q)
    (c : Fin l → ℝ) :
    let qt := min q q⁻¹
    (IsMarkovGen (combM l q c) ↔ ∀ i : Fin l, 0 ≤ L_top l i c qt) ∧
    (IsStrictlyPosGen (combM l q c) ↔ ∀ i : Fin l, 0 < L_top l i c qt) ∧
    (c = ∑ m : Fin l, L_top l m c qt • extremeRay l qt m) := by
  dsimp only
  by_cases hq1 : q ≤ 1
  · have hqle : q ≤ q⁻¹ := by
      have h1 : 1 ≤ q⁻¹ := (one_le_inv₀ hq).mpr hq1
      linarith
    rw [min_eq_left hqle]
    exact theorem3_q_le_one l hl q hq hq1 c
  · have hqgt : 1 < q := lt_of_not_ge hq1
    have hinv0 : 0 < q⁻¹ := inv_pos.mpr hq
    have hinv1 : q⁻¹ ≤ 1 := (inv_le_one₀ hq).mpr (le_of_lt hqgt)
    have hqle : q⁻¹ ≤ q := by linarith
    rw [min_eq_right hqle]
    have hswap := cor2_4_q_inv_swap l hl q hq c
    have hM := (isMarkovGen_iff_swap (combM l q c)).symm
    have hS := (isStrictlyPosGen_iff_swap (combM l q c)).symm
    rw [← hswap] at hM hS
    have hres := theorem3_q_le_one l hl q⁻¹ hinv0 hinv1 c
    exact ⟨hM.trans hres.1, hS.trans hres.2.1, hres.2.2⟩

/-- Irredundancy of every top-row facet inequality `L_top l i c qt ≥ 0` in Theorem 3:
for each `i : Fin l`, there exists `c` violating only the `i`-th top-row facet while strictly
satisfying all other `l - 1` top-row facets, and failing `IsMarkovGen`. -/
theorem theorem3_irredundancy (l : ℕ) (hl : 1 ≤ l) (q : ℝ) (hq : 0 < q) (i : Fin l) :
    let qt := min q q⁻¹
    ∃ c : Fin l → ℝ,
      L_top l i c qt < 0 ∧
      (∀ j : Fin l, j ≠ i → 0 < L_top l j c qt) ∧
      ¬ IsMarkovGen (combM l q c) := by
  dsimp only
  set qt := min q q⁻¹
  have hqt : 0 < qt := lt_min hq (inv_pos.mpr hq)
  let c : Fin l → ℝ := (-1 : ℝ) • extremeRay l qt i + ∑ j ∈ Finset.univ.erase i, extremeRay l qt j
  refine ⟨c, ?_, ?_, ?_⟩
  · have hval : L_top l i c qt = -1 := by
      dsimp only [c]
      rw [L_top_add, L_top_smul, L_top_sum, lemma5_1_top_duality l hl qt hqt i i, ite_eq_left rfl]
      have hrest : ∑ j ∈ Finset.univ.erase i, L_top l i (extremeRay l qt j) qt = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        rw [lemma5_1_top_duality l hl qt hqt i j, ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)]
      rw [hrest]; ring
    linarith
  · intro j hji
    have hval : L_top l j c qt = 1 := by
      dsimp only [c]
      rw [L_top_add, L_top_smul, L_top_sum, lemma5_1_top_duality l hl qt hqt j i, ite_eq_right hji]
      have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      rw [Finset.sum_eq_single j]
      · rw [lemma5_1_top_duality l hl qt hqt j j, ite_eq_left rfl]; ring
      · intro k _ hkj
        rw [lemma5_1_top_duality l hl qt hqt j k, ite_eq_right (Ne.symm hkj)]
      · intro h; exact False.elim (h hmem)
    linarith
  · intro hM
    have hge := ((theorem3_simplicial_positivity_cone l hl q hq c).1.mp hM) i
    have hval : L_top l i c qt = -1 := by
      dsimp only [c]
      rw [L_top_add, L_top_smul, L_top_sum, lemma5_1_top_duality l hl qt hqt i i, ite_eq_left rfl]
      have hrest : ∑ j ∈ Finset.univ.erase i, L_top l i (extremeRay l qt j) qt = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        rw [lemma5_1_top_duality l hl qt hqt i j, ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)]
      rw [hrest]; ring
    linarith

/-- Redundancy of all lower boundary facets: every `c` in the positivity cone automatically
satisfies `0 ≤ L_si l s i c qt` for every `0 ≤ s < l` and `0 ≤ i < l - s`. -/
theorem theorem3_lower_facets_redundant (l : ℕ) (hl : 1 ≤ l) (q : ℝ) (hq : 0 < q)
    (c : Fin l → ℝ) (hcone : ∀ m : Fin l, 0 ≤ L_top l m c (min q q⁻¹))
    (s i : ℕ) (hs : s < l) (hi : i < l - s) :
    0 ≤ L_si l s i c (min q q⁻¹) := by
  set qt := min q q⁻¹
  have hqt : 0 < qt := lt_min hq (inv_pos.mpr hq)
  rw [conical_expansion_of_L_top l hl qt hqt c, L_si_sum]
  apply Finset.sum_nonneg
  intro m _
  rw [L_si_smul, lemma5_1_triangular_inversion l hl qt hqt m s i hs hi]
  apply mul_nonneg (hcone m)
  split_ifs
  · exact mul_nonneg (le_of_lt (zpow_pos hqt _)) (qBinom_nonneg hqt _ _)
  · exact le_refl 0

/-! ### Corollary 5.2: Isotropic `q = 1` hypergeometric block-swap kernel -/

private theorem card_spinBasis_weight (n k : ℕ) :
    (Finset.univ.filter (fun u : SpinBasis n => hammingWeight u = k)).card = n.choose k := by
  trans (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card
  · refine Finset.card_bij (fun u _ => Finset.univ.filter (fun i : Fin n => u i = true)) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hu).2⟩
    · intro u1 _ u2 _ heq
      ext i
      have hmem : i ∈ Finset.univ.filter (fun j : Fin n => u1 j = true) ↔
          i ∈ Finset.univ.filter (fun j : Fin n => u2 j = true) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases h1 : u1 i <;> cases h2 : u2 i <;> simp [h1, h2] at hmem ⊢
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨fun i => decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · unfold hammingWeight
        have hfeq : Finset.univ.filter (fun i : Fin n => decide (i ∈ S) = true) = S := by
          ext i; simp
        rw [hfeq, hS.2]
      · ext i; simp
  · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Four-block splitting `SpinBasis (2 * l) ≃ (O_L × I_L) × (I_R × O_R)` for `m' ≤ l`. -/
private def splitBlocks (l m' : ℕ) (hml : m' ≤ l) :
    SpinBasis (2 * l) ≃
      (SpinBasis (l - m') × SpinBasis m') × (SpinBasis m' × SpinBasis (l - m')) where
  toFun w :=
    ((fun k => w ⟨k.val, by omega⟩, fun k => w ⟨l - m' + k.val, by omega⟩),
     (fun k => w ⟨l + k.val, by omega⟩, fun k => w ⟨l + m' + k.val, by omega⟩))
  invFun p i :=
    if h1 : i.val < l - m' then p.1.1 ⟨i.val, h1⟩
    else if h2 : i.val < l then p.1.2 ⟨i.val - (l - m'), by omega⟩
    else if h3 : i.val < l + m' then p.2.1 ⟨i.val - l, by omega⟩
    else p.2.2 ⟨i.val - (l + m'), by omega⟩
  left_inv w := by
    ext i; dsimp
    split_ifs with h1 h2 h3
    · rfl
    · congr 1; ext; dsimp; omega
    · congr 1; ext; dsimp; omega
    · congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨⟨oL, iL⟩, ⟨iR, oR⟩⟩
    apply Prod.ext
    · apply Prod.ext
      · ext k; dsimp; rw [dite_eq_left k.isLt]
      · ext k; dsimp; rw [dite_eq_right (by omega), dite_eq_left (by omega)]; congr 1; ext; dsimp; omega
    · apply Prod.ext
      · ext k; dsimp; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 1; ext; dsimp; omega
      · ext k; dsimp; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
        congr 1; ext; dsimp; omega

private theorem hammingWeight_splitLeft_blocks {l m' : ℕ} (hml : m' ≤ l)
    (oL : SpinBasis (l - m')) (iL iR : SpinBasis m') (oR : SpinBasis (l - m')) :
    hammingWeight (splitLeft ((splitBlocks l m' hml).symm ((oL, iL), (iR, oR)))) =
      hammingWeight oL + hammingWeight iL := by
  let w := (splitBlocks l m' hml).symm ((oL, iL), (iR, oR))
  let emb1 : Fin (l - m') ↪ Fin l :=
    ⟨fun k => ⟨k.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let emb2 : Fin m' ↪ Fin l :=
    ⟨fun k => ⟨l - m' + k.val, by omega⟩,
     fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hdisj : Disjoint ((Finset.univ.filter (fun k : Fin (l - m') => oL k = true)).map emb1)
      ((Finset.univ.filter (fun k : Fin m' => iL k = true)).map emb2) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    rcases Finset.mem_map.mp hk1 with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hk2 with ⟨b, _, h⟩
    have hv : (emb1 a).val = (emb2 b).val := congrArg Fin.val h.symm
    change a.val = l - m' + b.val at hv
    omega
  have hunion : Finset.univ.filter (fun k : Fin l => splitLeft w k = true) =
      (Finset.univ.filter (fun k : Fin (l - m') => oL k = true)).map emb1 ∪
      (Finset.univ.filter (fun k : Fin m' => iL k = true)).map emb2 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
    constructor
    · intro hk
      dsimp only [splitLeft, w, splitBlocks, Equiv.coe_fn_symm_mk] at hk
      by_cases h1 : k.val < l - m'
      · rw [dite_eq_left h1] at hk; left; exact ⟨⟨k.val, h1⟩, hk, by ext; rfl⟩
      · rw [dite_eq_right h1, dite_eq_left k.isLt] at hk; right
        refine ⟨⟨k.val - (l - m'), by omega⟩, hk, ?_⟩
        apply Fin.ext; change l - m' + (k.val - (l - m')) = k.val; omega
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · change (if h1 : a.val < l - m' then oL ⟨a.val, h1⟩ else _) = true
        rw [dite_eq_left a.isLt]; exact ha
      · change (if h1 : l - m' + b.val < l - m' then oL ⟨l - m' + b.val, h1⟩
          else if h2 : l - m' + b.val < l then iL ⟨l - m' + b.val - (l - m'), _⟩ else _) = true
        have hn1 : ¬ (l - m' + b.val < l - m') := by omega
        have h2 : l - m' + b.val < l := by omega
        rw [dite_eq_right hn1, dite_eq_left h2]
        convert hb using 2; ext; dsimp; omega
  unfold hammingWeight
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private theorem hammingWeight_splitRight_blocks {l m' : ℕ} (hml : m' ≤ l)
    (oL : SpinBasis (l - m')) (iL iR : SpinBasis m') (oR : SpinBasis (l - m')) :
    hammingWeight (splitRight ((splitBlocks l m' hml).symm ((oL, iL), (iR, oR)))) =
      hammingWeight iR + hammingWeight oR := by
  let w := (splitBlocks l m' hml).symm ((oL, iL), (iR, oR))
  let emb1 : Fin m' ↪ Fin l :=
    ⟨fun k => ⟨k.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let emb2 : Fin (l - m') ↪ Fin l :=
    ⟨fun k => ⟨m' + k.val, by omega⟩,
     fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hdisj : Disjoint ((Finset.univ.filter (fun k : Fin m' => iR k = true)).map emb1)
      ((Finset.univ.filter (fun k : Fin (l - m') => oR k = true)).map emb2) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    rcases Finset.mem_map.mp hk1 with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hk2 with ⟨b, _, h⟩
    have hv : (emb1 a).val = (emb2 b).val := congrArg Fin.val h.symm
    change a.val = m' + b.val at hv
    omega
  have hunion : Finset.univ.filter (fun k : Fin l => splitRight w k = true) =
      (Finset.univ.filter (fun k : Fin m' => iR k = true)).map emb1 ∪
      (Finset.univ.filter (fun k : Fin (l - m') => oR k = true)).map emb2 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
    constructor
    · intro hk
      dsimp only [splitRight, w, splitBlocks, Equiv.coe_fn_symm_mk] at hk
      rw [dite_eq_right (by omega), dite_eq_right (by omega)] at hk
      by_cases h3 : l + k.val < l + m'
      · rw [dite_eq_left h3] at hk; left
        exact ⟨⟨k.val, by omega⟩, by convert hk using 2; ext; dsimp; omega, by ext; rfl⟩
      · rw [dite_eq_right h3] at hk; right
        refine ⟨⟨k.val - m', by omega⟩, by convert hk using 2; ext; dsimp; omega, ?_⟩
        apply Fin.ext; change m' + (k.val - m') = k.val; omega
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · change (if h1 : l + a.val < l - m' then _ else if h2 : l + a.val < l then _
          else if h3 : l + a.val < l + m' then iR ⟨l + a.val - l, _⟩ else _) = true
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        convert ha using 2; ext; dsimp; omega
      · change (if h1 : l + (m' + b.val) < l - m' then _ else if h2 : l + (m' + b.val) < l then _
          else if h3 : l + (m' + b.val) < l + m' then _ else oR ⟨l + (m' + b.val) - (l + m'), _⟩) = true
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
        convert hb using 2; ext; dsimp; omega
  unfold hammingWeight
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private theorem blockSwap_blocks {l m' : ℕ} (hml : m' ≤ l)
    (oL : SpinBasis (l - m')) (iL iR : SpinBasis m') (oR : SpinBasis (l - m')) :
    blockSwap l m' hml ((splitBlocks l m' hml).symm ((oL, iL), (iR, oR))) =
      (splitBlocks l m' hml).symm ((oL, iR), (iL, oR)) := by
  ext i
  dsimp only [blockSwap, splitBlocks, Equiv.coe_fn_symm_mk]
  by_cases h1 : i.val < l - m'
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h1, dite_eq_left h1]
  · by_cases h2 : i.val < l
    · rw [dite_eq_left (by omega), dite_eq_right h1, dite_eq_left h2,
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; ext; dsimp; omega
    · by_cases h3 : i.val < l + m'
      · rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right h1, dite_eq_right h2, dite_eq_left h3,
          dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 1; ext; dsimp; omega
      · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right h1, dite_eq_right h2, dite_eq_right h3,
          dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]

/-- Corollary 5.2 (Eq. 5.6): Isotropic `q = 1` hypergeometric block-swap kernel for every extreme
ray `m : Fin l` and every particle-conserving off-diagonal transition `col → row`. -/
theorem cor5_2_q1_hypergeom_kernel (l : ℕ) (hl : 1 ≤ l) (m : Fin l)
    (row col : TwoSite l) (hoff : IsParticleConservingOffDiag row col) :
    combM l 1 (extremeRay l 1 m) row col =
      (l.choose (m.val + 1) : ℝ) *
        ∑ j ∈ Finset.range (m.val + 2), ∑ k ∈ Finset.range (m.val + 2),
          if j ≤ col.1.val ∧ k ≤ col.2.val ∧ (k : ℤ) - j = (row.1.val : ℤ) - col.1.val then
            (((m.val + 1).choose j * (l - (m.val + 1)).choose (col.1.val - j) : ℕ) : ℝ) /
              (l.choose col.1.val : ℝ) *
            ((((m.val + 1).choose k * (l - (m.val + 1)).choose (col.2.val - k) : ℕ) : ℝ) /
              (l.choose col.2.val : ℝ))
          else 0 := by
  let m' := m.val + 1
  have hml : m' ≤ l := m.isLt
  rw [theorem3c_extreme_ray_braid l hl 1 zero_lt_one le_rfl m]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, ite_eq_right hoff.2, smul_eq_mul,
    mul_zero, sub_zero, qBinom_at_one, simConj, Matrix.of_apply, one_zpow, one_mul,
    fusedBraid, fusedMatEl]
  congr 1
  -- Evaluate fusedBraid l m' 1 row col using rectBraid_at_one
  have hcollapse :
      ∑ w' : SpinBasis (2 * l), ∑ w : SpinBasis (2 * l),
          twoKet l 1 row w' * rectBraid l m' 1 w' w * twoKetNorm l 1 col w =
        ((l.choose col.1.val : ℝ)⁻¹ * (l.choose col.2.val : ℝ)⁻¹) *
          ∑ w : SpinBasis (2 * l),
            if hammingWeight (splitLeft (blockSwap l m' hml w)) = row.1.val ∧
               hammingWeight (splitRight (blockSwap l m' hml w)) = row.2.val ∧
               hammingWeight (splitLeft w) = col.1.val ∧
               hammingWeight (splitRight w) = col.2.val then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    simp_rw [rectBraid_at_one hml, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (blockSwap l m' hml w), ite_eq_left (Finset.mem_univ _)]
    unfold twoKet twoKetNorm ketNormCoeff ketCoeff
    simp only [Real.sqrt_one, one_zpow, qBinom_at_one]
    split_ifs <;> simp_all
  rw [hcollapse]
  rw [Fintype.sum_equiv (splitBlocks l m' hml) _ (fun p =>
    if hammingWeight (splitLeft (blockSwap l m' hml ((splitBlocks l m' hml).symm p))) = row.1.val ∧
       hammingWeight (splitRight (blockSwap l m' hml ((splitBlocks l m' hml).symm p))) = row.2.val ∧
       hammingWeight (splitLeft ((splitBlocks l m' hml).symm p)) = col.1.val ∧
       hammingWeight (splitRight ((splitBlocks l m' hml).symm p)) = col.2.val then (1 : ℝ) else 0)
    (fun w => by simp)]
  have hblocks :
      ∑ p : (SpinBasis (l - m') × SpinBasis m') × (SpinBasis m' × SpinBasis (l - m')),
          (if hammingWeight (splitLeft (blockSwap l m' hml ((splitBlocks l m' hml).symm p))) = row.1.val ∧
              hammingWeight (splitRight (blockSwap l m' hml ((splitBlocks l m' hml).symm p))) = row.2.val ∧
              hammingWeight (splitLeft ((splitBlocks l m' hml).symm p)) = col.1.val ∧
              hammingWeight (splitRight ((splitBlocks l m' hml).symm p)) = col.2.val
           then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.range (m' + 1), ∑ k ∈ Finset.range (m' + 1),
          if j ≤ col.1.val ∧ k ≤ col.2.val ∧ (k : ℤ) - j = (row.1.val : ℤ) - col.1.val then
            ((m'.choose j * (l - m').choose (col.1.val - j) : ℕ) : ℝ) *
              ((m'.choose k * (l - m').choose (col.2.val - k) : ℕ) : ℝ)
          else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hcond : ∀ (oL : SpinBasis (l - m')) (iL iR : SpinBasis m') (oR : SpinBasis (l - m')),
        (hammingWeight (splitLeft (blockSwap l m' hml ((splitBlocks l m' hml).symm ((oL, iL), (iR, oR))))) = row.1.val ∧
         hammingWeight (splitRight (blockSwap l m' hml ((splitBlocks l m' hml).symm ((oL, iL), (iR, oR))))) = row.2.val ∧
         hammingWeight (splitLeft ((splitBlocks l m' hml).symm ((oL, iL), (iR, oR)))) = col.1.val ∧
         hammingWeight (splitRight ((splitBlocks l m' hml).symm ((oL, iL), (iR, oR)))) = col.2.val) ↔
        (hammingWeight iL ≤ col.1.val ∧ hammingWeight iR ≤ col.2.val ∧
         (hammingWeight iR : ℤ) - hammingWeight iL = (row.1.val : ℤ) - col.1.val ∧
         hammingWeight oL = col.1.val - hammingWeight iL ∧
         hammingWeight oR = col.2.val - hammingWeight iR) := by
      intro oL iL iR oR
      rw [blockSwap_blocks hml, hammingWeight_splitLeft_blocks hml,
        hammingWeight_splitRight_blocks hml, hammingWeight_splitLeft_blocks hml,
        hammingWeight_splitRight_blocks hml]
      have hcons := hoff.1
      omega
    simp_rw [hcond]
    have hwt_le : ∀ u : SpinBasis m', hammingWeight u < m' + 1 := fun u => by
      unfold hammingWeight
      calc (Finset.univ.filter (fun i : Fin m' => u i = true)).card
          ≤ (Finset.univ : Finset (Fin m')).card := Finset.card_filter_le _ _
        _ = m' := Fintype.card_fin m'
        _ < m' + 1 := Nat.lt_succ_self m'
    rw [Finset.sum_comm]
    trans ∑ iL : SpinBasis m', ∑ iR : SpinBasis m',
        ∑ oL : SpinBasis (l - m'), ∑ oR : SpinBasis (l - m'),
          if hammingWeight iL ≤ col.1.val ∧ hammingWeight iR ≤ col.2.val ∧
             (hammingWeight iR : ℤ) - hammingWeight iL = (row.1.val : ℤ) - col.1.val ∧
             hammingWeight oL = col.1.val - hammingWeight iL ∧
             hammingWeight oR = col.2.val - hammingWeight iR
          then (1 : ℝ) else 0
    · apply Finset.sum_congr rfl; intro iL _
      rw [Finset.sum_comm]
    -- Evaluate inner ∑ oL, ∑ oR
    have hinner : ∀ iL iR : SpinBasis m',
        ∑ oL : SpinBasis (l - m'), ∑ oR : SpinBasis (l - m'),
            (if hammingWeight iL ≤ col.1.val ∧ hammingWeight iR ≤ col.2.val ∧
                (hammingWeight iR : ℤ) - hammingWeight iL = (row.1.val : ℤ) - col.1.val ∧
                hammingWeight oL = col.1.val - hammingWeight iL ∧
                hammingWeight oR = col.2.val - hammingWeight iR
             then (1 : ℝ) else 0) =
          if hammingWeight iL ≤ col.1.val ∧ hammingWeight iR ≤ col.2.val ∧
             (hammingWeight iR : ℤ) - hammingWeight iL = (row.1.val : ℤ) - col.1.val then
            ((l - m').choose (col.1.val - hammingWeight iL) : ℝ) *
              ((l - m').choose (col.2.val - hammingWeight iR) : ℝ)
          else 0 := by
      intro iL iR
      by_cases hc : hammingWeight iL ≤ col.1.val ∧ hammingWeight iR ≤ col.2.val ∧
          (hammingWeight iR : ℤ) - hammingWeight iL = (row.1.val : ℤ) - col.1.val
      · rw [ite_eq_left hc]
        trans ∑ oL : SpinBasis (l - m'),
            (if hammingWeight oL = col.1.val - hammingWeight iL then (1 : ℝ) else 0) *
            ∑ oR : SpinBasis (l - m'),
              (if hammingWeight oR = col.2.val - hammingWeight iR then (1 : ℝ) else 0)
        · apply Finset.sum_congr rfl; intro oL _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro oR _
          simp only [hc, true_and]
          by_cases h1 : hammingWeight oL = col.1.val - hammingWeight iL <;>
            by_cases h2 : hammingWeight oR = col.2.val - hammingWeight iR <;>
            simp [h1, h2]
        · rw [← Finset.sum_mul]
          have hc1 : (∑ oL : SpinBasis (l - m'),
              if hammingWeight oL = col.1.val - hammingWeight iL then (1 : ℝ) else 0) =
              ((l - m').choose (col.1.val - hammingWeight iL) : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_spinBasis_weight]
          have hc2 : (∑ oR : SpinBasis (l - m'),
              if hammingWeight oR = col.2.val - hammingWeight iR then (1 : ℝ) else 0) =
              ((l - m').choose (col.2.val - hammingWeight iR) : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_spinBasis_weight]
          rw [hc1, hc2]
      · rw [ite_eq_right hc]
        apply Finset.sum_eq_zero; intro oL _
        apply Finset.sum_eq_zero; intro oR _
        have hnot : ¬ (hammingWeight iL ≤ col.1.val ∧ hammingWeight iR ≤ col.2.val ∧
            (hammingWeight iR : ℤ) - hammingWeight iL = (row.1.val : ℤ) - col.1.val ∧
            hammingWeight oL = col.1.val - hammingWeight iL ∧
            hammingWeight oR = col.2.val - hammingWeight iR) := fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩
        rw [ite_eq_right hnot]
    simp_rw [hinner]
    -- Partition iL and iR by their hamming weights into Finset.range (m' + 1)
    have hfib : ∀ (f : ℕ → ℝ),
        ∑ u : SpinBasis m', f (hammingWeight u) =
          ∑ j ∈ Finset.range (m' + 1), (m'.choose j : ℝ) * f j := by
      intro f
      rw [← Finset.sum_fiberwise_of_maps_to (g := hammingWeight)
        (fun u _ => Finset.mem_range.mpr (hwt_le u))]
      apply Finset.sum_congr rfl; intro j _
      trans ∑ _u ∈ Finset.univ.filter (fun u : SpinBasis m' => hammingWeight u = j), f j
      · apply Finset.sum_congr rfl; intro u hu; rw [(Finset.mem_filter.mp hu).2]
      · rw [Finset.sum_const, nsmul_eq_mul, card_spinBasis_weight]
    trans ∑ iL : SpinBasis m', ∑ k ∈ Finset.range (m' + 1), (m'.choose k : ℝ) *
        if hammingWeight iL ≤ col.1.val ∧ k ≤ col.2.val ∧
           (k : ℤ) - hammingWeight iL = (row.1.val : ℤ) - col.1.val then
          ((l - m').choose (col.1.val - hammingWeight iL) : ℝ) * ((l - m').choose (col.2.val - k) : ℝ)
        else 0
    · apply Finset.sum_congr rfl; intro iL _
      exact hfib (fun k =>
        if hammingWeight iL ≤ col.1.val ∧ k ≤ col.2.val ∧
           (k : ℤ) - hammingWeight iL = (row.1.val : ℤ) - col.1.val then
          ((l - m').choose (col.1.val - hammingWeight iL) : ℝ) * ((l - m').choose (col.2.val - k) : ℝ)
        else 0)
    rw [hfib (fun j => ∑ k ∈ Finset.range (m' + 1), (m'.choose k : ℝ) *
      if j ≤ col.1.val ∧ k ≤ col.2.val ∧ (k : ℤ) - j = (row.1.val : ℤ) - col.1.val then
        ((l - m').choose (col.1.val - j) : ℝ) * ((l - m').choose (col.2.val - k) : ℝ)
      else 0)]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    split_ifs <;> push_cast <;> ring
  rw [hblocks, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  split_ifs
  · field_simp
    ring
  · ring

end MatsuiMultistateASEP
