import OMAStatements.S_mo_237817

namespace OMA.P_mo_237817

open OMA.S_mo_237817

theorem shift_pow_entry {R : Type} [Semiring R] {n : ℕ} (k : ℕ) (i j : Fin n) :
    (shift R n ^ k) i j = if j.val = i.val + k then 1 else 0 := by
  induction k generalizing j with
  | zero =>
      rw [pow_zero, Matrix.one_apply, Nat.add_zero]
      have h : i = j ↔ j.val = i.val := Fin.ext_iff.trans eq_comm
      simp only [h]
  | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      simp only [ih]
      simp only [shift, Matrix.of_apply]
      split
      · rename_i h
        let t : Fin n := ⟨i.val + k, by have := j.isLt; omega⟩
        have ht : t.val = i.val + k := rfl
        have hj : j.val = t.val + 1 := by omega
        rw [Finset.sum_eq_single t]
        · simp [ht, hj]
        · intro b _ hbt
          have hb : b.val ≠ i.val + k := fun he => hbt (Fin.ext (he.trans ht.symm))
          simp [hb]
        · simp
      · rename_i h
        apply Finset.sum_eq_zero
        intro b _
        by_cases hb : b.val = i.val + k
        · have hb' : j.val ≠ b.val + 1 := by omega
          simp only [if_pos hb, if_neg hb', mul_zero]
        · simp [hb]

theorem shift_pow_eq_zero {R : Type} [Semiring R] {n k : ℕ} (h : n ≤ k) :
    shift R n ^ k = 0 := by
  ext i j
  have hj : j.val ≠ i.val + k := by have := j.isLt; omega
  simp only [shift_pow_entry, hj, if_false, Matrix.zero_apply]

theorem mulLeft_pow_apply {R A : Type} [CommRing R] [Ring A] [Algebra R A]
    (e X : A) (k : ℕ) : (LinearMap.mulLeft R e ^ k) X = e ^ k * X := by
  induction k with
  | zero => simp [Module.End.one_apply]
  | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, LinearMap.mulLeft_apply, ih, pow_succ', mul_assoc]

theorem mulRight_pow_apply {R A : Type} [CommRing R] [Ring A] [Algebra R A]
    (e X : A) (k : ℕ) : (LinearMap.mulRight R e ^ k) X = X * e ^ k := by
  induction k with
  | zero => simp [Module.End.one_apply]
  | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, LinearMap.mulRight_apply, ih, pow_succ, mul_assoc]

theorem adjoint_iterate_sum {R : Type} [CommRing R] {n : ℕ}
    (e X : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (ad e)^[k] X =
      ∑ i ∈ Finset.range (k + 1),
        ((k.choose i : R) * (-1 : R) ^ (k - i)) • (e ^ i * X * e ^ (k - i)) := by
  let L := LinearMap.mulLeft R e
  let D := LinearMap.mulRight R (-e)
  have hc : Commute L D := by
    apply LinearMap.ext
    intro Y
    change e * (Y * -e) = (e * Y) * -e
    exact (mul_assoc _ _ _).symm
  have he : ⇑(L + D) = ad e := by
    funext Y
    change e * Y + Y * -e = e * Y - Y * e
    rw [mul_neg, sub_eq_add_neg]
  rw [← he, ← Module.End.pow_apply, hc.add_pow, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.End.mul_apply, Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul R,
    LinearMap.map_smul, Module.End.mul_apply]
  change (k.choose i : R) •
    ((LinearMap.mulLeft R e ^ i) ((LinearMap.mulRight R (-e) ^ (k - i)) X)) = _
  rw [mulLeft_pow_apply, mulRight_pow_apply, ← mul_assoc]
  have hneg : (-e) ^ (k - i) = (-1 : R) ^ (k - i) • e ^ (k - i) := by
    conv_lhs => rw [← neg_one_smul R e, smul_pow]
  rw [hneg, Matrix.mul_smul, smul_smul]

theorem rational_top (n : ℕ) (hn : 2 ≤ n) :
    ∃ X : Matrix (Fin n) (Fin n) ℚ,
      X.trace = 0 ∧ (ad (shift ℚ n))^[2 * n - 2] X ≠ 0 := by
  let low : Fin n := ⟨0, by omega⟩
  let high : Fin n := ⟨n - 1, by omega⟩
  let X := Matrix.single high low (1 : ℚ)
  have hne : high ≠ low := by
    intro h
    have hv := congrArg Fin.val h
    change n - 1 = 0 at hv
    omega
  refine ⟨X, ?_, ?_⟩
  · change (∑ i : Fin n, Matrix.single high low (1 : ℚ) i i) = 0
    apply Finset.sum_eq_zero
    intro i _
    have hi : ¬ (high = i ∧ low = i) := fun h => hne (h.1.trans h.2.symm)
    simp [hi]
  · let B := shift ℚ n ^ (n - 1)
    have hrow (j : Fin n) : B low j = if j = high then 1 else 0 := by
      have hh : (j.val = low.val + (n - 1)) ↔ j = high := by
        simp [low, high, Fin.ext_iff]
      simp only [B, shift_pow_entry, hh]
    have hcol (i : Fin n) : B i high = if i = low then 1 else 0 := by
      have hh : (high.val = i.val + (n - 1)) ↔ i = low := by
        rw [Fin.ext_iff]
        change n - 1 = i.val + (n - 1) ↔ i.val = 0
        omega
      simp only [B, shift_pow_entry, hh]
    have hentry : (B * X * B) low high = 1 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single low]
      · simp only [hcol]
        rw [Matrix.mul_apply, Finset.sum_eq_single high]
        · simp [hrow, X, Matrix.single_apply_same]
        · intro i _ hi
          simp [hrow, hi]
        · simp
      · intro i _ hi
        simp [hcol, hi]
      · simp
    rw [adjoint_iterate_sum, Finset.sum_eq_single_of_mem (n - 1) (by
      rw [Finset.mem_range]
      omega)]
    · rw [show 2 * n - 2 - (n - 1) = n - 1 by omega]
      intro hzero
      have hz := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M low high) hzero
      change (((((2 * n - 2).choose (n - 1) : ℕ) : ℚ) * (-1 : ℚ) ^ (n - 1)) •
        (B * X * B)) low high = 0 at hz
      rw [Matrix.smul_apply, hentry, smul_eq_mul, mul_one] at hz
      have hchoose : ((2 * n - 2).choose (n - 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
      exact (mul_ne_zero hchoose (pow_ne_zero _ (by norm_num))) hz
    · intro i _ hi
      by_cases hil : n ≤ i
      · rw [shift_pow_eq_zero hil, zero_mul, zero_mul, smul_zero]
      · have hir : n ≤ 2 * n - 2 - i := by omega
        rw [shift_pow_eq_zero hir, mul_zero, smul_zero]

end OMA.P_mo_237817

open OMA.S_mo_237817 OMA.P_mo_237817

theorem OMA.solution : type_of% @OMA.S_mo_237817.main := by
  constructor
  · intro n hn
    refine ⟨?_, rational_top n hn⟩
    intro X _
    rw [adjoint_iterate_sum]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hil : n ≤ i
    · rw [shift_pow_eq_zero hil, zero_mul, zero_mul, smul_zero]
    · have hir : n ≤ 2 * n - 1 - i := by omega
      rw [shift_pow_eq_zero hir, mul_zero, smul_zero]
  · intro n p _ hp hnp X _
    rw [adjoint_iterate_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst i
      rw [Nat.sub_zero, shift_pow_eq_zero hnp, mul_zero, smul_zero]
    by_cases hip : i = p
    · subst i
      rw [shift_pow_eq_zero hnp, zero_mul, zero_mul, smul_zero]
    have hd : p ∣ p.choose i := hp.dvd_choose (by omega) (by omega) le_rfl
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul, zero_smul]
