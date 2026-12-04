module

public import OriginalClaim

@[expose] public section

open OMA.S_mo_135626

namespace OMA.H135626

-- Every rational center in the old interval admits a smaller interval to its right.
lemma shrink_for_rational {κ l u : ℝ} (h : l < u) :
    ∃ r : ℚ, ∃ v : ℝ, l < (r : ℝ) ∧ (r : ℝ) < v ∧ v ≤ u ∧
      ∀ x : ℝ, (r : ℝ) < x → x < v → IsRothApproximation κ x r := by
  obtain ⟨r, hl, hu⟩ := exists_rat_btwn h
  have hp : 0 < (r.den : ℝ) ^ (-κ) := Real.rpow_pos_of_pos (by exact_mod_cast r.den_pos) _
  refine ⟨r, min u ((r : ℝ) + (r.den : ℝ) ^ (-κ)), hl,
    lt_min hu (lt_add_of_pos_right _ hp), min_le_left _ _, ?_⟩
  intro x hx hv
  rw [IsRothApproximation, abs_of_pos (sub_pos.mpr hx)]
  exact sub_lt_iff_lt_add'.mpr (hv.trans_le (min_le_right _ _))

lemma rational_window (κ : ℝ) (N : ℕ) :
    ∃ l u : ℝ, 0 ≤ l ∧ l < u ∧ u ≤ 1 ∧
      ∃ r : Fin N → ℚ, Function.Injective r ∧
        ∀ i, (r i : ℝ) ≤ l ∧ ∀ x : ℝ, l < x → x < u → IsRothApproximation κ x (r i) := by
  induction N with
  | zero =>
      exact ⟨0, 1, le_rfl, zero_lt_one, le_rfl, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
      obtain ⟨l, u, hl, hlu, hu, r, hrin, hr⟩ := ih
      obtain ⟨q, v, hlq, hqv, hvu, hq⟩ := shrink_for_rational (κ := κ) hlu
      have hne (i : Fin n) : q ≠ r i := by
        intro e
        exact (not_lt_of_ge (hr i).1) (e ▸ hlq)
      refine ⟨q, v, hl.trans hlq.le, hqv, hvu.trans hu, Fin.cons q r, ?_, ?_⟩
      · intro i j hij
        induction i using Fin.cases <;> induction j using Fin.cases
        · rfl
        · exact (hne _ (by simpa using hij)).elim
        · exact (hne _ (by simpa using hij.symm)).elim
        · exact congrArg Fin.succ (hrin (by simpa using hij))
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using And.intro le_rfl hq
        · simp only [Fin.cons_succ]
          exact ⟨(hr j).1.trans hlq.le, fun x hx hxv => (hr j).2 x (hlq.trans hx) (hxv.trans_le hvu)⟩

lemma sqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma one_lt_sqrt_two : 1 < Real.sqrt 2 := by
  nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]

lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]

lemma sqrt_unit_pow (n : ℕ) :
    ∃ a b : ℤ, (Real.sqrt 2 - 1) ^ n = (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
  induction n with
  | zero => exact ⟨1, 0, by simp⟩
  | succ n ih =>
      obtain ⟨a, b, hab⟩ := ih
      refine ⟨2 * b - a, a - b, ?_⟩
      rw [pow_succ, hab]
      push_cast
      linear_combination (b : ℝ) * sqrt_two_sq

lemma lattice_in_interval {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ 1) (T : ℝ) :
    ∃ a b : ℤ, b ≠ 0 ∧ l < (a : ℝ) + (b : ℝ) * Real.sqrt 2 ∧
      (a : ℝ) + (b : ℝ) * Real.sqrt 2 < u ∧ T < |(a : ℝ) - (b : ℝ) * Real.sqrt 2| := by
  -- Making both coefficients multiples of m forces the nonzero coefficient to be large.
  obtain ⟨m, hm⟩ := exists_int_gt (max T 0 + 1)
  have hm0 : 0 < (m : ℝ) := by linarith [le_max_right T 0]
  have hunit0 : 0 < Real.sqrt 2 - 1 := sub_pos.mpr one_lt_sqrt_two
  have hunit1 : Real.sqrt 2 - 1 < 1 := by linarith [sqrt_two_lt_two]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (Real.sqrt 2 - 1) ^ n < (u - l) / (m : ℝ) := by
    exact exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hlu) hm0) hunit1
  obtain ⟨x, y, hxy⟩ := sqrt_unit_pow n
  let step : ℝ := (m : ℝ) * (Real.sqrt 2 - 1) ^ n
  have hs0 : 0 < step := mul_pos hm0 (pow_pos hunit0 _)
  have hslt : step < u - l := (lt_div_iff₀' hm0).mp hn
  -- Consecutive multiples of the step are closer than the width of the interval.
  let k : ℤ := ⌊l / step⌋ + 1
  have hkl : l < (k : ℝ) * step := by
    apply (div_lt_iff₀ hs0).mp
    simpa only [k, Int.cast_add, Int.cast_one] using Int.lt_floor_add_one (l / step)
  have hku : (k : ℝ) * step < u := by
    have hk : (k : ℝ) ≤ l / step + 1 := by
      simpa only [k, Int.cast_add, Int.cast_one] using
        add_le_add (Int.floor_le (l / step)) (le_refl (1 : ℝ))
    have h := mul_le_mul_of_nonneg_right hk hs0.le
    rw [add_mul, div_mul_cancel₀ _ hs0.ne', one_mul] at h
    linarith
  let a : ℤ := k * m * x
  let b : ℤ := m * (k * y)
  have heq : (a : ℝ) + (b : ℝ) * Real.sqrt 2 = (k : ℝ) * step := by
    simp only [a, b, step, hxy, Int.cast_mul]
    ring
  have ha0 : 0 < (a : ℝ) + (b : ℝ) * Real.sqrt 2 := hl.trans_lt (heq.symm ▸ hkl)
  have ha1 : (a : ℝ) + (b : ℝ) * Real.sqrt 2 < 1 := (heq.symm ▸ hku).trans_le hu
  have hb : b ≠ 0 := by
    intro h
    simp only [h, Int.cast_zero, zero_mul, add_zero] at ha0 ha1
    have h0 : 0 < a := by exact_mod_cast ha0
    have h1 : a < 1 := by exact_mod_cast ha1
    omega
  have hky : k * y ≠ 0 := by
    intro h
    exact hb (by simp [b, h])
  have habsky : (1 : ℤ) ≤ |k * y| := by
    have h := abs_pos.mpr hky
    omega
  have hmb : (m : ℝ) ≤ |(b : ℝ)| := by
    have hmZ : 0 ≤ m := by exact_mod_cast hm0.le
    have h : m ≤ |b| := by
      change m ≤ |m * (k * y)|
      rw [abs_mul, abs_of_nonneg hmZ]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left habsky hmZ
    exact_mod_cast h
  refine ⟨a, b, hb, heq.symm ▸ hkl, heq.symm ▸ hku, ?_⟩
  have h := abs_sub ((a : ℝ) + (b : ℝ) * Real.sqrt 2) ((a : ℝ) - (b : ℝ) * Real.sqrt 2)
  rw [show (a : ℝ) + (b : ℝ) * Real.sqrt 2 - ((a : ℝ) - (b : ℝ) * Real.sqrt 2) =
    2 * (b : ℝ) * Real.sqrt 2 by ring, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos ha0] at h
  have hbig := mul_le_mul_of_nonneg_left one_lt_sqrt_two.le
    (show 0 ≤ 2 * |(b : ℝ)| by positivity)
  linarith [le_max_left T 0, le_max_right T 0]

open Polynomial

lemma quadratic_integer (a b : ℤ) (hb : b ≠ 0) :
    let α : ℝ := a + b * Real.sqrt 2
    IsIntegral ℤ α ∧ (minpoly ℚ α).natDegree = 2 := by
  let α : ℝ := a + b * Real.sqrt 2
  change IsIntegral ℤ α ∧ (minpoly ℚ α).natDegree = 2
  have hz (c : ℤ) : IsIntegral ℤ (c : ℝ) := isIntegral_algebraMap
  have hsint : IsIntegral ℤ (Real.sqrt 2) := by
    apply IsIntegral.of_pow (n := 2) (by norm_num)
    rw [sqrt_two_sq]
    exact hz 2
  have hint : IsIntegral ℤ α := (hz a).add ((hz b).mul hsint)
  refine ⟨hint, ?_⟩
  let p : ℚ[X] := (X - C (a : ℚ)) ^ 2 - C (2 * (b : ℚ) ^ 2)
  have hroot : aeval α p = 0 := by
    simp [p, α]
    rw [mul_pow, sqrt_two_sq]
    ring
  have hdp : p.natDegree = 2 := by
    have hpow : (((X : ℚ[X]) - C (a : ℚ)) ^ 2).natDegree = 2 := by
      rw [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]
    have hlt : (C (2 * (b : ℚ) ^ 2)).natDegree <
        (((X : ℚ[X]) - C (a : ℚ)) ^ 2).natDegree := by
      rw [natDegree_C, hpow]
      exact Nat.zero_lt_two
    exact (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hpow
  have hpne : p ≠ 0 := by
    intro h
    simp [h] at hdp
  have hUpper := (natDegree_le_of_dvd (minpoly.dvd ℚ α hroot) hpne).trans_eq hdp
  have hPos := minpoly.natDegree_pos (hint.tower_top (A := ℚ))
  have hirr : Irrational α := (irrational_sqrt_two.intCast_mul hb).intCast_add a
  have hOne : (minpoly ℚ α).natDegree ≠ 1 := by
    intro h
    obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.mp h
    exact hirr.ne_rat q hq.symm
  omega

end OMA.H135626

theorem OMA.solution : @OMA.S_mo_135626.claim := by
  intro κ _ N
  obtain ⟨l, u, hl, hlu, hu, r, hrin, hr⟩ := OMA.H135626.rational_window κ N
  let D := Finset.univ.sup (fun i : Fin N => (r i).den)
  refine ⟨max 1 D, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
  intro T
  obtain ⟨a, b, hb, hal, hau, hT⟩ := OMA.H135626.lattice_in_interval hl hlu hu T
  obtain ⟨hi, hd⟩ := OMA.H135626.quadratic_integer a b hb
  refine ⟨a, b, hb, hl.trans_lt hal, hau.trans_le hu, hi, hd, hT, r, hrin, ?_⟩
  intro i
  have hden : (r i).den ≤ D :=
    Finset.le_sup (f := fun j : Fin N => (r j).den) (Finset.mem_univ i)
  exact ⟨hden.trans (le_max_right _ _), (hr i).2 _ hal hau⟩
