import OMAStatements.S_mo_344844

namespace OMA.Mo344844

variable {R : Type} [CommRing R] (A : Subring R) (π : Rˣ)

def Clears (x : R) (k : ℤ) : Prop := (↑(π ^ k) : R) * x ∈ A

theorem clears_mono (hπ : (π : R) ∈ A) {x : R} {k l : ℤ} (hkl : k ≤ l)
    (hx : Clears A π x k) : Clears A π x l := by
  unfold Clears at *
  convert A.mul_mem (A.pow_mem hπ (l - k).toNat) hx using 1
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← mul_assoc, ← Units.val_mul,
    ← zpow_add, Int.toNat_of_nonneg (sub_nonneg.mpr hkl), sub_add_cancel]

theorem least_clearing (hπ : (π : R) ∈ A)
    (hex : ∀ x, ∃ k : ℕ, Clears A π x k)
    (hsep : ∀ x, (∀ k : ℕ, Clears A π x (-(k : ℤ))) → x = 0)
    {x : R} (hx : x ≠ 0) :
    ∃ k, Clears A π x k ∧ ∀ l, Clears A π x l → k ≤ l := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ¬ Clears A π x (-(k : ℤ)) := by
    by_contra! h
    exact hx (hsep x h)
  apply Int.exists_least_of_bdd (P := Clears A π x)
  · refine ⟨-(k : ℤ), fun l hl => le_of_not_ge ?_⟩
    exact fun h => hk (clears_mono A π hπ h hl)
  · obtain ⟨l, hl⟩ := hex x
    exact ⟨(l : ℤ), hl⟩

variable (hπ : (π : R) ∈ A)
    (hex : ∀ x, ∃ k : ℕ, Clears A π x k)
    (hsep : ∀ x, (∀ k : ℕ, Clears A π x (-(k : ℤ))) → x = 0)

noncomputable def gauge (x : R) : ℝ := by
  classical
  exact if hx : x = 0 then 0 else
    Real.exp ((Classical.choose (least_clearing A π hπ hex hsep hx) : ℤ) : ℝ)

theorem gauge_zero : gauge A π hπ hex hsep 0 = 0 := by
  simp [gauge]

theorem gauge_eq_exp {x : R} (hx : x ≠ 0) :
    ∃ k : ℤ, gauge A π hπ hex hsep x = Real.exp (k : ℝ) ∧ Clears A π x k := by
  let k := Classical.choose (least_clearing A π hπ hex hsep hx)
  refine ⟨k, ?_, (Classical.choose_spec (least_clearing A π hπ hex hsep hx)).1⟩
  simp [gauge, hx, k]

theorem gauge_nonneg (x : R) : 0 ≤ gauge A π hπ hex hsep x := by
  by_cases hx : x = 0
  · rw [hx, gauge_zero]
  · obtain ⟨k, hk, _⟩ := gauge_eq_exp A π hπ hex hsep hx
    rw [hk]
    exact (Real.exp_pos _).le

theorem gauge_le_exp (x : R) (l : ℤ) :
    gauge A π hπ hex hsep x ≤ Real.exp (l : ℝ) ↔ Clears A π x l := by
  by_cases hx : x = 0
  · simpa [hx, gauge_zero, Clears] using (Real.exp_pos (l : ℝ)).le
  · let k := Classical.choose (least_clearing A π hπ hex hsep hx)
    have hG : gauge A π hπ hex hsep x = Real.exp (k : ℝ) := by
      simp [gauge, hx, k]
    have hspec := Classical.choose_spec (least_clearing A π hπ hex hsep hx)
    rw [hG, Real.exp_le_exp, Int.cast_le]
    exact ⟨fun h => clears_mono A π hπ h hspec.1, hspec.2 l⟩

theorem gauge_nonarchimedean : IsNonarchimedean (gauge A π hπ hex hsep) := by
  intro x y
  by_cases hx : x = 0
  · rw [hx, zero_add]
    exact le_max_right _ _
  by_cases hy : y = 0
  · rw [hy, add_zero]
    exact le_max_left _ _
  obtain ⟨k, hk, hxk⟩ := gauge_eq_exp A π hπ hex hsep hx
  obtain ⟨l, hl, hyl⟩ := gauge_eq_exp A π hπ hex hsep hy
  have hadd : Clears A π (x + y) (max k l) := by
    unfold Clears
    rw [mul_add]
    exact A.add_mem (clears_mono A π hπ (le_max_left k l) hxk)
      (clears_mono A π hπ (le_max_right k l) hyl)
  have h := (gauge_le_exp A π hπ hex hsep _ _).mpr hadd
  by_cases hkl : k ≤ l
  · rw [max_eq_right hkl] at h
    exact h.trans (hl ▸ le_max_right _ _)
  · rw [max_eq_left (le_of_not_ge hkl)] at h
    exact h.trans (hk ▸ le_max_left _ _)

theorem gauge_neg (x : R) : gauge A π hπ hex hsep (-x) = gauge A π hπ hex hsep x := by
  by_cases hx : x = 0
  · rw [hx, neg_zero]
  obtain ⟨k, hk, hxk⟩ := gauge_eq_exp A π hπ hex hsep hx
  obtain ⟨l, hl, hxl⟩ := gauge_eq_exp A π hπ hex hsep (neg_ne_zero.mpr hx)
  apply le_antisymm
  · rw [hk, gauge_le_exp]
    simpa only [Clears, mul_neg] using A.neg_mem hxk
  · rw [hl, gauge_le_exp]
    rw [Clears, mul_neg] at hxl
    exact neg_mem_iff.mp hxl

theorem gauge_mul (x y : R) :
    gauge A π hπ hex hsep (x * y) ≤ gauge A π hπ hex hsep x * gauge A π hπ hex hsep y := by
  by_cases hx : x = 0
  · simp [hx, gauge_zero]
  by_cases hy : y = 0
  · simp [hy, gauge_zero]
  obtain ⟨k, hk, hxk⟩ := gauge_eq_exp A π hπ hex hsep hx
  obtain ⟨l, hl, hyl⟩ := gauge_eq_exp A π hπ hex hsep hy
  rw [hk, hl, ← Real.exp_add, ← Int.cast_add, gauge_le_exp]
  unfold Clears at *
  rw [zpow_add, Units.val_mul, mul_mul_mul_comm]
  exact A.mul_mem hxk hyl

noncomputable def clearingSeminorm : RingSeminorm R where
  toFun := gauge A π hπ hex hsep
  map_zero' := gauge_zero A π hπ hex hsep
  add_le' x y :=
    (gauge_nonarchimedean A π hπ hex hsep x y).trans
      (max_le (le_add_of_nonneg_right (gauge_nonneg A π hπ hex hsep y))
        (le_add_of_nonneg_left (gauge_nonneg A π hπ hex hsep x)))
  neg' := gauge_neg A π hπ hex hsep
  mul_le' := gauge_mul A π hπ hex hsep


def clearingValues (x : R) : Set ℝ :=
  {r | ∃ (m : ℕ+) (k : ℤ), Clears A π (x ^ (m : ℕ)) k ∧
    r = Real.exp ((k : ℝ) / (m : ℝ))}

theorem values_bddBelow (x : R) : BddBelow (clearingValues A π x) := by
  refine ⟨0, ?_⟩
  rintro r ⟨m, k, hk, rfl⟩
  exact (Real.exp_pos _).le

theorem values_nonempty (hex : ∀ x, ∃ k : ℕ, Clears A π x k) (x : R) :
    (clearingValues A π x).Nonempty := by
  obtain ⟨k, hk⟩ := hex (x ^ ((1 : ℕ+) : ℕ))
  exact ⟨_, 1, (k : ℤ), hk, rfl⟩

theorem exp_rpow_nat (k : ℤ) (m : ℕ+) :
    Real.exp (k : ℝ) ^ (1 / (m : ℝ)) = Real.exp ((k : ℝ) / (m : ℝ)) := by
  rw [← Real.exp_mul, one_div, ← div_eq_mul_inv]

theorem inf_values_eq_smoothing (x : R) :
    sInf (clearingValues A π x) = smoothingFun (clearingSeminorm A π hπ hex hsep) x := by
  let g := gauge A π hπ hex hsep
  change sInf (clearingValues A π x) = ⨅ m : ℕ+, g (x ^ (m : ℕ)) ^ (1 / (m : ℝ))
  have hB := values_bddBelow A π x
  have hmpos (m : ℕ+) : 0 < (m : ℝ) := by exact_mod_cast m.pos
  apply le_antisymm
  · apply le_ciInf
    intro m
    by_cases hz : x ^ (m : ℕ) = 0
    · rw [hz, show g 0 = 0 from gauge_zero A π hπ hex hsep,
        Real.zero_rpow (ne_of_gt (one_div_pos.mpr (hmpos m)))]
      by_contra! h
      let ε := sInf (clearingValues A π x) / 2
      have hε : 0 < ε := half_pos h
      let k : ℤ := ⌊Real.log ε * (m : ℝ)⌋
      have hmem : Real.exp ((k : ℝ) / (m : ℝ)) ∈ clearingValues A π x :=
        ⟨m, k, by simp [Clears, hz], rfl⟩
      have hsmall : Real.exp ((k : ℝ) / (m : ℝ)) ≤ ε := by
        rw [← Real.exp_log hε, Real.exp_le_exp, div_le_iff₀ (hmpos m)]
        exact Int.floor_le _
      have hle := (csInf_le hB hmem).trans hsmall
      dsimp [ε] at hle
      linarith
    · obtain ⟨k, hk, hmem⟩ := gauge_eq_exp A π hπ hex hsep hz
      change g (x ^ (m : ℕ)) = _ at hk
      rw [hk, exp_rpow_nat]
      exact csInf_le hB ⟨m, k, hmem, rfl⟩
  · refine le_csInf (values_nonempty A π hex x) ?_
    rintro r ⟨m, k, hk, rfl⟩
    have hn (n : ℕ+) : 0 ≤ g (x ^ (n : ℕ)) ^ (1 / (n : ℝ)) :=
      Real.rpow_nonneg (gauge_nonneg A π hπ hex hsep _) _
    have hb : BddBelow (Set.range fun n : ℕ+ => g (x ^ (n : ℕ)) ^ (1 / (n : ℝ))) := by
      refine ⟨0, ?_⟩
      rintro r ⟨n, rfl⟩
      exact hn n
    refine (ciInf_le hb m).trans ?_
    rw [← exp_rpow_nat]
    exact Real.rpow_le_rpow (gauge_nonneg A π hπ hex hsep _)
      ((gauge_le_exp A π hπ hex hsep _ _).mpr hk) (one_div_pos.mpr (hmpos m)).le

theorem no_bounded_root_closed (hsep : ∀ x, (∀ k : ℕ, Clears A π x (-(k : ℤ))) → x = 0)
    (hx : ∃ x : R, x ≠ 0 ∧ IsNilpotent x) :
    ¬ ∃ B : Subring R, (∃ N : ℕ, ∀ x ∈ B, Clears A π x (N : ℤ)) ∧
      (∀ (x : R) (m : ℕ), 0 < m → x ^ m ∈ B → x ∈ B) := by
  rintro ⟨B, ⟨N, hN⟩, hroot⟩
  obtain ⟨x, hx, m, hm⟩ := hx
  apply hx
  apply hsep
  intro k
  let a : ℤ := -((N : ℤ) + (k : ℤ))
  let y : R := (↑(π ^ a) : R) * x
  have hy : y ∈ B := by
    apply hroot y (m + 1) (Nat.succ_pos m)
    have hpow : y ^ (m + 1) = 0 := by
      dsimp [y]
      rw [mul_pow, pow_succ x, hm, zero_mul, mul_zero]
    rw [hpow]
    exact B.zero_mem
  have h := hN y hy
  change (↑(π ^ (N : ℤ)) : R) * ((↑(π ^ a) : R) * x) ∈ A at h
  rw [← mul_assoc, ← Units.val_mul, ← zpow_add] at h
  have ha : (N : ℤ) + a = -(k : ℤ) := by dsimp [a]; omega
  rw [ha] at h
  exact h

end OMA.Mo344844

open OMA.Mo344844 in
theorem OMA.solution : type_of% @OMA.S_mo_344844.main := by
  intro R inst A π hπ hex hsep
  change IsNonarchimedean (fun x => sInf (clearingValues A π x)) ∧ _
  refine ⟨?_, no_bounded_root_closed A π hsep⟩
  have heq : (fun x => sInf (clearingValues A π x)) =
      smoothingFun (clearingSeminorm A π hπ hex hsep) :=
    funext (inf_values_eq_smoothing A π hπ hex hsep)
  rw [heq]
  apply isNonarchimedean_smoothingFun
  · change gauge A π hπ hex hsep 1 ≤ 1
    have h := (gauge_le_exp A π hπ hex hsep 1 0).mpr (by simp [Clears])
    simpa using h
  · exact gauge_nonarchimedean A π hπ hex hsep
