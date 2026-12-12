module

public import ErdosSzekeresFourthRoot.Definitions

/-! Extracting polygons of an exact size and absorbing the ceiling term. -/

@[expose] public section

namespace ES

noncomputable def bound (x : ℝ) : ℝ :=
  x + 1200 * x ^ ((1 : ℝ) / 4) + 170000 * (Nat.ceil (Real.logb 2 (4 * x)) : ℝ) ^ 4

theorem convex_subset {S T : Finset (ℝ × ℝ)} (h : S ⊆ T) (hT : InConvexPosition T) :
    InConvexPosition S := by
  intro p hp hmem
  exact hT p (h hp) (convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset_erase p h)) hmem)

theorem avoiding {n : ℕ} {P : Finset (ℝ × ℝ)}
    (h : ¬ ∃ S ⊆ P, InConvexPosition S ∧ S.card = n) :
    ∀ S ⊆ P, InConvexPosition S → S.card ≤ n - 1 := by
  intro S hs hc
  by_contra! hsize
  obtain ⟨T, ht, he⟩ := Finset.exists_subset_card_eq (show n ≤ S.card by omega)
  exact h ⟨T, ht.trans hs, convex_subset ht hc, he⟩

theorem polygon (n : ℕ) (P : Finset (ℝ × ℝ))
    (hlog : P.Nonempty → (∀ S ⊆ P, InConvexPosition S → S.card ≤ n - 1) →
      Real.logb 2 (P.card : ℝ) ≤ bound (n - 1 : ℕ))
    (hsize : Nat.floor ((2 : ℝ) ^ bound (n - 1 : ℕ)) + 1 ≤ P.card) :
    ∃ S ⊆ P, InConvexPosition S ∧ S.card = n := by
  by_contra h
  have hp := Finset.card_pos.mp (show 0 < P.card by omega)
  have hc : 0 < (P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hp
  have hle := Nat.le_floor ((Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hc).mp
    (hlog hp (avoiding h)))
  omega

private theorem ceiling (x : ℝ) (hx : 1 ≤ x) :
    (Nat.ceil (Real.logb 2 (4 * x)) : ℝ) ^ 4 ≤
      ((Real.log 4 + 16) / Real.log 2 + 1) ^ 4 * x ^ ((1 : ℝ) / 4) := by
  let z := x ^ ((1 : ℝ) / 16)
  have hx0 : 0 < x := by linarith
  have hz : 1 ≤ z := Real.one_le_rpow hx (by norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hu : Real.log x ≤ 16 * z := by
    unfold z
    linarith [Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 1 / 16 by norm_num)]
  have he : x ^ ((1 : ℝ) / 4) = z ^ 4 := by
    unfold z
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num
  rw [he, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  refine (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (show 1 ≤ 4 * x by linarith))).le.trans ?_
  rw [Real.logb, Real.log_mul (by norm_num) hx0.ne', add_mul, one_mul, div_mul_eq_mul_div]
  exact add_le_add (div_le_div_of_nonneg_right (by nlinarith) h2.le) hz

theorem uniform_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      bound (n - 1 : ℕ) < (n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  let k := ((Real.log 4 + 16) / Real.log 2 + 1) ^ 4
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨1200 + 170000 * k, by positivity, ?_⟩
  intro n hn
  have h : (1 : ℝ) ≤ (↑(n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
  have ht : (↑(n - 1 : ℕ) : ℝ) < n := by exact_mod_cast (show n - 1 < n by omega)
  have hm := Real.rpow_le_rpow (by positivity) ht.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
  unfold bound k
  linarith [ceiling _ h, mul_le_mul_of_nonneg_left hm hk]

theorem floor_threshold {x y : ℝ} {m : ℕ} (h : x < y) (hs : (2 : ℝ) ^ y ≤ m) :
    Nat.floor ((2 : ℝ) ^ x) + 1 ≤ m :=
  (Nat.floor_lt (by positivity)).mpr
    ((Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h).trans_le hs)

end ES
