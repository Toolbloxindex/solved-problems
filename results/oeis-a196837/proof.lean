import OMAStatements.S_oeis_a196837

open Polynomial OMA.S_oeis_a196837

namespace A196837

lemma reflect_linear (k : ℕ) :
    reflect 1 ((X : ℤ[X]) - C (k : ℤ)) = 1 - (k : ℤ) • X := by
  rw [reflect_sub, reflect_one_X, reflect_C, pow_one, zsmul_eq_mul]
  simp only [Int.cast_natCast, map_natCast]

lemma reflect_product (s : Finset ℕ) :
    reflect s.card (∏ k ∈ s, ((X : ℤ[X]) - C (k : ℤ))) =
      ∏ k ∈ s, (1 - (k : ℤ) • X) := by
  induction s using Finset.induction_on with
  | empty => simp [reflect_one]
  | @insert k s hk ih =>
    have hd : (∏ j ∈ s, ((X : ℤ[X]) - C (j : ℤ))).natDegree ≤ s.card := by
      simpa only [natDegree_X_sub_C, Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
        using natDegree_prod_le s (fun j => (X : ℤ[X]) - C (j : ℤ))
    rw [Finset.card_insert_of_notMem hk, Finset.prod_insert hk, Finset.prod_insert hk,
      add_comm s.card 1, reflect_mul _ _ (by rw [natDegree_X_sub_C]) hd,
      reflect_linear, ih]

lemma derivative_product (s : Finset ℕ) :
    derivative (∏ k ∈ s, ((X : ℤ[X]) - C (k : ℤ))) =
      ∑ j ∈ s, ∏ k ∈ s.erase j, ((X : ℤ[X]) - C (k : ℤ)) := by
  simp only [Finset.prod_eq_multiset_prod, derivative_prod, Finset.sum_eq_multiset_sum,
    Finset.erase_val, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]

lemma coeff_stirling (n d : ℕ) :
    s1 (n + 1) (d + 1) = (∏ k ∈ Finset.Icc 1 n, ((X : ℤ[X]) - C (k : ℤ))).coeff d := by
  have hs : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hz : 0 ∉ Finset.Icc 1 n := by simp
  unfold s1
  rw [hs, Finset.prod_insert hz]
  simp only [Nat.cast_zero, map_zero, sub_zero, coeff_X_mul]

end A196837

theorem OMA.solution : type_of% @OMA.S_oeis_a196837.main := by
  intro n hn m hm
  -- The derivative drops one linear factor in each summand.
  have hcoeff :
      T n m =
        (derivative (∏ k ∈ Finset.Icc 1 n, ((X : ℤ[X]) - C (k : ℤ)))).coeff (n - 1 - m) := by
    rw [T, P, A196837.derivative_product, finsetSum_coeff, finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro j hj
    have hc : ((Finset.Icc 1 n).erase j).card = n - 1 := by
      rw [Finset.card_erase_of_mem hj, Nat.card_Icc, Nat.add_sub_cancel]
    rw [← A196837.reflect_product, coeff_reflect, hc, revAt_le (by omega)]
  have hi : n + 1 - m = (n - 1 - m + 1) + 1 := by omega
  have hz : ((n - 1 - m : ℕ) : ℤ) + 1 = (n : ℤ) - (m : ℤ) := by omega
  rw [hcoeff, coeff_derivative, hi, A196837.coeff_stirling, hz, mul_comm]
