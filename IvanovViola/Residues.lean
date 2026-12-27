module

public import IvanovViola.Projection
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Section 3a: Residue Counts, Mod-2 Parities, Fifth-Root Filter, and Base Sums F, G, H

This module formalizes the first half of Section 3 of `PAPER.md`:
1. Residue class counts `N_j = |{x in {0,1}^n : |x| = j (mod 5)}| = sum_{k = j (mod 5)} C(n, k)`.
2. Symmetry `N_1 = N_4` and `N_2 = N_3` whenever `5 ∣ n`.
3. Mod-2 parities `(N_0, N_1, N_2, N_3, N_4) = (0, 1, 1, 1, 1) (mod 2)` for every positive
   multiple of 15 (hence every positive multiple of 30), proved verbatim via
   `(1 + X)^15 = 1 (mod Phi_5(X))` and coprimality of `1 + X` and `Phi_5(X)` over `ZMod 2`.
4. Fifth-root filter formulas for `5 r, 5 s, 5 t` whenever `10 ∣ n`.
5. Exact parities and exponential sums `F, G, H` of the five adjacent-pair base tables.
-/

@[expose] public section


namespace IvanovViola

open scoped BigOperators

/-- Number of vectors in `{0, 1}^n` with Hamming weight congruent to `j (mod 5)`. -/
def residueCount (n : ℕ) (j : ZMod 5) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → Bool => ((weight x : ℕ) : ZMod 5) = j)).card

lemma card_weight_eq (n k : ℕ) :
    (Finset.univ.filter (fun x : Fin n → Bool => weight x = k)).card = Nat.choose n k := by
  have hbij :
      (Finset.univ.filter (fun x : Fin n → Bool => weight x = k)).card =
        (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun x _ => support x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hx⟩
    · intro x₁ _ x₂ _ hEq
      exact (supportEquiv n).injective hEq
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      exact ⟨indicator S, by simp [weight_indicator, hS.2], support_indicator S⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact binomial sum formula `N_j = sum_{k ≡ j (mod 5)} C(n, k)`. -/
theorem residueCount_eq_sum_choose (n : ℕ) (j : ZMod 5) :
    residueCount n j =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ((k : ℕ) : ZMod 5) = j), Nat.choose n k := by
  unfold residueCount
  have hpart :
      (Finset.univ.filter (fun x : Fin n → Bool => ((weight x : ℕ) : ZMod 5) = j)).card =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ((k : ℕ) : ZMod 5) = j),
          (Finset.univ.filter (fun x : Fin n → Bool => weight x = k)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro hx
        exact ⟨weight x, ⟨Nat.lt_succ_of_le (weight_le x), hx⟩, rfl⟩
      · rintro ⟨k, ⟨_, hk⟩, rfl⟩
        exact hk
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hne (hx1.symm.trans hx2)
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ => card_weight_eq n k

lemma residueCount_neg {n : ℕ} (h5 : 5 ∣ n) (j : ZMod 5) :
    residueCount n (-j) = residueCount n j := by
  unfold residueCount
  have hn5 : (n : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff n 5).mpr h5
  refine Finset.card_bij (fun x _ => compCube x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hadd : ((weight (compCube x) : ℕ) : ZMod 5) + ((weight x : ℕ) : ZMod 5) = 0 := by
      have h := congrArg (fun m : ℕ => (m : ZMod 5)) (weight_compCube_add x)
      push_cast at h
      rwa [hn5] at h
    rw [hx] at hadd
    exact eq_neg_of_add_eq_zero_left hadd |>.trans (neg_neg j)
  · intro x₁ _ x₂ _ hEq
    exact (compCubeEquiv n).injective hEq
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨compCube y, ?_, compCube_compCube y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hadd : ((weight (compCube y) : ℕ) : ZMod 5) + ((weight y : ℕ) : ZMod 5) = 0 := by
      have h := congrArg (fun m : ℕ => (m : ZMod 5)) (weight_compCube_add y)
      push_cast at h
      rwa [hn5] at h
    rw [hy] at hadd
    exact eq_neg_of_add_eq_zero_left hadd

lemma residueCount_four_eq_one {n : ℕ} (h5 : 5 ∣ n) :
    residueCount n 4 = residueCount n 1 := by
  have h : (4 : ZMod 5) = -(1 : ZMod 5) := by decide
  rw [h, residueCount_neg h5]

lemma residueCount_three_eq_two {n : ℕ} (h5 : 5 ∣ n) :
    residueCount n 3 = residueCount n 2 := by
  have h : (3 : ZMod 5) = -(2 : ZMod 5) := by decide
  rw [h, residueCount_neg h5]

section Mod2Parities

open Polynomial

private lemma zmod2_poly_add_self (P : Polynomial (ZMod 2)) : P + P = 0 := by
  ext k
  simp only [coeff_add, coeff_zero]
  rcases zmod2_eq_zero_or_one (P.coeff k) with h | h <;> rw [h] <;> decide

private lemma zmod2_poly_sub_eq_add (P Q : Polynomial (ZMod 2)) : P - Q = P + Q := by
  have h : Q + Q = 0 := zmod2_poly_add_self Q
  have hneg : -Q = Q := eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact neg_eq_iff_add_eq_zero.mpr h |>.symm ▸ by simp [h])
  rw [sub_eq_add_neg, hneg]

private lemma zmod2_poly_sq_add (P Q : Polynomial (ZMod 2)) : (P + Q) ^ 2 = P ^ 2 + Q ^ 2 := by
  have h2 : P * Q + P * Q = 0 := zmod2_poly_add_self (P * Q)
  calc
    (P + Q) ^ 2 = P ^ 2 + Q ^ 2 + (P * Q + P * Q) := by ring
    _ = P ^ 2 + Q ^ 2 + 0 := by rw [h2]
    _ = P ^ 2 + Q ^ 2 := add_zero _

/-- The 5th cyclotomic polynomial `Phi_5(X) = 1 + X + X^2 + X^3 + X^4` over `ZMod 2`. -/
noncomputable def phi5Poly : Polynomial (ZMod 2) :=
  1 + X + X ^ 2 + X ^ 3 + X ^ 4

/-- The idempotent representative `e(X) = X + X^2 + X^3 + X^4` over `ZMod 2`. -/
noncomputable def idemEPoly : Polynomial (ZMod 2) :=
  X + X ^ 2 + X ^ 3 + X ^ 4

private lemma one_add_X_mul_phi5 : (1 + X) * phi5Poly = 1 + X ^ 5 := by
  unfold phi5Poly
  have h1 : (X + X) = (0 : Polynomial (ZMod 2)) := zmod2_poly_add_self X
  have h2 : (X ^ 2 + X ^ 2) = (0 : Polynomial (ZMod 2)) := zmod2_poly_add_self (X ^ 2)
  have h3 : (X ^ 3 + X ^ 3) = (0 : Polynomial (ZMod 2)) := zmod2_poly_add_self (X ^ 3)
  have h4 : (X ^ 4 + X ^ 4) = (0 : Polynomial (ZMod 2)) := zmod2_poly_add_self (X ^ 4)
  linear_combination h1 + h2 + h3 + h4

private lemma bezout_phi5_one_add_X :
    phi5Poly + (1 + X) * (X ^ 3 + X) = 1 := by
  unfold phi5Poly
  have h1 : (X + X) = (0 : Polynomial (ZMod 2)) := zmod2_poly_add_self X
  have h2 : (X ^ 2 + X ^ 2) = (0 : Polynomial (ZMod 2)) := zmod2_poly_add_self (X ^ 2)
  have h3 : (X ^ 3 + X ^ 3) = (0 : Polynomial (ZMod 2)) := zmod2_poly_add_self (X ^ 3)
  have h4 : (X ^ 4 + X ^ 4) = (0 : Polynomial (ZMod 2)) := zmod2_poly_add_self (X ^ 4)
  linear_combination h1 + h2 + h3 + h4

private lemma one_add_X_pow_sixteen :
    ((1 + X : Polynomial (ZMod 2)) ^ 16) = 1 + X ^ 16 := by
  have h2 : (1 + X : Polynomial (ZMod 2)) ^ 2 = 1 + X ^ 2 := by
    rw [zmod2_poly_sq_add, one_pow]
  have h4 : (1 + X : Polynomial (ZMod 2)) ^ 4 = 1 + X ^ 4 := by
    calc
      (1 + X : Polynomial (ZMod 2)) ^ 4 = ((1 + X) ^ 2) ^ 2 := by ring
      _ = (1 + X ^ 2) ^ 2 := by rw [h2]
      _ = 1 ^ 2 + (X ^ 2) ^ 2 := zmod2_poly_sq_add _ _
      _ = 1 + X ^ 4 := by ring
  have h8 : (1 + X : Polynomial (ZMod 2)) ^ 8 = 1 + X ^ 8 := by
    calc
      (1 + X : Polynomial (ZMod 2)) ^ 8 = ((1 + X) ^ 4) ^ 2 := by ring
      _ = (1 + X ^ 4) ^ 2 := by rw [h4]
      _ = 1 ^ 2 + (X ^ 4) ^ 2 := zmod2_poly_sq_add _ _
      _ = 1 + X ^ 8 := by ring
  calc
    (1 + X : Polynomial (ZMod 2)) ^ 16 = ((1 + X) ^ 8) ^ 2 := by ring
    _ = (1 + X ^ 8) ^ 2 := by rw [h8]
    _ = 1 ^ 2 + (X ^ 8) ^ 2 := zmod2_poly_sq_add _ _
    _ = 1 + X ^ 16 := by ring

/-- `(1 + X)^15 ≡ 1 (mod Phi_5(X))` over `ZMod 2` (Section 3 of PAPER.md). -/
lemma phi5_dvd_one_add_X_pow_fifteen_sub_one :
    phi5Poly ∣ (1 + X : Polynomial (ZMod 2)) ^ 15 - 1 := by
  have h16 : phi5Poly ∣ (1 + X : Polynomial (ZMod 2)) * ((1 + X) ^ 15 - 1) := by
    have heq : (1 + X : Polynomial (ZMod 2)) * ((1 + X) ^ 15 - 1) =
        X * ((1 + X) * phi5Poly) * (X ^ 10 + X ^ 5 + 1) := by
      have hpow : (1 + X : Polynomial (ZMod 2)) * ((1 + X) ^ 15 - 1) = (1 + X) ^ 16 - (1 + X) := by
        ring
      rw [hpow, one_add_X_pow_sixteen, zmod2_poly_sub_eq_add, one_add_X_mul_phi5]
      have h1 : (1 + 1 : Polynomial (ZMod 2)) = 0 := zmod2_poly_add_self 1
      have h6 : (X ^ 6 + X ^ 6 : Polynomial (ZMod 2)) = 0 := zmod2_poly_add_self (X ^ 6)
      have h11 : (X ^ 11 + X ^ 11 : Polynomial (ZMod 2)) = 0 := zmod2_poly_add_self (X ^ 11)
      linear_combination h1 - h6 - h11
    rw [heq]
    exact ⟨X * (1 + X) * (X ^ 10 + X ^ 5 + 1), by ring⟩
  rcases h16 with ⟨Q, hQ⟩
  set D : Polynomial (ZMod 2) := (1 + X) ^ 15 - 1
  refine ⟨D + Q * (X ^ 3 + X), ?_⟩
  have hbez := bezout_phi5_one_add_X
  calc
    D = D * 1 := (mul_one D).symm
    _ = D * (phi5Poly + (1 + X) * (X ^ 3 + X)) := by rw [hbez]
    _ = D * phi5Poly + ((1 + X) * D) * (X ^ 3 + X) := by ring
    _ = D * phi5Poly + (phi5Poly * Q) * (X ^ 3 + X) := by rw [hQ]
    _ = phi5Poly * (D + Q * (X ^ 3 + X)) := by ring

/-- `(1 + X)^n ≡ X + X^2 + X^3 + X^4 (mod 1 + X^5)` over `ZMod 2` for every positive multiple
of 15. -/
lemma one_add_X_pow_five_dvd {n : ℕ} (hpos : 0 < n) (h15 : 15 ∣ n) :
    (1 + X ^ 5 : Polynomial (ZMod 2)) ∣ (1 + X) ^ n - idemEPoly := by
  rcases h15 with ⟨m, rfl⟩
  have hphi_pow : phi5Poly ∣ (1 + X : Polynomial (ZMod 2)) ^ (15 * m) - 1 := by
    rw [pow_mul]
    have h1 := phi5_dvd_one_add_X_pow_fifteen_sub_one
    have h2 : (1 + X : Polynomial (ZMod 2)) ^ 15 - 1 ∣
        ((1 + X) ^ 15) ^ m - 1 ^ m := sub_dvd_pow_sub_pow _ _ m
    rw [one_pow] at h2
    exact h1.trans h2
  have hphi_e : phi5Poly ∣ (1 + X : Polynomial (ZMod 2)) ^ (15 * m) - idemEPoly := by
    have heq : (1 + X : Polynomial (ZMod 2)) ^ (15 * m) - idemEPoly =
        ((1 + X) ^ (15 * m) - 1) - phi5Poly := by
      unfold idemEPoly phi5Poly
      rw [zmod2_poly_sub_eq_add, zmod2_poly_sub_eq_add, zmod2_poly_sub_eq_add]
      have h1 : (1 + 1 : Polynomial (ZMod 2)) = 0 := zmod2_poly_add_self 1
      linear_combination -h1
    rw [heq]
    exact dvd_sub hphi_pow (dvd_refl _)
  have h1X_e : (1 + X : Polynomial (ZMod 2)) ∣ (1 + X) ^ (15 * m) - idemEPoly := by
    have h1 : (1 + X : Polynomial (ZMod 2)) ∣ (1 + X) ^ (15 * m) :=
      dvd_pow_self _ (Nat.ne_of_gt hpos)
    have h2 : (1 + X : Polynomial (ZMod 2)) ∣ idemEPoly := by
      refine ⟨X ^ 3 + X, ?_⟩
      unfold idemEPoly
      ring
    exact dvd_sub h1 h2
  rcases h1X_e with ⟨A, hA⟩
  rcases hphi_e with ⟨B, hB⟩
  set P : Polynomial (ZMod 2) := (1 + X) ^ (15 * m) - idemEPoly
  refine ⟨A + B * (X ^ 3 + X), ?_⟩
  have hbez := bezout_phi5_one_add_X
  have hfac := one_add_X_mul_phi5
  calc
    P = P * 1 := (mul_one P).symm
    _ = P * (phi5Poly + (1 + X) * (X ^ 3 + X)) := by rw [hbez]
    _ = P * phi5Poly + P * (1 + X) * (X ^ 3 + X) := by ring
    _ = ((1 + X) * A) * phi5Poly + (phi5Poly * B) * (1 + X) * (X ^ 3 + X) := by
          congr 1
          · rw [hA]
          · rw [hB]
    _ = ((1 + X) * phi5Poly) * (A + B * (X ^ 3 + X)) := by ring
    _ = (1 + X ^ 5) * (A + B * (X ^ 3 + X)) := by rw [hfac]

/-- Sum of coefficients of a `ZMod 2` polynomial at exponents congruent to `j (mod 5)`. -/
noncomputable def coeffMod5 (j : ZMod 5) (P : Polynomial (ZMod 2)) : ZMod 2 :=
  P.sum fun k a => if ((k : ℕ) : ZMod 5) = j then a else 0

private lemma coeffMod5_eq_sum_range (j : ZMod 5) (P : Polynomial (ZMod 2)) (N : ℕ)
    (hN : P.natDegree < N) :
    coeffMod5 j P = ∑ k ∈ Finset.range N, if ((k : ℕ) : ZMod 5) = j then P.coeff k else 0 := by
  unfold coeffMod5 Polynomial.sum
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    rw [Finset.mem_range]
    exact lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp k hk) hN
  · intro k _ hk
    have h0 : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    simp [h0]

private lemma coeffMod5_add (j : ZMod 5) (P Q : Polynomial (ZMod 2)) :
    coeffMod5 j (P + Q) = coeffMod5 j P + coeffMod5 j Q := by
  set N := max P.natDegree Q.natDegree + 1
  have hP : P.natDegree < N := Nat.lt_succ_of_le (le_max_left _ _)
  have hQ : Q.natDegree < N := Nat.lt_succ_of_le (le_max_right _ _)
  have hPQ : (P + Q).natDegree < N :=
    lt_of_le_of_lt (Polynomial.natDegree_add_le P Q) (Nat.lt_succ_self _)
  rw [coeffMod5_eq_sum_range j (P + Q) N hPQ,
    coeffMod5_eq_sum_range j P N hP,
    coeffMod5_eq_sum_range j Q N hQ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : ((k : ℕ) : ZMod 5) = j <;> simp [h]

private lemma coeffMod5_sub (j : ZMod 5) (P Q : Polynomial (ZMod 2)) :
    coeffMod5 j (P - Q) = coeffMod5 j P + coeffMod5 j Q := by
  rw [zmod2_poly_sub_eq_add, coeffMod5_add]

private lemma coeffMod5_X_pow_five_mul (j : ZMod 5) (Q : Polynomial (ZMod 2)) :
    coeffMod5 j (X ^ 5 * Q) = coeffMod5 j Q := by
  have hdeg : (X ^ 5 * Q).natDegree < Q.natDegree + 6 := by
    calc
      (X ^ 5 * Q).natDegree ≤ (X ^ 5 : Polynomial (ZMod 2)).natDegree + Q.natDegree :=
        Polynomial.natDegree_mul_le
      _ = 5 + Q.natDegree := by simp
      _ < Q.natDegree + 6 := by omega
  rw [coeffMod5_eq_sum_range j (X ^ 5 * Q) (Q.natDegree + 6) hdeg]
  rw [coeffMod5_eq_sum_range j Q (Q.natDegree + 1) (by omega)]
  have hshift :
      (∑ k ∈ Finset.range (Q.natDegree + 6),
        if ((k : ℕ) : ZMod 5) = j then (X ^ 5 * Q).coeff k else 0) =
      (∑ k ∈ Finset.range 5, if ((k : ℕ) : ZMod 5) = j then (X ^ 5 * Q).coeff k else 0) +
      (∑ k ∈ Finset.range (Q.natDegree + 1),
        if (((k + 5 : ℕ) : ZMod 5)) = j then (X ^ 5 * Q).coeff (k + 5) else 0) := by
    have h6 : Q.natDegree + 6 = 5 + (Q.natDegree + 1) := by omega
    rw [h6, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [add_comm]
  rw [hshift]
  have hlow : (∑ k ∈ Finset.range 5,
      if ((k : ℕ) : ZMod 5) = j then (X ^ 5 * Q).coeff k else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_X_pow_mul']
    simp [show ¬(5 ≤ k) by omega]
  rw [hlow, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmod : (((k + 5 : ℕ) : ZMod 5)) = ((k : ℕ) : ZMod 5) := by
    push_cast
    have h5 : (5 : ZMod 5) = 0 := by decide
    rw [h5, add_zero]
  rw [hmod, Polynomial.coeff_X_pow_mul']
  simp

private lemma coeffMod5_one_add_X_pow_five_mul (j : ZMod 5) (Q : Polynomial (ZMod 2)) :
    coeffMod5 j ((1 + X ^ 5) * Q) = 0 := by
  rw [add_mul, one_mul, coeffMod5_add, coeffMod5_X_pow_five_mul]
  rcases zmod2_eq_zero_or_one (coeffMod5 j Q) with h | h <;> rw [h] <;> decide

private lemma coeff_one_add_X_pow (n k : ℕ) :
    ((1 + X : Polynomial (ZMod 2)) ^ n).coeff k = (Nat.choose n k : ZMod 2) := by
  rw [add_comm, add_pow]
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp [Polynomial.coeff_X_pow]
    · intro b _ hbk
      simp [Polynomial.coeff_X_pow, Ne.symm hbk]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  · have hch : Nat.choose n k = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)
    rw [hch, Nat.cast_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hlt : b < k := lt_of_lt_of_le (Finset.mem_range.mp hb) (by omega)
    simp [Polynomial.coeff_X_pow, Nat.ne_of_gt hlt]

/-- Section 3 residue-count parities: for every positive multiple `n` of 15 (and in particular
every positive multiple of 30), `(N_0, N_1, N_2, N_3, N_4) ≡ (0, 1, 1, 1, 1) (mod 2)`. -/
theorem residueCount_mod_two {n : ℕ} (hpos : 0 < n) (h15 : 15 ∣ n) (j : ZMod 5) :
    (residueCount n j : ZMod 2) = if j = 0 then 0 else 1 := by
  rcases one_add_X_pow_five_dvd hpos h15 with ⟨Q, hQ⟩
  have hdiff : coeffMod5 j ((1 + X) ^ n) + coeffMod5 j idemEPoly = 0 := by
    rw [← coeffMod5_sub, hQ, coeffMod5_one_add_X_pow_five_mul]
  have heq : coeffMod5 j ((1 + X) ^ n) = coeffMod5 j idemEPoly := by
    rcases zmod2_eq_zero_or_one (coeffMod5 j ((1 + X) ^ n)) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (coeffMod5 j idemEPoly) with h2 | h2
    · rw [h1, h2]
    · rw [h1, h2] at hdiff; exact False.elim ((by decide : (0 : ZMod 2) + 1 ≠ 0) hdiff)
    · rw [h1, h2] at hdiff; exact False.elim ((by decide : (1 : ZMod 2) + 0 ≠ 0) hdiff)
    · rw [h1, h2]
  have hlhs : coeffMod5 j ((1 + X) ^ n) = (residueCount n j : ZMod 2) := by
    have hdeg : ((1 + X : Polynomial (ZMod 2)) ^ n).natDegree < n + 1 := by
      calc
        ((1 + X : Polynomial (ZMod 2)) ^ n).natDegree
            ≤ n * (1 + X : Polynomial (ZMod 2)).natDegree := Polynomial.natDegree_pow_le
        _ ≤ n * 1 := by
              have h1X : (1 + X : Polynomial (ZMod 2)).natDegree ≤ 1 := by
                refine (Polynomial.natDegree_add_le 1 X).trans ?_
                simp
              exact Nat.mul_le_mul_left n h1X
        _ < n + 1 := by omega
    rw [coeffMod5_eq_sum_range j _ (n + 1) hdeg, residueCount_eq_sum_choose,
      Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_one_add_X_pow]
  have hrhs : coeffMod5 j idemEPoly = if j = 0 then 0 else 1 := by
    have hdeg : idemEPoly.natDegree < 5 := by
      unfold idemEPoly
      have hle1 : (X + X ^ 2 : Polynomial (ZMod 2)).natDegree ≤ 2 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_X_le.trans (by omega))
          (Polynomial.natDegree_X_pow_le 2))
      have hle2 : (X + X ^ 2 + X ^ 3 : Polynomial (ZMod 2)).natDegree ≤ 3 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (hle1.trans (by omega))
          (Polynomial.natDegree_X_pow_le 3))
      have hle3 : (X + X ^ 2 + X ^ 3 + X ^ 4 : Polynomial (ZMod 2)).natDegree ≤ 4 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (hle2.trans (by omega))
          (Polynomial.natDegree_X_pow_le 4))
      omega
    rw [coeffMod5_eq_sum_range j idemEPoly 5 hdeg]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hc0 : idemEPoly.coeff 0 = 0 := by unfold idemEPoly; simp
    have hc1 : idemEPoly.coeff 1 = 1 := by unfold idemEPoly; simp
    have hc2 : idemEPoly.coeff 2 = 1 := by unfold idemEPoly; simp [Polynomial.coeff_X]
    have hc3 : idemEPoly.coeff 3 = 1 := by unfold idemEPoly; simp [Polynomial.coeff_X]
    have hc4 : idemEPoly.coeff 4 = 1 := by unfold idemEPoly; simp [Polynomial.coeff_X]
    rw [hc0, hc1, hc2, hc3, hc4]
    have hdec : ∀ j : ZMod 5,
        (if ((0 : ℕ) : ZMod 5) = j then (0 : ZMod 2) else 0) +
        (if ((1 : ℕ) : ZMod 5) = j then (1 : ZMod 2) else 0) +
        (if ((2 : ℕ) : ZMod 5) = j then (1 : ZMod 2) else 0) +
        (if ((3 : ℕ) : ZMod 5) = j then (1 : ZMod 2) else 0) +
        (if ((4 : ℕ) : ZMod 5) = j then (1 : ZMod 2) else 0) =
        if j = 0 then 0 else 1 := by decide
    exact hdec j
  rw [← hlhs, heq, hrhs]

lemma sum_baseSet_eq {n : ℕ} (S : Finset (ZMod 5)) :
    (∑ x : Fin n → Bool, baseSet S x) = ∑ j ∈ S, (residueCount n j : ZMod 2) := by
  unfold baseSet residueCount
  have h1 : (∑ x : Fin n → Bool, if ((weight x : ℕ) : ZMod 5) ∈ S then (1 : ZMod 2) else 0) =
      ((Finset.univ.filter (fun x : Fin n → Bool => ((weight x : ℕ) : ZMod 5) ∈ S)).card : ZMod 2) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1]
  have hcard :
      (Finset.univ.filter (fun x : Fin n → Bool => ((weight x : ℕ) : ZMod 5) ∈ S)).card =
        ∑ j ∈ S, (Finset.univ.filter (fun x : Fin n → Bool => ((weight x : ℕ) : ZMod 5) = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hne (hx1.symm.trans hx2)
  rw [hcard, Nat.cast_sum]

lemma isEvenTable_basePair_iff {n : ℕ} (k : ZMod 5) :
    IsEvenTable (basePair (n := n) k) ↔
      (residueCount n k : ZMod 2) + (residueCount n (k + 1) : ZMod 2) = 0 := by
  rw [isEvenTable_iff_sum_eq_zero, basePair, sum_baseSet_eq]
  have hne : k ≠ k + 1 := by
    intro h
    have h01 : (0 : ZMod 5) = 1 := add_left_cancel (by rw [add_zero]; exact h)
    exact (by decide : (0 : ZMod 5) ≠ 1) h01
  rw [Finset.sum_pair hne]

lemma not_isEvenTable_basePair_zero {n : ℕ} (hpos : 0 < n) (h15 : 15 ∣ n) :
    ¬IsEvenTable (basePair (n := n) 0) := by
  rw [isEvenTable_basePair_iff, zero_add,
    residueCount_mod_two hpos h15 0, residueCount_mod_two hpos h15 1]
  decide

lemma isEvenTable_basePair_one {n : ℕ} (hpos : 0 < n) (h15 : 15 ∣ n) :
    IsEvenTable (basePair (n := n) 1) := by
  rw [isEvenTable_basePair_iff,
    residueCount_mod_two hpos h15 1, residueCount_mod_two hpos h15 (1 + 1)]
  decide

lemma isEvenTable_basePair_two {n : ℕ} (hpos : 0 < n) (h15 : 15 ∣ n) :
    IsEvenTable (basePair (n := n) 2) := by
  rw [isEvenTable_basePair_iff,
    residueCount_mod_two hpos h15 2, residueCount_mod_two hpos h15 (2 + 1)]
  decide

lemma isEvenTable_basePair_three {n : ℕ} (hpos : 0 < n) (h15 : 15 ∣ n) :
    IsEvenTable (basePair (n := n) 3) := by
  rw [isEvenTable_basePair_iff,
    residueCount_mod_two hpos h15 3, residueCount_mod_two hpos h15 (3 + 1)]
  decide

lemma not_isEvenTable_basePair_four {n : ℕ} (hpos : 0 < n) (h15 : 15 ∣ n) :
    ¬IsEvenTable (basePair (n := n) 4) := by
  rw [isEvenTable_basePair_iff,
    residueCount_mod_two hpos h15 4, residueCount_mod_two hpos h15 (4 + 1)]
  decide

end Mod2Parities

section FifthRootFilter

/-- Fifth-root filter identity:
`5 * N_j = sum_{l = 0}^4 star(z^{l j}) * (1 + z^l)^n`. -/
theorem fifth_root_filter (n : ℕ) (j : ZMod 5) :
    5 * (residueCount n j : ℂ) =
      ∑ l : Fin 5, starRingEnd ℂ (zeta5 ^ (l.val * j.val)) * (1 + zeta5 ^ l.val) ^ n := by
  have h1 :
      (∑ l : Fin 5, starRingEnd ℂ (zeta5 ^ (l.val * j.val)) * (1 + zeta5 ^ l.val) ^ n) =
        ∑ l : Fin 5, ∑ x : Fin n → Bool,
          starRingEnd ℂ (zeta5 ^ (l.val * j.val)) * (zeta5 ^ l.val) ^ weight x := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← sum_pow_weight (zeta5 ^ l.val), Finset.mul_sum]
  rw [h1, Finset.sum_comm]
  have hinner : ∀ x : Fin n → Bool,
      (∑ l : Fin 5, starRingEnd ℂ (zeta5 ^ (l.val * j.val)) * (zeta5 ^ l.val) ^ weight x) =
        if ((weight x : ℕ) : ZMod 5) = j then (5 : ℂ) else 0 := by
    intro x
    set d : ℕ := weight x + 4 * j.val
    have hterm : ∀ l : Fin 5,
        starRingEnd ℂ (zeta5 ^ (l.val * j.val)) * (zeta5 ^ l.val) ^ weight x =
          (zeta5 ^ d) ^ l.val := by
      intro l
      rw [star_zeta5_pow, ← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      dsimp only [d]
      ring
    simp_rw [hterm, sum_zeta5_pow_fin5 d]
    have hiff : 5 ∣ d ↔ ((weight x : ℕ) : ZMod 5) = j := by
      rw [← ZMod.natCast_eq_zero_iff d 5]
      dsimp only [d]
      push_cast
      have h4 : (4 : ZMod 5) = -1 := by decide
      have hjcast : ((j.val : ℕ) : ZMod 5) = j := ZMod.natCast_zmod_val j
      rw [h4, hjcast]
      constructor
      · intro h
        exact eq_of_sub_eq_zero (by linear_combination h)
      · intro h
        rw [h]
        ring
    by_cases h : ((weight x : ℕ) : ZMod 5) = j
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, residueCount]

/-- Exact fifth-root filter for `5 r = T + 2 A + 2 B` (`10 ∣ n`). -/
theorem five_mul_residueCount_zero {n : ℕ} (h10 : 10 ∣ n) :
    5 * (residueCount n 0 : ℝ) =
      (2 : ℝ) ^ n + 2 * goldenG ^ n + 2 * goldenH ^ n := by
  have hc := fifth_root_filter n 0
  rw [Fin.sum_univ_five] at hc
  have hv0 : (0 : ZMod 5).val = 0 := rfl
  rw [hv0] at hc
  simp only [mul_zero, pow_zero, map_one, one_mul, Fin.val_zero, Fin.val_one, Fin.val_two] at hc
  change 5 * (residueCount n 0 : ℂ) =
    (1 + zeta5 ^ 0) ^ n + (1 + zeta5 ^ 1) ^ n + (1 + zeta5 ^ 2) ^ n +
      (1 + zeta5 ^ 3) ^ n + (1 + zeta5 ^ 4) ^ n at hc
  rw [pow_zero, pow_one, one_add_zeta5_pow_of_ten_dvd h10, one_add_zeta5_sq_pow_of_ten_dvd h10,
    one_add_zeta5_cube_pow_of_ten_dvd h10, one_add_zeta5_four_pow_of_ten_dvd h10] at hc
  have h2 : (1 + (1 : ℂ)) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) := by norm_num
  rw [h2] at hc
  have hre' := congrArg Complex.re hc
  have h5re : (5 : ℂ).re = 5 := rfl
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero, h5re] at hre'
  linarith

/-- Exact fifth-root filter for `5 s = T + h A - g B` (`10 ∣ n`). -/
theorem five_mul_residueCount_one {n : ℕ} (h10 : 10 ∣ n) :
    5 * (residueCount n 1 : ℝ) =
      (2 : ℝ) ^ n + goldenH * goldenG ^ n - goldenG * goldenH ^ n := by
  have hc := fifth_root_filter n 1
  rw [Fin.sum_univ_five] at hc
  have hv1 : (1 : ZMod 5).val = 1 := rfl
  rw [hv1] at hc
  change 5 * (residueCount n 1 : ℂ) =
    starRingEnd ℂ (zeta5 ^ (0 * 1)) * (1 + zeta5 ^ 0) ^ n +
    starRingEnd ℂ (zeta5 ^ (1 * 1)) * (1 + zeta5 ^ 1) ^ n +
    starRingEnd ℂ (zeta5 ^ (2 * 1)) * (1 + zeta5 ^ 2) ^ n +
    starRingEnd ℂ (zeta5 ^ (3 * 1)) * (1 + zeta5 ^ 3) ^ n +
    starRingEnd ℂ (zeta5 ^ (4 * 1)) * (1 + zeta5 ^ 4) ^ n at hc
  simp only [mul_one, pow_zero, pow_one, map_one, one_mul] at hc
  rw [star_zeta5, star_zeta5_sq, star_zeta5_cube, star_zeta5_four,
    one_add_zeta5_pow_of_ten_dvd h10, one_add_zeta5_sq_pow_of_ten_dvd h10,
    one_add_zeta5_cube_pow_of_ten_dvd h10, one_add_zeta5_four_pow_of_ten_dvd h10] at hc
  have h2 : (1 + (1 : ℂ)) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) := by norm_num
  rw [h2] at hc
  have hgroup :
      (((2 : ℝ) ^ n : ℝ) : ℂ) + zeta5 ^ 4 * ((goldenG ^ n : ℝ) : ℂ) +
        zeta5 ^ 3 * ((goldenH ^ n : ℝ) : ℂ) + zeta5 ^ 2 * ((goldenH ^ n : ℝ) : ℂ) +
        zeta5 * ((goldenG ^ n : ℝ) : ℂ) =
      (((2 : ℝ) ^ n : ℝ) : ℂ) + (zeta5 + zeta5 ^ 4) * ((goldenG ^ n : ℝ) : ℂ) +
        (zeta5 ^ 2 + zeta5 ^ 3) * ((goldenH ^ n : ℝ) : ℂ) := by ring
  rw [hgroup, zeta5_add_pow_four_eq_goldenH, zeta5_sq_add_cube_eq_neg_goldenG] at hc
  have hre := congrArg Complex.re hc
  have h5re : (5 : ℂ).re = 5 := rfl
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.natCast_re,
    Complex.ofReal_im, Complex.natCast_im, Complex.neg_im, mul_zero, sub_zero, neg_zero, h5re] at hre
  linarith

/-- Exact fifth-root filter for `5 t = T - g A + h B` (`10 ∣ n`). -/
theorem five_mul_residueCount_two {n : ℕ} (h10 : 10 ∣ n) :
    5 * (residueCount n 2 : ℝ) =
      (2 : ℝ) ^ n - goldenG * goldenG ^ n + goldenH * goldenH ^ n := by
  have hc := fifth_root_filter n 2
  rw [Fin.sum_univ_five] at hc
  have hv2 : (2 : ZMod 5).val = 2 := rfl
  rw [hv2] at hc
  change 5 * (residueCount n 2 : ℂ) =
    starRingEnd ℂ (zeta5 ^ (0 * 2)) * (1 + zeta5 ^ 0) ^ n +
    starRingEnd ℂ (zeta5 ^ (1 * 2)) * (1 + zeta5 ^ 1) ^ n +
    starRingEnd ℂ (zeta5 ^ (2 * 2)) * (1 + zeta5 ^ 2) ^ n +
    starRingEnd ℂ (zeta5 ^ (3 * 2)) * (1 + zeta5 ^ 3) ^ n +
    starRingEnd ℂ (zeta5 ^ (4 * 2)) * (1 + zeta5 ^ 4) ^ n at hc
  have h6 : zeta5 ^ (3 * 2) = zeta5 := by rw [zeta5_pow_mod]; simp
  have h8 : zeta5 ^ (4 * 2) = zeta5 ^ 3 := by rw [zeta5_pow_mod]
  rw [h6, h8] at hc
  simp only [zero_mul, one_mul, pow_zero, pow_one, map_one, one_mul] at hc
  have h22 : (2 * 2 : ℕ) = 4 := rfl
  rw [h22] at hc
  rw [star_zeta5_sq, star_zeta5_four, star_zeta5, star_zeta5_cube,
    one_add_zeta5_pow_of_ten_dvd h10, one_add_zeta5_sq_pow_of_ten_dvd h10,
    one_add_zeta5_cube_pow_of_ten_dvd h10, one_add_zeta5_four_pow_of_ten_dvd h10] at hc
  have h2 : (1 + (1 : ℂ)) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) := by norm_num
  rw [h2] at hc
  have hgroup :
      (((2 : ℝ) ^ n : ℝ) : ℂ) + zeta5 ^ 3 * ((goldenG ^ n : ℝ) : ℂ) +
        zeta5 * ((goldenH ^ n : ℝ) : ℂ) + zeta5 ^ 4 * ((goldenH ^ n : ℝ) : ℂ) +
        zeta5 ^ 2 * ((goldenG ^ n : ℝ) : ℂ) =
      (((2 : ℝ) ^ n : ℝ) : ℂ) + (zeta5 ^ 2 + zeta5 ^ 3) * ((goldenG ^ n : ℝ) : ℂ) +
        (zeta5 + zeta5 ^ 4) * ((goldenH ^ n : ℝ) : ℂ) := by ring
  rw [hgroup, zeta5_add_pow_four_eq_goldenH, zeta5_sq_add_cube_eq_neg_goldenG] at hc
  have hre := congrArg Complex.re hc
  have h5re : (5 : ℂ).re = 5 := rfl
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.natCast_re,
    Complex.ofReal_im, Complex.natCast_im, Complex.neg_im, mul_zero, sub_zero, neg_zero, h5re] at hre
  linarith

end FifthRootFilter

section BaseSums

/-- The base exponential sum `F = A - 2 r - 2 s z` for pair `{0, 1}`. -/
noncomputable def Fsum (n : ℕ) : ℂ :=
  ((goldenG ^ n : ℝ) : ℂ) - 2 * (residueCount n 0 : ℂ) - 2 * (residueCount n 1 : ℂ) * zeta5

/-- The base exponential sum `G = A - 2 s z - 2 t z^2` for pair `{1, 2}`. -/
noncomputable def Gsum (n : ℕ) : ℂ :=
  ((goldenG ^ n : ℝ) : ℂ) - 2 * (residueCount n 1 : ℂ) * zeta5 -
    2 * (residueCount n 2 : ℂ) * zeta5 ^ 2

/-- The base exponential sum `H = A + 2 g t` for pair `{2, 3}`. -/
noncomputable def Hsum (n : ℕ) : ℂ :=
  ((goldenG ^ n : ℝ) : ℂ) + 2 * (goldenG : ℂ) * (residueCount n 2 : ℂ)

lemma Qsum_baseSet {n : ℕ} (S : Finset (ZMod 5)) :
    Qsum (baseSet (n := n) S) =
      Qsum (fun _ : Fin n → Bool => (0 : ZMod 2)) -
        2 * ∑ j ∈ S, (residueCount n j : ℂ) * zeta5 ^ j.val := by
  unfold Qsum baseSet
  have hterm : ∀ x : Fin n → Bool,
      signZ2 (if ((weight x : ℕ) : ZMod 5) ∈ S then 1 else 0) * zeta5 ^ weight x =
        zeta5 ^ weight x -
          (if ((weight x : ℕ) : ZMod 5) ∈ S then 2 * zeta5 ^ weight x else 0) := by
    intro x
    by_cases hx : ((weight x : ℕ) : ZMod 5) ∈ S
    · simp [hx]
      ring
    · simp [hx]
  simp_rw [hterm, Finset.sum_sub_distrib, signZ2_zero, one_mul]
  congr 1
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  have hpart :
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ((weight x : ℕ) : ZMod 5) ∈ S),
          zeta5 ^ weight x) =
        ∑ j ∈ S, ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ((weight x : ℕ) : ZMod 5) = j),
          zeta5 ^ weight x := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext x
      simp
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hne (hx1.symm.trans hx2)
  rw [hpart]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hconst :
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ((weight x : ℕ) : ZMod 5) = j),
          zeta5 ^ weight x) =
        ∑ _x ∈ Finset.univ.filter (fun x : Fin n → Bool => ((weight x : ℕ) : ZMod 5) = j),
          zeta5 ^ j.val := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [zeta5_pow_zmod5, hx]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, residueCount]

lemma Qsum_basePair_zero {n : ℕ} (h10 : 10 ∣ n) :
    Qsum (basePair (n := n) 0) = Fsum n := by
  unfold basePair Fsum
  rw [Qsum_baseSet, Qsum_zero_of_ten_dvd h10, zero_add]
  have hne : (0 : ZMod 5) ≠ 1 := by decide
  rw [Finset.sum_pair hne]
  have hv0 : (0 : ZMod 5).val = 0 := rfl
  have hv1 : (1 : ZMod 5).val = 1 := rfl
  rw [hv0, hv1]
  ring

lemma Qsum_basePair_one {n : ℕ} (h10 : 10 ∣ n) :
    Qsum (basePair (n := n) 1) = Gsum n := by
  unfold basePair Gsum
  rw [Qsum_baseSet, Qsum_zero_of_ten_dvd h10]
  have hne : (1 : ZMod 5) ≠ 1 + 1 := by decide
  rw [Finset.sum_pair hne]
  have hv1 : (1 : ZMod 5).val = 1 := rfl
  have hv2 : (1 + 1 : ZMod 5).val = 2 := rfl
  have h11 : (1 + 1 : ZMod 5) = 2 := rfl
  rw [hv1, hv2, h11]
  ring

lemma Qsum_basePair_two {n : ℕ} (h10 : 10 ∣ n) :
    Qsum (basePair (n := n) 2) = Hsum n := by
  have h5 : 5 ∣ n := dvd_trans (by decide) h10
  unfold basePair Hsum
  rw [Qsum_baseSet, Qsum_zero_of_ten_dvd h10]
  have hne : (2 : ZMod 5) ≠ 2 + 1 := by decide
  rw [Finset.sum_pair hne]
  have hv2 : (2 : ZMod 5).val = 2 := rfl
  have hv3 : (2 + 1 : ZMod 5).val = 3 := rfl
  have h21 : (2 + 1 : ZMod 5) = 3 := rfl
  rw [hv2, hv3, h21, residueCount_three_eq_two h5]
  have hcomb :
      ((goldenG ^ n : ℝ) : ℂ) -
        2 * ((residueCount n 2 : ℂ) * zeta5 ^ 2 + (residueCount n 2 : ℂ) * zeta5 ^ 3) =
      ((goldenG ^ n : ℝ) : ℂ) - 2 * (residueCount n 2 : ℂ) * (zeta5 ^ 2 + zeta5 ^ 3) := by
    ring
  rw [hcomb, zeta5_sq_add_cube_eq_neg_goldenG]
  ring

lemma basePair_three_eq_compCube {n : ℕ} (h5 : 5 ∣ n) :
    basePair (n := n) 3 = fun x => basePair 1 (compCube x) := by
  have hn5 : (n : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff n 5).mpr h5
  funext x
  unfold basePair baseSet
  have hwc : ((weight (compCube x) : ℕ) : ZMod 5) = -((weight x : ℕ) : ZMod 5) := by
    have h := congrArg (fun m : ℕ => (m : ZMod 5)) (weight_compCube_add x)
    push_cast at h
    rw [hn5] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [hwc]
  have hiff : ∀ j : ZMod 5, j ∈ ({3, 3 + 1} : Finset (ZMod 5)) ↔
      -j ∈ ({1, 1 + 1} : Finset (ZMod 5)) := by decide
  simp [hiff]

lemma basePair_four_eq_compCube {n : ℕ} (h5 : 5 ∣ n) :
    basePair (n := n) 4 = fun x => basePair 0 (compCube x) := by
  have hn5 : (n : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff n 5).mpr h5
  funext x
  unfold basePair baseSet
  have hwc : ((weight (compCube x) : ℕ) : ZMod 5) = -((weight x : ℕ) : ZMod 5) := by
    have h := congrArg (fun m : ℕ => (m : ZMod 5)) (weight_compCube_add x)
    push_cast at h
    rw [hn5] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [hwc]
  have hiff : ∀ j : ZMod 5, j ∈ ({4, 4 + 1} : Finset (ZMod 5)) ↔
      -j ∈ ({0, 0 + 1} : Finset (ZMod 5)) := by decide
  simp [hiff]

/-- Exact formula for `Q(p)` after flipping a single entry `a` of `p`. -/
lemma Qsum_singleFlip {n : ℕ} (p : (Fin n → Bool) → ZMod 2) (a : Fin n → Bool) :
    Qsum (singleFlip p a) = Qsum p - 2 * signZ2 (p a) * zeta5 ^ weight a := by
  unfold Qsum singleFlip
  have hdiff :
      (∑ x : Fin n → Bool, signZ2 (p x + if x = a then 1 else 0) * zeta5 ^ weight x) -
        (∑ x : Fin n → Bool, signZ2 (p x) * zeta5 ^ weight x) =
      -(2 * signZ2 (p a) * zeta5 ^ weight a) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
    · simp only [↓reduceIte, signZ2_add_one]
      ring
    · intro x _ hxa
      simp [hxa]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  linear_combination hdiff

/-- Sign sequence `(sigma_0, ..., sigma_4) = (-1, -1, 1, 1, 1)` for repairs of `F`. -/
def repairSign (j : ZMod 5) : ℝ :=
  if j ∈ ({0, 1} : Finset (ZMod 5)) then -1 else 1

lemma Qsum_singleFlip_basePair_zero {n : ℕ} (h10 : 10 ∣ n) (a : Fin n → Bool) :
    Qsum (singleFlip (basePair (n := n) 0) a) =
      Fsum n - 2 * (repairSign ((weight a : ℕ) : ZMod 5) : ℂ) *
        zeta5 ^ ((weight a : ℕ) : ZMod 5).val := by
  rw [Qsum_singleFlip, Qsum_basePair_zero h10, zeta5_pow_zmod5 (weight a)]
  congr 2
  unfold basePair baseSet repairSign
  rw [zero_add]
  by_cases h : ((weight a : ℕ) : ZMod 5) ∈ ({0, 1} : Finset (ZMod 5)) <;> simp [h]

end BaseSums

end IvanovViola
