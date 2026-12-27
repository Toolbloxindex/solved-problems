module

public import AKLT.ThreeSpin

/-!
# Exact Recoupling Overlap via Signed Triple Chu-Vandermonde

This module evaluates the exact overlap between the coupled orthonormal bases `u12` of `im P12`
and `u23` of `im P23` without any Wigner `6j`-symbol machinery:
* Explicit three-site coordinate formulas for `embed12LM (hwVec (a+b) c k)` and
  `embed23LM (hwVec a (b+c) k)`
* Exact cancellation of all square roots in the inner product and evaluation via
  `signed_triple_chu_vandermonde`
* Exact recoupling overlap theorem `inner_u12_u23`:
  `⟪u12 idx1, u23 idx2⟫_ℂ = δ_{k1,k2} δ_{t1,t2} √(lambda k a b c)`
* Exact action of `P23` on `u12`, `P12` on `u23`, and `P12 * P23 * P12` on `u12`, plus
  `u12_zero_eq_u23_zero`.
-/

@[expose] public section

namespace AKLT

open scoped InnerProductSpace

/-! ### Three-Site Coordinates of Embedded Highest-Weight Vectors -/

lemma embed12_hwVec_coord (a b c k : ℕ) (hk : k ≤ min (a + b) c)
    (r : Fin (a + 1)) (s : Fin (b + 1)) (t : Fin (c + 1)) :
    (embed12LM a b c (hwVec (a + b) c k hk)) (r, s, t) =
      if r.1 + s.1 + t.1 = k then
        ((hwCoeff (a + b) c k (r.1 + s.1) * dickeCoeff a b r.1 s.1 : ℝ) : ℂ)
      else 0 := by
  rw [← EuclideanSpace.basisFun_inner (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ _ (r, s, t)]
  unfold hwVec
  rw [map_sum, inner_sum]
  by_cases hsum : r.1 + s.1 + t.1 = k
  · rw [ite_eq_left hsum]
    have hj_lt : r.1 + s.1 < k + 1 := by omega
    rw [Finset.sum_eq_single (⟨r.1 + s.1, hj_lt⟩ : Fin (k + 1))]
    · rw [map_smul, inner_smul_right, EuclideanSpace.basisFun_inner, embed12LM_coord]
      have hcond : t = (⟨k - (r.1 + s.1), by omega⟩ : Fin (c + 1)) ∧ r.1 + s.1 = r.1 + s.1 := by
        refine ⟨?_, rfl⟩
        ext
        dsimp
        omega
      rw [ite_eq_left hcond, Complex.ofReal_mul]
    · intro j _ hj
      rw [map_smul, inner_smul_right, EuclideanSpace.basisFun_inner, embed12LM_coord]
      have hneg : ¬ (t = (⟨k - j.1, by omega⟩ : Fin (c + 1)) ∧ r.1 + s.1 = j.1) := by
        rintro ⟨_, h2⟩
        exact hj (Fin.ext h2.symm)
      rw [ite_eq_right hneg, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right hsum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, inner_smul_right, EuclideanSpace.basisFun_inner, embed12LM_coord]
    have hneg : ¬ (t = (⟨k - j.1, by omega⟩ : Fin (c + 1)) ∧ r.1 + s.1 = j.1) := by
      rintro ⟨h1, h2⟩
      have ht : t.1 = k - j.1 := congrArg Fin.val h1
      have hjk : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
      omega
    rw [ite_eq_right hneg, mul_zero]

lemma embed23_hwVec_coord (a b c k : ℕ) (hk : k ≤ min a (b + c))
    (r : Fin (a + 1)) (s : Fin (b + 1)) (t : Fin (c + 1)) :
    (embed23LM a b c (hwVec a (b + c) k hk)) (r, s, t) =
      if r.1 + s.1 + t.1 = k then
        ((hwCoeff a (b + c) k r.1 * dickeCoeff b c s.1 t.1 : ℝ) : ℂ)
      else 0 := by
  rw [← EuclideanSpace.basisFun_inner (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ _ (r, s, t)]
  unfold hwVec
  rw [map_sum, inner_sum]
  by_cases hsum : r.1 + s.1 + t.1 = k
  · rw [ite_eq_left hsum]
    have hj_lt : r.1 < k + 1 := by omega
    rw [Finset.sum_eq_single (⟨r.1, hj_lt⟩ : Fin (k + 1))]
    · rw [map_smul, inner_smul_right, EuclideanSpace.basisFun_inner, embed23LM_coord]
      have hcond : r = (⟨r.1, by omega⟩ : Fin (a + 1)) ∧ s.1 + t.1 = k - r.1 := by
        exact ⟨rfl, by omega⟩
      rw [ite_eq_left hcond, Complex.ofReal_mul]
    · intro j _ hj
      rw [map_smul, inner_smul_right, EuclideanSpace.basisFun_inner, embed23LM_coord]
      have hneg : ¬ (r = (⟨j.1, by omega⟩ : Fin (a + 1)) ∧ s.1 + t.1 = k - j.1) := by
        rintro ⟨h1, _⟩
        exact hj (Fin.ext (congrArg Fin.val h1).symm)
      rw [ite_eq_right hneg, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right hsum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, inner_smul_right, EuclideanSpace.basisFun_inner, embed23LM_coord]
    have hneg : ¬ (r = (⟨j.1, by omega⟩ : Fin (a + 1)) ∧ s.1 + t.1 = k - j.1) := by
      rintro ⟨h1, h2⟩
      have hr : r.1 = j.1 := congrArg Fin.val h1
      have hjk : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
      omega
    rw [ite_eq_right hneg, mul_zero]

/-! ### Exact Rational Cancellation in the Highest-Weight Overlap -/

private lemma hw_overlap_term_eq (a b c k r s t : ℕ)
    (hk : k ≤ min a c) (hsb : s ≤ b) (hrst : r + s + t = k) :
    (hwCoeff (a + b) c k (r + s) * dickeCoeff a b r s) *
      (hwCoeff a (b + c) k r * dickeCoeff b c s t) =
    ((-1 : ℝ) ^ s * (b.choose s : ℝ) *
      (((a + b - k) + t).choose t : ℝ) * (((b + c - k) + r).choose r : ℝ)) /
      (((a + b).choose k * (b + c).choose k : ℕ) : ℝ) := by
  have hka : k ≤ a := le_trans hk (min_le_left a c)
  have hkc : k ≤ c := le_trans hk (min_le_right a c)
  have hra : r ≤ a := by omega
  have htc : t ≤ c := by omega
  have hrs_ab : r + s ≤ a + b := by omega
  have hst_bc : s + t ≤ b + c := by omega
  have hkt : k - (r + s) = t := by omega
  have hkr : k - r = s + t := by omega
  have ha_pos : (0 : ℝ) < (a.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hra
  have hc_pos : (0 : ℝ) < (c.choose t : ℝ) := by exact_mod_cast Nat.choose_pos htc
  have hab_rs_pos : (0 : ℝ) < ((a + b).choose (r + s) : ℝ) := by exact_mod_cast Nat.choose_pos hrs_ab
  have hbc_st_pos : (0 : ℝ) < ((b + c).choose (s + t) : ℝ) := by exact_mod_cast Nat.choose_pos hst_bc
  have hab_k_pos : (0 : ℝ) < ((a + b).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ a + b)
  have hbc_k_pos : (0 : ℝ) < ((b + c).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ b + c)
  have hsign : (-1 : ℝ) ^ (r + s) * (-1 : ℝ) ^ r = (-1 : ℝ) ^ s := by
    rw [← pow_add]
    have hexp : r + s + r = 2 * r + s := by omega
    rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have hmag :
      ((k.choose (r + s) : ℝ) / Real.sqrt (((a + b).choose (r + s) * c.choose (k - (r + s)) : ℕ) : ℝ) *
        dickeCoeff a b r s) *
      ((k.choose r : ℝ) / Real.sqrt ((a.choose r * (b + c).choose (k - r) : ℕ) : ℝ) *
        dickeCoeff b c s t) =
      ((k.choose (r + s) : ℝ) * (k.choose r : ℝ) * (b.choose s : ℝ)) /
        (((a + b).choose (r + s) : ℝ) * ((b + c).choose (s + t) : ℝ)) := by
    have hL_nonneg : 0 ≤ ((k.choose (r + s) : ℝ) /
        Real.sqrt (((a + b).choose (r + s) * c.choose (k - (r + s)) : ℕ) : ℝ) *
        dickeCoeff a b r s) *
        ((k.choose r : ℝ) / Real.sqrt ((a.choose r * (b + c).choose (k - r) : ℕ) : ℝ) *
        dickeCoeff b c s t) := by
      unfold dickeCoeff
      positivity
    have hR_nonneg : 0 ≤ ((k.choose (r + s) : ℝ) * (k.choose r : ℝ) * (b.choose s : ℝ)) /
        (((a + b).choose (r + s) : ℝ) * ((b + c).choose (s + t) : ℝ)) := by
      positivity
    apply (sq_eq_sq₀ hL_nonneg hR_nonneg).mp
    unfold dickeCoeff
    rw [hkt, hkr]
    rw [mul_pow, mul_pow, mul_pow, div_pow, div_pow, div_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
  have hflip1 : ((a + b).choose k : ℝ) * (k.choose (r + s) : ℝ) =
      ((a + b).choose (r + s) : ℝ) * (((a + b - k) + t).choose t : ℝ) := by
    have hNat := choose_flip (n := a + b) (k := k) (j := r + s) (by omega)
    have heq1 : a + b - (r + s) = a + b - k + t := by omega
    rw [heq1, hkt] at hNat
    exact_mod_cast hNat
  have hflip2 : ((b + c).choose k : ℝ) * (k.choose r : ℝ) =
      ((b + c).choose (s + t) : ℝ) * (((b + c - k) + r).choose r : ℝ) := by
    have hNat := choose_flip (n := b + c) (k := k) (j := s + t) (by omega)
    have hsym : k.choose (s + t) = k.choose r := by
      have h := Nat.choose_symm (n := k) (k := r) (by omega)
      rw [hkr] at h
      exact h
    have heq1 : b + c - (s + t) = b + c - k + r := by omega
    have heq2 : k - (s + t) = r := by omega
    rw [hsym, heq1, heq2] at hNat
    exact_mod_cast hNat
  have hrat :
      ((k.choose (r + s) : ℝ) * (k.choose r : ℝ) * (b.choose s : ℝ)) /
        (((a + b).choose (r + s) : ℝ) * ((b + c).choose (s + t) : ℝ)) =
      ((b.choose s : ℝ) * (((a + b - k) + t).choose t : ℝ) * (((b + c - k) + r).choose r : ℝ)) /
        (((a + b).choose k * (b + c).choose k : ℕ) : ℝ) := by
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    calc
      (k.choose (r + s) : ℝ) * (k.choose r : ℝ) * (b.choose s : ℝ) *
          (((a + b).choose k : ℝ) * ((b + c).choose k : ℝ))
        = (b.choose s : ℝ) * (((a + b).choose k : ℝ) * (k.choose (r + s) : ℝ)) *
          (((b + c).choose k : ℝ) * (k.choose r : ℝ)) := by ring
      _ = (b.choose s : ℝ) * (((a + b).choose (r + s) : ℝ) * (((a + b - k) + t).choose t : ℝ)) *
          (((b + c).choose (s + t) : ℝ) * (((b + c - k) + r).choose r : ℝ)) := by
          rw [hflip1, hflip2]
      _ = (b.choose s : ℝ) * (((a + b - k) + t).choose t : ℝ) * (((b + c - k) + r).choose r : ℝ) *
          (((a + b).choose (r + s) : ℝ) * ((b + c).choose (s + t) : ℝ)) := by ring
  unfold hwCoeff
  have hrearr :
      ((-1 : ℝ) ^ (r + s) *
          ((k.choose (r + s) : ℝ) / Real.sqrt (((a + b).choose (r + s) * c.choose (k - (r + s)) : ℕ) : ℝ)) *
          dickeCoeff a b r s) *
        ((-1 : ℝ) ^ r *
          ((k.choose r : ℝ) / Real.sqrt ((a.choose r * (b + c).choose (k - r) : ℕ) : ℝ)) *
          dickeCoeff b c s t) =
      ((-1 : ℝ) ^ (r + s) * (-1 : ℝ) ^ r) *
        (((k.choose (r + s) : ℝ) /
            Real.sqrt (((a + b).choose (r + s) * c.choose (k - (r + s)) : ℕ) : ℝ) *
            dickeCoeff a b r s) *
          ((k.choose r : ℝ) / Real.sqrt ((a.choose r * (b + c).choose (k - r) : ℕ) : ℝ) *
            dickeCoeff b c s t)) := by ring
  rw [hrearr, hsign, hmag, hrat]
  ring

/-- Exact highest-weight overlap via `signed_triple_chu_vandermonde`. -/
theorem inner_embed12_embed23_hwVec (a b c k : ℕ) (hk : k ≤ min a c) :
    ⟪embed12LM a b c (hwVec (a + b) c k (by omega)),
      embed23LM a b c (hwVec a (b + c) k (by omega))⟫_ℂ =
    Complex.ofReal (((a + b + c - k + 1).choose k : ℝ) /
      (((a + b).choose k * (b + c).choose k : ℕ) : ℝ)) := by
  let eb := EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ
  have hsum : ∀ u v : ThreeSpinSpace a b c,
      ⟪u, v⟫_ℂ = ∑ i : Fin (a + 1) × Fin (b + 1) × Fin (c + 1),
        starRingEnd ℂ (u i) * v i := fun u v => by
    conv_lhs => rw [← eb.sum_repr' u]
    simp only [sum_inner, inner_smul_left, eb, EuclideanSpace.basisFun_inner]
  rw [hsum]
  have hterm : ∀ rst : Fin (a + 1) × Fin (b + 1) × Fin (c + 1),
      starRingEnd ℂ ((embed12LM a b c (hwVec (a + b) c k (by omega))) rst) *
        (embed23LM a b c (hwVec a (b + c) k (by omega))) rst =
      Complex.ofReal (if rst.1.1 + rst.2.1.1 + rst.2.2.1 = k then
        ((-1 : ℝ) ^ rst.2.1.1 * (b.choose rst.2.1.1 : ℝ) *
          (((a + b - k) + rst.2.2.1).choose rst.2.2.1 : ℝ) *
          (((b + c - k) + rst.1.1).choose rst.1.1 : ℝ)) /
          (((a + b).choose k * (b + c).choose k : ℕ) : ℝ)
      else 0) := by
    rintro ⟨r, s, t⟩
    rw [embed12_hwVec_coord, embed23_hwVec_coord]
    split_ifs with h1
    · rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal
        (hw_overlap_term_eq a b c k r.1 s.1 t.1 hk (Nat.lt_succ_iff.mp s.2) h1)
    · simp
  simp_rw [hterm]
  rw [← Complex.ofReal_sum]
  congr 1
  let D : ℝ := (((a + b).choose k * (b + c).choose k : ℕ) : ℝ)
  have hreal :
      (∑ rst : Fin (a + 1) × Fin (b + 1) × Fin (c + 1),
        if rst.1.1 + rst.2.1.1 + rst.2.2.1 = k then
          ((-1 : ℝ) ^ rst.2.1.1 * (b.choose rst.2.1.1 : ℝ) *
            (((a + b - k) + rst.2.2.1).choose rst.2.2.1 : ℝ) *
            (((b + c - k) + rst.1.1).choose rst.1.1 : ℝ)) / D
        else 0) =
      (∑ s : Fin (b + 1), (-1 : ℝ) ^ s.1 * (b.choose s.1 : ℝ) *
        (∑ r : Fin (a + 1), ∑ t : Fin (c + 1),
          if r.1 + s.1 + t.1 = k then
            (((a + b - k) + t.1).choose t.1 : ℝ) * (((b + c - k) + r.1).choose r.1 : ℝ)
          else 0)) / D := by
    rw [Finset.sum_div, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  rw [hreal]
  congr 1
  have hinner : ∀ s : Fin (b + 1),
      (∑ r : Fin (a + 1), ∑ t : Fin (c + 1),
        if r.1 + s.1 + t.1 = k then
          (((a + b - k) + t.1).choose t.1 : ℝ) * (((b + c - k) + r.1).choose r.1 : ℝ)
        else 0) =
      if s.1 ≤ k then
        ∑ r ∈ Finset.range (k - s.1 + 1),
          (((a + b - k) + (k - s.1 - r)).choose (k - s.1 - r) : ℝ) *
            (((b + c - k) + r).choose r : ℝ)
      else 0 := by
    intro s
    by_cases hsk : s.1 ≤ k
    · rw [ite_eq_left hsk]
      have hka : k ≤ a := le_trans hk (min_le_left a c)
      have hkc : k ≤ c := le_trans hk (min_le_right a c)
      have ht_sum : ∀ r : Fin (a + 1),
          (∑ t : Fin (c + 1),
            if r.1 + s.1 + t.1 = k then
              (((a + b - k) + t.1).choose t.1 : ℝ) * (((b + c - k) + r.1).choose r.1 : ℝ)
            else 0) =
          if r.1 ≤ k - s.1 then
            (((a + b - k) + (k - s.1 - r.1)).choose (k - s.1 - r.1) : ℝ) *
              (((b + c - k) + r.1).choose r.1 : ℝ)
          else 0 := by
        intro r
        by_cases hrs : r.1 ≤ k - s.1
        · rw [ite_eq_left hrs]
          have ht_lt : k - s.1 - r.1 < c + 1 := by omega
          rw [Finset.sum_eq_single (⟨k - s.1 - r.1, ht_lt⟩ : Fin (c + 1))]
          · rw [ite_eq_left (by dsimp; omega)]
          · intro t _ ht
            rw [ite_eq_right]
            intro heq
            apply ht
            ext
            dsimp
            omega
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [ite_eq_right hrs]
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [ite_eq_right]
          omega
      simp_rw [ht_sum]
      rw [Fin.sum_univ_eq_sum_range (fun r =>
        if r ≤ k - s.1 then
          (((a + b - k) + (k - s.1 - r)).choose (k - s.1 - r) : ℝ) *
            (((b + c - k) + r).choose r : ℝ)
        else 0) (a + 1)]
      have hsub : Finset.range (k - s.1 + 1) ⊆ Finset.range (a + 1) :=
        Finset.range_mono (by omega)
      calc
        ∑ r ∈ Finset.range (a + 1),
            (if r ≤ k - s.1 then
              (((a + b - k) + (k - s.1 - r)).choose (k - s.1 - r) : ℝ) *
                (((b + c - k) + r).choose r : ℝ)
            else 0)
          = ∑ r ∈ Finset.range (k - s.1 + 1),
              (if r ≤ k - s.1 then
                (((a + b - k) + (k - s.1 - r)).choose (k - s.1 - r) : ℝ) *
                  (((b + c - k) + r).choose r : ℝ)
              else 0) := by
              symm
              exact Finset.sum_subset hsub fun r _ hnot => by
                rw [ite_eq_right]
                simp only [Finset.mem_range] at hnot
                omega
        _ = ∑ r ∈ Finset.range (k - s.1 + 1),
              (((a + b - k) + (k - s.1 - r)).choose (k - s.1 - r) : ℝ) *
                (((b + c - k) + r).choose r : ℝ) := by
              refine Finset.sum_congr rfl fun r hr => ?_
              rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
    · rw [ite_eq_right hsk]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => ?_
      rw [ite_eq_right]
      omega
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun s =>
    (-1 : ℝ) ^ s * (b.choose s : ℝ) *
      if s ≤ k then
        ∑ r ∈ Finset.range (k - s + 1),
          (((a + b - k) + (k - s - r)).choose (k - s - r) : ℝ) *
            (((b + c - k) + r).choose r : ℝ)
      else 0) (b + 1)]
  have hrange_eq :
      (∑ s ∈ Finset.range (b + 1),
        (-1 : ℝ) ^ s * (b.choose s : ℝ) *
          if s ≤ k then
            ∑ r ∈ Finset.range (k - s + 1),
              (((a + b - k) + (k - s - r)).choose (k - s - r) : ℝ) *
                (((b + c - k) + r).choose r : ℝ)
          else 0) =
      ∑ s ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ s * (b.choose s : ℝ) *
          ∑ r ∈ Finset.range (k - s + 1),
            (((a + b - k) + (k - s - r)).choose (k - s - r) : ℝ) *
              (((b + c - k) + r).choose r : ℝ) := by
    by_cases hbk : b ≤ k
    · have hsub : Finset.range (b + 1) ⊆ Finset.range (k + 1) :=
        Finset.range_mono (by omega)
      calc
        ∑ s ∈ Finset.range (b + 1),
            (-1 : ℝ) ^ s * (b.choose s : ℝ) *
              (if s ≤ k then
                ∑ r ∈ Finset.range (k - s + 1),
                  (((a + b - k) + (k - s - r)).choose (k - s - r) : ℝ) *
                    (((b + c - k) + r).choose r : ℝ)
              else 0)
          = ∑ s ∈ Finset.range (b + 1),
              (-1 : ℝ) ^ s * (b.choose s : ℝ) *
                ∑ r ∈ Finset.range (k - s + 1),
                  (((a + b - k) + (k - s - r)).choose (k - s - r) : ℝ) *
                    (((b + c - k) + r).choose r : ℝ) := by
              refine Finset.sum_congr rfl fun s hs => ?_
              have hsk : s ≤ k := by have := Finset.mem_range.mp hs; omega
              rw [ite_eq_left hsk]
        _ = ∑ s ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ s * (b.choose s : ℝ) *
                ∑ r ∈ Finset.range (k - s + 1),
                  (((a + b - k) + (k - s - r)).choose (k - s - r) : ℝ) *
                    (((b + c - k) + r).choose r : ℝ) := by
              exact Finset.sum_subset hsub fun s _ hnot => by
                have hlt : b < s := by simp only [Finset.mem_range] at hnot; omega
                rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
    · have hsub : Finset.range (k + 1) ⊆ Finset.range (b + 1) :=
        Finset.range_mono (by omega)
      calc
        ∑ s ∈ Finset.range (b + 1),
            (-1 : ℝ) ^ s * (b.choose s : ℝ) *
              (if s ≤ k then
                ∑ r ∈ Finset.range (k - s + 1),
                  (((a + b - k) + (k - s - r)).choose (k - s - r) : ℝ) *
                    (((b + c - k) + r).choose r : ℝ)
              else 0)
          = ∑ s ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ s * (b.choose s : ℝ) *
                (if s ≤ k then
                  ∑ r ∈ Finset.range (k - s + 1),
                    (((a + b - k) + (k - s - r)).choose (k - s - r) : ℝ) *
                      (((b + c - k) + r).choose r : ℝ)
                else 0) := by
              symm
              exact Finset.sum_subset hsub fun s _ hnot => by
                have hnotle : ¬ s ≤ k := by simp only [Finset.mem_range] at hnot; omega
                rw [ite_eq_right hnotle, mul_zero]
        _ = ∑ s ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ s * (b.choose s : ℝ) *
                ∑ r ∈ Finset.range (k - s + 1),
                  (((a + b - k) + (k - s - r)).choose (k - s - r) : ℝ) *
                    (((b + c - k) + r).choose r : ℝ) := by
              refine Finset.sum_congr rfl fun s hs => ?_
              rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  rw [hrange_eq]
  have hZ := signed_triple_chu_vandermonde (a + b - k) (b + c - k) b k (by omega)
  have hidx : (a + b - k) + (b + c - k) + 1 - b + k = a + b + c - k + 1 := by omega
  rw [hidx] at hZ
  have hR := congrArg (fun z : ℤ => (z : ℝ)) hZ
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast] using hR

/-! ### Exact Recoupling Overlap on All Coupled Basis States `u12` and `u23` -/

/-- Exact recoupling overlap `⟪u12 idx1, u23 idx2⟫_ℂ = δ_{k1,k2} δ_{t1,t2} √(lambda k a b c)`. -/
theorem inner_u12_u23 (a b c : ℕ) (idx1 : CGIdx (a + b) c) (idx2 : CGIdx a (b + c)) :
    ⟪u12 a b c idx1, u23 a b c idx2⟫_ℂ =
      if idx1.1.1 = idx2.1.1 ∧ idx1.2.1 = idx2.2.1 then
        (Real.sqrt (lambda idx1.1.1 a b c : ℝ) : ℂ)
      else 0 := by
  rcases idx1 with ⟨⟨k1, hk1_lt⟩, ⟨t1, ht1_lt⟩⟩
  rcases idx2 with ⟨⟨k2, hk2_lt⟩, ⟨t2, ht2_lt⟩⟩
  dsimp only
  by_cases hcond : k1 = k2 ∧ t1 = t2
  · rw [ite_eq_left hcond]
    obtain ⟨rfl, rfl⟩ := hcond
    have hk1 : k1 ≤ min (a + b) c := Nat.lt_succ_iff.mp hk1_lt
    have hk2 : k1 ≤ min a (b + c) := Nat.lt_succ_iff.mp hk2_lt
    have hk_ac : k1 ≤ min a c := by omega
    have ht_le : t1 ≤ a + b + c - 2 * k1 := Nat.lt_succ_iff.mp ht1_lt
    let M := a + b + c - 2 * k1
    have hM2 : a + (b + c) - 2 * k1 = M := by omega
    have hfac_pos : 0 < Su2Rep.ladderFactor M t1 := Su2Rep.ladderFactor_pos ht_le
    have hnorm1_pos : 0 < ‖hwVec (a + b) c k1 hk1‖ := hwVec_norm_pos (a + b) c k1 hk1
    have hnorm2_pos : 0 < ‖hwVec a (b + c) k1 hk2‖ := hwVec_norm_pos a (b + c) k1 hk2
    have hu1 : u12 a b c ⟨⟨k1, hk1_lt⟩, ⟨t1, ht1_lt⟩⟩ =
        (((Real.sqrt (Su2Rep.ladderFactor M t1) * ‖hwVec (a + b) c k1 hk1‖)⁻¹ : ℝ) : ℂ) •
          ((tot3Sm a b c ^ t1) (embed12LM a b c (hwVec (a + b) c k1 hk1))) := by
      unfold u12 cgVec
      change embed12LM a b c _ = _
      rw [map_smul, ← tot3Sm_pow_embed12]
    have hu2 : u23 a b c ⟨⟨k1, hk2_lt⟩, ⟨t1, ht2_lt⟩⟩ =
        (((Real.sqrt (Su2Rep.ladderFactor M t1) * ‖hwVec a (b + c) k1 hk2‖)⁻¹ : ℝ) : ℂ) •
          ((tot3Sm a b c ^ t1) (embed23LM a b c (hwVec a (b + c) k1 hk2))) := by
      unfold u23 cgVec
      change embed23LM a b c _ = _
      rw [map_smul, ← tot3Sm_pow_embed23]
      congr 1
      exact congrArg
        (fun n => (((Real.sqrt (Su2Rep.ladderFactor n t1) * ‖hwVec a (b + c) k1 hk2‖)⁻¹ : ℝ) : ℂ))
        hM2
    rw [hu1, hu2, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hsp2 : (tot3Su2Rep a b c).Sp (embed23LM a b c (hwVec a (b + c) k1 hk2)) = 0 := by
      change tot3Sp a b c (embed23LM a b c (hwVec a (b + c) k1 hk2)) = 0
      have h := LinearMap.congr_fun (tot3Sp_embed23 a b c) (hwVec a (b + c) k1 hk2)
      simp only [LinearMap.comp_apply] at h
      rw [h, twoSpinSp_hwVec, map_zero]
    have hsz2 : (tot3Su2Rep a b c).Sz (embed23LM a b c (hwVec a (b + c) k1 hk2)) =
        ((M : ℂ) / 2) • embed23LM a b c (hwVec a (b + c) k1 hk2) := by
      change tot3Sz a b c (embed23LM a b c (hwVec a (b + c) k1 hk2)) = _
      have h := LinearMap.congr_fun (tot3Sz_embed23 a b c) (hwVec a (b + c) k1 hk2)
      simp only [LinearMap.comp_apply] at h
      rw [h, twoSpinSz_hwVec, map_smul, hM2]
    have hpow_inner := (tot3Su2Rep a b c).inner_pow_Sm
      (v := embed12LM a b c (hwVec (a + b) c k1 hk1)) hsp2 hsz2 ht_le
    change ⟪(tot3Sm a b c ^ t1) (embed12LM a b c (hwVec (a + b) c k1 hk1)),
        (tot3Sm a b c ^ t1) (embed23LM a b c (hwVec a (b + c) k1 hk2))⟫_ℂ =
      (Su2Rep.ladderFactor M t1 : ℂ) *
        ⟪embed12LM a b c (hwVec (a + b) c k1 hk1),
          embed23LM a b c (hwVec a (b + c) k1 hk2)⟫_ℂ at hpow_inner
    rw [hpow_inner, inner_embed12_embed23_hwVec a b c k1 hk_ac]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hL_nonneg : 0 ≤ (Real.sqrt (Su2Rep.ladderFactor M t1) * ‖hwVec (a + b) c k1 hk1‖)⁻¹ *
        ((Real.sqrt (Su2Rep.ladderFactor M t1) * ‖hwVec a (b + c) k1 hk2‖)⁻¹ *
          (Su2Rep.ladderFactor M t1 *
            (((a + b + c - k1 + 1).choose k1 : ℝ) / (((a + b).choose k1 * (b + c).choose k1 : ℕ) : ℝ)))) := by
      positivity
    apply (sq_eq_sq₀ hL_nonneg (Real.sqrt_nonneg _)).mp
    have hlam_nonneg : (0 : ℝ) ≤ (lambda k1 a b c : ℝ) := by
      exact_mod_cast le_of_lt (lambda_pos hk_ac)
    rw [Real.sq_sqrt hlam_nonneg]
    have hn1 : ‖hwVec (a + b) c k1 hk1‖ ^ 2 =
        ((a + b + c - k1 + 1).choose k1 : ℝ) / (((a + b).choose k1 * c.choose k1 : ℕ) : ℝ) :=
      norm_sq_hwVec (a + b) c k1 hk1
    have hn2 : ‖hwVec a (b + c) k1 hk2‖ ^ 2 =
        ((a + b + c - k1 + 1).choose k1 : ℝ) / ((a.choose k1 * (b + c).choose k1 : ℕ) : ℝ) := by
      have h := norm_sq_hwVec a (b + c) k1 hk2
      have hadd : a + (b + c) - k1 + 1 = a + b + c - k1 + 1 := by omega
      rwa [hadd] at h
    have hN_pos : (0 : ℝ) < ((a + b + c - k1 + 1).choose k1 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k1 ≤ a + b + c - k1 + 1)
    have ha_pos : (0 : ℝ) < (a.choose k1 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k1 ≤ a)
    have hc_pos : (0 : ℝ) < (c.choose k1 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k1 ≤ c)
    have hab_pos : (0 : ℝ) < ((a + b).choose k1 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k1 ≤ a + b)
    have hbc_pos : (0 : ℝ) < ((b + c).choose k1 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k1 ≤ b + c)
    unfold lambda
    rw [mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, mul_pow, mul_pow,
      Real.sq_sqrt (le_of_lt hfac_pos), hn1, hn2]
    push_cast
    field_simp
  · rw [ite_eq_right hcond]
    by_cases hk : k1 = k2
    · subst hk
      have ht_ne : t1 ≠ t2 := fun ht => hcond ⟨rfl, ht⟩
      have heig_ne :
          ((((a + b + c - 2 * k1 : ℕ) : ℂ) / 2) - (t1 : ℂ)) ≠
          ((((a + b + c - 2 * k1 : ℕ) : ℂ) / 2) - (t2 : ℂ)) := by
        intro heq
        have hsub : (t1 : ℂ) = (t2 : ℂ) := by linear_combination -heq
        exact ht_ne (Nat.cast_injective hsub)
      exact orthogonal_of_isSymmetric_eigenvectors (tot3Su2Rep a b c).Sz_symm
        (tot3Sz_u12 a b c ⟨⟨k1, hk1_lt⟩, ⟨t1, ht1_lt⟩⟩)
        (tot3Sz_u23 a b c ⟨⟨k1, hk2_lt⟩, ⟨t2, ht2_lt⟩⟩) heig_ne
    · have hM_ne : a + b + c - 2 * k1 ≠ a + b + c - 2 * k2 := by
        have h1 : k1 ≤ min (a + b) c := Nat.lt_succ_iff.mp hk1_lt
        have h2 : k2 ≤ min a (b + c) := Nat.lt_succ_iff.mp hk2_lt
        omega
      have heig_ne :
          ((((a + b + c - 2 * k1 : ℕ) : ℂ) / 2) *
            (((a + b + c - 2 * k1 : ℕ) : ℂ) / 2 + 1)) ≠
          ((((a + b + c - 2 * k2 : ℕ) : ℂ) / 2) *
            (((a + b + c - 2 * k2 : ℕ) : ℂ) / 2 + 1)) :=
        fun heq => hM_ne (Su2Rep.casimir_eigval_inj heq)
      exact orthogonal_of_isSymmetric_eigenvectors (tot3Casimir_isSymmetric a b c)
        (tot3Casimir_u12 a b c ⟨⟨k1, hk1_lt⟩, ⟨t1, ht1_lt⟩⟩)
        (tot3Casimir_u23 a b c ⟨⟨k2, hk2_lt⟩, ⟨t2, ht2_lt⟩⟩) heig_ne

/-! ### Exact Action of `P23`, `P12`, and `P12 * P23 * P12` on Coupled Basis Vectors -/

lemma P23_apply_u12 (a b c : ℕ) (idx : CGIdx (a + b) c) :
    P23 a b c (u12 a b c idx) =
      if h : idx.1.1 ≤ min a c then
        (Real.sqrt (lambda idx.1.1 a b c : ℝ) : ℂ) •
          u23 a b c ⟨⟨idx.1.1, by omega⟩, ⟨idx.2.1, by have := idx.2.2; dsimp; omega⟩⟩
      else 0 := by
  rw [P23_eq_sum_u23]
  have hinner : ∀ j : CGIdx a (b + c),
      ⟪u23 a b c j, u12 a b c idx⟫_ℂ =
        if idx.1.1 = j.1.1 ∧ idx.2.1 = j.2.1 then
          (Real.sqrt (lambda idx.1.1 a b c : ℝ) : ℂ)
        else 0 := fun j => by
    rw [← inner_conj_symm, inner_u12_u23]
    split_ifs <;> simp
  simp_rw [hinner]
  by_cases h : idx.1.1 ≤ min a c
  · rw [dite_eq_left h]
    let j0 : CGIdx a (b + c) := ⟨⟨idx.1.1, by omega⟩, ⟨idx.2.1, by have := idx.2.2; dsimp; omega⟩⟩
    rw [Finset.sum_eq_single j0]
    · rw [ite_eq_left ⟨rfl, rfl⟩]
    · intro j _ hne
      rw [ite_eq_right]
      · simp
      · rintro ⟨h1, h2⟩
        apply hne
        rcases j with ⟨⟨k2, hk2⟩, ⟨t2, ht2⟩⟩
        dsimp only [j0] at h1 h2 ⊢
        subst h1
        congr 1
        exact Fin.ext h2.symm
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right]
    · simp
    · rintro ⟨h1, _⟩
      have h1' : idx.1.1 ≤ min (a + b) c := Nat.lt_succ_iff.mp idx.1.2
      have h2' : j.1.1 ≤ min a (b + c) := Nat.lt_succ_iff.mp j.1.2
      omega

lemma P12_apply_u23 (a b c : ℕ) (idx : CGIdx a (b + c)) :
    P12 a b c (u23 a b c idx) =
      if h : idx.1.1 ≤ min a c then
        (Real.sqrt (lambda idx.1.1 a b c : ℝ) : ℂ) •
          u12 a b c ⟨⟨idx.1.1, by omega⟩, ⟨idx.2.1, by have := idx.2.2; dsimp; omega⟩⟩
      else 0 := by
  rw [P12_eq_sum_u12]
  simp_rw [inner_u12_u23]
  by_cases h : idx.1.1 ≤ min a c
  · rw [dite_eq_left h]
    let j0 : CGIdx (a + b) c := ⟨⟨idx.1.1, by omega⟩, ⟨idx.2.1, by have := idx.2.2; dsimp; omega⟩⟩
    rw [Finset.sum_eq_single j0]
    · rw [ite_eq_left ⟨rfl, rfl⟩]
    · intro j _ hne
      rw [ite_eq_right]
      · simp
      · rintro ⟨h1, h2⟩
        apply hne
        rcases j with ⟨⟨k1, hk1⟩, ⟨t1, ht1⟩⟩
        dsimp only [j0] at h1 h2 ⊢
        subst h1
        congr 1
        exact Fin.ext h2
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right]
    · simp
    · rintro ⟨h1, _⟩
      have h1' : j.1.1 ≤ min (a + b) c := Nat.lt_succ_iff.mp j.1.2
      have h2' : idx.1.1 ≤ min a (b + c) := Nat.lt_succ_iff.mp idx.1.2
      omega

/-- Exact eigenvalue action of `P12 * P23 * P12` on every coupled basis vector `u12`. -/
theorem P12_P23_P12_apply_u12 (a b c : ℕ) (idx : CGIdx (a + b) c) :
    (P12 a b c * P23 a b c * P12 a b c) (u12 a b c idx) =
      (if idx.1.1 ≤ min a c then ((lambda idx.1.1 a b c : ℝ) : ℂ) else 0) • u12 a b c idx := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, P12_apply_u12, P23_apply_u12]
  by_cases h : idx.1.1 ≤ min a c
  · rw [dite_eq_left h, ite_eq_left h, map_smul, P12_apply_u23, dite_eq_left (by dsimp; exact h), smul_smul]
    have hidx :
        (⟨⟨idx.1.1, by omega⟩, ⟨idx.2.1, by have := idx.2.2; dsimp; omega⟩⟩ : CGIdx (a + b) c) =
        idx := by
      rcases idx with ⟨⟨k, hk⟩, ⟨t, ht⟩⟩
      rfl
    rw [hidx]
    congr 1
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt]
    exact_mod_cast le_of_lt (lambda_pos h)
  · rw [dite_eq_right h, ite_eq_right h, map_zero, zero_smul]

/-- In the maximal total-spin sector `k = 0`, the two coupled basis vectors coincide identically. -/
theorem u12_zero_eq_u23_zero (a b c : ℕ) (t : Fin (a + b + c + 1)) :
    u12 a b c ⟨⟨0, Nat.succ_pos _⟩, t⟩ =
      u23 a b c ⟨⟨0, Nat.succ_pos _⟩, ⟨t.1, by have := t.2; dsimp; omega⟩⟩ := by
  let x := u12 a b c ⟨⟨0, Nat.succ_pos _⟩, t⟩
  let y := u23 a b c ⟨⟨0, Nat.succ_pos _⟩, ⟨t.1, by have := t.2; dsimp; omega⟩⟩
  have hnx : ⟪x, x⟫_ℂ = 1 := by
    have h := (orthonormal_iff_ite.mp (u12_orthonormal a b c)) ⟨⟨0, Nat.succ_pos _⟩, t⟩
      ⟨⟨0, Nat.succ_pos _⟩, t⟩
    simpa [x] using h
  have hny : ⟪y, y⟫_ℂ = 1 := by
    have h := (orthonormal_iff_ite.mp (u23_orthonormal a b c))
      ⟨⟨0, Nat.succ_pos _⟩, ⟨t.1, by have := t.2; dsimp; omega⟩⟩
      ⟨⟨0, Nat.succ_pos _⟩, ⟨t.1, by have := t.2; dsimp; omega⟩⟩
    simpa [y] using h
  have hxy : ⟪x, y⟫_ℂ = 1 := by
    have h := inner_u12_u23 a b c ⟨⟨0, Nat.succ_pos _⟩, t⟩
      ⟨⟨0, Nat.succ_pos _⟩, ⟨t.1, by have := t.2; dsimp; omega⟩⟩
    simpa [x, y, lambda_zero] using h
  have hyx : ⟪y, x⟫_ℂ = 1 := by
    rw [← inner_conj_symm, hxy, map_one]
  have hdiff : ⟪x - y, x - y⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hnx, hny, hxy, hyx]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)

end AKLT
