import AhmedShiuCycle

/-!
# Independent Audit Script: Disproof and Exact Dichotomy for Ahmed et al. Conjecture 4.6

Verifies exact theorem signatures, concrete non-vacuity controls, and Lean 4 kernel axioms
dependencies across every headline theorem, anti-loophole bridge, non-vacuity control, and core
supporting lemma in all 6 library submodules of `AhmedShiuCycle`.
Every checked declaration must depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace AhmedShiuCycle.Audit

open scoped BigOperators Matrix

-- ============================================================================
-- 1. Headline Theorems & Concrete Non-Vacuity Controls
-- ============================================================================

#print axioms AhmedShiuCycle.ahmed_shiu_conjecture_4_6_dichotomy
#print axioms AhmedShiuCycle.theorem_1_1_a
#print axioms AhmedShiuCycle.theorem_1_1_b
#print axioms AhmedShiuCycle.theorem_1_1_c
#print axioms AhmedShiuCycle.theorem_1_1_c_of_leakInterlacing
#print axioms AhmedShiuCycle.theorem_1_2_a
#print axioms AhmedShiuCycle.theorem_1_2_b
#print axioms AhmedShiuCycle.theorem_1_2_c_irreducible
#print axioms AhmedShiuCycle.theorem_1_2_c_singularLocus_p_eq_n

#print axioms AhmedShiuCycle.control1_minorPolyP_small
#print axioms AhmedShiuCycle.control2_disproof_n3_p2_and_n4_p3
#print axioms AhmedShiuCycle.control3_irreducible_and_nonlinear_p_eq_n_n4
#print axioms AhmedShiuCycle.control4_affirmative_n4_p3_both_subcases_and_boundary
#print axioms AhmedShiuCycle.control5_dichotomy_both_truth_values

-- ============================================================================
-- 2. Anti-Loophole Bridges & Core Supporting Lemmas Across All Submodules
-- ============================================================================

-- SymmetricPoly
#print axioms AhmedShiuCycle.esymmOf_insert
#print axioms AhmedShiuCycle.esymmOf_erase_eq_sum
#print axioms AhmedShiuCycle.esymmOf_erase_sub_erase
#print axioms AhmedShiuCycle.esymmOf_union_disjoint
#print axioms AhmedShiuCycle.prod_X_add_C_eq_sum_esymmOf
#print axioms AhmedShiuCycle.pderiv_prod
#print axioms AhmedShiuCycle.pderiv_esymmOf
#print axioms AhmedShiuCycle.det_esymmOf_erase_matrix

-- Model (Anti-loophole bridges 1-3)
#print axioms AhmedShiuCycle.charpoly_compartmentalMatrix_eq
#print axioms AhmedShiuCycle.jacobian_eq_partial_deriv
#print axioms AhmedShiuCycle.mem_singularLocus_iff_exists_nullvec
#print axioms AhmedShiuCycle.rank_eq_card_of_submatrix_det_ne_zero

-- Nullvectors (Anti-loophole bridge 4 & explicit nullvectors)
#print axioms AhmedShiuCycle.genericallyLocallyIdentifiable_imp_isLeakInterlacing
#print axioms AhmedShiuCycle.mulVec_eq_zero_of_exitRate_cancel
#print axioms AhmedShiuCycle.boundary_nullvector_at_zero
#print axioms AhmedShiuCycle.three_column_nullvector
#print axioms AhmedShiuCycle.four_column_nullvector

-- MinorFactorization
#print axioms AhmedShiuCycle.minorPolyP_eval_self
#print axioms AhmedShiuCycle.minorPolyP_succ_decomp

-- Dichotomy
#print axioms AhmedShiuCycle.posWitnessZ_pos
#print axioms AhmedShiuCycle.posWitnessZ_mem_hyperplane
#print axioms AhmedShiuCycle.posWitnessZ_minor_det_ne_zero

-- ============================================================================
-- 3. Explicit Verbatim Headline Signature Checks
-- ============================================================================

/-- Exact signature check: Anti-loophole Bridge 1 (characteristic polynomial of `A`). -/
example (n p : ℕ) (hn : 2 ≤ n) (Leak : Finset (Fin n)) :
    ((Polynomial.X : Polynomial (MvPolynomial (ParamIdx n Leak) ℤ)) •
        (1 : Matrix (Fin n) (Fin n) (Polynomial (MvPolynomial (ParamIdx n Leak) ℤ))) -
      (compartmentalMatrix n Leak).map Polynomial.C).det =
    Polynomial.X ^ n +
      ∑ r : Fin n,
        Polynomial.C (coeffPoly n p Leak (Sum.inl r)) * Polynomial.X ^ (n - 1 - r.val) :=
  charpoly_compartmentalMatrix_eq n p hn Leak

/-- Exact signature check: Anti-loophole Bridge 2 (symbolic Jacobian = analytic `deriv`). -/
example (n p : ℕ) (Leak : Finset (Fin n)) (θ : Param n Leak)
    (r : CoeffIdx n p) (c : ParamIdx n Leak) :
    jacobian n p Leak θ r c =
      deriv (fun t : ℝ => coeffMap n p Leak (Function.update θ c t) r) (θ c) :=
  jacobian_eq_partial_deriv n p Leak θ r c

/-- Exact signature check: Anti-loophole Bridge 3 (`SingularLocus` iff nonzero nullvector). -/
example (n p : ℕ) (Leak : Finset (Fin n)) (θ : Param n Leak) :
    θ ∈ SingularLocus n p Leak ↔
      ∃ v : ParamIdx n Leak → ℝ, v ≠ 0 ∧ (jacobian n p Leak θ).mulVec v = 0 :=
  mem_singularLocus_iff_exists_nullvec n p Leak θ

/-- Exact signature check: Anti-loophole Bridge 4 (`GLI → IsLeakInterlacing`). -/
example {n p : ℕ} (hn : 1 ≤ n) (Leak : Finset (Fin n))
    (hGLI : GenericallyLocallyIdentifiable n p Leak) :
    IsLeakInterlacing n p Leak :=
  genericallyLocallyIdentifiable_imp_isLeakInterlacing hn Leak hGLI

/-- Exact signature check: Theorem 1.1(a) complete disproof for `Leak = {p}`. -/
example (n p : ℕ) (hn : 3 ≤ n) (hp2 : 2 ≤ p) (hpn : p ≤ n)
    (a : Fin n) (ha : a.val + 1 < p) :
    let pFin : Fin n := ⟨p - 1, by omega⟩
    let l : {x : Fin n // x ∈ ({pFin} : Finset (Fin n))} := ⟨pFin, Finset.mem_singleton_self _⟩
    let H := Hyperplane n {pFin} a l
    ¬ (H ⊆ SingularLocus n p {pFin}) ∧
    (∃ (θZ : ParamIdx n {pFin} → ℤ),
      (∀ c, 0 < θZ c) ∧
      (fun c => (θZ c : ℝ)) ∈ H \ SingularLocus n p {pFin}) ∧
    (∃ P : MvPolynomial (ParamIdx n {pFin}) ℝ,
      ({θ ∈ H | MvPolynomial.eval θ P ≠ 0}).Nonempty ∧
      {θ ∈ H | MvPolynomial.eval θ P ≠ 0} ⊆ H \ SingularLocus n p {pFin}) :=
  theorem_1_1_a n p hn hp2 hpn a ha

/-- Exact signature check: Theorem 1.1(b) complete positive resolution for `Leak ∩ [p-1] ≠ ∅`. -/
example (n p : ℕ) (hn : 3 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n)
    (Leak : Finset (Fin n))
    (hUp : (Leak.filter (fun i : Fin n => i.val + 1 < p)).Nonempty)
    (a : Fin n) (ha : a.val + 1 < p) (ha_not : a ∉ Leak)
    (l : {x : Fin n // x ∈ Leak}) (hl : l.1.val + 1 ≤ p) :
    Hyperplane n Leak a l ⊆ SingularLocus n p Leak :=
  theorem_1_1_b n p hn hp1 hpn Leak hUp a ha ha_not l hl

/-- Exact signature check: Theorem 1.1(c) exact necessary-and-sufficient dichotomy under GLI. -/
example (n p : ℕ) (hn : 3 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n)
    (Leak : Finset (Fin n))
    (hGLI : GenericallyLocallyIdentifiable n p Leak)
    (hNonempty : (∃ a : Fin n, a.val + 1 < p ∧ a ∉ Leak) ∧
                 (∃ l : Fin n, l ∈ Leak ∧ l.val + 1 ≤ p)) :
    (∀ (a : Fin n) (_ : a.val + 1 < p) (_ : a ∉ Leak)
       (l : {x : Fin n // x ∈ Leak}) (_ : l.1.val + 1 ≤ p),
       Hyperplane n Leak a l ⊆ SingularLocus n p Leak) ↔
    (Leak.filter (fun i : Fin n => i.val + 1 < p)).Nonempty :=
  theorem_1_1_c n p hn hp1 hpn Leak hGLI hNonempty

/-- Exact signature check: Theorem 1.2(a) exact signed global minor factorization in `ℤ[θ]`. -/
example (n p : ℕ) (hn : 3 ≤ n) (hp2 : 2 ≤ p) (hpn : p ≤ n) :
    let pFin : Fin n := ⟨p - 1, by omega⟩
    let x : Fin (p - 1) → MvPolynomial (ParamIdx n {pFin}) ℤ :=
      fun i => MvPolynomial.X (Sum.inl ⟨i.val, by omega⟩)
    let y : MvPolynomial (ParamIdx n {pFin}) ℤ :=
      MvPolynomial.X (Sum.inl pFin) + MvPolynomial.X (Sum.inr ⟨pFin, Finset.mem_singleton_self _⟩)
    let z : Fin (n - p) → MvPolynomial (ParamIdx n {pFin}) ℤ :=
      fun j => MvPolynomial.X (Sum.inl ⟨p + j.val, by omega⟩)
    (minorSubmatrixPoly n p hp2 hpn).det =
      -(kappaPoly n p {pFin}) ^ (n - p + 1) *
      (∏ j : Fin (n - p), z j) *
      (∏ i : Fin (n - p), ∏ j ∈ Finset.Ioi i, (z i - z j)) *
      (∏ i : Fin (p - 1), ∏ j ∈ Finset.Ioi i, (x i - x j)) *
      minorPolyP (p - 1) x y :=
  theorem_1_2_a n p hn hp2 hpn

/-- Exact signature check: Theorem 1.2(b) specialization of `det M` on `H_{a,p}`. -/
example (n p : ℕ) (hn : 3 ≤ n) (hp2 : 2 ≤ p) (hpn : p ≤ n)
    (a : Fin (p - 1))
    (θ : Param n {⟨p - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hp2) Nat.one_pos) hpn⟩})
    (hH : θ ∈ Hyperplane n
                {⟨p - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hp2) Nat.one_pos) hpn⟩}
                ⟨a.val, by omega⟩
                ⟨⟨p - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hp2) Nat.one_pos) hpn⟩,
                  Finset.mem_singleton_self _⟩) :
    let x : Fin (p - 1) → ℝ := fun i => θ (Sum.inl ⟨i.val, by omega⟩)
    let z : Fin (n - p) → ℝ := fun j => θ (Sum.inl ⟨p + j.val, by omega⟩)
    let κ : ℝ := ∏ i : Fin (p - 1), x i
    ((minorSubmatrixPoly n p hp2 hpn).map (MvPolynomial.aeval θ)).det =
      -(κ ^ (n - p + 1) * (∏ i ∈ Finset.univ.erase a, x i)) *
      (∏ j : Fin (n - p), z j) *
      (∏ i : Fin (n - p), ∏ j ∈ Finset.Ioi i, (z i - z j)) *
      (∏ i : Fin (p - 1), ∏ j ∈ Finset.Ioi i, (x i - x j)) :=
  theorem_1_2_b n p hn hp2 hpn a θ hH

/-- Exact signature check: Theorem 1.2(c) Part 1, irreducibility of `P_m` over `ℂ`. -/
example (m : ℕ) (hm : 2 ≤ m) :
    Irreducible (minorPolyP m
      (fun i : Fin m => (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin m ⊕ Unit) ℂ))
      (MvPolynomial.X (Sum.inr ()))) :=
  theorem_1_2_c_irreducible m hm

/-- Exact signature check: Theorem 1.2(c) Part 2, complete singular locus at `p = n`. -/
example (n : ℕ) (hn : 3 ≤ n)
    (θ : Param n {⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hn) Nat.one_pos⟩}) :
    let nFin : Fin n := ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hn) Nat.one_pos⟩
    let x : Fin (n - 1) → ℝ := fun i => θ (Sum.inl ⟨i.val, by omega⟩)
    let y : ℝ := θ (Sum.inl nFin) + θ (Sum.inr ⟨nFin, Finset.mem_singleton_self _⟩)
    θ ∈ SingularLocus n n {nFin} ↔
      (∏ i : Fin (n - 1), x i) *
      (∏ i : Fin (n - 1), ∏ j ∈ Finset.Ioi i, (x i - x j)) *
      minorPolyP (n - 1) x y = 0 :=
  theorem_1_2_c_singularLocus_p_eq_n n hn θ

end AhmedShiuCycle.Audit
