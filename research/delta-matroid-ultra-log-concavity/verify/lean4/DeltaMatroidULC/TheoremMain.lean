module

public import DeltaMatroidULC.Defs
public import DeltaMatroidULC.Lorentzian
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace DeltaMatroidULC

open MvPolynomial Finsupp Matrix Finset

/-!
# Theorem 1 (Weighted q-Lorentzian Theorem) and Corollary 1.1 (Larson's Conjecture 1.5)

This module proves:
1. Section 3.1 (`pottsPoly_lorentzian`): Direct self-contained proof that the dual-matroid
   homogenized Potts polynomial of any finite matroid at `q ∈ (0, 1]` with positive weights
   is Lorentzian of type (2.1).
2. Coordinate averaging induction (`multimatroidPoly_pos_lorentzian`): Averaging one skew class
   at a time via Lemma 2.3 proves `SquarefreeSupport n` and `IsLorentzian n` for every
   multimatroid at `q ∈ (0, 1]` and `λ > 0`.
3. Direct M-convexity (`multimatroidPoly_mconvex`) for ALL `q ∈ [0, 1]` and `λ ≥ 0` using
   submodularity and Bouchet's skew-pair axiom.
4. Theorem 1 (`multimatroid_weighted_lorentzian`, `deltaMatroid_weighted_lorentzian`): Full
   weighted `q`-Lorentzian theorem and exact undifferentiated Hessian signature at all strictly
   positive points for every multimatroid and delta-matroid at all `q ∈ [0, 1]` and `λ ≥ 0`.
5. Corollary 1.1 (`multimatroid_weighted_ulc`, `larson_conjecture_all_three`, equality cases):
   Complete unconditional resolution of all three parts (1.3), (1.4), (1.5) of Larson's
   Conjecture 1.5 for arbitrary delta-matroids and multimatroids.
-/

section OmittedPoly

variable {n : ℕ}

/-- Monomial exponent `αA A` corresponding to `z^{|A|} ∏_{i ∉ A} x_i`. -/
noncomputable def omittedExp (A : Finset (Fin n)) : Option (Fin n) →₀ ℕ :=
  Finsupp.single none A.card + ∑ i ∈ Finset.univ \ A, Finsupp.single (some i) 1

lemma omittedExp_none (A : Finset (Fin n)) : omittedExp A none = A.card := by
  unfold omittedExp
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, finsupp_sum_apply]
  have h0 : ∑ i ∈ Finset.univ \ A, (Finsupp.single (Option.some i) (1 : ℕ)) none = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [Finsupp.single_eq_of_ne]
  rw [h0, add_zero]

lemma omittedExp_some (A : Finset (Fin n)) (i : Fin n) :
    omittedExp A (some i) = if i ∉ A then 1 else 0 := by
  unfold omittedExp
  simp only [Finsupp.add_apply,
    Finsupp.single_eq_of_ne (by simp : (Option.some i : Option (Fin n)) ≠ none),
    zero_add, finsupp_sum_apply, Finsupp.single_apply]
  by_cases hi : i ∈ A
  · rw [ite_eq_right_iff.mpr (fun h => absurd hi h)]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
    simp [hji]
  · rw [ite_eq_left_iff.mpr (fun h => absurd hi h), Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩) h

lemma omittedExp_degree (A : Finset (Fin n)) : (omittedExp A).degree = n := by
  rw [degree_eq_sum, Fintype.sum_option, omittedExp_none]
  simp_rw [omittedExp_some]
  have hsum : (∑ i : Fin n, if i ∉ A then (1 : ℕ) else 0) = (Finset.univ \ A).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1; ext i; simp
  rw [hsum]
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega

lemma omittedExp_injective : Function.Injective (@omittedExp n) := by
  intro A B hAB
  ext i
  have hi := congrFun (congrArg DFunLike.coe hAB) (some i)
  rw [omittedExp_some, omittedExp_some] at hi
  by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp_all

lemma omittedExp_monomial (A : Finset (Fin n)) :
    (X (none : Option (Fin n)) ^ A.card *
      ∏ i ∈ Finset.univ \ A, (X (some i) : MvPolynomial (Option (Fin n)) ℝ)) =
    monomial (omittedExp A) 1 := by
  have h1 : (X (none : Option (Fin n)) ^ A.card : MvPolynomial (Option (Fin n)) ℝ) =
      monomial (Finsupp.single none A.card) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have h2 : (∏ i ∈ Finset.univ \ A, (X (some i) : MvPolynomial (Option (Fin n)) ℝ)) =
      monomial (∑ i ∈ Finset.univ \ A, Finsupp.single (some i) 1) 1 := by
    refine Finset.induction_on (Finset.univ \ A) (by simp [MvPolynomial.monomial_zero']) fun i s hi ih => ?_
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]
  rw [h1, h2, MvPolynomial.monomial_mul_monomial, mul_one]
  rfl

/-- Omitted-pair homogeneous degree-`n` polynomial `∑_{A ⊆ Fin n} c A z^{|A|} ∏_{i ∉ A} x_i`. -/
noncomputable def omittedPoly (c : Finset (Fin n) → ℝ) : MvPolynomial (Option (Fin n)) ℝ :=
  ∑ A : Finset (Fin n),
    C (c A) * (X none ^ A.card * ∏ i ∈ Finset.univ \ A, X (some i))

lemma omittedPoly_coeff_omittedExp (c : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    (omittedPoly c).coeff (omittedExp A) = c A := by
  unfold omittedPoly
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single A]
  · rw [omittedExp_monomial, MvPolynomial.coeff_C_mul]; simp
  · intro B _ hBA
    rw [omittedExp_monomial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
      ite_eq_right_iff.mpr (fun h => absurd (omittedExp_injective h) hBA), mul_zero]
  · intro h; exact absurd (Finset.mem_univ A) h

lemma omittedExp_surj_of_squarefree {α : Option (Fin n) →₀ ℕ}
    (hdeg : α.degree = n) (hsq : ∀ i : Fin n, α (some i) ≤ 1) :
    α = omittedExp (Finset.univ.filter (fun i : Fin n => α (some i) = 0)) := by
  let A := Finset.univ.filter (fun i : Fin n => α (some i) = 0)
  ext a
  cases a with
  | some i =>
    rw [omittedExp_some]
    have hle := hsq i
    by_cases hi : α (some i) = 0
    · have hmem : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [ite_eq_right_iff.mpr (fun h => absurd hmem h)]; exact hi
    · have hnot : i ∉ A := fun h => hi (Finset.mem_filter.mp h).2
      rw [ite_eq_left_iff.mpr (fun h => absurd hnot h)]; omega
  | none =>
    rw [omittedExp_none]
    rw [degree_eq_sum, Fintype.sum_option] at hdeg
    have hsum : ∑ i : Fin n, α (some i) = (Finset.univ \ A).card := by
      have hfil : Finset.univ \ A = Finset.univ.filter (fun i : Fin n => α (some i) ≠ 0) := by
        ext i; simp [A]
      rw [hfil, Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hle := hsq i
      split_ifs with hi <;> omega
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    rw [hsum] at hdeg
    show α none = A.card
    omega

lemma omittedPoly_coeff_eq_zero_of_not_squarefree (c : Finset (Fin n) → ℝ)
    {α : Option (Fin n) →₀ ℕ} (h : ¬ (α.degree = n ∧ ∀ i : Fin n, α (some i) ≤ 1)) :
    (omittedPoly c).coeff α = 0 := by
  unfold omittedPoly
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun A _ => ?_
  rw [omittedExp_monomial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  have hne : omittedExp A ≠ α := by
    intro heq
    apply h
    rw [← heq]
    refine ⟨omittedExp_degree A, fun i => ?_⟩
    rw [omittedExp_some]
    split_ifs <;> omega
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' hne), mul_zero]

lemma omittedPoly_isHomogeneous (c : Finset (Fin n) → ℝ) :
    (omittedPoly c).IsHomogeneous n := by
  unfold omittedPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun A _ => ?_
  rw [omittedExp_monomial]
  have h1 : (C (c A) : MvPolynomial (Option (Fin n)) ℝ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have h2 : (monomial (omittedExp A) (1 : ℝ)).IsHomogeneous n :=
    MvPolynomial.isHomogeneous_monomial 1 (omittedExp_degree A)
  simpa using h1.mul h2

lemma omittedPoly_coeff_nonneg {c : Finset (Fin n) → ℝ} (hc : ∀ A, 0 ≤ c A)
    (α : Option (Fin n) →₀ ℕ) : 0 ≤ (omittedPoly c).coeff α := by
  by_cases h : α.degree = n ∧ ∀ i : Fin n, α (some i) ≤ 1
  · rw [omittedExp_surj_of_squarefree h.1 h.2, omittedPoly_coeff_omittedExp]
    exact hc _
  · rw [omittedPoly_coeff_eq_zero_of_not_squarefree c h]

lemma omittedPoly_squarefreeSupport {c : Finset (Fin n) → ℝ} (hc : ∀ A, 0 < c A) :
    SquarefreeSupport n (omittedPoly c) := by
  refine ⟨omittedPoly_isHomogeneous c, omittedPoly_coeff_nonneg (fun A => (hc A).le), fun α => ?_⟩
  constructor
  · intro hpos
    by_contra hnot
    rw [omittedPoly_coeff_eq_zero_of_not_squarefree c hnot] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨hdeg, hsq⟩
    rw [omittedExp_surj_of_squarefree hdeg hsq, omittedPoly_coeff_omittedExp]
    exact hc _

lemma omittedPoly_pderiv_some_congr {c₁ c₂ : Finset (Fin n) → ℝ} {i : Fin n}
    (heq : ∀ A : Finset (Fin n), i ∉ A → c₁ A = c₂ A) :
    MvPolynomial.pderiv (some i) (omittedPoly c₁) =
      MvPolynomial.pderiv (some i) (omittedPoly c₂) := by
  ext α
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
  by_cases h : (α + Finsupp.single (Option.some i) 1).degree = n ∧
      ∀ j : Fin n, ((α + Finsupp.single (Option.some i) 1 : Option (Fin n) →₀ ℕ) (some j)) ≤ 1
  · let A := Finset.univ.filter
      (fun j : Fin n => ((α + Finsupp.single (Option.some i) 1 : Option (Fin n) →₀ ℕ) (some j)) = 0)
    have hiA : i ∉ A := by
      simp [A]
    have hα : α + Finsupp.single (Option.some i) 1 = omittedExp A :=
      omittedExp_surj_of_squarefree h.1 h.2
    rw [hα, omittedPoly_coeff_omittedExp, omittedPoly_coeff_omittedExp, heq A hiA]
  · rw [omittedPoly_coeff_eq_zero_of_not_squarefree c₁ h,
      omittedPoly_coeff_eq_zero_of_not_squarefree c₂ h]

end OmittedPoly

/-! ## Section 3.1: Direct quadratic test for the dual-matroid Potts polynomial -/

section Potts

variable {n : ℕ}

/-- Coefficient `c_M(A) = q^{|A| - r_M(A)} ∏_{i ∈ A} L_i` of the dual-matroid homogenized Potts
polynomial of a finite matroid `M` on `Fin n`. -/
noncomputable def pottsCoeff (M : FinMatroid (Fin n)) (L : Fin n → ℝ) (q : ℝ)
    (A : Finset (Fin n)) : ℝ :=
  q ^ (A.card - M.rk A) * ∏ i ∈ A, L i

/-- **Section 3.1 (`subsec:potts`):** For every ordinary matroid `M` on `Fin n`, strictly positive
weights `L > 0`, and parameter `q ∈ (0, 1]`, the dual-matroid homogenized Potts polynomial
`P_M(z, x) = ∑_{A ⊆ E} q^{|A| - r_M(A)} (∏_{i ∈ A} L_i) z^{|A|} x^{E \ A}` satisfies
`SquarefreeSupport n` and `IsLorentzian n`. -/
theorem pottsPoly_lorentzian (M : FinMatroid (Fin n)) {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    let P := omittedPoly (pottsCoeff M L q)
    SquarefreeSupport n P ∧ IsLorentzian n P := by
  intro P
  have hc_pos : ∀ A : Finset (Fin n), 0 < pottsCoeff M L q A := fun A =>
    mul_pos (pow_pos hq0 _) (Finset.prod_pos fun i _ => hL i)
  have hP_sf : SquarefreeSupport n P := omittedPoly_squarefreeSupport hc_pos
  refine ⟨hP_sf, hP_sf.1, hP_sf.2.1, squarefreeSupport_mconvex hP_sf, ?_⟩
  intro hn2 γ hγ
  by_cases htwo : ∃ j : Fin n, 2 ≤ γ (some j)
  · rcases htwo with ⟨j, hj⟩
    rw [pderivMulti_eq_zero_of_two_x hP_sf hj, quadHessian_zero]
    exact atMostOnePosEig_zero
  push Not at htwo
  have hγ_le : ∀ j : Fin n, γ (some j) ≤ 1 := fun j => by have := htwo j; omega
  -- Let `B = {j | γ (some j) = 1}`, `T = univ \ B`, `m = T.card ≥ 2`.
  let B : Finset (Fin n) := Finset.univ.filter (fun j => γ (some j) = 1)
  let T : Finset (Fin n) := Finset.univ \ B
  let m : ℕ := T.card
  have hsumB : ∑ j : Fin n, γ (some j) = B.card := by
    rw [Finset.card_eq_sum_ones, show B = Finset.univ.filter (fun j => γ (some j) = 1) from rfl,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hle := hγ_le j
    split_ifs with hj <;> omega
  have hγ_none : γ none = m - 2 := by
    rw [degree_eq_sum, Fintype.sum_option, hsumB] at hγ
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    dsimp only [m, T]
    omega
  have hm2 : 2 ≤ m := by
    rw [degree_eq_sum, Fintype.sum_option, hsumB] at hγ
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    dsimp only [m, T]
    omega
  -- Compute entries of `Hfull := quadHessian (pderivMulti γ P)`.
  let Hfull := quadHessian (pderivMulti γ P)
  have hB_zero_left : ∀ j ∈ B, ∀ b : Option (Fin n), Hfull (some j) b = 0 := by
    intro j hj b
    simp only [Hfull, quadHessian, Matrix.of_apply]
    have hder : MvPolynomial.pderiv (some j) (MvPolynomial.pderiv b (pderivMulti γ P)) =
        pderivMulti (γ + Finsupp.single b 1 + Finsupp.single (some j) 1) P := by
      rw [pderivMulti_add_single_one, pderivMulti_add_single_one]
    rw [hder]
    have hj1 : γ (some j) = 1 := (Finset.mem_filter.mp hj).2
    rw [pderivMulti_eq_zero_of_two_x hP_sf (j := j) (by simp [hj1])]
    rfl
  have hB_zero_right : ∀ a : Option (Fin n), ∀ j ∈ B, Hfull a (some j) = 0 := by
    intro a j hj
    have hT : Hfullᵀ = Hfull := (isHermitian_iff_transpose_eq Hfull).mp (quadHessian_isHermitian _)
    have : Hfull a (some j) = Hfull (some j) a := congrFun (congrFun hT (some j)) a
    rw [this]; exact hB_zero_left j hj a
  -- Define the active subtype `Option {i : Fin n // i ∈ T}` and scaled Hessian `H`.
  let ιT := {i : Fin n // i ∈ T}
  let emb : Option ιT → Option (Fin n) := fun a => Option.map Subtype.val a
  let fac : ℝ := ((m - 2).factorial : ℝ)
  have hfac_pos : 0 < fac := Nat.cast_pos.mpr (Nat.factorial_pos (m - 2))
  let H : Matrix (Option ιT) (Option ιT) ℝ := fac⁻¹ • Hfull.submatrix emb emb
  -- Compute exact entries of `H` matching equation (3.1):
  have hH_zz : H none none = (m : ℝ) * ((m - 1 : ℕ) : ℝ) * pottsCoeff M L q T := by
    simp only [H, Hfull, emb, Matrix.smul_apply, Matrix.submatrix_apply, Option.map_none,
      smul_eq_mul, quadHessian, Matrix.of_apply]
    have hder : MvPolynomial.pderiv none (MvPolynomial.pderiv none (pderivMulti γ P)) =
        pderivMulti (γ + Finsupp.single none 1 + Finsupp.single none 1) P := by
      rw [pderivMulti_add_single_one, pderivMulti_add_single_one]
    rw [hder, coeff_pderivMulti]
    have hexp : (0 : Option (Fin n) →₀ ℕ) + (γ + Finsupp.single none 1 + Finsupp.single none 1) =
        omittedExp T := by
      ext a
      cases a with
      | none => rw [omittedExp_none]; simp [hγ_none]; omega
      | some j =>
        rw [omittedExp_some]
        simp only [zero_add, Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp : (some j : Option (Fin n)) ≠ none),
          add_zero]
        have hle := hγ_le j
        by_cases hj : j ∈ T
        · have hnotB : j ∉ B := (Finset.mem_sdiff.mp hj).2
          have h0 : γ (some j) = 0 := by
            by_contra hne; exact hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩)
          rw [ite_eq_right_iff.mpr (fun h => absurd hj h)]; exact h0
        · have hB : j ∈ B := by
            by_contra hnotB; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnotB⟩)
          rw [ite_eq_left_iff.mpr (fun h => absurd hj h)]
          exact (Finset.mem_filter.mp hB).2
    rw [hexp, omittedPoly_coeff_omittedExp]
    -- Evaluate product of descending factorials = `m!`.
    let γzz : Option (Fin n) →₀ ℕ := γ + Finsupp.single none 1 + Finsupp.single none 1
    have hprod : (∏ a : Option (Fin n),
        (Nat.descFactorial ((0 : Option (Fin n) →₀ ℕ) a + γzz a) (γzz a) : ℝ)) = (m.factorial : ℝ) := by
      rw [Fintype.prod_option]
      have hrest : ∏ j : Fin n, (Nat.descFactorial
          ((0 : Option (Fin n) →₀ ℕ) (some j) + γzz (some j)) (γzz (some j)) : ℝ) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        have hle := hγ_le j
        simp only [γzz, Finsupp.zero_apply, zero_add, Finsupp.add_apply,
          Finsupp.single_eq_of_ne (by simp : (Option.some j : Option (Fin n)) ≠ none), add_zero,
          Nat.descFactorial_self]
        interval_cases (γ (some j)) <;> simp
      rw [hrest, mul_one]
      simp only [γzz, Finsupp.zero_apply, zero_add, Finsupp.add_apply, Finsupp.single_eq_same,
        Nat.descFactorial_self]
      have hm_eq : γ none + 1 + 1 = m := by omega
      rw [hm_eq]
    change fac⁻¹ * (pottsCoeff M L q T * ∏ a : Option (Fin n),
        (Nat.descFactorial ((0 : Option (Fin n) →₀ ℕ) a + γzz a) (γzz a) : ℝ)) = _
    rw [hprod]
    have hfac_m : (m.factorial : ℝ) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) * fac := by
      dsimp only [fac]
      have h1 : m = (m - 1) + 1 := by omega
      have h2 : m - 1 = (m - 2) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
      rw [← h2, ← h1]
      push_cast; ring
    rw [hfac_m]
    field_simp [hfac_pos.ne']
  have hH_zi : ∀ i : ιT, H none (some i) = ((m - 1 : ℕ) : ℝ) * pottsCoeff M L q (T.erase i.1) := by
    intro i
    simp only [H, Hfull, emb, Matrix.smul_apply, Matrix.submatrix_apply, Option.map_none,
      Option.map_some, smul_eq_mul, quadHessian, Matrix.of_apply]
    have hder : MvPolynomial.pderiv none (MvPolynomial.pderiv (some i.1) (pderivMulti γ P)) =
        pderivMulti (γ + Finsupp.single (some i.1) 1 + Finsupp.single none 1) P := by
      rw [pderivMulti_add_single_one, pderivMulti_add_single_one]
    rw [hder, coeff_pderivMulti]
    have hiT : i.1 ∈ T := i.2
    have hi0 : γ (some i.1) = 0 := by
      have hnotB : i.1 ∉ B := (Finset.mem_sdiff.mp hiT).2
      have hle := hγ_le i.1
      by_contra hne; exact hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, by omega⟩)
    have hexp : (0 : Option (Fin n) →₀ ℕ) + (γ + Finsupp.single (some i.1) 1 + Finsupp.single none 1) =
        omittedExp (T.erase i.1) := by
      ext a
      cases a with
      | none =>
        rw [omittedExp_none, Finset.card_erase_of_mem hiT]
        simp [hγ_none]; omega
      | some j =>
        rw [omittedExp_some]
        simp only [zero_add, Finsupp.add_apply,
          Finsupp.single_eq_of_ne (by simp : (some j : Option (Fin n)) ≠ none), add_zero]
        by_cases hji : j = i.1
        · subst hji
          have hnot : i.1 ∉ T.erase i.1 := Finset.notMem_erase i.1 T
          rw [ite_eq_left_iff.mpr (fun h => absurd hnot h)]
          simp [hi0]
        · rw [Finsupp.single_eq_of_ne (by simp [hji]), add_zero]
          have hle := hγ_le j
          by_cases hj : j ∈ T
          · have hmem : j ∈ T.erase i.1 := Finset.mem_erase.mpr ⟨hji, hj⟩
            have hnotB : j ∉ B := (Finset.mem_sdiff.mp hj).2
            have h0 : γ (some j) = 0 := by
              by_contra hne; exact hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩)
            rw [ite_eq_right_iff.mpr (fun h => absurd hmem h)]; exact h0
          · have hnot : j ∉ T.erase i.1 := fun h => hj (Finset.mem_erase.mp h).2
            have hB : j ∈ B := by
              by_contra hnotB; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnotB⟩)
            rw [ite_eq_left_iff.mpr (fun h => absurd hnot h)]
            exact (Finset.mem_filter.mp hB).2
    rw [hexp, omittedPoly_coeff_omittedExp]
    let γzi : Option (Fin n) →₀ ℕ := γ + Finsupp.single (Option.some i.1) 1 + Finsupp.single none 1
    have hprod : (∏ a : Option (Fin n),
        (Nat.descFactorial ((0 : Option (Fin n) →₀ ℕ) a + γzi a) (γzi a) : ℝ)) =
        ((m - 1).factorial : ℝ) := by
      rw [Fintype.prod_option]
      have hrest : ∏ j : Fin n, (Nat.descFactorial
          ((0 : Option (Fin n) →₀ ℕ) (some j) + γzi (some j)) (γzi (some j)) : ℝ) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        simp only [γzi, Finsupp.zero_apply, zero_add, Finsupp.add_apply,
          Finsupp.single_eq_of_ne (by simp : (Option.some j : Option (Fin n)) ≠ none), add_zero,
          Nat.descFactorial_self]
        by_cases hji : j = i.1
        · subst hji; simp [hi0]
        · rw [Finsupp.single_eq_of_ne (by simp [hji]), add_zero]
          have hle := hγ_le j
          interval_cases (γ (some j)) <;> simp
      rw [hrest, mul_one]
      simp only [γzi, Finsupp.zero_apply, zero_add, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by simp : (none : Option (Fin n)) ≠ Option.some i.1), add_zero,
        Nat.descFactorial_self]
      have hm1 : γ none + 1 = m - 1 := by omega
      rw [hm1]
    change fac⁻¹ * (pottsCoeff M L q (T.erase i.1) * ∏ a : Option (Fin n),
        (Nat.descFactorial ((0 : Option (Fin n) →₀ ℕ) a + γzi a) (γzi a) : ℝ)) = _
    rw [hprod]
    have hfac_m1 : ((m - 1).factorial : ℝ) = ((m - 1 : ℕ) : ℝ) * fac := by
      dsimp only [fac]
      have h2 : m - 1 = (m - 2) + 1 := by omega
      conv_lhs => rw [h2, Nat.factorial_succ]
      rw [← h2]; push_cast; ring
    rw [hfac_m1]
    field_simp [hfac_pos.ne']
  have hH_ii : ∀ i : ιT, H (some i) (some i) = 0 := by
    intro i
    simp only [H, Hfull, emb, Matrix.smul_apply, Matrix.submatrix_apply, Option.map_some,
      smul_eq_mul, quadHessian, Matrix.of_apply]
    have hder : MvPolynomial.pderiv (some i.1) (MvPolynomial.pderiv (some i.1) (pderivMulti γ P)) =
        pderivMulti (γ + Finsupp.single (some i.1) 1 + Finsupp.single (some i.1) 1) P := by
      rw [pderivMulti_add_single_one, pderivMulti_add_single_one]
    rw [hder, pderivMulti_eq_zero_of_two_x hP_sf (j := i.1) (by simp)]
    simp
  have hH_ij : ∀ i j : ιT, i ≠ j →
      H (some i) (some j) = pottsCoeff M L q ((T.erase i.1).erase j.1) := by
    intro i j hij
    have hij_val : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    simp only [H, Hfull, emb, Matrix.smul_apply, Matrix.submatrix_apply, Option.map_some,
      smul_eq_mul, quadHessian, Matrix.of_apply]
    have hder : MvPolynomial.pderiv (some i.1) (MvPolynomial.pderiv (some j.1) (pderivMulti γ P)) =
        pderivMulti (γ + Finsupp.single (some j.1) 1 + Finsupp.single (some i.1) 1) P := by
      rw [pderivMulti_add_single_one, pderivMulti_add_single_one]
    rw [hder, coeff_pderivMulti]
    have hi0 : γ (some i.1) = 0 := by
      have hnotB : i.1 ∉ B := (Finset.mem_sdiff.mp i.2).2
      have hle := hγ_le i.1
      by_contra hne; exact hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, by omega⟩)
    have hj0 : γ (some j.1) = 0 := by
      have hnotB : j.1 ∉ B := (Finset.mem_sdiff.mp j.2).2
      have hle := hγ_le j.1
      by_contra hne; exact hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, by omega⟩)
    have hexp : (0 : Option (Fin n) →₀ ℕ) + (γ + Finsupp.single (some j.1) 1 + Finsupp.single (some i.1) 1) =
        omittedExp ((T.erase i.1).erase j.1) := by
      ext a
      cases a with
      | none =>
        rw [omittedExp_none, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij_val.symm, j.2⟩),
          Finset.card_erase_of_mem i.2]
        simp [hγ_none]; omega
      | some k =>
        rw [omittedExp_some]
        simp only [zero_add, Finsupp.add_apply]
        by_cases hki : k = i.1
        · subst hki
          have hnot : i.1 ∉ (T.erase i.1).erase j.1 := fun h => Finset.notMem_erase i.1 T (Finset.mem_erase.mp h).2
          rw [ite_eq_left_iff.mpr (fun h => absurd hnot h)]
          simp [hij_val, hi0]
        · by_cases hkj : k = j.1
          · subst hkj
            have hnot : j.1 ∉ (T.erase i.1).erase j.1 := Finset.notMem_erase j.1 _
            rw [ite_eq_left_iff.mpr (fun h => absurd hnot h)]
            simp [Ne.symm hij_val, hj0]
          · have h1 : (Finsupp.single (Option.some j.1) (1 : ℕ)) (Option.some k) = 0 :=
              Finsupp.single_eq_of_ne (by simp [hkj])
            have h2 : (Finsupp.single (Option.some i.1) (1 : ℕ)) (Option.some k) = 0 :=
              Finsupp.single_eq_of_ne (by simp [hki])
            rw [h1, h2, add_zero, add_zero]
            have hle := hγ_le k
            by_cases hkT : k ∈ T
            · have hmem : k ∈ (T.erase i.1).erase j.1 :=
                Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, hkT⟩⟩
              have hnotB : k ∉ B := (Finset.mem_sdiff.mp hkT).2
              have h0 : γ (some k) = 0 := by
                by_contra hne; exact hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega⟩)
              rw [ite_eq_right_iff.mpr (fun h => absurd hmem h)]; exact h0
            · have hnot : k ∉ (T.erase i.1).erase j.1 := fun h =>
                hkT (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
              have hB : k ∈ B := by
                by_contra hnotB; exact hkT (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hnotB⟩)
              rw [ite_eq_left_iff.mpr (fun h => absurd hnot h)]
              exact (Finset.mem_filter.mp hB).2
    rw [hexp, omittedPoly_coeff_omittedExp]
    let γij : Option (Fin n) →₀ ℕ := γ + Finsupp.single (Option.some j.1) 1 + Finsupp.single (Option.some i.1) 1
    have hprod : (∏ a : Option (Fin n),
        (Nat.descFactorial ((0 : Option (Fin n) →₀ ℕ) a + γij a) (γij a) : ℝ)) = fac := by
      rw [Fintype.prod_option]
      have hrest : ∏ k : Fin n, (Nat.descFactorial
          ((0 : Option (Fin n) →₀ ℕ) (some k) + γij (some k)) (γij (some k)) : ℝ) = 1 := by
        refine Finset.prod_eq_one fun k _ => ?_
        simp only [γij, Finsupp.zero_apply, zero_add, Finsupp.add_apply, Nat.descFactorial_self]
        by_cases hki : k = i.1
        · subst hki; simp [hij_val, hi0]
        · by_cases hkj : k = j.1
          · subst hkj; simp [Ne.symm hij_val, hj0]
          · have h1 : (Finsupp.single (Option.some j.1) (1 : ℕ)) (Option.some k) = 0 :=
              Finsupp.single_eq_of_ne (by simp [hkj])
            have h2 : (Finsupp.single (Option.some i.1) (1 : ℕ)) (Option.some k) = 0 :=
              Finsupp.single_eq_of_ne (by simp [hki])
            rw [h1, h2, add_zero, add_zero]
            have hle := hγ_le k
            interval_cases (γ (some k)) <;> simp
      rw [hrest, mul_one]
      have h1 : (Finsupp.single (Option.some j.1) (1 : ℕ)) (none : Option (Fin n)) = 0 :=
        Finsupp.single_eq_of_ne (by simp)
      have h2 : (Finsupp.single (Option.some i.1) (1 : ℕ)) (none : Option (Fin n)) = 0 :=
        Finsupp.single_eq_of_ne (by simp)
      simp only [γij, Finsupp.zero_apply, zero_add, Finsupp.add_apply, h1, h2, add_zero,
        Nat.descFactorial_self, hγ_none]
      rfl
    change fac⁻¹ * (pottsCoeff M L q ((T.erase i.1).erase j.1) * ∏ a : Option (Fin n),
        (Nat.descFactorial ((0 : Option (Fin n) →₀ ℕ) a + γij a) (γij a) : ℝ)) = _
    rw [hprod]
    field_simp [hfac_pos.ne']
  -- Apply `schur_complement_atMostOnePosEig` to `H` using `N := (M.restrict T).dual`!
  have hH_symm : H.IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    ext a b
    have hT : Hfullᵀ = Hfull := (isHermitian_iff_transpose_eq _).mp (quadHessian_isHermitian _)
    have : Hfull (emb b) (emb a) = Hfull (emb a) (emb b) := congrFun (congrFun hT (emb a)) (emb b)
    simp [H, this]
  have hH_zz_pos : 0 < H none none := by
    rw [hH_zz]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    exact mul_pos (mul_pos hm_pos hm1_pos) (hc_pos T)
  let N : FinMatroid ιT := (M.restrict T).dual
  have hH_atMost : AtMostOnePosEig H := by
    refine schur_complement_atMostOnePosEig hH_symm hH_zz_pos fun x => ?_
    -- Relate `pottsCoeff` product ratio to `N.parallelRel`!
    have hratio : ∀ i j : ιT, i ≠ j →
        pottsCoeff M L q T * pottsCoeff M L q ((T.erase i.1).erase j.1) =
          (if N.parallelRel i j then q else 1) *
            pottsCoeff M L q (T.erase i.1) * pottsCoeff M L q (T.erase j.1) := by
      intro i j hij
      have hij_val : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      unfold pottsCoeff
      -- Product of weights `L` matches identically.
      have hL_eq : (∏ k ∈ T, L k) * (∏ k ∈ (T.erase i.1).erase j.1, L k) =
          (∏ k ∈ T.erase i.1, L k) * (∏ k ∈ T.erase j.1, L k) := by
        have h1 : ∏ k ∈ T, L k = L i.1 * ∏ k ∈ T.erase i.1, L k :=
          (Finset.mul_prod_erase T L i.2).symm
        have h2 : ∏ k ∈ T.erase j.1, L k = L i.1 * ∏ k ∈ (T.erase j.1).erase i.1, L k :=
          (Finset.mul_prod_erase (T.erase j.1) L (Finset.mem_erase.mpr ⟨hij_val, i.2⟩)).symm
        have hcomm : (T.erase i.1).erase j.1 = (T.erase j.1).erase i.1 := Finset.erase_right_comm
        rw [h1, h2, hcomm]; ring
      -- Dual rank identity on `N = (M.restrict T).dual`!
      have hN_rk : ∀ S : Finset ιT, N.rk S + M.rk T = S.card + M.rk (T \ S.image Subtype.val) := by
        intro S
        have hd := (M.restrict T).dual_rk_add S
        have huniv : (Finset.univ : Finset ιT).image Subtype.val = T := by
          ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop,
            exists_eq_right]
        have hsdiff : (Finset.univ \ S).image Subtype.val = T \ S.image Subtype.val := by
          ext a
          simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, Subtype.exists]
          constructor
          · rintro ⟨b, hbT, hbS, rfl⟩
            refine ⟨hbT, ?_⟩
            rintro ⟨c, hcT, hcS, rfl⟩
            exact hbS hcS
          · rintro ⟨haT, haS⟩
            exact ⟨a, haT, fun h => haS ⟨a, haT, h, rfl⟩, rfl⟩
        change N.rk S + M.rk ((Finset.univ : Finset ιT).image Subtype.val) =
          S.card + M.rk ((Finset.univ \ S).image Subtype.val) at hd
        rwa [huniv, hsdiff] at hd
      have hN_i := hN_rk {i}
      have hN_j := hN_rk {j}
      have hN_ij := hN_rk {i, j}
      have hs1 : T \ ({i} : Finset ιT).image Subtype.val = T.erase i.1 := by
        ext a; simp [Finset.mem_erase, and_comm]
      have hs2 : T \ ({j} : Finset ιT).image Subtype.val = T.erase j.1 := by
        ext a; simp [Finset.mem_erase, and_comm]
      have hs12 : T \ ({i, j} : Finset ιT).image Subtype.val = (T.erase i.1).erase j.1 := by
        ext a; simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_erase, exists_eq_or_imp, exists_eq_left, not_or]
        tauto
      rw [hs1, Finset.card_singleton] at hN_i
      rw [hs2, Finset.card_singleton] at hN_j
      rw [hs12, Finset.card_pair hij] at hN_ij
      have hrk_rel := N.rk_singleton_add_sub_pair hij
      have hle_T := M.rk_le_card T
      have hle_Ti := M.rk_le_card (T.erase i.1)
      have hle_Tj := M.rk_le_card (T.erase j.1)
      have hle_Tij := M.rk_le_card ((T.erase i.1).erase j.1)
      have hci : (T.erase i.1).card = m - 1 := Finset.card_erase_of_mem i.2
      have hcj : (T.erase j.1).card = m - 1 := Finset.card_erase_of_mem j.2
      have hcij : ((T.erase i.1).erase j.1).card = m - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij_val.symm, j.2⟩), hci]; omega
      have hN_le : N.rk {i, j} ≤ N.rk {i} + N.rk {j} := by
        have h := N.rk_submod ({i} : Finset ιT) ({j} : Finset ιT)
        have hu : ({i} : Finset ιT) ∪ {j} = {i, j} := by ext a; simp
        have hi_empty : ({i} : Finset ιT) ∩ {j} = ∅ := by
          ext a; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, rfl⟩; exact hij rfl
        rw [hu, hi_empty, N.rk_empty] at h; omega
      have hexp_eq :
          (T.card - M.rk T) + (((T.erase i.1).erase j.1).card - M.rk ((T.erase i.1).erase j.1)) =
          (if N.parallelRel i j then 1 else 0) +
            ((T.erase i.1).card - M.rk (T.erase i.1)) + ((T.erase j.1).card - M.rk (T.erase j.1)) := by
        omega
      have hq_pow : q ^ (T.card - M.rk T) * q ^ (((T.erase i.1).erase j.1).card - M.rk ((T.erase i.1).erase j.1)) =
          (if N.parallelRel i j then q else 1) *
            q ^ ((T.erase i.1).card - M.rk (T.erase i.1)) *
            q ^ ((T.erase j.1).card - M.rk (T.erase j.1)) := by
        rw [← pow_add, hexp_eq, pow_add, pow_add]
        split_ifs <;> simp [mul_assoc]
      calc (q ^ (T.card - M.rk T) * ∏ k ∈ T, L k) *
              (q ^ (((T.erase i.1).erase j.1).card - M.rk ((T.erase i.1).erase j.1)) *
                ∏ k ∈ (T.erase i.1).erase j.1, L k)
          = (q ^ (T.card - M.rk T) * q ^ (((T.erase i.1).erase j.1).card - M.rk ((T.erase i.1).erase j.1))) *
              ((∏ k ∈ T, L k) * ∏ k ∈ (T.erase i.1).erase j.1, L k) := by ring
        _ = ((if N.parallelRel i j then q else 1) *
              q ^ ((T.erase i.1).card - M.rk (T.erase i.1)) *
              q ^ ((T.erase j.1).card - M.rk (T.erase j.1))) *
              ((∏ k ∈ T.erase i.1, L k) * ∏ k ∈ T.erase j.1, L k) := by rw [hq_pow, hL_eq]
        _ = (if N.parallelRel i j then q else 1) *
              (q ^ ((T.erase i.1).card - M.rk (T.erase i.1)) * ∏ k ∈ T.erase i.1, L k) *
              (q ^ ((T.erase j.1).card - M.rk (T.erase j.1)) * ∏ k ∈ T.erase j.1, L k) := by ring
    -- Apply `partition_matrix_psd` to `v i := x i * pottsCoeff M L q (T.erase i.1)`.
    let v : ιT → ℝ := fun i => x i * pottsCoeff M L q (T.erase i.1)
    have hpsd := partition_matrix_psd N.parallelRel N.parallelRel_equivalence hq0.le hq1 v
    have hcard_ιT : (Fintype.card ιT : ℝ) = (m : ℝ) := by
      simp [ιT, m]
    rw [hcard_ιT] at hpsd
    have hm1_nn : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsum_eq :
        ∑ i : ιT, ∑ j : ιT, x i * x j *
          (H none (some i) * H none (some j) - H none none * H (some i) (some j)) =
        ((m - 1 : ℕ) : ℝ) * ∑ i : ιT, ∑ j : ιT, v i * v j *
          ((m : ℝ) * (q * (if i = j then (1 : ℝ) else 0) +
            (1 - q) * (if N.parallelRel i j then (1 : ℝ) else 0)) - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hH_zi i, hH_zi j, hH_zz]
      by_cases hij : i = j
      · subst hij
        rw [hH_ii i, ite_eq_left_iff.mpr (fun h => absurd rfl h),
          ite_eq_left_iff.mpr (fun h => absurd (N.parallelRel_equivalence.refl i) h)]
        have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
        dsimp only [v]
        rw [hm1_cast]; ring
      · rw [hH_ij i j hij, ite_eq_right_iff.mpr (fun h => absurd h hij)]
        have hr := hratio i j hij
        have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
        dsimp only [v]
        by_cases hrel : N.parallelRel i j
        · rw [ite_eq_left_iff.mpr (fun h => absurd hrel h)] at hr ⊢
          rw [hm1_cast]
          calc x i * x j * (((m : ℝ) - 1) * pottsCoeff M L q (T.erase i.1) *
                  (((m : ℝ) - 1) * pottsCoeff M L q (T.erase j.1)) -
                  (m : ℝ) * ((m : ℝ) - 1) * pottsCoeff M L q T *
                    pottsCoeff M L q ((T.erase i.1).erase j.1))
              = x i * x j * (((m : ℝ) - 1) ^ 2 * pottsCoeff M L q (T.erase i.1) *
                  pottsCoeff M L q (T.erase j.1) -
                  (m : ℝ) * ((m : ℝ) - 1) *
                    (pottsCoeff M L q T * pottsCoeff M L q ((T.erase i.1).erase j.1))) := by ring
            _ = x i * x j * (((m : ℝ) - 1) ^ 2 * pottsCoeff M L q (T.erase i.1) *
                  pottsCoeff M L q (T.erase j.1) -
                  (m : ℝ) * ((m : ℝ) - 1) *
                    (q * pottsCoeff M L q (T.erase i.1) * pottsCoeff M L q (T.erase j.1))) := by rw [hr]
            _ = ((m : ℝ) - 1) * (x i * pottsCoeff M L q (T.erase i.1) *
                  (x j * pottsCoeff M L q (T.erase j.1)) *
                  ((m : ℝ) * (q * 0 + (1 - q) * 1) - 1)) := by ring
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hrel)] at hr ⊢
          rw [hm1_cast]
          calc x i * x j * (((m : ℝ) - 1) * pottsCoeff M L q (T.erase i.1) *
                  (((m : ℝ) - 1) * pottsCoeff M L q (T.erase j.1)) -
                  (m : ℝ) * ((m : ℝ) - 1) * pottsCoeff M L q T *
                    pottsCoeff M L q ((T.erase i.1).erase j.1))
              = x i * x j * (((m : ℝ) - 1) ^ 2 * pottsCoeff M L q (T.erase i.1) *
                  pottsCoeff M L q (T.erase j.1) -
                  (m : ℝ) * ((m : ℝ) - 1) *
                    (pottsCoeff M L q T * pottsCoeff M L q ((T.erase i.1).erase j.1))) := by ring
            _ = x i * x j * (((m : ℝ) - 1) ^ 2 * pottsCoeff M L q (T.erase i.1) *
                  pottsCoeff M L q (T.erase j.1) -
                  (m : ℝ) * ((m : ℝ) - 1) *
                    (1 * pottsCoeff M L q (T.erase i.1) * pottsCoeff M L q (T.erase j.1))) := by rw [hr]
            _ = ((m : ℝ) - 1) * (x i * pottsCoeff M L q (T.erase i.1) *
                  (x j * pottsCoeff M L q (T.erase j.1)) *
                  ((m : ℝ) * (q * 0 + (1 - q) * 0) - 1)) := by ring
    rw [hsum_eq]
    exact mul_nonneg hm1_nn hpsd
  -- Lift `AtMostOnePosEig H` back to `Hfull` via congruence!
  have hH_scaled : AtMostOnePosEig (Hfull.submatrix emb emb) := by
    have heq : Hfull.submatrix emb emb = fac • H := by
      simp [H, smul_smul, mul_inv_cancel₀ hfac_pos.ne']
    rw [heq]
    exact atMostOnePosEig_smul hH_atMost hfac_pos.le
  let proj : Matrix (Option ιT) (Option (Fin n)) ℝ :=
    Matrix.of fun a b => if emb a = b then 1 else 0
  have hlift : projᵀ * Hfull.submatrix emb emb * proj = Hfull := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, proj, Matrix.of_apply,
      Matrix.submatrix_apply]
    have hcase : ∀ c : Option (Fin n), (∃ u : Option ιT, emb u = c) ∨ (∃ j ∈ B, c = some j) := by
      intro c
      cases c with
      | none => exact Or.inl ⟨none, rfl⟩
      | some j =>
        by_cases hj : j ∈ T
        · exact Or.inl ⟨some ⟨j, hj⟩, rfl⟩
        · exact Or.inr ⟨j, by by_contra hnotB; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnotB⟩), rfl⟩
    have hemb_inj : Function.Injective emb := Option.map_injective Subtype.val_injective
    rcases hcase a with ⟨ua, hua⟩ | ⟨ja, hja, rfl⟩
    · rcases hcase b with ⟨ub, hub⟩ | ⟨jb, hjb, rfl⟩
      · have h1 : ∀ u : Option ιT,
            (∑ v : Option ιT, (if emb v = a then (1 : ℝ) else 0) * Hfull (emb v) (emb u)) =
            Hfull a (emb u) := by
          intro u
          rw [Finset.sum_eq_single ua]
          · simp [hua]
          · intro v _ hv
            have hne : emb v ≠ a := fun h => hv (hemb_inj (h.trans hua.symm))
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [h1]
        rw [Finset.sum_eq_single ub]
        · simp [hub]
        · intro u _ hu
          have hne : emb u ≠ b := fun h => hu (hemb_inj (h.trans hub.symm))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hB_zero_right a jb hjb]
        refine Finset.sum_eq_zero fun u _ => ?_
        have hne : emb u ≠ some jb := by
          cases u with
          | none => intro h; cases h
          | some k =>
            intro h
            have hEq : k.1 = jb := Option.some.inj h
            exact (Finset.mem_sdiff.mp k.2).2 (hEq ▸ hjb)
        simp [hne]
    · rw [hB_zero_left ja hja b]
      refine Finset.sum_eq_zero fun u _ => ?_
      have h0 : ∑ v : Option ιT, (if emb v = some ja then (1 : ℝ) else 0) * Hfull (emb v) (emb u) = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        have hne : emb v ≠ some ja := by
          cases v with
          | none => intro h; cases h
          | some k =>
            intro h
            have hEq : k.1 = ja := Option.some.inj h
            exact (Finset.mem_sdiff.mp k.2).2 (hEq ▸ hja)
        simp [hne]
      rw [h0, zero_mul]
  change AtMostOnePosEig Hfull
  rw [← hlift]
  exact atMostOnePosEig_congr hH_scaled proj

end Potts

/-! ## Weighted q-Polynomial of a Multimatroid and Coordinate Averaging -/

section MultimatroidMain

variable {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Coefficient of `z^{|A|} ∏_{i ∉ A} x_i` in the weighted `q`-polynomial `G_{M, q, λ}` of a
multimatroid `M`. -/
noncomputable def multimatroidCoeff (M : Multimatroid n Ω) (q : ℝ) (w : Ω → ℝ)
    (A : Finset (Fin n)) : ℝ :=
  ∑ S ∈ M.subtransversals.filter (fun S => S.image M.classOf = A),
    q ^ (M.nu S) * ∏ s ∈ S, w s

/-- The weighted `q`-polynomial `G_{M, q, λ}(z, x)` of a multimatroid (Theorem 1). -/
noncomputable def multimatroidPoly (M : Multimatroid n Ω) (q : ℝ) (w : Ω → ℝ) :
    MvPolynomial (Option (Fin n)) ℝ :=
  omittedPoly (multimatroidCoeff M q w)

/-- Weighted `k`-th coefficient `a_k(q, λ) = [z^k u^{n-k}] G_{M, q, λ}(z, u, ..., u)`. -/
noncomputable def multimatroidAK (M : Multimatroid n Ω) (q : ℝ) (w : Ω → ℝ) (k : ℕ) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = k),
    multimatroidCoeff M q w A

lemma multimatroidCoeff_empty (M : Multimatroid n Ω) (q : ℝ) (w : Ω → ℝ) :
    multimatroidCoeff M q w ∅ = 1 := by
  unfold multimatroidCoeff
  have hfil : M.subtransversals.filter (fun S => S.image M.classOf = ∅) = {∅} := by
    ext S
    simp only [Multimatroid.subtransversals, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.image_eq_empty]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨fun _ hx => absurd hx (Finset.notMem_empty _), rfl⟩
  rw [hfil, Finset.sum_singleton]
  simp [Multimatroid.nu, M.rk_empty]

/-- **Coordinate averaging theorem for strictly positive parameters (`q ∈ (0, 1]`, `w > 0`):**
Inductively averages one skew class at a time from the dual-matroid Potts base case using
Lemma 2.3 (`coord_averaging_lorentzian`). -/
theorem multimatroidPoly_pos_lorentzian (M : Multimatroid n Ω)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {w : Ω → ℝ} (hw : ∀ s : Ω, 0 < w s) :
    SquarefreeSupport n (multimatroidPoly M q w) ∧ IsLorentzian n (multimatroidPoly M q w) := by
  let L : Fin n → ℝ := fun i => ∑ s ∈ M.skewClass i, w s
  have hL_pos : ∀ i : Fin n, 0 < L i := fun i =>
    Finset.sum_pos (fun s _ => hw s) (M.skewClass_nonempty i)
  -- Partially averaged coefficients over a subset `J : Finset (Fin n)` of skew classes,
  -- holding a full transversal `σ` fixed outside `J`.
  let avgCoeff : Finset (Fin n) → (Fin n → Ω) → Finset (Fin n) → ℝ := fun J σ A =>
    ∑ S ∈ M.subtransversals.filter (fun S => S.image M.classOf = A ∧ ∀ j ∈ A \ J, σ j ∈ S),
      q ^ (M.nu S) * (∏ s ∈ S.filter (fun s => M.classOf s ∈ J), w s) * (∏ j ∈ A \ J, L j)
  -- Prove by induction on `J` that `omittedPoly (avgCoeff J σ)` satisfies `SquarefreeSupport n ∧ IsLorentzian n`
  -- for every full transversal `σ` (`∀ i, M.classOf (σ i) = i`).
  have hind : ∀ J : Finset (Fin n), ∀ (σ : Fin n → Ω), (∀ i, M.classOf (σ i) = i) →
      SquarefreeSupport n (omittedPoly (avgCoeff J σ)) ∧
      IsLorentzian n (omittedPoly (avgCoeff J σ)) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro σ hσ
      have hEq : avgCoeff ∅ σ = pottsCoeff (M.transversalMatroid σ hσ) L q := by
        ext A
        dsimp only [avgCoeff, pottsCoeff]
        have hinj : Function.Injective σ := fun i j h => by
          have := congrArg M.classOf h; rwa [hσ i, hσ j] at this
        have hfil : M.subtransversals.filter
            (fun S => S.image M.classOf = A ∧ ∀ j ∈ A \ ∅, σ j ∈ S) = {A.image σ} := by
          ext S
          simp only [Multimatroid.subtransversals, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.sdiff_empty, Finset.mem_singleton]
          constructor
          · rintro ⟨hSsub, hSimg, hSσ⟩
            ext x
            simp only [Finset.mem_image]
            constructor
            · intro hx
              have hcl : M.classOf x ∈ A := by
                rw [← hSimg]; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
              have hσin : σ (M.classOf x) ∈ S := hSσ (M.classOf x) hcl
              have hxeq : σ (M.classOf x) = x := hSsub _ hσin _ hx (hσ (M.classOf x))
              exact ⟨M.classOf x, hcl, hxeq⟩
            · rintro ⟨j, hjA, rfl⟩; exact hSσ j hjA
          · rintro rfl
            refine ⟨?_, ?_, fun j hjA => Finset.mem_image.mpr ⟨j, hjA, rfl⟩⟩
            · intro x hx y hy hxy
              rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
              rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
              rw [hσ i, hσ j] at hxy; rw [hxy]
            · ext i
              simp only [Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨j, hjA, rfl⟩, rfl⟩; rwa [hσ j]
              · intro hiA; exact ⟨σ i, ⟨i, hiA, rfl⟩, hσ i⟩
        rw [hfil, Finset.sum_singleton]
        have hnu : M.nu (A.image σ) = A.card - (M.transversalMatroid σ hσ).rk A := by
          unfold Multimatroid.nu Multimatroid.transversalMatroid
          rw [Finset.card_image_of_injective A hinj]
        simp [hnu]
      rw [hEq]
      exact pottsPoly_lorentzian (M.transversalMatroid σ hσ) hL_pos hq0 hq1
    | @insert i J hiJ ih =>
      intro σ hσ
      let σs : Ω → (Fin n → Ω) := fun s => Function.update σ i s
      have hσs : ∀ s ∈ M.skewClass i, ∀ j : Fin n, M.classOf (σs s j) = j := by
        intro s hs j
        by_cases hji : j = i
        · subst hji; simp [σs, (Finset.mem_filter.mp hs).2]
        · simp [σs, hji, hσ j]
      -- Verify the convex combination identity `avgCoeff (insert i J) σ = ∑_{s ∈ U_i} (w s / L i) * avgCoeff J (σs s)`.
      have hcomb : omittedPoly (avgCoeff (insert i J) σ) =
          ∑ s ∈ M.skewClass i, C (w s / L i) * omittedPoly (avgCoeff J (σs s)) := by
        have hcoeff_eq : ∀ A : Finset (Fin n),
            avgCoeff (insert i J) σ A = ∑ s ∈ M.skewClass i, (w s / L i) * avgCoeff J (σs s) A := by
          intro A
          by_cases hiA : i ∈ A
          · -- `i ∈ A`: `L i` cancels `1 / L i`, and `S` partitions by its unique element in `skewClass i`!
            have hAsdiff : A \ J = insert i (A \ insert i J) := by
              ext j; simp only [Finset.mem_sdiff, Finset.mem_insert]
              by_cases hji : j = i
              · subst hji; simp [hiA, hiJ]
              · simp [hji]
            have hi_not : i ∉ A \ insert i J := by simp
            have hLprod : ∏ j ∈ A \ J, L j = L i * ∏ j ∈ A \ insert i J, L j := by
              rw [hAsdiff, Finset.prod_insert hi_not]
            -- Rewrite RHS by distributing `w s / L i` into the inner sum and swapping sums.
            dsimp only [avgCoeff]
            have hstep : ∀ s ∈ M.skewClass i,
                (w s / L i) *
                  (∑ S ∈ M.subtransversals.filter (fun S => S.image M.classOf = A ∧ ∀ j ∈ A \ J, σs s j ∈ S),
                    q ^ M.nu S * (∏ u ∈ S.filter (fun u => M.classOf u ∈ J), w u) * ∏ j ∈ A \ J, L j) =
                ∑ S ∈ M.subtransversals.filter (fun S => S.image M.classOf = A ∧ ∀ j ∈ A \ insert i J, σ j ∈ S)
                    |>.filter (fun S => s ∈ S),
                  q ^ M.nu S * (∏ u ∈ S.filter (fun u => M.classOf u ∈ insert i J), w u) *
                    ∏ j ∈ A \ insert i J, L j := by
              intro s hs
              have hscl : M.classOf s = i := (Finset.mem_filter.mp hs).2
              rw [Finset.mul_sum]
              have hset : M.subtransversals.filter (fun S => S.image M.classOf = A ∧ ∀ j ∈ A \ J, σs s j ∈ S) =
                  (M.subtransversals.filter (fun S => S.image M.classOf = A ∧ ∀ j ∈ A \ insert i J, σ j ∈ S)).filter
                    (fun S => s ∈ S) := by
                ext S
                simp only [Finset.mem_filter]
                constructor
                · rintro ⟨hS1, hS2, hS3⟩
                  refine ⟨⟨hS1, hS2, fun j hj => ?_⟩, ?_⟩
                  · have hji : j ≠ i := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ Finset.mem_insert_self i J)
                    have hjAJ : j ∈ A \ J := Finset.mem_sdiff.mpr
                      ⟨(Finset.mem_sdiff.mp hj).1, fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_insert_of_mem h)⟩
                    simpa [σs, hji] using hS3 j hjAJ
                  · simpa [σs] using hS3 i (Finset.mem_sdiff.mpr ⟨hiA, hiJ⟩)
                · rintro ⟨⟨hS1, hS2, hS3⟩, hsS⟩
                  refine ⟨hS1, hS2, fun j hj => ?_⟩
                  by_cases hji : j = i
                  · subst hji; simpa [σs] using hsS
                  · have hjA : j ∈ A \ insert i J := Finset.mem_sdiff.mpr
                      ⟨(Finset.mem_sdiff.mp hj).1, fun h => by
                        rcases Finset.mem_insert.mp h with rfl | hJ
                        · exact hji rfl
                        · exact (Finset.mem_sdiff.mp hj).2 hJ⟩
                    simpa [σs, hji] using hS3 j hjA
              rw [hset]
              refine Finset.sum_congr rfl fun S hS => ?_
              rcases Finset.mem_filter.mp hS with ⟨hS', hsS⟩
              have hSsub : IsSubtransversal M.classOf S :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hS').1).2
              have hSfil : S.filter (fun u => M.classOf u ∈ insert i J) =
                  insert s (S.filter (fun u => M.classOf u ∈ J)) := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨huS, huI | huJ⟩
                  · exact Or.inl (hSsub u huS s hsS (huI.trans hscl.symm))
                  · exact Or.inr ⟨huS, huJ⟩
                · rintro (rfl | ⟨huS, huJ⟩)
                  · exact ⟨hsS, Or.inl hscl⟩
                  · exact ⟨huS, Or.inr huJ⟩
              have hs_not : s ∉ S.filter (fun u => M.classOf u ∈ J) := by
                simp [hscl, hiJ]
              rw [hLprod, hSfil, Finset.prod_insert hs_not]
              have hLi : L i ≠ 0 := (hL_pos i).ne'
              field_simp [hLi]
            rw [Finset.sum_congr rfl hstep]
            -- Now sum over `s ∈ skewClass i` of filtered sums equals the full sum!
            let Tset := M.subtransversals.filter (fun S => S.image M.classOf = A ∧ ∀ j ∈ A \ insert i J, σ j ∈ S)
            let gterm : Finset Ω → ℝ := fun S =>
              q ^ M.nu S * (∏ u ∈ S.filter (fun u => M.classOf u ∈ insert i J), w u) * ∏ j ∈ A \ insert i J, L j
            change ∑ S ∈ Tset, gterm S = ∑ s ∈ M.skewClass i, ∑ S ∈ Tset.filter (fun S => s ∈ S), gterm S
            rw [← Finset.sum_biUnion]
            · congr 1
              ext S
              simp only [Finset.mem_biUnion, Finset.mem_filter]
              constructor
              · intro hS
                have hSimg : S.image M.classOf = A := (Finset.mem_filter.mp hS).2.1
                have hiImg : i ∈ S.image M.classOf := hSimg.symm ▸ hiA
                rcases Finset.mem_image.mp hiImg with ⟨s, hsS, hscl⟩
                exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hscl⟩, hS, hsS⟩
              · rintro ⟨_, _, hS, _⟩; exact hS
            · intro s₁ hs₁ s₂ hs₂ hne
              show Disjoint _ _
              rw [Finset.disjoint_left]
              intro S h1 h2
              have hSsub : IsSubtransversal M.classOf S :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2
              have h1cl : M.classOf s₁ = i := (Finset.mem_filter.mp hs₁).2
              have h2cl : M.classOf s₂ = i := (Finset.mem_filter.mp hs₂).2
              exact hne (hSsub s₁ (Finset.mem_filter.mp h1).2 s₂ (Finset.mem_filter.mp h2).2 (h1cl.trans h2cl.symm))
          · -- `i ∉ A`: `avgCoeff J (σs s) A = avgCoeff (insert i J) σ A` for every `s`, and `∑ w s / L i = 1`!
            have hconst : ∀ s ∈ M.skewClass i, avgCoeff J (σs s) A = avgCoeff (insert i J) σ A := by
              intro s _
              dsimp only [avgCoeff]
              have hAsdiff : A \ insert i J = A \ J := by
                ext j; simp only [Finset.mem_sdiff, Finset.mem_insert]
                by_cases hji : j = i
                · subst hji; simp [hiA]
                · simp [hji]
              rw [hAsdiff]
              have hset_eq : M.subtransversals.filter (fun S => S.image M.classOf = A ∧ ∀ j ∈ A \ J, σs s j ∈ S) =
                  M.subtransversals.filter (fun S => S.image M.classOf = A ∧ ∀ j ∈ A \ J, σ j ∈ S) := by
                ext S
                simp only [Finset.mem_filter]
                refine and_congr_right fun _ => and_congr_right fun _ => ?_
                refine forall₂_congr fun j hj => ?_
                have hji : j ≠ i := fun h => hiA (h ▸ (Finset.mem_sdiff.mp hj).1)
                simp [σs, hji]
              rw [hset_eq]
              refine Finset.sum_congr rfl fun S hS => ?_
              have hSimg : S.image M.classOf = A := (Finset.mem_filter.mp hS).2.1
              have hSfil : S.filter (fun u => M.classOf u ∈ insert i J) =
                  S.filter (fun u => M.classOf u ∈ J) := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨huS, hui | huJ⟩
                  · exfalso; apply hiA; rw [← hSimg]; exact Finset.mem_image.mpr ⟨u, huS, hui⟩
                  · exact ⟨huS, huJ⟩
                · rintro ⟨huS, huJ⟩; exact ⟨huS, Or.inr huJ⟩
              rw [hSfil]
            rw [Finset.sum_congr rfl (fun s hs => by rw [hconst s hs]), ← Finset.sum_mul,
              ← Finset.sum_div]
            have hsum : ∑ s ∈ M.skewClass i, w s = L i := rfl
            rw [hsum, div_self (hL_pos i).ne', one_mul]
        -- Lift `hcoeff_eq` to polynomial equality!
        unfold omittedPoly
        simp_rw [hcoeff_eq, map_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [map_mul, mul_assoc]
      rw [hcomb]
      -- Shared `∂_{x_i}` derivative across all `s ∈ M.skewClass i`!
      have hshared : ∀ s₁ ∈ M.skewClass i, ∀ s₂ ∈ M.skewClass i,
          MvPolynomial.pderiv (some i) (omittedPoly (avgCoeff J (σs s₁))) =
          MvPolynomial.pderiv (some i) (omittedPoly (avgCoeff J (σs s₂))) := by
        intro s₁ _ s₂ _
        refine omittedPoly_pderiv_some_congr fun A hiA => ?_
        dsimp only [avgCoeff]
        congr 1
        ext S
        simp only [Finset.mem_filter]
        refine and_congr_right fun _ => and_congr_right fun _ => ?_
        refine forall₂_congr fun j hj => ?_
        have hji : j ≠ i := fun h => hiA (h ▸ (Finset.mem_sdiff.mp hj).1)
        simp [σs, hji]
      rcases M.skewClass_nonempty i with ⟨s₀, hs₀⟩
      exact coord_averaging_lorentzian (M.skewClass i)
        (fun s => omittedPoly (avgCoeff J (σs s))) (fun s => w s / L i) i
        (fun s _ => div_nonneg (hw s).le (hL_pos i).le)
        ⟨s₀, hs₀, div_pos (hw s₀) (hL_pos i)⟩
        (fun s hs => (ih (σs s) (hσs s hs)).1)
        (fun s hs => (ih (σs s) (hσs s hs)).2)
        hshared
  -- Pick any full transversal `σ₀` (exists since `M.classOf_surj`) and instantiate `J = Finset.univ`!
  let σ₀ : Fin n → Ω := fun i => Classical.choose (M.classOf_surj i)
  have hσ₀ : ∀ i, M.classOf (σ₀ i) = i := fun i => Classical.choose_spec (M.classOf_surj i)
  have hfinal := hind Finset.univ σ₀ hσ₀
  have heq_univ : avgCoeff Finset.univ σ₀ = multimatroidCoeff M q w := by
    ext A
    have hsd : A \ Finset.univ = ∅ := by ext x; simp
    simp [avgCoeff, multimatroidCoeff, hsd]
  simpa [multimatroidPoly, heq_univ] using hfinal

/-! ## Direct M-convexity of `multimatroidPoly M q w` for ALL `q ∈ [0, 1]` and ALL `w ≥ 0` -/

/-- Submodularity helper: if every element `y ∈ U \ W` satisfies `r(U \ {y}) < r(U)` in a
subtransversal `U`, then `r(W) + |U \ W| ≤ r(U)`. -/
lemma multimatroid_rk_circuit_bound (M : Multimatroid n Ω) {U W : Finset Ω}
    (hU : IsSubtransversal M.classOf U) (hWU : W ⊆ U)
    (hdrop : ∀ y ∈ U \ W, M.rk (U.erase y) < M.rk U) :
    M.rk W + (U \ W).card ≤ M.rk U := by
  have hdec : ∀ k, ∀ W' : Finset Ω, W' ⊆ U → (U \ W').card = k →
      (∀ y ∈ U \ W', M.rk (U.erase y) < M.rk U) → M.rk W' + k ≤ M.rk U := by
    intro k
    induction k with
    | zero =>
      intro W' hW'U h0 _
      have hEq : W' = U := Finset.Subset.antisymm hW'U
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0))
      subst hEq; omega
    | succ k ih =>
      intro W' hW'U hcard hd
      rcases Finset.card_pos.mp (by omega : 0 < (U \ W').card) with ⟨y, hy⟩
      have hyU : y ∈ U := (Finset.mem_sdiff.mp hy).1
      have hyW' : y ∉ W' := (Finset.mem_sdiff.mp hy).2
      have hW''U : insert y W' ⊆ U := Finset.insert_subset_iff.mpr ⟨hyU, hW'U⟩
      have hsd : U \ insert y W' = (U \ W').erase y := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
      have hcard' : (U \ insert y W').card = k := by
        rw [hsd, Finset.card_erase_of_mem hy, hcard]; simp
      have hd' : ∀ z ∈ U \ insert y W', M.rk (U.erase z) < M.rk U := fun z hz =>
        hd z (by rw [hsd] at hz; exact (Finset.mem_erase.mp hz).2)
      have hih := ih (insert y W') hW''U hcard' hd'
      -- Submodularity on `insert y W'` and `U.erase y` (union = `U`, inter = `W'`)!
      have hunion : insert y W' ∪ U.erase y = U := by
        ext z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ((rfl | hzW') | ⟨_, hzU⟩)
          · exact hyU
          · exact hW'U hzW'
          · exact hzU
        · intro hzU
          by_cases hzy : z = y
          · exact Or.inl (Or.inl hzy)
          · exact Or.inr ⟨hzy, hzU⟩
      have hinter : insert y W' ∩ U.erase y = W' := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | hzW', hzy, _⟩
          · exact absurd rfl hzy
          · exact hzW'
        · intro hzW'
          exact ⟨Or.inr hzW', fun h => hyW' (h ▸ hzW'), hW'U hzW'⟩
      have hU' : IsSubtransversal M.classOf (insert y W' ∪ U.erase y) := by rw [hunion]; exact hU
      have hsub := M.rk_submod (S := insert y W') (T := U.erase y) hU'
      rw [hunion, hinter] at hsub
      have hdy := hd y hy
      omega
  exact hdec (U \ W).card W hWU rfl hdrop

/-- **Self-contained exchange theorem for independent subtransversal projections:**
For any multimatroid `M`, any positive-weight subset `Ω_pos`, and any two independent
subtransversals `S, T ⊆ Ω_pos` with `A = S.image classOf`, `B = T.image classOf` and `i ∈ B \ A`,
there exists an independent subtransversal `S' ⊆ Ω_pos` whose projection is either `insert i A`
or `insert i (A.erase j)` for some `j ∈ A \ B`. -/
theorem multimatroid_indep_projection_exchange (M : Multimatroid n Ω) (Pset : Ω → Prop)
    {S T : Finset Ω}
    (hS_ind : M.IsIndep S) (hT_ind : M.IsIndep T)
    (hS_P : ∀ s ∈ S, Pset s) (hT_P : ∀ t ∈ T, Pset t)
    {i : Fin n} (hiA : i ∉ S.image M.classOf) (hiB : i ∈ T.image M.classOf) :
    (∃ S', M.IsIndep S' ∧ (∀ s ∈ S', Pset s) ∧ S'.image M.classOf = insert i (S.image M.classOf)) ∨
    (∃ j ∈ S.image M.classOf \ T.image M.classOf,
      ∃ S', M.IsIndep S' ∧ (∀ s ∈ S', Pset s) ∧
        S'.image M.classOf = insert i ((S.image M.classOf).erase j)) := by
  -- Strong induction on the number of classes in `A ∩ B` where `S` and `T` disagree: `|S \ T|`!
  have hmain : ∀ d : ℕ, ∀ S : Finset Ω,
      M.IsIndep S → (∀ s ∈ S, Pset s) →
      i ∉ S.image M.classOf → (S \ T).card = d →
      (∃ S', M.IsIndep S' ∧ (∀ s ∈ S', Pset s) ∧ S'.image M.classOf = insert i (S.image M.classOf)) ∨
      (∃ j ∈ S.image M.classOf \ T.image M.classOf,
        ∃ S', M.IsIndep S' ∧ (∀ s ∈ S', Pset s) ∧
          S'.image M.classOf = insert i ((S.image M.classOf).erase j)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro S hS_ind hS_P hiA hd
      rcases Finset.mem_image.mp hiB with ⟨ti, htiT, hti_cl⟩
      have hSsub : IsSubtransversal M.classOf S := hS_ind.1
      have hTsub : IsSubtransversal M.classOf T := hT_ind.1
      have hSrk : M.rk S = S.card := (M.isIndep_iff_rk_eq_card hSsub).mp hS_ind
      have hTrk : M.rk T = T.card := (M.isIndep_iff_rk_eq_card hTsub).mp hT_ind
      have htiS : ti ∉ S := fun h => hiA (Finset.mem_image.mpr ⟨ti, h, hti_cl⟩)
      have hSti_sub : IsSubtransversal M.classOf (insert ti S) := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · rcases Finset.mem_insert.mp hy with rfl | hyS
          · rfl
          · exact absurd (Finset.mem_image.mpr ⟨y, hyS, hxy.symm.trans hti_cl⟩) hiA
        · rcases Finset.mem_insert.mp hy with rfl | hyS
          · exact absurd (Finset.mem_image.mpr ⟨x, hxS, hxy.trans hti_cl⟩) hiA
          · exact hSsub x hxS y hyS hxy
      -- Case 1: `insert ti S` is already independent!
      by_cases hind1 : M.IsIndep (insert ti S)
      · left
        refine ⟨insert ti S, hind1, ?_, ?_⟩
        · intro s hs
          rcases Finset.mem_insert.mp hs with h | hsS
          · rw [h]; exact hT_P ti htiT
          · exact hS_P s hsS
        · rw [Finset.image_insert, hti_cl]
      -- Case 2: `insert ti S` is dependent, so `M.rk (insert ti S) = S.card`.
      have hU_rk : M.rk (insert ti S) = S.card := by
        have hle := M.rk_insert_le hSti_sub
        have hge := M.rk_mono hSti_sub (Finset.subset_insert ti S)
        have hne : M.rk (insert ti S) ≠ (insert ti S).card :=
          fun h => hind1 ((M.isIndep_iff_rk_eq_card hSti_sub).mpr h)
        rw [Finset.card_insert_of_notMem htiS] at hne
        omega
      -- Define the fundamental circuit `C := insert ti {s ∈ S | r(insert ti (S.erase s)) = |S|}`.
      let C : Finset Ω := insert ti (S.filter (fun s => M.rk (insert ti (S.erase s)) = S.card))
      have hCU : C ⊆ insert ti S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hxF).1
      have hdrop : ∀ y ∈ insert ti S \ C, M.rk ((insert ti S).erase y) < M.rk (insert ti S) := by
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hyU, hyC⟩
        have hyti : y ≠ ti := fun h => hyC (h ▸ Finset.mem_insert_self _ _)
        have hyS : y ∈ S := (Finset.mem_insert.mp hyU).resolve_left hyti
        have hnotF : M.rk (insert ti (S.erase y)) ≠ S.card := fun h =>
          hyC (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyS, h⟩))
        have herase : (insert ti S).erase y = insert ti (S.erase y) :=
          Finset.erase_insert_of_ne hyti.symm
        have hle := M.rk_mono hSti_sub (Finset.erase_subset y (insert ti S))
        rw [herase] at hle ⊢
        omega
      have hC_bound := multimatroid_rk_circuit_bound M hSti_sub hCU hdrop
      have hC_card : (insert ti S \ C).card + C.card = (insert ti S).card :=
        Finset.card_sdiff_add_card_eq_card hCU
      rw [Finset.card_insert_of_notMem htiS] at hC_card
      have hC_dep : M.rk C < C.card := by omega
      -- Since `T` is independent, every subset of `T` is independent, so `¬ (C ⊆ T)`.
      have hnot_CT : ¬ C ⊆ T := by
        intro hCT
        have hC_rk_le : M.rk T ≤ M.rk C + (T \ C).card := by
          have haux : ∀ R : Finset Ω, C ∪ R ⊆ T → M.rk (C ∪ R) ≤ M.rk C + R.card := by
            intro R
            induction R using Finset.induction_on with
            | empty => intro _; simp
            | @insert a r ha ihr =>
              intro hsub
              have h1 : C ∪ insert a r = insert a (C ∪ r) := by ext z; simp
              rw [h1, Finset.card_insert_of_notMem ha]
              have hsub1 : IsSubtransversal M.classOf (insert a (C ∪ r)) :=
                Multimatroid.isSubtransversal_subset hTsub (h1 ▸ hsub)
              exact (M.rk_insert_le hsub1).trans
                (Nat.add_le_add_right (ihr ((Finset.union_subset_union_right (Finset.subset_insert a r)).trans hsub)) 1)
          have h := haux (T \ C) (by rw [Finset.union_sdiff_of_subset hCT])
          rwa [Finset.union_sdiff_of_subset hCT] at h
        have hcTC := Finset.card_sdiff_add_card_eq_card hCT
        omega
      rcases Finset.not_subset.mp hnot_CT with ⟨s, hsC, hsT⟩
      have hsti : s ≠ ti := fun h => hsT (h ▸ htiT)
      have hsF := Finset.mem_filter.mp ((Finset.mem_insert.mp hsC).resolve_left hsti)
      have hsS : s ∈ S := hsF.1
      have hS0ti_rk : M.rk (insert ti (S.erase s)) = S.card := hsF.2
      -- Check whether `M.classOf s ∈ T.image M.classOf`!
      by_cases hclB : M.classOf s ∈ T.image M.classOf
      · -- `k = M.classOf s ∈ A ∩ B`: let `tk ∈ T` have `M.classOf tk = k`, so `s ≠ tk`.
        rcases Finset.mem_image.mp hclB with ⟨tk, htkT, htk_cl⟩
        have hstk : s ≠ tk := fun h => hsT (h ▸ htkT)
        let S₀ : Finset Ω := S.erase s
        have hS0_sub : IsSubtransversal M.classOf S₀ :=
          Multimatroid.isSubtransversal_subset hSsub (Finset.erase_subset s S)
        have hS0_not_cl : ∀ u ∈ S₀, M.classOf u ≠ M.classOf s := by
          intro u hu hEq
          rcases Finset.mem_erase.mp hu with ⟨hus, huS⟩
          exact hus (hSsub u huS s hsS hEq)
        have hS0_tk_sub : IsSubtransversal M.classOf (insert tk S₀) := by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx0
          · rcases Finset.mem_insert.mp hy with rfl | hy0
            · rfl
            · exact absurd (hxy.symm.trans htk_cl) (hS0_not_cl y hy0)
          · rcases Finset.mem_insert.mp hy with rfl | hy0
            · exact absurd (hxy.trans htk_cl) (hS0_not_cl x hx0)
            · exact hS0_sub x hx0 y hy0 hxy
        have htkS0 : tk ∉ S₀ := fun h => hS0_not_cl tk h htk_cl
        have hS0_card : S₀.card = S.card - 1 := Finset.card_erase_of_mem hsS
        have hS0_rk : M.rk S₀ = S.card - 1 := by
          have h1 := M.rk_le_card hS0_sub
          have h2 : M.rk S ≤ M.rk S₀ + 1 := by
            have heq : insert s S₀ = S := Finset.insert_erase hsS
            rw [← heq]; exact M.rk_insert_le (heq.symm ▸ hSsub)
          omega
        -- Check whether `insert tk S₀` is independent!
        by_cases hS'_ind : M.IsIndep (insert tk S₀)
        · -- `S' := insert tk S₀` is independent with the SAME projection `S.image classOf` and `|S' \ T| < |S \ T|`!
          let S' := insert tk S₀
          have hS'_P : ∀ u ∈ S', Pset u := by
            intro u hu
            rcases Finset.mem_insert.mp hu with h | hu0
            · rw [h]; exact hT_P tk htkT
            · exact hS_P u (Finset.mem_erase.mp hu0).2
          have hS'_img : S'.image M.classOf = S.image M.classOf := by
            ext c
            simp only [S', S₀, Finset.image_insert, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨u, ⟨_, huS⟩, rfl⟩)
              · exact ⟨s, hsS, htk_cl.symm⟩
              · exact ⟨u, huS, rfl⟩
            · rintro ⟨u, huS, rfl⟩
              by_cases hus : u = s
              · subst hus; exact Or.inl htk_cl.symm
              · exact Or.inr ⟨u, ⟨hus, huS⟩, rfl⟩
          have hS'_diff : S' \ T = (S \ T).erase s := by
            ext u
            simp only [S', S₀, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hus, huS⟩, huT⟩
              · exact absurd htkT huT
              · exact ⟨hus, huS, huT⟩
            · rintro ⟨hus, huS, huT⟩
              exact ⟨Or.inr ⟨hus, huS⟩, huT⟩
          have hlt : (S' \ T).card < d := by
            rw [hS'_diff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hsS, hsT⟩)]
            have hpos : 0 < (S \ T).card := Finset.card_pos.mpr ⟨s, Finset.mem_sdiff.mpr ⟨hsS, hsT⟩⟩
            omega
          have hres := ih (S' \ T).card hlt S' hS'_ind hS'_P (hS'_img ▸ hiA) rfl
          rwa [hS'_img] at hres
        · -- `insert tk S₀` is dependent: submodularity + Bouchet's skew-pair axiom give contradiction!
          exfalso
          have hS0tk_rk : M.rk (insert tk S₀) = S.card - 1 := by
            have hge := M.rk_mono hS0_tk_sub (Finset.subset_insert tk S₀)
            have hle := M.rk_insert_le hS0_tk_sub
            have hne : M.rk (insert tk S₀) ≠ (insert tk S₀).card :=
              fun h => hS'_ind ((M.isIndep_iff_rk_eq_card hS0_tk_sub).mpr h)
            rw [Finset.card_insert_of_notMem htkS0, hS0_card] at hne
            have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨s, hsS⟩
            omega
          have hcl_ti_s : M.classOf ti ≠ M.classOf s := fun h =>
            hiA (Finset.mem_image.mpr ⟨s, hsS, h.symm.trans hti_cl⟩)
          have hS0ti_not_cl : ∀ u ∈ insert ti S₀, M.classOf u ≠ M.classOf s := by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu0
            · exact hcl_ti_s
            · exact hS0_not_cl u hu0
          have hS0ti_sub : IsSubtransversal M.classOf (insert ti S₀) :=
            Multimatroid.isSubtransversal_subset hSti_sub
              (Finset.insert_subset_insert ti (Finset.erase_subset s S))
          have hS0tkti_sub : IsSubtransversal M.classOf (insert tk (insert ti S₀)) := by
            intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · rcases Finset.mem_insert.mp hy with rfl | hy1
              · rfl
              · exact absurd (hxy.symm.trans htk_cl) (hS0ti_not_cl y hy1)
            · rcases Finset.mem_insert.mp hy with rfl | hy1
              · exact absurd (hxy.trans htk_cl) (hS0ti_not_cl x hx1)
              · exact hS0ti_sub x hx1 y hy1 hxy
          have hu_eq : insert tk S₀ ∪ insert ti S₀ = insert tk (insert ti S₀) := by
            ext z; simp; tauto
          have hi_eq : insert tk S₀ ∩ insert ti S₀ = S₀ := by
            ext z
            simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hz0, hzt | hz0'⟩
              · exact absurd (hzt.symm ▸ htk_cl) hcl_ti_s
              · exact hz0'
              · exact hz0
              · exact hz0
            · intro hz0; exact ⟨Or.inr hz0, Or.inr hz0⟩
          have hsub := M.rk_submod (S := insert tk S₀) (T := insert ti S₀) (hu_eq ▸ hS0tkti_sub)
          rw [hu_eq, hi_eq, hS0_rk, hS0tk_rk, hS0ti_rk] at hsub
          -- Apply Bouchet's skew-pair axiom on `insert ti S₀` and `{s, tk}`!
          have hskew := M.rk_skew_pair hS0ti_sub htk_cl.symm hstk hS0ti_not_cl
          have hins_eq : insert s (insert ti S₀) = insert ti S := by
            ext z
            simp only [S₀, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro (rfl | rfl | ⟨_, hzS⟩)
              · exact Or.inr hsS
              · exact Or.inl rfl
              · exact Or.inr hzS
            · rintro (rfl | hzS)
              · exact Or.inr (Or.inl rfl)
              · by_cases hzs : z = s
                · exact Or.inl hzs
                · exact Or.inr (Or.inr ⟨hzs, hzS⟩)
          rw [hins_eq, hU_rk, hS0ti_rk] at hskew
          omega
      · -- `j := M.classOf s ∈ A \ B`: `S' := insert ti (S.erase s)` is independent with projection `insert i (A.erase j)`!
        right
        let S' := insert ti (S.erase s)
        have hS'_sub : IsSubtransversal M.classOf S' :=
          Multimatroid.isSubtransversal_subset hSti_sub
            (Finset.insert_subset_insert ti (Finset.erase_subset s S))
        have hS'_card : S'.card = S.card := by
          rw [Finset.card_insert_of_notMem (fun h => htiS (Finset.mem_erase.mp h).2),
            Finset.card_erase_add_one hsS]
        have hS'_ind : M.IsIndep S' := (M.isIndep_iff_rk_eq_card hS'_sub).mpr (by rw [hS'_card]; exact hS0ti_rk)
        refine ⟨M.classOf s, Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨s, hsS, rfl⟩, hclB⟩,
          S', hS'_ind, ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with h | hu0
          · rw [h]; exact hT_P ti htiT
          · exact hS_P u (Finset.mem_erase.mp hu0).2
        · ext c
          simp only [S', Finset.image_insert, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨u, ⟨hus, huS⟩, rfl⟩)
            · exact Or.inl hti_cl
            · refine Or.inr ⟨fun hcl => hus (hSsub u huS s hsS hcl), ⟨u, huS, rfl⟩⟩
          · rintro (rfl | ⟨hcs, ⟨u, huS, rfl⟩⟩)
            · exact Or.inl hti_cl.symm
            · exact Or.inr ⟨u, ⟨fun h => hcs (congrArg M.classOf h), huS⟩, rfl⟩
  exact hmain (S \ T).card S hS_ind hS_P hiA rfl

/-- **Direct M-convexity of `multimatroidPoly M q w`** for ALL `q ∈ [0, 1]` and ALL `w ≥ 0`
(with no external Branden-Huh limit-closure theorem!). -/
theorem multimatroidPoly_mconvex (M : Multimatroid n Ω)
    {q : ℝ} (hq0 : 0 ≤ q)
    {w : Ω → ℝ} (hw : ∀ s : Ω, 0 ≤ w s) :
    MConvex (multimatroidPoly M q w).support := by
  -- Characterize `A` with `0 < multimatroidCoeff M q w A`:
  have hc_nn : ∀ A : Finset (Fin n), 0 ≤ multimatroidCoeff M q w A := fun A =>
    Finset.sum_nonneg fun S _ =>
      mul_nonneg (pow_nonneg hq0 _) (Finset.prod_nonneg fun s _ => hw s)
  have hmem_supp : ∀ α : Option (Fin n) →₀ ℕ,
      α ∈ (multimatroidPoly M q w).support ↔
      ∃ A : Finset (Fin n), α = omittedExp A ∧ 0 < multimatroidCoeff M q w A := by
    intro α
    rw [MvPolynomial.mem_support_iff]
    constructor
    · intro hne
      have hsq : α.degree = n ∧ ∀ i : Fin n, α (some i) ≤ 1 := by
        by_contra hnot
        exact hne (omittedPoly_coeff_eq_zero_of_not_squarefree _ hnot)
      let A := Finset.univ.filter (fun i : Fin n => α (some i) = 0)
      have hα : α = omittedExp A := omittedExp_surj_of_squarefree hsq.1 hsq.2
      rw [hα, multimatroidPoly, omittedPoly_coeff_omittedExp] at hne
      exact ⟨A, hα, lt_of_le_of_ne (hc_nn A) (Ne.symm hne)⟩
    · rintro ⟨A, rfl, hpos⟩
      rw [multimatroidPoly, omittedPoly_coeff_omittedExp]
      exact hpos.ne'
  -- Helper: `0 < multimatroidCoeff M q w A ↔ ∃ S subtransversal, S.image classOf = A ∧ (∀ s ∈ S, 0 < w s) ∧ (q = 0 → M.nu S = 0)`.
  have hpos_iff : ∀ A : Finset (Fin n),
      0 < multimatroidCoeff M q w A ↔
      ∃ S : Finset Ω, IsSubtransversal M.classOf S ∧ S.image M.classOf = A ∧
        (∀ s ∈ S, 0 < w s) ∧ (q = 0 → M.nu S = 0) := by
    intro A
    unfold multimatroidCoeff
    constructor
    · intro hpos
      by_contra hnone
      push Not at hnone
      have h0 : ∑ S ∈ M.subtransversals.filter (fun S => S.image M.classOf = A),
          q ^ M.nu S * ∏ s ∈ S, w s = 0 := by
        refine Finset.sum_eq_zero fun S hS => ?_
        rcases Finset.mem_filter.mp hS with ⟨hSsub, hSimg⟩
        have hsubt : IsSubtransversal M.classOf S := (Finset.mem_filter.mp hSsub).2
        by_cases hwall : ∀ s ∈ S, 0 < w s
        · rcases hnone S hsubt hSimg hwall with ⟨hqz, hnu_ne⟩
          rw [hqz, zero_pow hnu_ne, zero_mul]
        · push Not at hwall
          rcases hwall with ⟨s, hsS, hws0⟩
          have hws : w s = 0 := le_antisymm hws0 (hw s)
          rw [Finset.prod_eq_zero hsS hws, mul_zero]
      linarith
    · rintro ⟨S, hSsub, hSimg, hSw, hSnu⟩
      have hSmem : S ∈ M.subtransversals.filter (fun S => S.image M.classOf = A) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSsub⟩, hSimg⟩
      refine Finset.sum_pos'
        (fun T _ => mul_nonneg (pow_nonneg hq0 _) (Finset.prod_nonneg fun s _ => hw s))
        ⟨S, hSmem, mul_pos ?_ (Finset.prod_pos hSw)⟩
      rcases eq_or_lt_of_le hq0 with hqz | hqpos
      · rw [hSnu hqz.symm, pow_zero]; norm_num
      · exact pow_pos hqpos _
  -- Helper: downward closure of `{A | 0 < multimatroidCoeff M q w A}`!
  have hdown : ∀ {A A' : Finset (Fin n)}, A' ⊆ A → 0 < multimatroidCoeff M q w A →
      0 < multimatroidCoeff M q w A' := by
    intro A A' hA'A hpos
    rcases (hpos_iff A).mp hpos with ⟨S, hSsub, hSimg, hSw, hSnu⟩
    let S' := S.filter (fun s => M.classOf s ∈ A')
    have hS'S : S' ⊆ S := Finset.filter_subset _ _
    have hS'sub : IsSubtransversal M.classOf S' := Multimatroid.isSubtransversal_subset hSsub hS'S
    refine (hpos_iff A').mpr ⟨S', hS'sub, ?_, fun s hs => hSw s (hS'S hs), ?_⟩
    · ext i
      simp only [S', Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨s, ⟨_, hi⟩, rfl⟩; exact hi
      · intro hiA'
        have hiA : i ∈ S.image M.classOf := hSimg.symm ▸ hA'A hiA'
        rcases Finset.mem_image.mp hiA with ⟨s, hsS, rfl⟩
        exact ⟨s, ⟨hsS, hiA'⟩, rfl⟩
    · intro hqz
      have hnuS : M.nu S = 0 := hSnu hqz
      have hSrk : M.rk S = S.card := (M.isIndep_iff_rk_eq_card hSsub).mp ⟨hSsub, hnuS⟩
      have hS'rk : M.rk S' = S'.card := by
        have hle := M.rk_le_card hS'sub
        have haux : ∀ R : Finset Ω, S' ∪ R ⊆ S → M.rk (S' ∪ R) ≤ M.rk S' + R.card := by
          intro R
          induction R using Finset.induction_on with
          | empty => intro _; simp
          | @insert a r ha ihr =>
            intro hsub
            have h1 : S' ∪ insert a r = insert a (S' ∪ r) := by ext z; simp
            rw [h1, Finset.card_insert_of_notMem ha]
            exact (M.rk_insert_le (Multimatroid.isSubtransversal_subset hSsub (h1 ▸ hsub))).trans
              (Nat.add_le_add_right (ihr ((Finset.union_subset_union_right (Finset.subset_insert a r)).trans hsub)) 1)
        have h1 := haux (S \ S') (by rw [Finset.union_sdiff_of_subset hS'S])
        rw [Finset.union_sdiff_of_subset hS'S] at h1
        have hc := Finset.card_sdiff_add_card_eq_card hS'S
        omega
      exact ((M.isIndep_iff_rk_eq_card hS'sub).mpr hS'rk).2
  -- Verify the M-convex exchange axiom!
  intro α hα β hβ u hu
  rcases (hmem_supp α).mp hα with ⟨A, rfl, hApos⟩
  rcases (hmem_supp β).mp hβ with ⟨B, rfl, hBpos⟩
  cases u with
  | none =>
    -- `B.card < A.card`: pick any `j ∈ A \ B`, swap `none` with `some j` (gives `A.erase j`)!
    rw [omittedExp_none, omittedExp_none] at hu
    have hne : (A \ B).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have := Finset.card_le_card hempty
      omega
    rcases hne with ⟨j, hj⟩
    have hjA : j ∈ A := (Finset.mem_sdiff.mp hj).1
    have hjB : j ∉ B := (Finset.mem_sdiff.mp hj).2
    refine ⟨some j, by rw [omittedExp_some, omittedExp_some]; simp [hjA, hjB], (hmem_supp _).mpr ?_⟩
    refine ⟨A.erase j, ?_, hdown (Finset.erase_subset j A) hApos⟩
    ext a
    cases a with
    | none =>
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, omittedExp_none, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by simp : (none : Option (Fin n)) ≠ some j), add_zero,
        Finset.card_erase_of_mem hjA]
    | some k =>
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, omittedExp_some,
        Finsupp.single_eq_of_ne (by simp : (some k : Option (Fin n)) ≠ none), tsub_zero]
      by_cases hkj : k = j
      · subst hkj; simp [hjA]
      · simp [hkj, Finset.mem_erase]
  | some i =>
    -- `omittedExp B (some i) < omittedExp A (some i)` means `i ∉ A` and `i ∈ B`!
    rw [omittedExp_some, omittedExp_some] at hu
    have hiA : i ∉ A := by by_contra h; simp [h] at hu
    have hiB : i ∈ B := by by_contra h; simp [h, hiA] at hu
    -- Obtain either `0 < c (insert i A)` or `∃ j ∈ A \ B, 0 < c (insert i (A.erase j))`!
    have hexch : (0 < multimatroidCoeff M q w (insert i A)) ∨
        (∃ j ∈ A \ B, 0 < multimatroidCoeff M q w (insert i (A.erase j))) := by
      rcases (hpos_iff A).mp hApos with ⟨S, hSsub, hSimg, hSw, hSnu⟩
      rcases (hpos_iff B).mp hBpos with ⟨T, hTsub, hTimg, hTw, hTnu⟩
      rcases eq_or_lt_of_le hq0 with hqz | hqpos
      · -- `q = 0`: both `S` and `T` are independent subtransversals!
        have hS_ind : M.IsIndep S := ⟨hSsub, hSnu hqz.symm⟩
        have hT_ind : M.IsIndep T := ⟨hTsub, hTnu hqz.symm⟩
        rcases multimatroid_indep_projection_exchange M (fun s => 0 < w s) hS_ind hT_ind hSw hTw
            (hSimg.symm ▸ hiA) (hTimg.symm ▸ hiB) with
          ⟨S', hS'ind, hS'w, hS'img⟩ | ⟨j, hj, S', hS'ind, hS'w, hS'img⟩
        · left
          rw [hSimg] at hS'img
          exact (hpos_iff _).mpr ⟨S', hS'ind.1, hS'img, hS'w, fun _ => hS'ind.2⟩
        · right
          rw [hSimg, hTimg] at hj
          rw [hSimg] at hS'img
          exact ⟨j, hj, (hpos_iff _).mpr ⟨S', hS'ind.1, hS'img, hS'w, fun _ => hS'ind.2⟩⟩
      · -- `q > 0`: simply add the `i`-element `ti ∈ T` directly to `S`!
        left
        rcases Finset.mem_image.mp (hTimg.symm ▸ hiB) with ⟨ti, htiT, hti_cl⟩
        have hSti_sub : IsSubtransversal M.classOf (insert ti S) := by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · rcases Finset.mem_insert.mp hy with rfl | hyS
            · rfl
            · exact absurd (hSimg ▸ Finset.mem_image.mpr ⟨y, hyS, hxy.symm.trans hti_cl⟩) hiA
          · rcases Finset.mem_insert.mp hy with rfl | hyS
            · exact absurd (hSimg ▸ Finset.mem_image.mpr ⟨x, hxS, hxy.trans hti_cl⟩) hiA
            · exact hSsub x hxS y hyS hxy
        refine (hpos_iff _).mpr ⟨insert ti S, hSti_sub, by rw [Finset.image_insert, hti_cl, hSimg],
          fun s hs => by
            rcases Finset.mem_insert.mp hs with h | hsS
            · rw [h]; exact hTw ti htiT
            · exact hSw s hsS,
          fun h => absurd h hqpos.ne'⟩
    -- Helper to lift `insert i (A.erase j)` (`j ∈ A \ B`) into M-convex swap `some i ↔ some j`.
    have hswap_j : ∀ j ∈ A \ B, 0 < multimatroidCoeff M q w (insert i (A.erase j)) →
        ∃ v : Option (Fin n), omittedExp A v < omittedExp B v ∧
          omittedExp A - Finsupp.single (some i) 1 + Finsupp.single v 1 ∈ (multimatroidPoly M q w).support := by
      intro j hj hpos'
      have hjA : j ∈ A := (Finset.mem_sdiff.mp hj).1
      have hjB : j ∉ B := (Finset.mem_sdiff.mp hj).2
      have hij : i ≠ j := fun h => hiA (h ▸ hjA)
      refine ⟨some j, by rw [omittedExp_some, omittedExp_some]; simp [hjA, hjB], (hmem_supp _).mpr ?_⟩
      refine ⟨insert i (A.erase j), ?_, hpos'⟩
      ext a
      cases a with
      | none =>
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, omittedExp_none,
          Finsupp.single_eq_of_ne (by simp : (none : Option (Fin n)) ≠ some i),
          Finsupp.single_eq_of_ne (by simp : (none : Option (Fin n)) ≠ some j),
          tsub_zero, add_zero]
        rw [Finset.card_insert_of_notMem (fun h => hiA (Finset.mem_erase.mp h).2),
          Finset.card_erase_add_one hjA]
      | some k =>
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, omittedExp_some]
        by_cases hki : k = i
        · subst hki; simp [hiA, hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hjA, hij.symm]
          · simp [hki, hkj, Finset.mem_erase]
    rcases hexch with hadd | ⟨j, hj, hpos'⟩
    · by_cases hcard : A.card < B.card
      · -- Swap `some i` with `none` (gives `insert i A`)!
        refine ⟨none, by rw [omittedExp_none, omittedExp_none]; exact hcard, (hmem_supp _).mpr ?_⟩
        refine ⟨insert i A, ?_, hadd⟩
        ext a
        cases a with
        | none =>
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, omittedExp_none,
            Finsupp.single_eq_of_ne (by simp : (none : Option (Fin n)) ≠ some i),
            Finsupp.single_eq_same, tsub_zero, Finset.card_insert_of_notMem hiA]
        | some k =>
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, omittedExp_some,
            Finsupp.single_eq_of_ne (by simp : (some k : Option (Fin n)) ≠ none), add_zero]
          by_cases hki : k = i
          · subst hki; simp [hiA]
          · simp [hki]
      · -- `B.card ≤ A.card` and `i ∈ B \ A`, so `A \ B` is nonempty; pick any `j ∈ A \ B` and use downward closure!
        have hne : (A \ B).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          have hsub : insert i A ⊆ B := Finset.insert_subset_iff.mpr ⟨hiB, hempty⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hiA] at hc
          omega
        rcases hne with ⟨j, hj⟩
        have hsub : insert i (A.erase j) ⊆ insert i A :=
          Finset.insert_subset_insert i (Finset.erase_subset j A)
        exact hswap_j j hj (hdown hsub hadd)
    · exact hswap_j j hj hpos'

/-! ## Theorem 1 (`thm:main`) and Corollary 1.1 (`cor:larson`) -/

/-- **Theorem 1 (`thm:main`), multimatroid version:** For every multimatroid `M` on `n` nonempty
skew classes, every fixed `q ∈ [0, 1]`, and arbitrary nonnegative weights `w : Ω → ℝ`, the
degree-`n` weighted polynomial `G_{M, q, w}` is Lorentzian, and for `n ≥ 2` its undifferentiated
Hessian at every strictly positive point `v > 0` has **exactly one** positive eigenvalue. -/
theorem multimatroid_weighted_lorentzian (M : Multimatroid n Ω)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {w : Ω → ℝ} (hw : ∀ s : Ω, 0 ≤ w s) :
    IsLorentzian n (multimatroidPoly M q w) ∧
    (2 ≤ n → ∀ v : Option (Fin n) → ℝ, (∀ a, 0 < v a) →
      ExactlyOnePosEig (hessianAt (multimatroidPoly M q w) v)) := by
  -- Approximating sequences `qseq m ∈ (0, 1]` and `wseq m > 0`.
  let qseq : ℕ → ℝ := fun m => if q = 0 then ((m : ℝ) + 1)⁻¹ else q
  let wseq : ℕ → Ω → ℝ := fun m s => w s + ((m : ℝ) + 1)⁻¹
  have hqseq_pos : ∀ m, 0 < qseq m := fun m => by
    dsimp only [qseq]
    split_ifs with hq
    · positivity
    · exact lt_of_le_of_ne hq0 (Ne.symm hq)
  have hqseq_le : ∀ m, qseq m ≤ 1 := fun m => by
    dsimp only [qseq]
    split_ifs
    · exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    · exact hq1
  have hwseq_pos : ∀ m s, 0 < wseq m s := fun m s => by
    have h1 : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    linarith [hw s]
  have hinv_lim : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hq_lim : Filter.Tendsto qseq Filter.atTop (nhds q) := by
    dsimp only [qseq]
    split_ifs with hq
    · rwa [hq]
    · exact tendsto_const_nhds
  have hw_lim : ∀ s : Ω, Filter.Tendsto (fun m => wseq m s) Filter.atTop (nhds (w s)) := fun s => by
    simpa [wseq] using tendsto_const_nhds.add hinv_lim
  have hcoeff_lim : ∀ A : Finset (Fin n),
      Filter.Tendsto (fun m => multimatroidCoeff M (qseq m) (wseq m) A)
        Filter.atTop (nhds (multimatroidCoeff M q w A)) := by
    intro A
    unfold multimatroidCoeff
    refine tendsto_finset_sum_real _ _ _ fun S _ => ?_
    exact (hq_lim.pow (M.nu S)).mul (tendsto_finset_prod_real S _ _ fun s _ => hw_lim s)
  have hpoly_lim : ∀ α : Option (Fin n) →₀ ℕ,
      Filter.Tendsto (fun m => (multimatroidPoly M (qseq m) (wseq m)).coeff α)
        Filter.atTop (nhds ((multimatroidPoly M q w).coeff α)) := by
    intro α
    by_cases h : α.degree = n ∧ ∀ i : Fin n, α (some i) ≤ 1
    · rw [omittedExp_surj_of_squarefree h.1 h.2]
      simp_rw [multimatroidPoly, omittedPoly_coeff_omittedExp]
      exact hcoeff_lim _
    · simp_rw [multimatroidPoly, omittedPoly_coeff_eq_zero_of_not_squarefree _ h]
      exact tendsto_const_nhds
  have hpos_lor : ∀ m, SquarefreeSupport n (multimatroidPoly M (qseq m) (wseq m)) ∧
      IsLorentzian n (multimatroidPoly M (qseq m) (wseq m)) :=
    fun m => multimatroidPoly_pos_lorentzian M (hqseq_pos m) (hqseq_le m) (hwseq_pos m)
  constructor
  · -- Part 1: `IsLorentzian n (multimatroidPoly M q w)`.
    refine ⟨omittedPoly_isHomogeneous _, omittedPoly_coeff_nonneg (fun A =>
        Finset.sum_nonneg fun S _ =>
          mul_nonneg (pow_nonneg hq0 _) (Finset.prod_nonneg fun s _ => hw s)),
      multimatroidPoly_mconvex M hq0 hw, ?_⟩
    intro hn2 γ hγ
    refine atMostOnePosEig_of_tendsto (fun m => (hpos_lor m).2.2.2.2 hn2 γ hγ) ?_
    intro a b
    simp only [quadHessian_apply, coeff_pderivMulti]
    split_ifs
    · exact ((hpoly_lim _).mul_const _).const_mul 2
    · exact (hpoly_lim _).mul_const _
  · -- Part 2: For `n ≥ 2` and `v > 0`, `ExactlyOnePosEig (hessianAt (multimatroidPoly M q w) v)`.
    intro hn2 v hv
    have hatMost : AtMostOnePosEig (hessianAt (multimatroidPoly M q w) v) := by
      refine atMostOnePosEig_of_tendsto
        (Hseq := fun m => hessianAt (multimatroidPoly M (qseq m) (wseq m)) v) (fun m => ?_) ?_
      · rcases hessianAt_exactlyOnePosEig_of_squarefree hn2 (hpos_lor m).1 (hpos_lor m).2 hv with ⟨hH, hc⟩
        exact ⟨hH, hc.le⟩
      · intro a b
        -- `hessianAt P v a b = eval v (pderiv a (pderiv b P))` is a finite linear combination of `c A`!
        have heval_eq : ∀ c : Finset (Fin n) → ℝ,
            hessianAt (omittedPoly c) v a b =
              ∑ A : Finset (Fin n), c A *
                MvPolynomial.eval v (MvPolynomial.pderiv a (MvPolynomial.pderiv b
                  (X none ^ A.card * ∏ i ∈ Finset.univ \ A, X (some i)))) := by
          intro c
          simp only [hessianAt, Matrix.of_apply, omittedPoly, map_sum, MvPolynomial.pderiv_C_mul,
            map_mul, MvPolynomial.eval_C]
        simp_rw [multimatroidPoly, heval_eq]
        refine tendsto_finset_sum_real Finset.univ _ _ fun A _ => ?_
        exact (hcoeff_lim A).mul_const _
    -- Check `vᵀ (hessianAt G v) v = n (n - 1) G(v) > 0` (since the `A = ∅` term is `∏ v(some i) > 0`)!
    have hGv_pos : 0 < MvPolynomial.eval v (multimatroidPoly M q w) := by
      rw [multimatroidPoly, omittedPoly, map_sum]
      refine Finset.sum_pos' (fun A _ => ?_) ⟨∅, Finset.mem_univ ∅, ?_⟩
      · rw [map_mul, MvPolynomial.eval_C, map_mul, map_pow, MvPolynomial.eval_X, map_prod]
        refine mul_nonneg (Finset.sum_nonneg fun S _ =>
            mul_nonneg (pow_nonneg hq0 _) (Finset.prod_nonneg fun s _ => hw s))
          (mul_nonneg (pow_nonneg (hv none).le _)
            (Finset.prod_nonneg fun i _ => by rw [MvPolynomial.eval_X]; exact (hv (some i)).le))
      · rw [map_mul, MvPolynomial.eval_C, multimatroidCoeff_empty, one_mul, Finset.card_empty,
          pow_zero, one_mul, Finset.sdiff_empty, map_prod]
        exact Finset.prod_pos fun i _ => by rw [MvPolynomial.eval_X]; exact hv (some i)
    have hq_pos : 0 < dotProduct v ((hessianAt (multimatroidPoly M q w) v).mulVec v) := by
      rw [multimatroidPoly, quadForm_hessianAt_self (omittedPoly_isHomogeneous _) hn2 v]
      have h1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h2 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      exact mul_pos (mul_pos h1 h2) hGv_pos
    exact exactlyOnePosEig_of_atMostOne_of_pos hatMost hq_pos

/-- **Corollary 1.1 (`cor:larson`), weighted multimatroid version:**
`k (n - k) a_k(q, λ)² ≥ (k + 1) (n - k + 1) a_{k - 1}(q, λ) a_{k + 1}(q, λ)` for every
multimatroid, every `q ∈ [0, 1]`, every `λ ≥ 0`, and every `1 ≤ k ≤ n - 1`. -/
theorem multimatroid_weighted_ulc (M : Multimatroid n Ω)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {w : Ω → ℝ} (hw : ∀ s : Ω, 0 ≤ w s)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (k : ℝ) * ((n - k : ℕ) : ℝ) * (multimatroidAK M q w k) ^ 2 ≥
      ((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) *
        multimatroidAK M q w (k - 1) * multimatroidAK M q w (k + 1) := by
  let qseq : ℕ → ℝ := fun m => if q = 0 then ((m : ℝ) + 1)⁻¹ else q
  let wseq : ℕ → Ω → ℝ := fun m s => w s + ((m : ℝ) + 1)⁻¹
  have hqseq_pos : ∀ m, 0 < qseq m := fun m => by
    dsimp only [qseq]
    split_ifs with hq
    · positivity
    · exact lt_of_le_of_ne hq0 (Ne.symm hq)
  have hqseq_le : ∀ m, qseq m ≤ 1 := fun m => by
    dsimp only [qseq]
    split_ifs
    · exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    · exact hq1
  have hwseq_pos : ∀ m s, 0 < wseq m s := fun m s => by
    have h1 : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    linarith [hw s]
  have hinv_lim : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hq_lim : Filter.Tendsto qseq Filter.atTop (nhds q) := by
    dsimp only [qseq]
    split_ifs with hq
    · rwa [hq]
    · exact tendsto_const_nhds
  have hw_lim : ∀ s : Ω, Filter.Tendsto (fun m => wseq m s) Filter.atTop (nhds (w s)) := fun s => by
    simpa [wseq] using tendsto_const_nhds.add hinv_lim
  have hAK_lim : ∀ j : ℕ,
      Filter.Tendsto (fun m => multimatroidAK M (qseq m) (wseq m) j)
        Filter.atTop (nhds (multimatroidAK M q w j)) := by
    intro j
    unfold multimatroidAK multimatroidCoeff
    refine tendsto_finset_sum_real _ _ _ fun A _ => ?_
    refine tendsto_finset_sum_real _ _ _ fun S _ => ?_
    exact (hq_lim.pow (M.nu S)).mul (tendsto_finset_prod_real S _ _ fun s _ => hw_lim s)
  have hseq_ineq : ∀ m : ℕ,
      ((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) *
        multimatroidAK M (qseq m) (wseq m) (k - 1) * multimatroidAK M (qseq m) (wseq m) (k + 1) ≤
      (k : ℝ) * ((n - k : ℕ) : ℝ) * (multimatroidAK M (qseq m) (wseq m) k) ^ 2 := by
    intro m
    have hpl := multimatroidPoly_pos_lorentzian M (hqseq_pos m) (hqseq_le m) (hwseq_pos m)
    exact ulc_of_squarefree_lorentzian (multimatroidCoeff M (qseq m) (wseq m)) rfl hpl.1 hpl.2 hk1 hkn
  have hLHS_lim : Filter.Tendsto
      (fun m => ((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) *
        multimatroidAK M (qseq m) (wseq m) (k - 1) * multimatroidAK M (qseq m) (wseq m) (k + 1))
      Filter.atTop
      (nhds (((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) *
        multimatroidAK M q w (k - 1) * multimatroidAK M q w (k + 1))) :=
    (((hAK_lim (k - 1)).const_mul _).mul (hAK_lim (k + 1)))
  have hRHS_lim : Filter.Tendsto
      (fun m => (k : ℝ) * ((n - k : ℕ) : ℝ) * (multimatroidAK M (qseq m) (wseq m) k) ^ 2)
      Filter.atTop
      (nhds ((k : ℝ) * ((n - k : ℕ) : ℝ) * (multimatroidAK M q w k) ^ 2)) :=
    ((hAK_lim k).pow 2).const_mul _
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Filter.Eventually.of_forall hseq_ineq)

lemma multimatroidAK_zero_one (M : Multimatroid n Ω) (k : ℕ) :
    multimatroidAK M 0 (fun _ => 1) k = (M.indepCount k : ℝ) := by
  unfold multimatroidAK multimatroidCoeff Multimatroid.indepCount
  have hinner : ∀ A : Finset (Fin n),
      (∑ S ∈ M.subtransversals.filter (fun S => S.image M.classOf = A),
        (0 : ℝ) ^ M.nu S * ∏ _s ∈ S, (1 : ℝ)) =
      ((M.subtransversals.filter (fun S => S.image M.classOf = A ∧ M.IsIndep S)).card : ℝ) := by
    intro A
    simp only [Finset.prod_const_one, mul_one]
    have hterm : ∀ S ∈ M.subtransversals.filter (fun S => S.image M.classOf = A),
        (0 : ℝ) ^ M.nu S = if M.IsIndep S then (1 : ℝ) else 0 := by
      intro S hS
      have hSsub : IsSubtransversal M.classOf S :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
      by_cases hnu : M.nu S = 0
      · have hind : M.IsIndep S := ⟨hSsub, hnu⟩
        rw [hnu, pow_zero, ite_eq_left_iff.mpr (fun h => absurd hind h)]
      · have hnind : ¬ M.IsIndep S := fun h => hnu h.2
        rw [zero_pow hnu, ite_eq_right_iff.mpr (fun h => absurd h hnind)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext S; simp [and_assoc]
  simp_rw [hinner]
  rw [← Nat.cast_sum]
  congr 1
  rw [← Finset.card_biUnion]
  · congr 1
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨A, hAcard, hSsub, rfl, hSind⟩
      have hScard : (S.image M.classOf).card = S.card :=
        Finset.card_image_of_injOn (fun x hx y hy hxy =>
          (Finset.mem_filter.mp hSsub).2 x hx y hy hxy)
      exact ⟨hSsub, by omega, hSind⟩
    · rintro ⟨hSsub, hScard, hSind⟩
      have hScard' : (S.image M.classOf).card = S.card :=
        Finset.card_image_of_injOn (fun x hx y hy hxy =>
          (Finset.mem_filter.mp hSsub).2 x hx y hy hxy)
      exact ⟨S.image M.classOf, by omega, hSsub, rfl, hSind⟩
  · intro A₁ _ A₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)

/-- **All three parts of Larson's Conjecture 1.5 for arbitrary multimatroids!** -/
theorem larson_conjecture_multimatroid (M : Multimatroid n Ω)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    let a : ℕ → ℝ := fun j => (M.indepCount j : ℝ)
    (a k) ^ 2 ≥ ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) * a (k + 1) * a (k - 1) ∧
    (a k) ^ 2 ≥ ((2 * n - k + 1 : ℕ) : ℝ) / ((2 * n - k : ℕ) : ℝ) *
      (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1) ∧
    (a k) ^ 2 ≥ ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) *
      (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1) := by
  intro a
  have hulc := multimatroid_weighted_ulc M (le_refl 0) (by norm_num) (w := fun _ => (1 : ℝ)) (fun _ => by norm_num) hk1 hkn
  simp_rw [multimatroidAK_zero_one] at hulc
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have h2nk_pos : (0 : ℝ) < ((2 * n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n - k)
  have ha_nn : ∀ j, 0 ≤ a j := fun j => Nat.cast_nonneg _
  have hpart3 : (a k) ^ 2 ≥ ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) *
      (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1) := by
    have hprod_pos : 0 < (k : ℝ) * ((n - k : ℕ) : ℝ) := mul_pos hk_pos hnk_pos
    have hmul : (((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) *
        (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1)) *
        ((k : ℝ) * ((n - k : ℕ) : ℝ)) ≤
        (a k) ^ 2 * ((k : ℝ) * ((n - k : ℕ) : ℝ)) := by
      have hLHS : (((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) *
          (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1)) *
          ((k : ℝ) * ((n - k : ℕ) : ℝ)) =
          ((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) * a (k - 1) * a (k + 1) := by
        field_simp [hk_pos.ne', hnk_pos.ne']
      rw [hLHS]
      linarith [hulc]
    exact le_of_mul_le_mul_right hmul hprod_pos
  have hpart1 : (a k) ^ 2 ≥ ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) * a (k + 1) * a (k - 1) := by
    have hk_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
      rw [one_le_div hk_pos]; push_cast; linarith
    have hnn : 0 ≤ ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) * a (k + 1) * a (k - 1) :=
      mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hnk_pos.le) (ha_nn _)) (ha_nn _)
    calc ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) * a (k + 1) * a (k - 1)
        = (((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) * a (k + 1) * a (k - 1)) * 1 := by ring
      _ ≤ (((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) * a (k + 1) * a (k - 1)) *
            (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := mul_le_mul_of_nonneg_left hk_ge1 hnn
      _ = ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) *
            (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1) := by ring
      _ ≤ (a k) ^ 2 := hpart3
  have hpart2 : (a k) ^ 2 ≥ ((2 * n - k + 1 : ℕ) : ℝ) / ((2 * n - k : ℕ) : ℝ) *
      (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1) := by
    have hfrac : ((2 * n - k + 1 : ℕ) : ℝ) / ((2 * n - k : ℕ) : ℝ) ≤
        ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ h2nk_pos hnk_pos]
      have hnat : (2 * n - k + 1) * (n - k) ≤ (n - k + 1) * (2 * n - k) := by
        have h1 : 2 * n - k = (n - k) + n := by omega
        rw [h1]; nlinarith
      exact_mod_cast hnat
    have hnn : 0 ≤ (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1) :=
      mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hk_pos.le) (ha_nn _)) (ha_nn _)
    calc ((2 * n - k + 1 : ℕ) : ℝ) / ((2 * n - k : ℕ) : ℝ) *
            (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1)
        = ((2 * n - k + 1 : ℕ) : ℝ) / ((2 * n - k : ℕ) : ℝ) *
            ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1)) := by ring
      _ ≤ ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) *
            ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1)) :=
          mul_le_mul_of_nonneg_right hfrac hnn
      _ = ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) *
            (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1) := by ring
      _ ≤ (a k) ^ 2 := hpart3
  exact ⟨hpart1, hpart2, hpart3⟩

end MultimatroidMain

/-! ## Delta-Matroid Specialization of Theorem 1 and Corollary 1.1 -/

section DeltaMatroidMain

variable {n : ℕ}

/-- The weighted `q`-polynomial `G_{D, q, λ}(z, x)` of a delta-matroid `D` (equation (1.6)). -/
noncomputable def deltaMatroidPoly (D : DeltaMatroid n) (q : ℝ) (w : SignedElem n → ℝ) :
    MvPolynomial (Option (Fin n)) ℝ :=
  multimatroidPoly D.toMultimatroid q w

/-- Weighted `k`-th coefficient `a_k(q, λ)` for a delta-matroid. -/
noncomputable def deltaMatroidAK (D : DeltaMatroid n) (q : ℝ) (w : SignedElem n → ℝ) (k : ℕ) : ℝ :=
  multimatroidAK D.toMultimatroid q w k

/-- **Theorem 1 (`thm:main`), delta-matroid version:** For every delta-matroid `D`, every
`q ∈ [0, 1]`, and arbitrary nonnegative weights `w ≥ 0`, `G_{D, q, w}` is Lorentzian, and for
`n ≥ 2` its Hessian at every strictly positive point has **exactly one** positive eigenvalue. -/
theorem deltaMatroid_weighted_lorentzian (D : DeltaMatroid n)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {w : SignedElem n → ℝ} (hw : ∀ s, 0 ≤ w s) :
    IsLorentzian n (deltaMatroidPoly D q w) ∧
    (2 ≤ n → ∀ v : Option (Fin n) → ℝ, (∀ a, 0 < v a) →
      ExactlyOnePosEig (hessianAt (deltaMatroidPoly D q w) v)) :=
  multimatroid_weighted_lorentzian D.toMultimatroid hq0 hq1 hw

/-- Explicit specialization `G_{D, 0, 1}(z, x) = ∑_{A ⊆ E} b_A z^{|A|} x^{E \ A}`. -/
theorem deltaMatroidPoly_zero_one (D : DeltaMatroid n) :
    deltaMatroidPoly D 0 (fun _ => 1) = omittedPoly (fun A => (D.traceCount A : ℝ)) := by
  unfold deltaMatroidPoly multimatroidPoly
  congr 1
  ext A
  unfold multimatroidCoeff
  rw [D.toMultimatroid_subtransversals]
  simp only [Finset.prod_const_one, mul_one]
  have hterm : ∀ S ∈ (admissibleSets n).filter (fun S => S.image D.toMultimatroid.classOf = A),
      (0 : ℝ) ^ D.toMultimatroid.nu S = if D.IsIndep S then (1 : ℝ) else 0 := by
    intro S hS
    have hSadm : IsAdmissible S := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
    by_cases hnu : D.nu S = 0
    · have hind : D.IsIndep S := ⟨hSadm, hnu⟩
      change (0 : ℝ) ^ D.nu S = _
      rw [hnu, pow_zero, ite_eq_left_iff.mpr (fun h => absurd hind h)]
    · have hnind : ¬ D.IsIndep S := fun h => hnu h.2
      change (0 : ℝ) ^ D.nu S = _
      rw [zero_pow hnu, ite_eq_right_iff.mpr (fun h => absurd h hnind)]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hset : ((admissibleSets n).filter (fun S => S.image D.toMultimatroid.classOf = A)).filter
      D.IsIndep = (admissibleSets n).filter (fun S => pi S = A ∧ D.IsIndep S) := by
    ext S
    simp only [Finset.mem_filter]
    change (S ∈ admissibleSets n ∧ pi S = A) ∧ D.IsIndep S ↔ S ∈ admissibleSets n ∧ pi S = A ∧ D.IsIndep S
    tauto
  rw [hset, D.card_indep_with_pi_eq_traceCount A]

/-- Explicit bivariate specialization `G_{D, 0, 1}(z, u, ..., u) = ∑_{k = 0}^n a_k z^k u^{n - k}`. -/
theorem deltaMatroidPoly_eval_bivariate (D : DeltaMatroid n) (z u : ℝ) :
    MvPolynomial.eval (fun a : Option (Fin n) => match a with | none => z | Option.some _ => u)
      (deltaMatroidPoly D 0 (fun _ => 1)) =
    ∑ k ∈ Finset.range (n + 1), (D.indepCount k : ℝ) * z ^ k * u ^ (n - k) := by
  rw [deltaMatroidPoly_zero_one, omittedPoly, map_sum]
  have hterm : ∀ A : Finset (Fin n),
      MvPolynomial.eval (fun a : Option (Fin n) => match a with | none => z | Option.some _ => u)
        (C (D.traceCount A : ℝ) * (X none ^ A.card * ∏ i ∈ Finset.univ \ A, X (some i))) =
      (D.traceCount A : ℝ) * z ^ A.card * u ^ (n - A.card) := by
    intro A
    simp only [map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, map_prod,
      Finset.prod_const]
    have hcard : (Finset.univ \ A).card = n - A.card := by
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      simp only [Finset.card_univ, Fintype.card_fin] at hc; omega
    rw [hcard]; ring
  simp_rw [hterm]
  -- Partition `Finset.univ` of `Finset (Fin n)` by cardinality `k ∈ range (n + 1)`.
  have hpart : (Finset.univ : Finset (Finset (Fin n))) =
      (Finset.range (n + 1)).biUnion (fun k => Finset.univ.filter (fun A : Finset (Fin n) => A.card = k)) := by
    ext A
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, true_and, true_iff]
    refine ⟨A.card, ?_, rfl⟩
    have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
    omega
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [D.indepCount_eq_sum_traceCount k, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [(Finset.mem_filter.mp hA).2]
  · intro k₁ _ k₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro A h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- **Corollary 1.1 (`cor:larson`), weighted delta-matroid version:** -/
theorem deltaMatroid_weighted_ulc (D : DeltaMatroid n)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {w : SignedElem n → ℝ} (hw : ∀ s, 0 ≤ w s)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (k : ℝ) * ((n - k : ℕ) : ℝ) * (deltaMatroidAK D q w k) ^ 2 ≥
      ((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) *
        deltaMatroidAK D q w (k - 1) * deltaMatroidAK D q w (k + 1) :=
  multimatroid_weighted_ulc D.toMultimatroid hq0 hq1 hw hk1 hkn

/-- **Unconditional resolution of all three parts (1.3), (1.4), (1.5) of Larson's Conjecture 1.5
for EVERY delta-matroid `D`!** -/
theorem larson_conjecture_all_three (D : DeltaMatroid n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    let a : ℕ → ℝ := fun j => (D.indepCount j : ℝ)
    (a k) ^ 2 ≥ ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) * a (k + 1) * a (k - 1) ∧
    (a k) ^ 2 ≥ ((2 * n - k + 1 : ℕ) : ℝ) / ((2 * n - k : ℕ) : ℝ) *
      (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1) ∧
    (a k) ^ 2 ≥ ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) *
      (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1) := by
  simpa [D.toMultimatroid_indepCount] using larson_conjecture_multimatroid D.toMultimatroid hk1 hkn

/-- Cleared-denominator natural-number form of the strongest Mason-type ULC inequality (1.5)
for every delta-matroid `D`. -/
theorem larson_conjecture_nat (D : DeltaMatroid n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (k + 1) * (n - k + 1) * D.indepCount (k - 1) * D.indepCount (k + 1) ≤
      k * (n - k) * (D.indepCount k) ^ 2 := by
  have h := multimatroid_weighted_ulc D.toMultimatroid (le_refl 0) (by norm_num)
    (w := fun _ => (1 : ℝ)) (fun _ => by norm_num) hk1 hkn
  simp_rw [multimatroidAK_zero_one, D.toMultimatroid_indepCount] at h
  exact_mod_cast h

/-- **Equality case 1 of Corollary 1.1:** When `|F| = 1`, `a_k = C(n, k)` and equality holds in (1.5). -/
theorem larson_equality_singleton (D : DeltaMatroid n) (h1 : D.feasible.card = 1) :
    (∀ k, D.indepCount k = Nat.choose n k) ∧
    ∀ k, 1 ≤ k → k ≤ n - 1 →
      k * (n - k) * (D.indepCount k) ^ 2 =
        (k + 1) * (n - k + 1) * D.indepCount (k - 1) * D.indepCount (k + 1) := by
  rcases Finset.card_eq_one.mp h1 with ⟨X₀, hF⟩
  have hak : ∀ k, D.indepCount k = Nat.choose n k := by
    intro k
    rw [D.indepCount_eq_sum_traceCount]
    have hb : ∀ A : Finset (Fin n), D.traceCount A = 1 := by
      intro A; simp [DeltaMatroid.traceCount, hF]
    simp_rw [hb, Finset.sum_const, smul_eq_mul, mul_one]
    have hpow : Finset.univ.filter (fun A : Finset (Fin n) => A.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
      ext A; simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  refine ⟨hak, fun k hk1 hkn => ?_⟩
  simp_rw [hak]
  -- Standard binomial identity: `k * C(n, k) = (n - k + 1) * C(n, k - 1)` and `(k + 1) * C(n, k + 1) = (n - k) * C(n, k)`.
  have h1 : Nat.choose n k * k = Nat.choose n (k - 1) * (n - k + 1) := by
    have h := Nat.choose_succ_right_eq n (k - 1)
    have hk' : k - 1 + 1 = k := by omega
    have hnk' : n - (k - 1) = n - k + 1 := by omega
    rw [hk', hnk'] at h
    exact h
  have h2 : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) :=
    Nat.choose_succ_right_eq n k
  calc k * (n - k) * Nat.choose n k ^ 2
      = (Nat.choose n k * k) * (Nat.choose n k * (n - k)) := by ring
    _ = (Nat.choose n (k - 1) * (n - k + 1)) * (Nat.choose n (k + 1) * (k + 1)) := by rw [h1, h2]
    _ = (k + 1) * (n - k + 1) * Nat.choose n (k - 1) * Nat.choose n (k + 1) := by ring

/-- **Equality case 2 of Corollary 1.1:** When `F = 2^E`, `a_k = 2^k C(n, k)` and equality holds in (1.5). -/
theorem larson_equality_full_cube (D : DeltaMatroid n) (hfull : D.feasible = Finset.univ) :
    (∀ k, D.indepCount k = 2 ^ k * Nat.choose n k) ∧
    ∀ k, 1 ≤ k → k ≤ n - 1 →
      k * (n - k) * (D.indepCount k) ^ 2 =
        (k + 1) * (n - k + 1) * D.indepCount (k - 1) * D.indepCount (k + 1) := by
  have hak : ∀ k, D.indepCount k = 2 ^ k * Nat.choose n k := by
    intro k
    rw [D.indepCount_eq_sum_traceCount]
    have hb : ∀ A : Finset (Fin n), D.traceCount A = 2 ^ A.card := by
      intro A
      unfold DeltaMatroid.traceCount
      rw [hfull]
      have himg : (Finset.univ : Finset (Finset (Fin n))).image (fun X => X ∩ A) = A.powerset := by
        ext Y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_powerset]
        constructor
        · rintro ⟨X, rfl⟩; exact Finset.inter_subset_right
        · intro hYA; exact ⟨Y, Finset.inter_eq_left.mpr hYA⟩
      rw [himg, Finset.card_powerset]
    have hterm : ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = k),
        D.traceCount A = 2 ^ k := by
      intro A hA; rw [hb A, (Finset.mem_filter.mp hA).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    have hpow : Finset.univ.filter (fun A : Finset (Fin n) => A.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
      ext A; simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  refine ⟨hak, fun k hk1 hkn => ?_⟩
  simp_rw [hak]
  have h1 : Nat.choose n k * k = Nat.choose n (k - 1) * (n - k + 1) := by
    have h := Nat.choose_succ_right_eq n (k - 1)
    have hk' : k - 1 + 1 = k := by omega
    have hnk' : n - (k - 1) = n - k + 1 := by omega
    rw [hk', hnk'] at h
    exact h
  have h2 : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) :=
    Nat.choose_succ_right_eq n k
  have hpow : 2 ^ (k - 1) * 2 ^ (k + 1) = (2 ^ k) ^ 2 := by
    rw [← pow_add, ← pow_mul]
    congr 1; omega
  calc k * (n - k) * (2 ^ k * Nat.choose n k) ^ 2
      = (2 ^ k) ^ 2 * ((Nat.choose n k * k) * (Nat.choose n k * (n - k))) := by ring
    _ = (2 ^ (k - 1) * 2 ^ (k + 1)) *
          ((Nat.choose n (k - 1) * (n - k + 1)) * (Nat.choose n (k + 1) * (k + 1))) := by
        rw [hpow, h1, h2]
    _ = (k + 1) * (n - k + 1) * (2 ^ (k - 1) * Nat.choose n (k - 1)) *
          (2 ^ (k + 1) * Nat.choose n (k + 1)) := by ring

end DeltaMatroidMain

end DeltaMatroidULC

end
