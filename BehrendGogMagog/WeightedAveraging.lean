module

public import BehrendGogMagog.AlgebraicResidue
public import BehrendGogMagog.Theorem12

@[expose] public section

namespace BehrendGogMagog

open MvPolynomial

/-!
# Weighted Signed-Permutation Averaging (Zeilberger Acts III-IV and Proposition 3.2)

This module proves:
1. Univariate simple-pole partial fractions over any field (`poly_simple_pole_pf`), and lifting
   partial-fraction identities in variable `R` into `RatField (m + 1)` (`isolateVarPoly`,
   `evalPolyAtR`, `evalRatFuncAtR`).
2. `W(B_k)`-transported coordinate-flip invariance (`FlipInvUnderWB`) and the general group-averaging
   reduction (`iterRes_wbAction_eq_of_flipInvUnderWB`).
3. Degree bounds and inverse-pair evaluation identities for `polyDelta` and `polyOmega` at any
   distinct coordinates `R ≠ I` (`degreeOf_polyPhi_le`, `polyDelta_eval_at_inv`, `polyOmega_eval_at_inv`).
4. **Zeilberger Act III (`prop_3_2_magog_averaging`)**: Weighted `W(B_k)` residue invariance for the
   zero-cutoff Magog integrand (row 1 of Table 1 in `paper.tex`).
5. **Zeilberger Act IV (`gog_flipInvUnderWB_gen`, `prop_3_2_gog_averaging`,
   `gog_boundary_iterRes_zero`)**: Weighted `W(B_k)` residue invariance for the general-exponent and
   zero-cutoff Gog integrands (rows 2 to 5 of Table 1 in `paper.tex`), plus the Gog top-boundary
   vanishing identity used in `GogConstantTerm`.
-/

/-! ## Part 1: Generic Simple-Pole Partial Fractions and Variable-`R` Isolation -/

/-- Monotone embedding enumerating all indices in `Fin (m + 2)` distinct from two fixed indices `R ≠ I`. -/
def embedAvoidTwo {m : ℕ} (R I : Fin (m + 2)) (hRI : R ≠ I) : Fin m ↪ Fin (m + 2) :=
  let S : Finset (Fin (m + 2)) := (Finset.univ.erase R).erase I
  have hcard : S.card = m := by
    have hI : I ∈ Finset.univ.erase R := Finset.mem_erase.mpr ⟨hRI.symm, Finset.mem_univ I⟩
    rw [Finset.card_erase_of_mem hI, Finset.card_erase_of_mem (Finset.mem_univ R), Finset.card_fin]
    omega
  (S.orderEmbOfFin hcard).toEmbedding

lemma embedAvoidTwo_strictMono {m : ℕ} (R I : Fin (m + 2)) (hRI : R ≠ I) :
    StrictMono (embedAvoidTwo R I hRI) :=
  (Finset.orderEmbOfFin _ _).strictMono

lemma embedAvoidTwo_ne {m : ℕ} (R I : Fin (m + 2)) (hRI : R ≠ I) (j : Fin m) :
    embedAvoidTwo R I hRI j ≠ R ∧ embedAvoidTwo R I hRI j ≠ I := by
  have hmem := Finset.orderEmbOfFin_mem ((Finset.univ.erase R).erase I)
    (by
      have hI : I ∈ Finset.univ.erase R := Finset.mem_erase.mpr ⟨hRI.symm, Finset.mem_univ I⟩
      rw [Finset.card_erase_of_mem hI, Finset.card_erase_of_mem (Finset.mem_univ R), Finset.card_fin]
      omega) j
  have h1 := Finset.mem_erase.mp hmem
  have h2 := Finset.mem_erase.mp h1.2
  exact ⟨h2.1, h1.1⟩

lemma embedAvoidTwo_surj {m : ℕ} (R I : Fin (m + 2)) (hRI : R ≠ I)
    (x : Fin (m + 2)) (hxR : x ≠ R) (hxI : x ≠ I) :
    ∃ j : Fin m, embedAvoidTwo R I hRI j = x := by
  have hmem : x ∈ (Finset.univ.erase R).erase I :=
    Finset.mem_erase.mpr ⟨hxI, Finset.mem_erase.mpr ⟨hxR, Finset.mem_univ x⟩⟩
  have hcard : ((Finset.univ.erase R).erase I).card = m := by
    have hI : I ∈ Finset.univ.erase R := Finset.mem_erase.mpr ⟨hRI.symm, Finset.mem_univ I⟩
    rw [Finset.card_erase_of_mem hI, Finset.card_erase_of_mem (Finset.mem_univ R), Finset.card_fin]
    omega
  have hrange := Finset.range_orderEmbOfFin ((Finset.univ.erase R).erase I) hcard
  have hx_range : x ∈ Set.range (((Finset.univ.erase R).erase I).orderEmbOfFin hcard) := by
    rw [hrange]; exact hmem
  rcases hx_range with ⟨j, hj⟩
  exact ⟨j, hj⟩

/-- **Generic Univariate Simple-Pole Partial Fractions**: over any field `F`, given pairwise distinct
nonzero elements `c : ι → F` and a polynomial `P : F[X]`, there exists a quotient polynomial `P_poly`
with `P_poly.natDegree ≤ P.natDegree - Fintype.card ι` (and `P_poly = 0` if `P.natDegree < card ι`)
such that in `RatFunc F`:
`P / ∏ i, (1 - c_i X) = P_poly + ∑ i, (P(c_i⁻¹) / ∏_{j ≠ i} (1 - c_j c_i⁻¹)) / (1 - c_i X)`. -/
theorem poly_simple_pole_pf {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → F) (hc_nz : ∀ i, c i ≠ 0) (hc_inj : Function.Injective c) (P : Polynomial F) :
    ∃ P_poly : Polynomial F,
      (P_poly.natDegree ≤ P.natDegree - Fintype.card ι) ∧
      (P.natDegree < Fintype.card ι → P_poly = 0) ∧
      algebraMap (Polynomial F) (RatFunc F) P /
          (∏ i : ι, (1 - RatFunc.C (c i) * RatFunc.X)) =
        algebraMap (Polynomial F) (RatFunc F) P_poly +
        ∑ i : ι,
          RatFunc.C (P.eval (c i)⁻¹ /
            ∏ j ∈ Finset.univ.erase i, (1 - c j * (c i)⁻¹)) /
            (1 - RatFunc.C (c i) * RatFunc.X) := by
  let lin (i : ι) : Polynomial F := 1 - Polynomial.C (c i) * Polynomial.X
  have hlin_deg : ∀ i : ι, (lin i).natDegree = 1 := fun i => by
    apply le_antisymm
    · exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp)
        (le_trans Polynomial.natDegree_mul_le (by simp)))
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right one_ne_zero, zero_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, neg_ne_zero]
      exact hc_nz i
  have hlin_nz : ∀ i : ι, lin i ≠ 0 := fun i h0 => by
    have := congrArg Polynomial.natDegree h0
    rw [hlin_deg i, Polynomial.natDegree_zero] at this
    exact one_ne_zero this
  let Q : Polynomial F := ∏ i : ι, lin i
  have hQ_nz : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hlin_nz i
  have hQ_deg : Q.natDegree = Fintype.card ι := by
    rw [Polynomial.natDegree_prod _ _ (fun i _ => hlin_nz i)]
    simp [hlin_deg]
  let L (i : ι) : Polynomial F := ∏ j ∈ Finset.univ.erase i, lin j
  let coeff_i (i : ι) : F :=
    P.eval (c i)⁻¹ / ∏ j ∈ Finset.univ.erase i, (1 - c j * (c i)⁻¹)
  let R : Polynomial F := ∑ i : ι, Polynomial.C (coeff_i i) * L i
  have hden_nz : ∀ i : ι, (∏ j ∈ Finset.univ.erase i, (1 - c j * (c i)⁻¹)) ≠ 0 := by
    intro i
    rw [Finset.prod_ne_zero_iff]
    intro j hj h0
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have h1 : c j * (c i)⁻¹ = 1 := by linear_combination -h0
    have h2 : c j = c i := by
      calc c j = c j * ((c i)⁻¹ * c i) := by rw [inv_mul_cancel₀ (hc_nz i), mul_one]
        _ = (c j * (c i)⁻¹) * c i := by ring
        _ = c i := by rw [h1, one_mul]
    exact hji (hc_inj h2)
  have hR_eval : ∀ i : ι, R.eval (c i)⁻¹ = P.eval (c i)⁻¹ := by
    intro i
    simp only [R, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single i]
    · have hLi : (L i).eval (c i)⁻¹ = ∏ j ∈ Finset.univ.erase i, (1 - c j * (c i)⁻¹) := by
        simp [L, lin, Polynomial.eval_prod]
      rw [hLi]
      exact div_mul_cancel₀ _ (hden_nz i)
    · intro k _ hki
      have hi_mem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩
      have hLk : (L k).eval (c i)⁻¹ = 0 := by
        simp only [L, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hi_mem (by simp [lin, mul_inv_cancel₀ (hc_nz i)])
      rw [hLk, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hlin_dvd : ∀ i : ι, lin i ∣ (P - R) := by
    intro i
    have hroot : (P - R).eval (c i)⁻¹ = 0 := by
      rw [Polynomial.eval_sub, hR_eval i, sub_self]
    rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨S, hS⟩
    refine ⟨-Polynomial.C (c i)⁻¹ * S, ?_⟩
    have h1 : lin i * (-Polynomial.C (c i)⁻¹) = Polynomial.X - Polynomial.C (c i)⁻¹ := by
      simp only [lin]
      calc (1 - Polynomial.C (c i) * Polynomial.X) * (-Polynomial.C (c i)⁻¹)
          = Polynomial.C (c i * (c i)⁻¹) * Polynomial.X - Polynomial.C (c i)⁻¹ := by
              rw [map_mul]; ring
        _ = Polynomial.X - Polynomial.C (c i)⁻¹ := by
              rw [mul_inv_cancel₀ (hc_nz i), map_one, one_mul]
    calc P - R = (Polynomial.X - Polynomial.C (c i)⁻¹) * S := hS
      _ = lin i * (-Polynomial.C (c i)⁻¹) * S := by rw [h1]
      _ = lin i * (-Polynomial.C (c i)⁻¹ * S) := by ring
  have hcop : ∀ i ∈ (Finset.univ : Finset ι), ∀ j ∈ (Finset.univ : Finset ι), i ≠ j →
      IsCoprime (lin i) (lin j) := by
    intro i _ j _ hij
    have hdiff : c j - c i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hc_inj h.symm))
    refine ⟨Polynomial.C (c j * (c j - c i)⁻¹), Polynomial.C (-c i * (c j - c i)⁻¹), ?_⟩
    have hinv : (c j - c i) * (c j - c i)⁻¹ = 1 := mul_inv_cancel₀ hdiff
    calc Polynomial.C (c j * (c j - c i)⁻¹) * (1 - Polynomial.C (c i) * Polynomial.X) +
          Polynomial.C (-c i * (c j - c i)⁻¹) * (1 - Polynomial.C (c j) * Polynomial.X)
        = Polynomial.C ((c j - c i) * (c j - c i)⁻¹) := by
            simp only [map_mul, map_sub, map_neg]; ring
      _ = 1 := by rw [hinv, map_one]
  have hQ_dvd : Q ∣ (P - R) :=
    Finset.prod_dvd_of_coprime hcop (fun i _ => hlin_dvd i)
  rcases hQ_dvd with ⟨P_poly, hP_poly⟩
  have hR_deg : ∀ i : ι, (Polynomial.C (coeff_i i) * L i).natDegree < Fintype.card ι := by
    intro i
    have hL_deg : (L i).natDegree = Fintype.card ι - 1 := by
      rw [Polynomial.natDegree_prod _ _ (fun j _ => hlin_nz j)]
      simp [hlin_deg, Finset.card_erase_of_mem (Finset.mem_univ i)]
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    calc (Polynomial.C (coeff_i i) * L i).natDegree
        ≤ (Polynomial.C (coeff_i i)).natDegree + (L i).natDegree := Polynomial.natDegree_mul_le
      _ = Fintype.card ι - 1 := by rw [Polynomial.natDegree_C, zero_add, hL_deg]
      _ < Fintype.card ι := by omega
  have hPR_deg : (P - R).natDegree ≤ max P.natDegree (Fintype.card ι - 1) := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_max_left _ _) ?_)
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i _ => ?_⟩
    dsimp only [Function.comp_apply]
    have := hR_deg i
    exact le_trans (by omega) (le_max_right _ _)
  refine ⟨P_poly, ?_, ?_, ?_⟩
  · by_cases h0 : P_poly = 0
    · simp [h0]
    · have hmul := Polynomial.natDegree_mul hQ_nz h0
      rw [← hP_poly, hQ_deg] at hmul
      by_cases hlt : P.natDegree < Fintype.card ι
      · exfalso
        have : max P.natDegree (Fintype.card ι - 1) < Fintype.card ι := max_lt hlt (by omega)
        omega
      · have : max P.natDegree (Fintype.card ι - 1) = P.natDegree := max_eq_left (by omega)
        omega
  · intro hlt
    by_contra h0
    have hmul := Polynomial.natDegree_mul hQ_nz h0
    rw [← hP_poly, hQ_deg] at hmul
    have : max P.natDegree (Fintype.card ι - 1) < Fintype.card ι := max_lt hlt (by omega)
    omega
  · have hP_eq : P = Q * P_poly + R := by linear_combination hP_poly
    have hmap_lin : ∀ i : ι,
        algebraMap (Polynomial F) (RatFunc F) (lin i) = 1 - RatFunc.C (c i) * RatFunc.X := fun i => by
      simp [lin, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    have hmap_Q : algebraMap (Polynomial F) (RatFunc F) Q =
        ∏ i : ι, (1 - RatFunc.C (c i) * RatFunc.X) := by
      simp [Q, map_prod, hmap_lin]
    have hQ_rf_nz : (∏ i : ι, (1 - RatFunc.C (c i) * RatFunc.X)) ≠ 0 := by
      rw [← hmap_Q]
      intro h0
      exact hQ_nz ((IsFractionRing.injective _ _) (by rw [h0, map_zero]))
    conv_lhs => rw [hP_eq]
    rw [map_add, map_mul, hmap_Q, add_div, mul_div_cancel_left₀ _ hQ_rf_nz]
    congr 1
    simp only [R, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hprod_split : (∏ j : ι, (1 - RatFunc.C (c j) * RatFunc.X)) =
        (1 - RatFunc.C (c i) * RatFunc.X) *
          ∏ j ∈ Finset.univ.erase i, (1 - RatFunc.C (c j) * RatFunc.X) :=
      (Finset.mul_prod_erase Finset.univ (fun j => 1 - RatFunc.C (c j) * RatFunc.X) (Finset.mem_univ i)).symm
    have hL_map : algebraMap (Polynomial F) (RatFunc F) (L i) =
        ∏ j ∈ Finset.univ.erase i, (1 - RatFunc.C (c j) * RatFunc.X) := by
      simp [L, map_prod, hmap_lin]
    have hL_nz : (∏ j ∈ Finset.univ.erase i, (1 - RatFunc.C (c j) * RatFunc.X)) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hprod_split; exact hQ_rf_nz hprod_split
    rw [map_mul, RatFunc.algebraMap_C, hL_map, hprod_split, mul_div_mul_right _ _ hL_nz]

/-- Isolate coordinate `R : Fin (m + 1)` as the univariate indeterminate `Polynomial.X` over `RatField m`. -/
noncomputable def isolateVarPoly {m : ℕ} (R : Fin (m + 1)) :
    MvPolynomial (Fin (m + 1)) ℚ →+* Polynomial (RatField m) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℚ (RatField m)))
    (fun j => if h : j = R then Polynomial.X else Polynomial.C (ratX (finRemove R j h)))

lemma isolateVarPoly_X_self {m : ℕ} (R : Fin (m + 1)) :
    isolateVarPoly R (X R) = Polynomial.X := by
  simp [isolateVarPoly]

lemma isolateVarPoly_X_succAbove {m : ℕ} (R : Fin (m + 1)) (j : Fin m) :
    isolateVarPoly R (X (R.succAbove j)) = Polynomial.C (ratX j) := by
  simp [isolateVarPoly, Fin.succAbove_ne R j, finRemove_succAbove]

lemma isolateVarPoly_natDegree_le {m : ℕ} (R : Fin (m + 1)) (p : MvPolynomial (Fin (m + 1)) ℚ) :
    (isolateVarPoly R p).natDegree ≤ MvPolynomial.degreeOf R p := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun s hs => ?_⟩
  have hm : isolateVarPoly R (monomial s (p.coeff s)) =
      Polynomial.C (algebraMap ℚ (RatField m) (p.coeff s) *
        ∏ j : Fin m, ratX j ^ s (R.succAbove j)) * Polynomial.X ^ s R := by
    rw [MvPolynomial.monomial_eq, map_mul,
      Finsupp.prod_of_support_subset s (Finset.subset_univ s.support) (fun i e => X i ^ e)
        (fun _ _ => pow_zero _), map_prod]
    have hC : isolateVarPoly R (MvPolynomial.C (p.coeff s)) =
        Polynomial.C (algebraMap ℚ (RatField m) (p.coeff s)) := by
      simp [isolateVarPoly]
    rw [hC, Fin.prod_univ_succAbove _ R]
    simp only [map_pow, isolateVarPoly_X_self, isolateVarPoly_X_succAbove]
    simp only [← Polynomial.C_pow, ← map_prod]
    rw [Polynomial.C_mul]; ring
  dsimp only [Function.comp_apply]
  rw [hm]
  have hle_s : (Polynomial.C (algebraMap ℚ (RatField m) (p.coeff s) *
      ∏ j : Fin m, ratX j ^ s (R.succAbove j)) * Polynomial.X ^ s R).natDegree ≤ s R :=
    le_trans Polynomial.natDegree_mul_le
      (by rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow])
  have hs_le : s R ≤ MvPolynomial.degreeOf R p := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun d : Fin (m + 1) →₀ ℕ => d R) hs
  exact le_trans hle_s hs_le

/-- Evaluate `isolateVarPoly R p` at any `a : RatField m` as a multivariate `eval₂` substituting `R ↦ a`. -/
lemma isolateVarPoly_eval {m : ℕ} (R : Fin (m + 1)) (a : RatField m)
    (p : MvPolynomial (Fin (m + 1)) ℚ) :
    (isolateVarPoly R p).eval a =
      MvPolynomial.eval₂ (algebraMap ℚ (RatField m))
        (fun j => if h : j = R then a else ratX (finRemove R j h)) p := by
  have hcomp : (Polynomial.evalRingHom a).comp (isolateVarPoly R) =
      MvPolynomial.eval₂Hom (algebraMap ℚ (RatField m))
        (fun j => if h : j = R then a else ratX (finRemove R j h)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [isolateVarPoly]
    · intro j
      by_cases hj : j = R
      · subst hj; simp [isolateVarPoly]
      · simp [isolateVarPoly, hj]
  exact RingHom.congr_fun hcomp p

/-- Evaluation homomorphism `Polynomial (RatField m) →+* RatField (m + 1)` substituting
`Polynomial.X ↦ ratX R` and lifting coefficients via `R.succAbove`. -/
noncomputable def evalPolyAtR {m : ℕ} (R : Fin (m + 1)) :
    Polynomial (RatField m) →+* RatField (m + 1) :=
  Polynomial.eval₂RingHom (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩) (ratX R)

lemma evalPolyAtR_C {m : ℕ} (R : Fin (m + 1)) (c : RatField m) :
    evalPolyAtR R (Polynomial.C c) = embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ c := by
  simp [evalPolyAtR]

lemma evalPolyAtR_X {m : ℕ} (R : Fin (m + 1)) :
    evalPolyAtR R Polynomial.X = ratX R := by
  simp [evalPolyAtR]

lemma evalPolyAtR_isolateVarPoly {m : ℕ} (R : Fin (m + 1)) (p : MvPolynomial (Fin (m + 1)) ℚ) :
    evalPolyAtR R (isolateVarPoly R p) = toRat p := by
  have hcomp : (evalPolyAtR R).comp (isolateVarPoly R) = toRat := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, isolateVarPoly, eval₂Hom_C, evalPolyAtR_C]
      rw [IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin m) ℚ) (RatField m),
        MvPolynomial.algebraMap_eq, embedRat_toRat, MvPolynomial.rename_C]
    · intro j
      by_cases hj : j = R
      · subst hj; simp [isolateVarPoly_X_self, evalPolyAtR_X]
      · have hjeq : j = R.succAbove (finRemove R j hj) := (succAbove_finRemove R j hj).symm
        conv_lhs => rw [hjeq]
        conv_rhs => rw [hjeq]
        simp [isolateVarPoly_X_succAbove, evalPolyAtR_C, embedRat_ratX]
  exact RingHom.congr_fun hcomp p

/-- Permutation of `Fin (m + 1)` sending `R ↦ 0` and `R.succAbove j ↦ j.succ`. -/
def permMoveToZero {m : ℕ} (R : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  { toFun := fun j => if h : j = R then 0 else (finRemove R j h).succ
    invFun := fun i => Fin.cases R R.succAbove i
    left_inv := fun j => by
      by_cases h : j = R
      · subst h; simp
      · simp [h, succAbove_finRemove]
    right_inv := fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [Fin.succAbove_ne R j, finRemove_succAbove] }

lemma evalPolyAtR_injective {m : ℕ} (R : Fin (m + 1)) :
    Function.Injective (evalPolyAtR R) := by
  let π := permMoveToZero R
  have hcomp :
      ((toRatFuncZero m).comp (wbRatAction (wbPerm π)).toRingHom).comp (evalPolyAtR R) =
      algebraMap (Polynomial (RatField m)) (RatFunc (RatField m)) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        evalPolyAtR_C, RatFunc.algebraMap_C]
      have hwb : wbRatAction (wbPerm π)
          (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ c) =
          embedRat ⟨Fin.succ, Fin.succ_injective m⟩ c := by
        rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin m) ℚ) c with ⟨p, q, _, rfl⟩
        have hpoly : ∀ r : MvPolynomial (Fin m) ℚ,
            wbRatAction (wbPerm π)
              (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (toRat r)) =
            embedRat ⟨Fin.succ, Fin.succ_injective m⟩ (toRat r) := by
          intro r
          rw [embedRat_toRat, embedRat_toRat, wbRatAction_toRat, wbAction_perm]
          congr 1
          rw [MvPolynomial.rename_rename]
          congr 1; ext j
          simp [π, permMoveToZero, Fin.succAbove_ne R j, finRemove_succAbove]
        rw [map_div₀, map_div₀, map_div₀, hpoly p, hpoly q]
      rw [hwb, toRatFuncZero_embedRat_succ]
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        evalPolyAtR_X, wbRatAction_ratX, wbPerm, flipExpr, Bool.false_eq_true, ↓reduceIte,
        RatFunc.algebraMap_X]
      have hπR : π R = 0 := by simp [π, permMoveToZero]
      rw [hπR, toRatFuncZero_ratX_zero]
  intro P Q hPQ
  have h1 := congrArg ((toRatFuncZero m).comp (wbRatAction (wbPerm π)).toRingHom) hPQ
  have h2 : algebraMap (Polynomial (RatField m)) (RatFunc (RatField m)) P =
      algebraMap (Polynomial (RatField m)) (RatFunc (RatField m)) Q := by
    rw [← RingHom.congr_fun hcomp P, ← RingHom.congr_fun hcomp Q]
    exact h1
  exact IsFractionRing.injective (Polynomial (RatField m)) (RatFunc (RatField m)) h2

/-- Lift `evalPolyAtR R` to a field embedding `RatFunc (RatField m) →+* RatField (m + 1)`. -/
noncomputable def evalRatFuncAtR {m : ℕ} (R : Fin (m + 1)) :
    RatFunc (RatField m) →+* RatField (m + 1) :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial (RatField m)))
    (g := evalPolyAtR R)
    (fun ⟨q, hq⟩ => by
      rw [mem_nonZeroDivisors_iff_ne_zero] at hq
      rw [isUnit_iff_ne_zero]
      intro h0
      exact hq (evalPolyAtR_injective R (by rw [h0, map_zero])))

lemma evalRatFuncAtR_poly {m : ℕ} (R : Fin (m + 1)) (P : Polynomial (RatField m)) :
    evalRatFuncAtR R (algebraMap (Polynomial (RatField m)) (RatFunc (RatField m)) P) =
      evalPolyAtR R P :=
  IsLocalization.lift_eq _ P

lemma evalRatFuncAtR_X {m : ℕ} (R : Fin (m + 1)) :
    evalRatFuncAtR R RatFunc.X = ratX R := by
  rw [← RatFunc.algebraMap_X, evalRatFuncAtR_poly, evalPolyAtR_X]

lemma evalRatFuncAtR_C {m : ℕ} (R : Fin (m + 1)) (c : RatField m) :
    evalRatFuncAtR R (RatFunc.C c) =
      embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ c := by
  rw [← RatFunc.algebraMap_C, evalRatFuncAtR_poly, evalPolyAtR_C]

lemma evalRatFuncAtR_isolateVarPoly {m : ℕ} (R : Fin (m + 1)) (p : MvPolynomial (Fin (m + 1)) ℚ) :
    evalRatFuncAtR R (algebraMap (Polynomial (RatField m)) (RatFunc (RatField m))
      (isolateVarPoly R p)) = toRat p := by
  rw [evalRatFuncAtR_poly, evalPolyAtR_isolateVarPoly]

/-! ## Part 2: `W(B_k)`-Transported Flip Invariance and Group-Averaging Reduction -/

lemma degreeOf_wbAction_rat_le {k : ℕ} (g : WB k) (p : MvPolynomial (Fin k) ℚ) (j : Fin k) :
    (wbAction g p).degreeOf (g.1 j) ≤ p.degreeOf j := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine le_trans (MvPolynomial.degreeOf_sum_le (g.1 j) _ _) ?_
  rw [Finset.sup_le_iff]
  intro s hs
  have hmon : wbAction g (monomial s (p.coeff s)) =
      MvPolynomial.C (p.coeff s) * ∏ i : Fin k, (flipExpr (g.2 i) (X (g.1 i))) ^ s i := by
    rw [MvPolynomial.monomial_eq, map_mul,
      Finsupp.prod_of_support_subset s (Finset.subset_univ s.support) (fun i e => X i ^ e)
        (fun _ _ => pow_zero _), map_prod]
    have hC : wbAction g (MvPolynomial.C (p.coeff s)) = MvPolynomial.C (p.coeff s) := by
      simp [wbAction]
    rw [hC]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, wbAction_X]
  rw [hmon]
  have hfac : ∀ i : Fin k,
      (flipExpr (g.2 i) (X (g.1 i) : MvPolynomial (Fin k) ℚ) ^ s i).degreeOf (g.1 j) ≤
        if i = j then s j else 0 := by
    intro i
    refine le_trans (MvPolynomial.degreeOf_pow_le _ _ _) ?_
    by_cases hij : i = j
    · subst hij
      have h1 : (flipExpr (g.2 i) (X (g.1 i) : MvPolynomial (Fin k) ℚ)).degreeOf (g.1 i) ≤ 1 := by
        cases g.2 i
        · simp [flipExpr]
        · simp only [flipExpr, ↓reduceIte]
          exact le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp) (by simp))
      calc s i * (flipExpr (g.2 i) (X (g.1 i) : MvPolynomial (Fin k) ℚ)).degreeOf (g.1 i)
          ≤ s i * 1 := Nat.mul_le_mul_left _ h1
        _ = s i := mul_one _
        _ = if i = i then s i else 0 := by simp
    · have hne : g.1 i ≠ g.1 j := fun h => hij (g.1.injective h)
      have h0 : (flipExpr (g.2 i) (X (g.1 i) : MvPolynomial (Fin k) ℚ)).degreeOf (g.1 j) = 0 := by
        cases g.2 i
        · simp [flipExpr, MvPolynomial.degreeOf_X, hne.symm]
        · simp only [flipExpr, ↓reduceIte]
          exact Nat.eq_zero_of_le_zero (le_trans (MvPolynomial.degreeOf_sub_le _ _ _)
            (max_le (by simp) (by simp [MvPolynomial.degreeOf_X, hne.symm])))
      rw [h0, mul_zero, ite_eq_right hij]
  have hprod : (∏ i : Fin k, (flipExpr (g.2 i) (X (g.1 i) : MvPolynomial (Fin k) ℚ)) ^ s i).degreeOf
      (g.1 j) ≤ s j := by
    refine le_trans (MvPolynomial.degreeOf_prod_le _ _ _) ?_
    calc ∑ i : Fin k, ((flipExpr (g.2 i) (X (g.1 i) : MvPolynomial (Fin k) ℚ)) ^ s i).degreeOf (g.1 j)
        ≤ ∑ i : Fin k, (if i = j then s j else 0) := Finset.sum_le_sum fun i _ => hfac i
      _ = s j := by simp
  have hC0 : (MvPolynomial.C (p.coeff s) : MvPolynomial (Fin k) ℚ).degreeOf (g.1 j) = 0 := by
    simp
  have hs_le : s j ≤ p.degreeOf j := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun d : Fin k →₀ ℕ => d j) hs
  exact le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by omega)

/-- One-variable flip invariance with polynomial numerator of degree `≤ d ≤ a + b - 2`. -/
lemma iterRes_wbFlip_oneVar_poly {m : ℕ} (R : Fin (m + 1)) {a b d : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : d + 2 ≤ a + b) (P : Polynomial (RatField m))
    (hP : P.natDegree ≤ d) :
    iterRes (wbRatAction (wbFlip R) (evalPolyAtR R P / (ratX R ^ a * (1 - ratX R) ^ b))) =
      iterRes (evalPolyAtR R P / (ratX R ^ a * (1 - ratX R) ^ b)) := by
  have hsum : P = ∑ p ∈ Finset.range (d + 1), Polynomial.C (P.coeff p) * Polynomial.X ^ p :=
    Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hP)
  rw [hsum, map_sum, Finset.sum_div, map_sum, iterRes_sum, iterRes_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpd : p ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  simp only [map_mul, map_pow, evalPolyAtR_C, evalPolyAtR_X]
  have hrearr :
      embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (P.coeff p) * ratX R ^ p /
        (ratX R ^ a * (1 - ratX R) ^ b) =
      (ratX R ^ p / (ratX R ^ a * (1 - ratX R) ^ b)) *
        embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (P.coeff p) := by
    ring
  rw [hrearr]
  exact iterRes_wbFlip_oneVar_block R ha hb (by omega) (P.coeff p)

/-- Two-variable flip invariance with multivariate polynomial numerator `N`. -/
lemma iterRes_wbFlip_twoVar_poly {m : ℕ} (R I : Fin (m + 2)) (hRI : R ≠ I)
    {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (εR εI : Bool) (N : MvPolynomial (Fin (m + 2)) ℚ)
    (hR : N.degreeOf R + c + 1 ≤ a + b) (hI : N.degreeOf I + a + 1 ≤ c + d)
    (B : RatField m) :
    let u : RatField (m + 2) := flipExpr εR (ratX R)
    let v : RatField (m + 2) := flipExpr εI (ratX I)
    let K : RatField (m + 2) :=
      (toRat N / (u ^ a * (1 - u) ^ b * v ^ c * (1 - v) ^ d * (1 - u * v))) *
        embedRat (embedAvoidTwo R I hRI) B
    iterRes (wbRatAction (wbFlip R) K) = iterRes K := by
  intro u v K
  let ε : Fin (m + 2) → Bool := fun t => if t = R then εR else if t = I then εI else false
  let gε : WB (m + 2) := (1, ε)
  let N' : MvPolynomial (Fin (m + 2)) ℚ := wbAction gε N
  have hN_eq : N = wbAction gε N' := by
    dsimp only [N']
    rw [← wbAction_mul]
    have hsq : wbMul gε gε = wbOne (m + 2) := by
      refine Prod.ext (by simp [wbMul, wbOne, gε]) (funext fun t => ?_)
      simp [wbMul, wbOne, gε]
    rw [hsq, wbAction_one]
  have hN'_R : N'.degreeOf R ≤ N.degreeOf R := by
    simpa [N', gε] using degreeOf_wbAction_rat_le gε N R
  have hN'_I : N'.degreeOf I ≤ N.degreeOf I := by
    simpa [N', gε] using degreeOf_wbAction_rat_le gε N I
  have hN_sum : toRat N = ∑ s ∈ N'.support,
      u ^ s R * v ^ s I *
        embedRat (embedAvoidTwo R I hRI)
          (toRat (MvPolynomial.C (N'.coeff s) *
            ∏ j : Fin m, (X j : MvPolynomial (Fin m) ℚ) ^ s (embedAvoidTwo R I hRI j))) := by
    conv_lhs => rw [hN_eq, MvPolynomial.as_sum N']
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_mul,
      Finsupp.prod_of_support_subset s (Finset.subset_univ s.support) (fun i e => X i ^ e)
        (fun _ _ => pow_zero _), map_prod, map_prod]
    have hC : wbAction gε (MvPolynomial.C (N'.coeff s)) = MvPolynomial.C (N'.coeff s) := by
      simp [wbAction]
    rw [hC, map_mul, map_mul, embedRat_toRat, MvPolynomial.rename_C, map_prod, map_prod]
    -- Split `∏ i : Fin (m + 2)` into `R`, `I`, and `embedAvoidTwo R I hRI`
    have hprod_split : ∀ (f : Fin (m + 2) → RatField (m + 2)),
        (∏ i : Fin (m + 2), f i) = f R * f I * ∏ j : Fin m, f (embedAvoidTwo R I hRI j) := by
      intro f
      have h1 : (∏ i : Fin (m + 2), f i) = f R * ∏ i ∈ Finset.univ.erase R, f i :=
        (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ R)).symm
      have hI_mem : I ∈ Finset.univ.erase R := Finset.mem_erase.mpr ⟨hRI.symm, Finset.mem_univ I⟩
      have h2 : (∏ i ∈ Finset.univ.erase R, f i) =
          f I * ∏ i ∈ (Finset.univ.erase R).erase I, f i :=
        (Finset.mul_prod_erase (Finset.univ.erase R) f hI_mem).symm
      have h3 : (∏ i ∈ (Finset.univ.erase R).erase I, f i) =
          ∏ j : Fin m, f (embedAvoidTwo R I hRI j) := by
        symm
        refine Finset.prod_bij (fun j _ => embedAvoidTwo R I hRI j) ?_ ?_ ?_ ?_
        · intro j _
          have hne := embedAvoidTwo_ne R I hRI j
          exact Finset.mem_erase.mpr ⟨hne.2, Finset.mem_erase.mpr ⟨hne.1, Finset.mem_univ _⟩⟩
        · intro j₁ _ j₂ _ h; exact (embedAvoidTwo R I hRI).injective h
        · intro x hx
          have hx1 := Finset.mem_erase.mp hx
          have hx2 := Finset.mem_erase.mp hx1.2
          rcases embedAvoidTwo_surj R I hRI x hx2.1 hx1.1 with ⟨j, rfl⟩
          exact ⟨j, Finset.mem_univ j, rfl⟩
        · intro j _; rfl
      rw [h1, h2, h3]; ring
    rw [hprod_split]
    have hR_fac : toRat (wbAction gε ((X R : MvPolynomial (Fin (m + 2)) ℚ) ^ s R)) = u ^ s R := by
      rw [map_pow, map_pow, wbAction_X]; cases εR <;> simp [u, gε, ε, flipExpr]
    have hI_fac : toRat (wbAction gε ((X I : MvPolynomial (Fin (m + 2)) ℚ) ^ s I)) = v ^ s I := by
      rw [map_pow, map_pow, wbAction_X]; cases εI <;> simp [v, gε, ε, hRI.symm, flipExpr]
    have hJ_fac : ∀ j : Fin m,
        toRat (wbAction gε ((X (embedAvoidTwo R I hRI j) : MvPolynomial (Fin (m + 2)) ℚ) ^
          s (embedAvoidTwo R I hRI j))) =
        embedRat (embedAvoidTwo R I hRI) (toRat ((X j : MvPolynomial (Fin m) ℚ) ^
          s (embedAvoidTwo R I hRI j))) := by
      intro j
      have hne := embedAvoidTwo_ne R I hRI j
      rw [map_pow, map_pow, wbAction_X, embedRat_toRat, map_pow, MvPolynomial.rename_X]
      simp [gε, ε, hne.1, hne.2, flipExpr]
    rw [hR_fac, hI_fac]
    simp_rw [hJ_fac]
    ring
  dsimp only [K]
  rw [hN_sum, Finset.sum_div, Finset.sum_mul, map_sum, iterRes_sum, iterRes_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsR : s R ≤ N'.degreeOf R := by
    rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun d : Fin (m + 2) →₀ ℕ => d R) hs
  have hsI : s I ≤ N'.degreeOf I := by
    rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun d : Fin (m + 2) →₀ ℕ => d I) hs
  let Bs : RatField m :=
    toRat (MvPolynomial.C (N'.coeff s) *
      ∏ j : Fin m, (X j : MvPolynomial (Fin m) ℚ) ^ s (embedAvoidTwo R I hRI j)) * B
  have hterm :
      u ^ s R * v ^ s I *
        embedRat (embedAvoidTwo R I hRI)
          (toRat (MvPolynomial.C (N'.coeff s) *
            ∏ j : Fin m, (X j : MvPolynomial (Fin m) ℚ) ^ s (embedAvoidTwo R I hRI j))) /
        (u ^ a * (1 - u) ^ b * v ^ c * (1 - v) ^ d * (1 - u * v)) *
        embedRat (embedAvoidTwo R I hRI) B =
      (u ^ s R * v ^ s I / (u ^ a * (1 - u) ^ b * v ^ c * (1 - v) ^ d * (1 - u * v))) *
        embedRat (embedAvoidTwo R I hRI) Bs := by
    simp only [Bs, map_mul]; ring
  rw [hterm]
  exact iterRes_wbFlip_twoVar_block R I hRI ha hb hc hd (by omega) (by omega) εR εI
    (embedAvoidTwo R I hRI) (embedAvoidTwo_strictMono R I hRI) (embedAvoidTwo_ne R I hRI) Bs

/-- `FlipInvUnderWB R F` states that for every signed permutation `g' ∈ W(B_k)`, flipping
coordinate `g'.1 R` of `wbRatAction g' F` leaves `iterRes` unchanged. -/
def FlipInvUnderWB {k : ℕ} (R : Fin k) (F : RatField k) : Prop :=
  ∀ g' : WB k, iterRes (wbRatAction (wbFlip (g'.1 R)) (wbRatAction g' F)) = iterRes (wbRatAction g' F)

lemma flipInvUnderWB_add {k : ℕ} {R : Fin k} {F G : RatField k}
    (hF : FlipInvUnderWB R F) (hG : FlipInvUnderWB R G) :
    FlipInvUnderWB R (F + G) := by
  intro g'
  rw [map_add, map_add, iterRes_add, iterRes_add, hF g', hG g']

lemma flipInvUnderWB_sum {k : ℕ} {R : Fin k} {ι : Type*} (s : Finset ι) (f : ι → RatField k)
    (hf : ∀ i ∈ s, FlipInvUnderWB R (f i)) :
    FlipInvUnderWB R (∑ i ∈ s, f i) := by
  intro g'
  rw [map_sum, map_sum, iterRes_sum, iterRes_sum]
  exact Finset.sum_congr rfl fun i hi => hf i hi g'

/-- Every degree-bounded one-variable block at coordinate `R` satisfies `FlipInvUnderWB R`. -/
lemma flipInvUnderWB_oneVar_block {m : ℕ} (R : Fin (m + 1)) {a b d : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : d + 2 ≤ a + b) (P : Polynomial (RatField m))
    (hP : P.natDegree ≤ d) :
    FlipInvUnderWB R (evalPolyAtR R P / (ratX R ^ a * (1 - ratX R) ^ b)) := by
  intro ⟨π, δ⟩
  let R' : Fin (m + 1) := π R
  -- Induced `WB m` action on the remaining `m` coordinates `{≠ R} → {≠ R'}`
  let πRest : Fin m → Fin m := fun j =>
    finRemove R' (π (R.succAbove j)) (fun h => Fin.succAbove_ne R j (π.injective h))
  have hπRest_inj : Function.Injective πRest := by
    intro j₁ j₂ h
    have h1 := congrArg R'.succAbove h
    simp only [πRest, succAbove_finRemove] at h1
    exact Fin.succAbove_right_injective (π.injective h1)
  let σRest : Equiv.Perm (Fin m) :=
    Equiv.ofBijective πRest ((Fintype.bijective_iff_injective_and_card πRest).mpr ⟨hπRest_inj, rfl⟩)
  let δRest : Fin m → Bool := fun j => δ (R.succAbove j)
  let gRest : WB m := (σRest, δRest)
  have hcomm_embed : ∀ c : RatField m,
      wbRatAction (π, δ) (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ c) =
      embedRat ⟨R'.succAbove, Fin.succAbove_right_injective⟩ (wbRatAction gRest c) := by
    intro c
    rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin m) ℚ) c with ⟨p, q, _, rfl⟩
    have hpoly : ∀ r : MvPolynomial (Fin m) ℚ,
        wbRatAction (π, δ) (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (toRat r)) =
        embedRat ⟨R'.succAbove, Fin.succAbove_right_injective⟩ (wbRatAction gRest (toRat r)) := by
      intro r
      rw [embedRat_toRat, wbRatAction_toRat, wbRatAction_toRat, embedRat_toRat]
      congr 1
      have hc : (wbAction (R := ℚ) (π, δ)).comp (MvPolynomial.rename R.succAbove) =
          (MvPolynomial.rename R'.succAbove).comp (wbAction (R := ℚ) gRest) := by
        apply MvPolynomial.algHom_ext
        intro j
        simp only [AlgHom.comp_apply, MvPolynomial.rename_X, wbAction_X, gRest, σRest, δRest,
          Equiv.ofBijective_apply, πRest]
        cases δ (R.succAbove j) <;> simp [flipExpr, succAbove_finRemove]
      exact AlgHom.congr_fun hc r
    rw [map_div₀, map_div₀, map_div₀, map_div₀, hpoly p, hpoly q]
  let P1 : Polynomial (RatField m) := P.map (wbRatAction gRest).toRingHom
  have hP1_deg : P1.natDegree ≤ d := le_trans Polynomial.natDegree_map_le hP
  let P2 : Polynomial (RatField m) := if δ R then polyFlip P1 else P1
  have hP2_deg : P2.natDegree ≤ d := by
    cases hδ : δ R
    · simpa [P2, hδ] using hP1_deg
    · simp only [P2, hδ, ↓reduceIte]
      have hdecomp : polyFlip P1 = ∑ k ∈ Finset.range (d + 1),
          Polynomial.C (P1.coeff k) * (1 - Polynomial.X) ^ k := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' P1 (Nat.lt_succ_of_le hP1_deg)]
        simp [map_sum, map_mul, map_pow, polyFlip_C, polyFlip_X]
      rw [hdecomp]
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun k hk => ?_⟩
      dsimp only [Function.comp_apply]
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact le_trans Polynomial.natDegree_mul_le
        (by simp only [Polynomial.natDegree_C, zero_add]; exact le_trans (one_sub_X_pow_natDegree_le k) hkd)
  have hP_act : wbRatAction (π, δ) (evalPolyAtR R P) = evalPolyAtR R' P2 := by
    have hcomp : (wbRatAction (π, δ)).toRingHom.comp (evalPolyAtR R) =
        (evalPolyAtR R').comp
          ((if δ R then polyFlip.toRingHom else RingHom.id _).comp
            (Polynomial.mapRingHom (wbRatAction gRest).toRingHom)) := by
      apply Polynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          evalPolyAtR_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
        cases hδ : δ R <;> simp [evalPolyAtR_C, polyFlip_C, hcomm_embed c]
      · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          evalPolyAtR_X, wbRatAction_ratX, Polynomial.coe_mapRingHom, Polynomial.map_X]
        cases hδ : δ R <;> simp [flipExpr, evalPolyAtR_X, polyFlip_X, R']
    have h := RingHom.congr_fun hcomp P
    cases hδ : δ R <;> simpa [P2, P1, hδ] using h
  cases hδ : δ R
  · have hact : wbRatAction (π, δ) (evalPolyAtR R P / (ratX R ^ a * (1 - ratX R) ^ b)) =
        evalPolyAtR R' P2 / (ratX R' ^ a * (1 - ratX R') ^ b) := by
      rw [map_div₀, map_mul, map_pow, map_pow, map_sub, map_one, hP_act, wbRatAction_ratX]
      simp only [hδ, flipExpr, Bool.false_eq_true, ↓reduceIte, R']
    rw [hact]
    exact iterRes_wbFlip_oneVar_poly R' ha hb hd P2 hP2_deg
  · have hact : wbRatAction (π, δ) (evalPolyAtR R P / (ratX R ^ a * (1 - ratX R) ^ b)) =
        evalPolyAtR R' P2 / (ratX R' ^ b * (1 - ratX R') ^ a) := by
      rw [map_div₀, map_mul, map_pow, map_pow, map_sub, map_one, hP_act, wbRatAction_ratX]
      simp only [hδ, flipExpr, ↓reduceIte, sub_sub_cancel, R']; ring
    rw [hact]
    exact iterRes_wbFlip_oneVar_poly R' hb ha (by omega) P2 hP2_deg

/-- Every degree-bounded two-variable block at distinct coordinates `(R, I)` satisfies `FlipInvUnderWB R`. -/
lemma flipInvUnderWB_twoVar_block {m : ℕ} (R I : Fin (m + 2)) (hRI : R ≠ I)
    {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (εR εI : Bool) (N : MvPolynomial (Fin (m + 2)) ℚ)
    (hR : N.degreeOf R + c + 1 ≤ a + b) (hI : N.degreeOf I + a + 1 ≤ c + d)
    (B : RatField m) :
    let u : RatField (m + 2) := flipExpr εR (ratX R)
    let v : RatField (m + 2) := flipExpr εI (ratX I)
    FlipInvUnderWB R
      ((toRat N / (u ^ a * (1 - u) ^ b * v ^ c * (1 - v) ^ d * (1 - u * v))) *
        embedRat (embedAvoidTwo R I hRI) B) := by
  intro u v ⟨π, δ⟩
  let R' : Fin (m + 2) := π R
  let I' : Fin (m + 2) := π I
  have hRI' : R' ≠ I' := fun h => hRI (π.injective h)
  -- Induced `WB m` action on `{≠ R, I} → {≠ R', I'}`
  have hmem' : ∀ j : Fin m, ∃ j' : Fin m, embedAvoidTwo R' I' hRI' j' = π (embedAvoidTwo R I hRI j) := by
    intro j
    have hne := embedAvoidTwo_ne R I hRI j
    exact embedAvoidTwo_surj R' I' hRI' (π (embedAvoidTwo R I hRI j))
      (fun h => hne.1 (π.injective h)) (fun h => hne.2 (π.injective h))
  let πRest : Fin m → Fin m := fun j => Classical.choose (hmem' j)
  have hπRest_spec : ∀ j : Fin m, embedAvoidTwo R' I' hRI' (πRest j) = π (embedAvoidTwo R I hRI j) :=
    fun j => Classical.choose_spec (hmem' j)
  have hπRest_inj : Function.Injective πRest := by
    intro j₁ j₂ h
    have h1 := congrArg (embedAvoidTwo R' I' hRI') h
    rw [hπRest_spec, hπRest_spec] at h1
    exact (embedAvoidTwo R I hRI).injective (π.injective h1)
  let σRest : Equiv.Perm (Fin m) :=
    Equiv.ofBijective πRest ((Fintype.bijective_iff_injective_and_card πRest).mpr ⟨hπRest_inj, rfl⟩)
  let gRest : WB m := (σRest, fun j => δ (embedAvoidTwo R I hRI j))
  have hB_act : wbRatAction (π, δ) (embedRat (embedAvoidTwo R I hRI) B) =
      embedRat (embedAvoidTwo R' I' hRI') (wbRatAction gRest B) := by
    rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin m) ℚ) B with ⟨p, q, _, rfl⟩
    have hpoly : ∀ r : MvPolynomial (Fin m) ℚ,
        wbRatAction (π, δ) (embedRat (embedAvoidTwo R I hRI) (toRat r)) =
        embedRat (embedAvoidTwo R' I' hRI') (wbRatAction gRest (toRat r)) := by
      intro r
      rw [embedRat_toRat, wbRatAction_toRat, wbRatAction_toRat, embedRat_toRat]
      congr 1
      have hc : (wbAction (R := ℚ) (π, δ)).comp (MvPolynomial.rename (embedAvoidTwo R I hRI)) =
          (MvPolynomial.rename (embedAvoidTwo R' I' hRI')).comp (wbAction (R := ℚ) gRest) := by
        apply MvPolynomial.algHom_ext
        intro j
        simp only [AlgHom.comp_apply, MvPolynomial.rename_X, wbAction_X, gRest, σRest,
          Equiv.ofBijective_apply]
        cases δ (embedAvoidTwo R I hRI j) <;> simp [flipExpr, hπRest_spec j]
      exact AlgHom.congr_fun hc r
    rw [map_div₀, map_div₀, map_div₀, map_div₀, hpoly p, hpoly q]
  have hu_act : wbRatAction (π, δ) u = flipExpr (xor εR (δ R)) (ratX R') := by
    dsimp only [u]
    cases εR <;> cases hδ : δ R <;> simp [flipExpr, wbRatAction_ratX, hδ, R']
  have hv_act : wbRatAction (π, δ) v = flipExpr (xor εI (δ I)) (ratX I') := by
    dsimp only [v]
    cases εI <;> cases hδ : δ I <;> simp [flipExpr, wbRatAction_ratX, hδ, I']
  have hN_degR : (wbAction (π, δ) N).degreeOf R' ≤ N.degreeOf R :=
    degreeOf_wbAction_rat_le (π, δ) N R
  have hN_degI : (wbAction (π, δ) N).degreeOf I' ≤ N.degreeOf I :=
    degreeOf_wbAction_rat_le (π, δ) N I
  have hact :
      wbRatAction (π, δ)
        ((toRat N / (u ^ a * (1 - u) ^ b * v ^ c * (1 - v) ^ d * (1 - u * v))) *
          embedRat (embedAvoidTwo R I hRI) B) =
      (toRat (wbAction (π, δ) N) /
        ((flipExpr (xor εR (δ R)) (ratX R')) ^ a * (1 - flipExpr (xor εR (δ R)) (ratX R')) ^ b *
         (flipExpr (xor εI (δ I)) (ratX I')) ^ c * (1 - flipExpr (xor εI (δ I)) (ratX I')) ^ d *
         (1 - flipExpr (xor εR (δ R)) (ratX R') * flipExpr (xor εI (δ I)) (ratX I')))) *
        embedRat (embedAvoidTwo R' I' hRI') (wbRatAction gRest B) := by
    rw [map_mul, map_div₀, wbRatAction_toRat, hB_act, map_mul, map_mul, map_mul, map_mul,
      map_pow, map_pow, map_pow, map_pow, map_sub, map_sub, map_sub, map_one, map_mul,
      hu_act, hv_act]
  rw [hact]
  exact iterRes_wbFlip_twoVar_poly R' I' hRI' ha hb hc hd (xor εR (δ R)) (xor εI (δ I))
    (wbAction (π, δ) N) (by omega) (by omega) (wbRatAction gRest B)

/-- **Master `W(B_k)` Averaging Reduction**: if `F = P / ((∏ x_i^{e_i}) * Q)` with `Q(0) ≠ 0`,
`e_i ≥ 1`, and `FlipInvUnderWB R F` holds for every coordinate `R : Fin k`, then
`iterRes (wbRatAction g F) = iterRes F` for every signed permutation `g ∈ W(B_k)`. -/
theorem iterRes_wbAction_eq_of_flipInvUnderWB {k : ℕ} (P Q : MvPolynomial (Fin k) ℚ)
    (hQ : MvPolynomial.constantCoeff Q ≠ 0) (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (hflip : ∀ R : Fin k, FlipInvUnderWB R (toRat P / ((∏ i : Fin k, ratX i ^ e i) * toRat Q)))
    (g : WB k) :
    iterRes (wbRatAction g (toRat P / ((∏ i : Fin k, ratX i ^ e i) * toRat Q))) =
      iterRes (toRat P / ((∏ i : Fin k, ratX i ^ e i) * toRat Q)) := by
  let F : RatField k := toRat P / ((∏ i : Fin k, ratX i ^ e i) * toRat Q)
  rcases g with ⟨π, ε⟩
  suffices hgen : ∀ (s : ℕ) (ε : Fin k → Bool),
      (Finset.univ.filter (fun i : Fin k => ε i = true)).card = s →
      iterRes (wbRatAction (π, ε) F) = iterRes F from
    hgen _ ε rfl
  intro s
  induction s with
  | zero =>
    intro ε hcard
    have hε_false : ε = fun _ => false := by
      ext i
      by_contra hne
      have htrue : ε i = true := by cases h : ε i <;> simp_all
      have hmem : i ∈ Finset.univ.filter (fun i : Fin k => ε i = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, htrue⟩
      have hpos : 0 < (Finset.univ.filter (fun i : Fin k => ε i = true)).card :=
        Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    rw [hε_false]
    exact iterRes_wbPerm_of_regular P Q hQ e he π
  | succ s ih =>
    intro ε hcard
    have hne : (Finset.univ.filter (fun i : Fin k => ε i = true)).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne with ⟨R, hRmem⟩
    have hRtrue : ε R = true := (Finset.mem_filter.mp hRmem).2
    let ε' : Fin k → Bool := Function.update ε R false
    have hcard' : (Finset.univ.filter (fun i : Fin k => ε' i = true)).card = s := by
      have hfilt : Finset.univ.filter (fun i : Fin k => ε' i = true) =
          (Finset.univ.filter (fun i : Fin k => ε i = true)).erase R := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ε']
        by_cases hi : i = R
        · subst hi; simp
        · simp [hi, Function.update_of_ne]
      rw [hfilt, Finset.card_erase_of_mem hRmem, hcard]; omega
    have hg_eq : (π, ε) = wbMul (wbFlip (π R)) (π, ε') := by
      refine Prod.ext (by simp [wbMul, wbFlip]) (funext fun i => ?_)
      simp only [wbMul, wbFlip, ε']
      by_cases hi : i = R
      · subst hi; simp [hRtrue]
      · have hne_π : π i ≠ π R := fun h => hi (π.injective h)
        simp [hi, hne_π, Function.update_of_ne]
    rw [hg_eq, wbRatAction_mul, hflip R (π, ε'), ih ε' hcard']

/-! ## Part 3: Degree Bounds and Inverse-Pair Evaluations for `polyDelta` and `polyOmega` -/

lemma degreeOf_polyPhi_le {k : ℕ} (hk : 1 ≤ k) (R : Fin k) :
    (polyPhi k).degreeOf R ≤ 3 * k - 2 := by
  cases k with
  | zero => omega
  | succ m =>
    rw [polyPhi_eq_delta_mul_omega (m + 1)]
    have h1 := degreeOf_polyDelta R
    have h2 := degreeOf_evalZ (polyOmega (m + 1)) R
    have h3 := lemma_4_1_omega_deg m R
    have hmul := MvPolynomial.degreeOf_mul_le R (polyDelta (m + 1)) (evalZ (polyOmega (m + 1)))
    omega

/-- Evaluating `polyDelta (m + 2)` at any vector `v : Fin (m + 2) → F` satisfying
`flipExpr εR (v R) = t⁻¹` and `flipExpr εI (v I) = t` (`t ≠ 0`) factors explicitly into
an `(R, I)` polynomial over `t^3`, `m` four-factor products over `t^2`, and `polyDelta m`
at the remaining coordinates `y j = v (embedAvoidTwo R I hRI j)`. -/
lemma polyDelta_eval_at_inv {F : Type*} [Field F] {m : ℕ} (R I : Fin (m + 2)) (hRI : R ≠ I)
    (εR εI : Bool) (v : Fin (m + 2) → F) {t : F} (ht : t ≠ 0)
    (hvR : flipExpr εR (v R) = t⁻¹) (hvI : flipExpr εI (v I) = t) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      MvPolynomial.eval₂ (Int.castRingHom F) v (polyDelta (m + 2)) =
        (s : F) *
          ((t - 2) * (1 - 2 * t) * (1 - t ^ 2) * (1 - t * (1 - t)) / t ^ 3) *
          (∏ j : Fin m,
            ((t - v (embedAvoidTwo R I hRI j)) * (t + v (embedAvoidTwo R I hRI j) - 1) *
             (1 - t * v (embedAvoidTwo R I hRI j)) * (1 - t * (1 - v (embedAvoidTwo R I hRI j)))) /
              t ^ 2) *
          MvPolynomial.eval₂ (Int.castRingHom F) (fun j => v (embedAvoidTwo R I hRI j)) (polyDelta m) := by
  let y : Fin m → F := fun j => v (embedAvoidTwo R I hRI j)
  have h12 : ∀ (b : Bool) (x : F), 1 - 2 * flipExpr b x = (if b then (-1 : F) else 1) * (1 - 2 * x) := by
    intro b x
    cases b
    · simp [flipExpr]
    · simp [flipExpr]; ring
  have hvR_eq : v R = flipExpr εR t⁻¹ := by
    cases εR <;> simp only [flipExpr, Bool.false_eq_true, ↓reduceIte] at hvR ⊢
    · exact hvR
    · linear_combination -hvR
  have hvI_eq : v I = flipExpr εI t := by
    cases εI <;> simp only [flipExpr, Bool.false_eq_true, ↓reduceIte] at hvI ⊢
    · exact hvI
    · linear_combination -hvI
  have hzR : v R * (1 - v R) = t⁻¹ * (1 - t⁻¹) := by
    rw [hvR_eq]
    cases εR
    · simp [flipExpr]
    · simp [flipExpr]; ring
  have hzI : v I * (1 - v I) = t * (1 - t) := by
    rw [hvI_eq]
    cases εI
    · simp [flipExpr]
    · simp [flipExpr]; ring
  -- Evaluate `polyDelta`
  have heval_delta : ∀ {n : ℕ} (w : Fin n → F),
      MvPolynomial.eval₂ (Int.castRingHom F) w (polyDelta n) =
        (∏ i : Fin n, (1 - 2 * w i)) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (w i * (1 - w i) - w j * (1 - w j)) := by
    intro n w
    unfold polyDelta zVar
    simp [eval₂_mul, eval₂_prod, eval₂_sub, eval₂_one, eval₂_X]
  -- Split single-variable product `∏ i, (1 - 2 * v i)`
  have hprod1 : (∏ i : Fin (m + 2), (1 - 2 * v i)) =
      (1 - 2 * v R) * (1 - 2 * v I) * ∏ j : Fin m, (1 - 2 * y j) := by
    have h1 := (Finset.mul_prod_erase Finset.univ (fun i => 1 - 2 * v i) (Finset.mem_univ R)).symm
    have hI_mem : I ∈ Finset.univ.erase R := Finset.mem_erase.mpr ⟨hRI.symm, Finset.mem_univ I⟩
    have h2 := (Finset.mul_prod_erase (Finset.univ.erase R) (fun i => 1 - 2 * v i) hI_mem).symm
    have h3 : (∏ i ∈ (Finset.univ.erase R).erase I, (1 - 2 * v i)) = ∏ j : Fin m, (1 - 2 * y j) := by
      symm
      refine Finset.prod_bij (fun j _ => embedAvoidTwo R I hRI j) ?_ ?_ ?_ ?_
      · intro j _
        have hne := embedAvoidTwo_ne R I hRI j
        exact Finset.mem_erase.mpr ⟨hne.2, Finset.mem_erase.mpr ⟨hne.1, Finset.mem_univ _⟩⟩
      · intro j₁ _ j₂ _ h; exact (embedAvoidTwo R I hRI).injective h
      · intro x hx
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        rcases embedAvoidTwo_surj R I hRI x hx2.1 hx1.1 with ⟨j, rfl⟩
        exact ⟨j, Finset.mem_univ j, rfl⟩
      · intro j _; rfl
    rw [h1, h2, h3]; ring
  -- Split pair product `∏_{p < q} (z(v p) - z(v q))`
  let pairVal (p q : Fin (m + 2)) : F := v p * (1 - v p) - v q * (1 - v q)
  -- Express `∏_{p < q} pairVal p q` over `Finset.univ.filter (fun pq : Fin (m+2) × Fin (m+2) => pq.1 < pq.2)`
  let P_all : Finset (Fin (m + 2) × Fin (m + 2)) :=
    Finset.univ.filter (fun pq => pq.1 < pq.2)
  have hprod_sigma :
      (∏ p : Fin (m + 2), ∏ q ∈ Finset.univ.filter (fun q : Fin (m + 2) => p < q), pairVal p q) =
      ∏ pq ∈ P_all, pairVal pq.1 pq.2 := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      have hlt : x.1 < x.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    · intro x₁ _ x₂ _ h
      cases x₁; cases x₂; cases h; rfl
    · intro pq hpq
      have hlt : pq.1 < pq.2 := (Finset.mem_filter.mp hpq).2
      exact ⟨⟨pq.1, pq.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩, rfl⟩
    · intro _ _; rfl
  -- Partition `P_all` into: pair `{R, I}`, pairs involving `R` and `J`, pairs involving `I` and `J`, and `(J1, J2)`
  let pRI : Fin (m + 2) × Fin (m + 2) := if R < I then (R, I) else (I, R)
  have hpRI_mem : pRI ∈ P_all := by
    simp only [P_all, Finset.mem_filter, Finset.mem_univ, true_and, pRI]
    rcases lt_or_gt_of_ne hRI with h | h
    · simp [h]
    · simp [not_lt.mpr (le_of_lt h), h]
  let pRJ (j : Fin m) : Fin (m + 2) × Fin (m + 2) :=
    let J := embedAvoidTwo R I hRI j
    if R < J then (R, J) else (J, R)
  let pIJ (j : Fin m) : Fin (m + 2) × Fin (m + 2) :=
    let J := embedAvoidTwo R I hRI j
    if I < J then (I, J) else (J, I)
  let S_RI : Finset (Fin (m + 2) × Fin (m + 2)) := {pRI}
  let S_RJ : Finset (Fin (m + 2) × Fin (m + 2)) := Finset.univ.image pRJ
  let S_IJ : Finset (Fin (m + 2) × Fin (m + 2)) := Finset.univ.image pIJ
  let S_JJ : Finset (Fin (m + 2) × Fin (m + 2)) :=
    P_all.filter (fun pq => pq.1 ≠ R ∧ pq.1 ≠ I ∧ pq.2 ≠ R ∧ pq.2 ≠ I)
  have hS_union : P_all = S_RI ∪ (S_RJ ∪ (S_IJ ∪ S_JJ)) := by
    ext ⟨a, b⟩
    simp only [P_all, S_RI, S_RJ, S_IJ, S_JJ, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hab
      by_cases haR : a = R
      · by_cases hbI : b = I
        · left; dsimp only [pRI]; rw [ite_eq_left (by rw [← haR, ← hbI]; exact hab), haR, hbI]
        · right; left
          have hbR : b ≠ R := by rw [haR] at hab; exact ne_of_gt hab
          rcases embedAvoidTwo_surj R I hRI b hbR hbI with ⟨j, hj⟩
          refine ⟨j, ?_⟩
          dsimp only [pRJ]
          rw [ite_eq_left (by rw [hj, ← haR]; exact hab), hj, haR]
      · by_cases haI : a = I
        · by_cases hbR : b = R
          · left; dsimp only [pRI]
            rw [ite_eq_right (not_lt.mpr (le_of_lt (by rw [← haI, ← hbR]; exact hab))), haI, hbR]
          · right; right; left
            have hbI : b ≠ I := by rw [haI] at hab; exact ne_of_gt hab
            rcases embedAvoidTwo_surj R I hRI b hbR hbI with ⟨j, hj⟩
            refine ⟨j, ?_⟩
            dsimp only [pIJ]
            rw [ite_eq_left (by rw [hj, ← haI]; exact hab), hj, haI]
        · by_cases hbR : b = R
          · right; left
            rcases embedAvoidTwo_surj R I hRI a haR haI with ⟨j, hj⟩
            refine ⟨j, ?_⟩
            dsimp only [pRJ]
            rw [ite_eq_right (not_lt.mpr (le_of_lt (by rw [hj, ← hbR]; exact hab))), hj, hbR]
          · by_cases hbI : b = I
            · right; right; left
              rcases embedAvoidTwo_surj R I hRI a haR haI with ⟨j, hj⟩
              refine ⟨j, ?_⟩
              dsimp only [pIJ]
              rw [ite_eq_right (not_lt.mpr (le_of_lt (by rw [hj, ← hbI]; exact hab))), hj, hbI]
            · right; right; right; exact ⟨hab, haR, haI, hbR, hbI⟩
    · rintro (h | ⟨j, h⟩ | ⟨j, h⟩ | h)
      · have h1 := (Finset.mem_filter.mp hpRI_mem).2
        rw [← h] at h1; exact h1
      · have h1 : (pRJ j).1 < (pRJ j).2 := by
          dsimp only [pRJ]
          have hne := (embedAvoidTwo_ne R I hRI j).1
          rcases lt_or_gt_of_ne hne.symm with hlt | hgt
          · rw [ite_eq_left hlt]; exact hlt
          · rw [ite_eq_right (not_lt.mpr (le_of_lt hgt))]; exact hgt
        rw [h] at h1; exact h1
      · have h1 : (pIJ j).1 < (pIJ j).2 := by
          dsimp only [pIJ]
          have hne := (embedAvoidTwo_ne R I hRI j).2
          rcases lt_or_gt_of_ne hne.symm with hlt | hgt
          · rw [ite_eq_left hlt]; exact hlt
          · rw [ite_eq_right (not_lt.mpr (le_of_lt hgt))]; exact hgt
        rw [h] at h1; exact h1
      · exact h.1
  -- Pairwise disjointness of the 4 pieces
  have hmem_RI : ∀ pq ∈ S_RI, (pq.1 = R ∧ pq.2 = I) ∨ (pq.1 = I ∧ pq.2 = R) := by
    intro pq hpq
    rw [Finset.mem_singleton.mp hpq]; dsimp only [pRI]
    split_ifs <;> simp
  have hmem_RJ : ∀ pq ∈ S_RJ, (pq.1 = R ∧ pq.2 ≠ R ∧ pq.2 ≠ I) ∨ (pq.2 = R ∧ pq.1 ≠ R ∧ pq.1 ≠ I) := by
    intro pq hpq
    rcases Finset.mem_image.mp hpq with ⟨j, _, rfl⟩
    have hne := embedAvoidTwo_ne R I hRI j
    dsimp only [pRJ]; split_ifs <;> simp [hne.1, hne.2]
  have hmem_IJ : ∀ pq ∈ S_IJ, (pq.1 = I ∧ pq.2 ≠ R ∧ pq.2 ≠ I) ∨ (pq.2 = I ∧ pq.1 ≠ R ∧ pq.1 ≠ I) := by
    intro pq hpq
    rcases Finset.mem_image.mp hpq with ⟨j, _, rfl⟩
    have hne := embedAvoidTwo_ne R I hRI j
    dsimp only [pIJ]; split_ifs <;> simp [hne.1, hne.2]
  have hd1 : Disjoint S_RI (S_RJ ∪ (S_IJ ∪ S_JJ)) := by
    rw [Finset.disjoint_left]; intro pq h1 h2
    simp only [Finset.mem_union] at h2
    rcases hmem_RI pq h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases h2 with h | h | h
      · rcases hmem_RJ pq h with ⟨_, _, hne⟩ | ⟨hR, _, _⟩
        · exact hne hb
        · exact hRI (hR.symm.trans hb)
      · rcases hmem_IJ pq h with ⟨hI, _, _⟩ | ⟨_, hne, _⟩
        · exact hRI (ha.symm.trans hI)
        · exact hne ha
      · exact (Finset.mem_filter.mp h).2.1 ha
    · rcases h2 with h | h | h
      · rcases hmem_RJ pq h with ⟨hR, _, _⟩ | ⟨_, _, hne⟩
        · exact hRI (hR.symm.trans ha)
        · exact hne ha
      · rcases hmem_IJ pq h with ⟨_, hne, _⟩ | ⟨hI, _, _⟩
        · exact hne hb
        · exact hRI (hb.symm.trans hI)
      · exact (Finset.mem_filter.mp h).2.2.1 ha
  have hd2 : Disjoint S_RJ (S_IJ ∪ S_JJ) := by
    rw [Finset.disjoint_left]; intro pq h1 h2
    simp only [Finset.mem_union] at h2
    rcases hmem_RJ pq h1 with ⟨ha, _, hbI⟩ | ⟨hb, _, haI⟩
    · rcases h2 with h | h
      · rcases hmem_IJ pq h with ⟨hI, _, _⟩ | ⟨hI, _, _⟩
        · exact hRI (ha.symm.trans hI)
        · exact hbI hI
      · exact (Finset.mem_filter.mp h).2.1 ha
    · rcases h2 with h | h
      · rcases hmem_IJ pq h with ⟨hI, _, _⟩ | ⟨hI, _, _⟩
        · exact haI hI
        · exact hRI (hb.symm.trans hI)
      · exact (Finset.mem_filter.mp h).2.2.2.1 hb
  have hd3 : Disjoint S_IJ S_JJ := by
    rw [Finset.disjoint_left]; intro pq h1 h2
    have hjj := (Finset.mem_filter.mp h2).2
    rcases hmem_IJ pq h1 with ⟨ha, _, _⟩ | ⟨hb, _, _⟩
    · exact hjj.2.1 ha
    · exact hjj.2.2.2 hb
  -- Injectivity of `pRJ` and `pIJ`
  have hpRJ_inj : Function.Injective pRJ := by
    intro j₁ j₂ h
    have h1 := embedAvoidTwo_ne R I hRI j₁
    have h2 := embedAvoidTwo_ne R I hRI j₂
    dsimp only [pRJ] at h
    split_ifs at h with c1 c2 c2
    · exact (embedAvoidTwo R I hRI).injective (Prod.mk.inj h).2
    · exact absurd (Prod.mk.inj h).1.symm h2.1
    · exact absurd (Prod.mk.inj h).1 h1.1
    · exact (embedAvoidTwo R I hRI).injective (Prod.mk.inj h).1
  have hpIJ_inj : Function.Injective pIJ := by
    intro j₁ j₂ h
    have h1 := embedAvoidTwo_ne R I hRI j₁
    have h2 := embedAvoidTwo_ne R I hRI j₂
    dsimp only [pIJ] at h
    split_ifs at h with c1 c2 c2
    · exact (embedAvoidTwo R I hRI).injective (Prod.mk.inj h).2
    · exact absurd (Prod.mk.inj h).1.symm h2.2
    · exact absurd (Prod.mk.inj h).1 h1.2
    · exact (embedAvoidTwo R I hRI).injective (Prod.mk.inj h).1
  -- Evaluate the `S_JJ` product as the pair product of `polyDelta m` at `y`
  have hS_JJ_prod :
      (∏ pq ∈ S_JJ, pairVal pq.1 pq.2) =
      ∏ j₁ : Fin m, ∏ j₂ ∈ Finset.univ.filter (fun j₂ : Fin m => j₁ < j₂),
        (y j₁ * (1 - y j₁) - y j₂ * (1 - y j₂)) := by
    symm
    rw [Finset.prod_sigma']
    refine Finset.prod_bij
      (fun jj _ => (embedAvoidTwo R I hRI jj.1, embedAvoidTwo R I hRI jj.2)) ?_ ?_ ?_ ?_
    · intro jj hjj
      have hlt : jj.1 < jj.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hjj).2).2
      have h1 := embedAvoidTwo_ne R I hRI jj.1
      have h2 := embedAvoidTwo_ne R I hRI jj.2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, embedAvoidTwo_strictMono R I hRI hlt⟩,
          h1.1, h1.2, h2.1, h2.2⟩
    · intro a _ b _ h
      cases a; cases b
      have h1 := (embedAvoidTwo R I hRI).injective (Prod.mk.inj h).1
      have h2 := (embedAvoidTwo R I hRI).injective (Prod.mk.inj h).2
      subst h1; subst h2; rfl
    · intro pq hpq
      have h1 := Finset.mem_filter.mp hpq
      have hlt : pq.1 < pq.2 := (Finset.mem_filter.mp h1.1).2
      rcases embedAvoidTwo_surj R I hRI pq.1 h1.2.1 h1.2.2.1 with ⟨j₁, hj₁⟩
      rcases embedAvoidTwo_surj R I hRI pq.2 h1.2.2.2.1 h1.2.2.2.2 with ⟨j₂, hj₂⟩
      rw [← hj₁, ← hj₂] at hlt
      have hlt' : j₁ < j₂ := (embedAvoidTwo_strictMono R I hRI).lt_iff_lt.mp hlt
      exact ⟨⟨j₁, j₂⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩⟩,
        Prod.ext hj₁ hj₂⟩
    · intro _ _; rfl
  -- Algebraic identities for the `(R, I)` and `(R, J) * (I, J)` factors
  have hRI_alg : (1 - 2 * t⁻¹) * (1 - 2 * t) * (t⁻¹ * (1 - t⁻¹) - t * (1 - t)) =
      -((t - 2) * (1 - 2 * t) * (1 - t ^ 2) * (1 - t * (1 - t)) / t ^ 3) := by
    field_simp [ht]; ring
  have hRJ_IJ_alg : ∀ w : F,
      (t⁻¹ * (1 - t⁻¹) - w * (1 - w)) * (t * (1 - t) - w * (1 - w)) =
      ((t - w) * (t + w - 1) * (1 - t * w) * (1 - t * (1 - w))) / t ^ 2 := by
    intro w; field_simp [ht]; ring
  -- Track signs cleanly as elements of `{1, -1} ⊆ ℤ`
  let sgn (b : Bool) : ℤ := if b then -1 else 1
  have hsgn_pm : ∀ b, sgn b = 1 ∨ sgn b = -1 := fun b => by cases b <;> simp [sgn]
  have hmul_pm : ∀ s₁ s₂ : ℤ, (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
      s₁ * s₂ = 1 ∨ s₁ * s₂ = -1 := by
    intro s₁ s₂ h1 h2; rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> norm_num
  have hprod_pm : ∀ (f : Fin m → ℤ), (∀ j, f j = 1 ∨ f j = -1) →
      (∏ j : Fin m, f j) = 1 ∨ (∏ j : Fin m, f j) = -1 := by
    intro f hf
    have hgen : ∀ S : Finset (Fin m), (∏ j ∈ S, f j) = 1 ∨ (∏ j ∈ S, f j) = -1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => left; simp
      | insert a S ha ih => rw [Finset.prod_insert ha]; exact hmul_pm _ _ (hf a) ih
    exact hgen Finset.univ
  let sJ (j : Fin m) : ℤ :=
    sgn (decide (embedAvoidTwo R I hRI j < R)) * sgn (decide (embedAvoidTwo R I hRI j < I))
  let sTot : ℤ :=
    (-1) * sgn εR * sgn εI * sgn (decide (I < R)) * ∏ j : Fin m, sJ j
  have hsTot_pm : sTot = 1 ∨ sTot = -1 := by
    refine hmul_pm _ _ (hmul_pm _ _ (hmul_pm _ _ (hmul_pm _ _ (Or.inr rfl) (hsgn_pm _))
      (hsgn_pm _)) (hsgn_pm _)) (hprod_pm sJ fun j => hmul_pm _ _ (hsgn_pm _) (hsgn_pm _))
  refine ⟨sTot, hsTot_pm, ?_⟩
  rw [heval_delta v, heval_delta y, hprod1, hprod_sigma, hS_union,
    Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_union hd3,
    Finset.prod_singleton, Finset.prod_image (fun a _ b _ h => hpRJ_inj h),
    Finset.prod_image (fun a _ b _ h => hpIJ_inj h), hS_JJ_prod]
  have h12_RI : (1 - 2 * v R) * (1 - 2 * v I) =
      (sgn εR : F) * (sgn εI : F) * ((1 - 2 * t⁻¹) * (1 - 2 * t)) := by
    rw [hvR_eq, hvI_eq, h12 εR t⁻¹, h12 εI t]
    cases εR <;> cases εI <;> simp [sgn] <;> ring
  have hpRI_val : pairVal pRI.1 pRI.2 = (sgn (decide (I < R)) : F) * (t⁻¹ * (1 - t⁻¹) - t * (1 - t)) := by
    dsimp only [pRI, pairVal]
    rcases lt_or_gt_of_ne hRI with h | h
    · have hnot : ¬ (I < R) := not_lt.mpr (le_of_lt h)
      simp only [h, ↓reduceIte, hnot, decide_false, sgn, Bool.false_eq_true, Int.cast_one, one_mul,
        hzR, hzI]
    · have hnot : ¬ (R < I) := not_lt.mpr (le_of_lt h)
      simp only [h, ↓reduceIte, hnot, decide_true, sgn, Int.cast_neg, Int.cast_one, hzR, hzI]
      ring
  have hpJ_prod :
      (∏ j : Fin m, pairVal (pRJ j).1 (pRJ j).2) * (∏ j : Fin m, pairVal (pIJ j).1 (pIJ j).2) =
      ((∏ j : Fin m, sJ j : ℤ) : F) *
      ∏ j : Fin m, ((t - y j) * (t + y j - 1) * (1 - t * y j) * (1 - t * (1 - y j))) / t ^ 2 := by
    rw [← Finset.prod_mul_distrib, Int.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hne := embedAvoidTwo_ne R I hRI j
    have hRJ_v : pairVal (pRJ j).1 (pRJ j).2 =
        (sgn (decide (embedAvoidTwo R I hRI j < R)) : F) * (t⁻¹ * (1 - t⁻¹) - y j * (1 - y j)) := by
      dsimp only [pRJ, pairVal, y]
      rcases lt_or_gt_of_ne hne.1 with h | h
      · have hnot : ¬ (R < embedAvoidTwo R I hRI j) := not_lt.mpr (le_of_lt h)
        simp only [h, hnot, ↓reduceIte, decide_true, sgn, Int.cast_neg, Int.cast_one, hzR]; ring
      · have hnot : ¬ (embedAvoidTwo R I hRI j < R) := not_lt.mpr (le_of_lt h)
        simp only [h, hnot, ↓reduceIte, decide_false, sgn, Bool.false_eq_true, Int.cast_one, one_mul, hzR]
    have hIJ_v : pairVal (pIJ j).1 (pIJ j).2 =
        (sgn (decide (embedAvoidTwo R I hRI j < I)) : F) * (t * (1 - t) - y j * (1 - y j)) := by
      dsimp only [pIJ, pairVal, y]
      rcases lt_or_gt_of_ne hne.2 with h | h
      · have hnot : ¬ (I < embedAvoidTwo R I hRI j) := not_lt.mpr (le_of_lt h)
        simp only [h, hnot, ↓reduceIte, decide_true, sgn, Int.cast_neg, Int.cast_one, hzI]; ring
      · have hnot : ¬ (embedAvoidTwo R I hRI j < I) := not_lt.mpr (le_of_lt h)
        simp only [h, hnot, ↓reduceIte, decide_false, sgn, Bool.false_eq_true, Int.cast_one, one_mul, hzI]
    rw [hRJ_v, hIJ_v]
    simp only [sJ, Int.cast_mul]
    rw [← hRJ_IJ_alg (y j)]
    ring
  rw [h12_RI, hpRI_val]
  calc ((sgn εR : F) * (sgn εI : F) * ((1 - 2 * t⁻¹) * (1 - 2 * t)) * ∏ j : Fin m, (1 - 2 * y j)) *
        ((sgn (decide (I < R)) : F) * (t⁻¹ * (1 - t⁻¹) - t * (1 - t)) *
          ((∏ j : Fin m, pairVal (pRJ j).1 (pRJ j).2) *
            ((∏ j : Fin m, pairVal (pIJ j).1 (pIJ j).2) *
              ∏ j₁ : Fin m, ∏ j₂ ∈ Finset.univ.filter (fun j₂ : Fin m => j₁ < j₂),
                (y j₁ * (1 - y j₁) - y j₂ * (1 - y j₂)))))
      = ((sgn εR : F) * (sgn εI : F) * (sgn (decide (I < R)) : F)) *
        ((1 - 2 * t⁻¹) * (1 - 2 * t) * (t⁻¹ * (1 - t⁻¹) - t * (1 - t))) *
        ((∏ j : Fin m, pairVal (pRJ j).1 (pRJ j).2) * (∏ j : Fin m, pairVal (pIJ j).1 (pIJ j).2)) *
        ((∏ j : Fin m, (1 - 2 * y j)) *
          ∏ j₁ : Fin m, ∏ j₂ ∈ Finset.univ.filter (fun j₂ : Fin m => j₁ < j₂),
            (y j₁ * (1 - y j₁) - y j₂ * (1 - y j₂))) := by ring
    _ = (sTot : F) * ((t - 2) * (1 - 2 * t) * (1 - t ^ 2) * (1 - t * (1 - t)) / t ^ 3) *
        (∏ j : Fin m, ((t - y j) * (t + y j - 1) * (1 - t * y j) * (1 - t * (1 - y j))) / t ^ 2) *
        ((∏ j : Fin m, (1 - 2 * y j)) *
          ∏ j₁ : Fin m, ∏ j₂ ∈ Finset.univ.filter (fun j₂ : Fin m => j₁ < j₂),
            (y j₁ * (1 - y j₁) - y j₂ * (1 - y j₂))) := by
        rw [hRI_alg, hpJ_prod]
        simp only [sTot, Int.cast_mul, Int.cast_neg, Int.cast_one]
        ring

/-- Evaluating `evalZ (polyOmega (m + 2))` at any vector `v : Fin (m + 2) → F` satisfying
`flipExpr εR (v R) = t⁻¹` and `flipExpr εI (v I) = t` (`t ≠ 0`). -/
lemma polyOmega_eval_at_inv {F : Type*} [Field F] {m : ℕ} (R I : Fin (m + 2)) (hRI : R ≠ I)
    (εR εI : Bool) (v : Fin (m + 2) → F) {t : F} (ht : t ≠ 0)
    (hvR : flipExpr εR (v R) = t⁻¹) (hvI : flipExpr εI (v I) = t) :
    MvPolynomial.eval₂ (Int.castRingHom F) v (evalZ (polyOmega (m + 2))) =
      (∏ j : Fin m,
        ((1 - (1 - t) * v (embedAvoidTwo R I hRI j)) *
         (1 - (1 - t) * (1 - v (embedAvoidTwo R I hRI j)))) / t) *
      MvPolynomial.eval₂ (Int.castRingHom F) (fun j => v (embedAvoidTwo R I hRI j))
        (evalZ (polyOmega m)) := by
  let y : Fin m → F := fun j => v (embedAvoidTwo R I hRI j)
  rw [eval₂_evalZ, eval₂_evalZ]
  -- Build permutation `σ : Equiv.Perm (Fin (m + 2))` with `σ 0 = R`, `σ 1 = I`, `σ j.succ.succ = embedAvoidTwo j`
  let f : Fin (m + 2) → Fin (m + 2) :=
    Fin.cases R (Fin.cases I (embedAvoidTwo R I hRI))
  have hf0 : f 0 = R := rfl
  have hf1 : f (Fin.succ 0) = I := rfl
  have hfj : ∀ j : Fin m, f j.succ.succ = embedAvoidTwo R I hRI j := fun _ => rfl
  have hf_inj : Function.Injective f := by
    intro a b
    refine Fin.cases ?_ (fun a1 => ?_) a <;> refine Fin.cases ?_ (fun b1 => ?_) b
    · intro _; rfl
    · refine Fin.cases (fun h => by rw [hf0, hf1] at h; exact absurd h hRI)
        (fun j h => by rw [hf0, hfj] at h; exact absurd h.symm (embedAvoidTwo_ne R I hRI j).1) b1
    · refine Fin.cases (fun h => by rw [hf1, hf0] at h; exact absurd h.symm hRI)
        (fun j h => by rw [hfj, hf0] at h; exact absurd h (embedAvoidTwo_ne R I hRI j).1) a1
    · refine Fin.cases ?_ (fun a2 => ?_) a1 <;> refine Fin.cases ?_ (fun b2 => ?_) b1
      · intro _; rfl
      · intro h; rw [hf1, hfj] at h; exact absurd h.symm (embedAvoidTwo_ne R I hRI b2).2
      · intro h; rw [hfj, hf1] at h; exact absurd h (embedAvoidTwo_ne R I hRI a2).2
      · intro h; rw [hfj, hfj] at h
        exact congrArg Fin.succ (congrArg Fin.succ ((embedAvoidTwo R I hRI).injective h))
  let σ : Equiv.Perm (Fin (m + 2)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hσ0 : σ 0 = R := rfl
  have hσ1 : σ (Fin.succ 0) = I := rfl
  have hσj : ∀ j : Fin m, σ j.succ.succ = embedAvoidTwo R I hRI j := fun _ => rfl
  have hsym : evalZAt v (polyOmega (m + 2)) = evalZAt (v ∘ σ) (polyOmega (m + 2)) := by
    unfold evalZAt
    have hren := polyOmega_isSymmetric (m + 2) σ
    conv_lhs => rw [← hren]
    rw [MvPolynomial.eval₂_rename]
    rfl
  have hv_comp : evalZAt (v ∘ σ) (polyOmega (m + 2)) =
      evalZAt (Fin.cons t⁻¹ (Fin.cons t y)) (polyOmega (m + 2)) := by
    have hzR : v R * (1 - v R) = t⁻¹ * (1 - t⁻¹) := by
      cases εR <;> simp only [flipExpr, Bool.false_eq_true, ↓reduceIte] at hvR
      · rw [hvR]
      · have : v R = 1 - t⁻¹ := by linear_combination -hvR
        rw [this]; ring
    have hzI : v I * (1 - v I) = t * (1 - t) := by
      cases εI <;> simp only [flipExpr, Bool.false_eq_true, ↓reduceIte] at hvI
      · rw [hvI]
      · have : v I = 1 - t := by linear_combination -hvI
        rw [this]; ring
    unfold evalZAt
    congr 1; ext i
    refine Fin.cases ?_ (fun i1 => Fin.cases ?_ (fun j => ?_) i1) i
    · dsimp only [Function.comp_apply]; rw [hσ0, Fin.cons_zero]; exact hzR
    · dsimp only [Function.comp_apply]; rw [hσ1, Fin.cons_succ, Fin.cons_zero]; exact hzI
    · dsimp only [Function.comp_apply, y]; rw [hσj, Fin.cons_succ, Fin.cons_succ]
  rw [hsym, hv_comp]
  have huniv := polyOmega_eval_inv_pair_universal y ht
  apply mul_left_cancel₀ (pow_ne_zero m ht)
  rw [huniv]
  have hpm : t ^ m * ∏ j : Fin m, ((1 - (1 - t) * y j) * (1 - (1 - t) * (1 - y j)) / t) =
      ∏ j : Fin m, (1 - (1 - t) * y j) * (1 - (1 - t) * (1 - y j)) := by
    have h1 : t ^ m = ∏ _j : Fin m, t := by simp
    rw [h1, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => mul_div_cancel₀ _ ht
  rw [← mul_assoc, hpm, mul_comm]

/-! ## Part 4: Basic Nonzero/Distinctness Lemmas and Zeilberger Act III (Magog Averaging) -/

lemma ratX_ne_zero {k : ℕ} (i : Fin k) : (ratX i : RatField k) ≠ 0 := by
  intro h0
  have h1 : (X i : MvPolynomial (Fin k) ℚ) = 0 :=
    (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (RatField k)) (by rw [map_zero]; exact h0)
  have h2 := congrArg (MvPolynomial.eval (fun _ => (1 : ℚ))) h1
  simp at h2

lemma one_sub_ratX_ne_zero {k : ℕ} (i : Fin k) : (1 - ratX i : RatField k) ≠ 0 := by
  intro h0
  have h1 : (1 - X i : MvPolynomial (Fin k) ℚ) = 0 :=
    (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (RatField k))
      (by rw [map_sub, map_one, map_zero]; exact h0)
  have h2 := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h1
  simp at h2

lemma ratX_injective {k : ℕ} : Function.Injective (ratX (k := k)) := by
  intro i j hij
  have h1 : (X i : MvPolynomial (Fin k) ℚ) = X j :=
    (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (RatField k)) hij
  have h2 := congrArg (MvPolynomial.eval (fun t : Fin k => if t = i then (1 : ℚ) else 0)) h1
  simp only [eval_X, ↓reduceIte] at h2
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at h2
  exact one_ne_zero h2

/-- Helper: splitting a strictly ordered pair product `∏_{p < q} f p q` around one coordinate `R`. -/
lemma prod_pairs_split_one {A : Type*} [CommMonoid A] {m : ℕ} (R : Fin (m + 1))
    (f : Fin (m + 1) → Fin (m + 1) → A) :
    (∏ p : Fin (m + 1), ∏ q ∈ Finset.univ.filter (fun q : Fin (m + 1) => p < q), f p q) =
      (∏ j : Fin m, if R.succAbove j < R then f (R.succAbove j) R else f R (R.succAbove j)) *
      (∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b : Fin m => a < b),
        f (R.succAbove a) (R.succAbove b)) := by
  let P_all : Finset (Fin (m + 1) × Fin (m + 1)) := Finset.univ.filter (fun pq => pq.1 < pq.2)
  have hL : (∏ p : Fin (m + 1), ∏ q ∈ Finset.univ.filter (fun q : Fin (m + 1) => p < q), f p q) =
      ∏ pq ∈ P_all, f pq.1 pq.2 := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2⟩
    · intro x₁ _ x₂ _ h; cases x₁; cases x₂; cases h; rfl
    · intro pq hpq
      exact ⟨⟨pq.1, pq.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpq).2⟩⟩, rfl⟩
    · intro _ _; rfl
  let S_R : Finset (Fin (m + 1) × Fin (m + 1)) := P_all.filter (fun pq => pq.1 = R ∨ pq.2 = R)
  let S_noR : Finset (Fin (m + 1) × Fin (m + 1)) := P_all.filter (fun pq => pq.1 ≠ R ∧ pq.2 ≠ R)
  have hunion : P_all = S_R ∪ S_noR := by
    ext pq; simp only [S_R, S_noR, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : pq.1 = R <;> by_cases h2 : pq.2 = R <;> simp [h1, h2]
  have hdisj : Disjoint S_R S_noR := by
    rw [Finset.disjoint_left]; intro pq h1 h2
    have ha := (Finset.mem_filter.mp h1).2
    have hb := (Finset.mem_filter.mp h2).2
    rcases ha with h | h
    · exact hb.1 h
    · exact hb.2 h
  rw [hL, hunion, Finset.prod_union hdisj]
  congr 1
  · symm
    refine Finset.prod_bij
      (fun j _ => if R.succAbove j < R then (R.succAbove j, R) else (R, R.succAbove j))
      ?_ ?_ ?_ ?_
    · intro j _
      have hne := Fin.succAbove_ne R j
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ite_eq_left hlt]; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Or.inr rfl⟩
      · rw [ite_eq_right (not_lt.mpr (le_of_lt hgt))]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Or.inl rfl⟩
    · intro j₁ _ j₂ _ h
      split_ifs at h with c1 c2 c2
      · exact Fin.succAbove_right_injective (Prod.mk.inj h).1
      · exact absurd (Prod.mk.inj h).1 (Fin.succAbove_ne R j₁)
      · exact absurd (Prod.mk.inj h).1.symm (Fin.succAbove_ne R j₂)
      · exact Fin.succAbove_right_injective (Prod.mk.inj h).2
    · intro pq hpq
      have hlt : pq.1 < pq.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpq).1).2
      rcases (Finset.mem_filter.mp hpq).2 with h1 | h2
      · have hne2 : pq.2 ≠ R := by rw [h1] at hlt; exact ne_of_gt hlt
        refine ⟨finRemove R pq.2 hne2, Finset.mem_univ _, ?_⟩
        rw [succAbove_finRemove, ite_eq_right (not_lt.mpr (le_of_lt (by rw [← h1]; exact hlt)))]
        exact Prod.ext h1.symm rfl
      · have hne1 : pq.1 ≠ R := by rw [h2] at hlt; exact ne_of_lt hlt
        refine ⟨finRemove R pq.1 hne1, Finset.mem_univ _, ?_⟩
        rw [succAbove_finRemove, ite_eq_left (by rw [← h2]; exact hlt)]
        exact Prod.ext rfl h2.symm
    · intro j _; split_ifs <;> rfl
  · symm
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun ab _ => (R.succAbove ab.1, R.succAbove ab.2)) ?_ ?_ ?_ ?_
    · intro ab hab
      have hlt : ab.1 < ab.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hab).2).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, R.strictMono_succAbove hlt⟩,
          Fin.succAbove_ne R ab.1, Fin.succAbove_ne R ab.2⟩
    · intro a _ b _ h
      cases a; cases b
      have h1 := Fin.succAbove_right_injective (Prod.mk.inj h).1
      have h2 := Fin.succAbove_right_injective (Prod.mk.inj h).2
      subst h1; subst h2; rfl
    · intro pq hpq
      have hlt : pq.1 < pq.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpq).1).2
      have hne := (Finset.mem_filter.mp hpq).2
      let a := finRemove R pq.1 hne.1
      let b := finRemove R pq.2 hne.2
      have hlt' : a < b := by
        apply R.strictMono_succAbove.lt_iff_lt.mp
        rw [succAbove_finRemove, succAbove_finRemove]; exact hlt
      exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩⟩,
        Prod.ext (succAbove_finRemove R pq.1 hne.1) (succAbove_finRemove R pq.2 hne.2)⟩
    · intro _ _; rfl

/-- Helper: splitting a strictly ordered pair product on `Fin (m + 2) \ {R}` around a second
coordinate `I ≠ R`. -/
lemma prod_pairs_split_second {A : Type*} [CommMonoid A] {m : ℕ} (R I : Fin (m + 2)) (hRI : R ≠ I)
    (f : Fin (m + 2) → Fin (m + 2) → A) :
    (∏ a : Fin (m + 1), ∏ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => a < b),
        f (R.succAbove a) (R.succAbove b)) =
      (∏ r : Fin m, if embedAvoidTwo R I hRI r < I then f (embedAvoidTwo R I hRI r) I
        else f I (embedAvoidTwo R I hRI r)) *
      (∏ r₁ : Fin m, ∏ r₂ ∈ Finset.univ.filter (fun r₂ : Fin m => r₁ < r₂),
        f (embedAvoidTwo R I hRI r₁) (embedAvoidTwo R I hRI r₂)) := by
  let jI : Fin (m + 1) := finRemove R I hRI.symm
  have hjI : R.succAbove jI = I := succAbove_finRemove R I hRI.symm
  rw [prod_pairs_split_one jI (fun a b => f (R.succAbove a) (R.succAbove b))]
  -- Relate `R.succAbove ∘ jI.succAbove` to `embedAvoidTwo R I hRI` (both are the unique order embedding!)
  have hemb : ∀ r : Fin m, R.succAbove (jI.succAbove r) = embedAvoidTwo R I hRI r := by
    have hcard : ((Finset.univ.erase R).erase I).card = m := by
      have hI : I ∈ Finset.univ.erase R := Finset.mem_erase.mpr ⟨hRI.symm, Finset.mem_univ I⟩
      rw [Finset.card_erase_of_mem hI, Finset.card_erase_of_mem (Finset.mem_univ R), Finset.card_fin]
      omega
    have huniq := Finset.orderEmbOfFin_unique (s := (Finset.univ.erase R).erase I) hcard
      (f := fun r : Fin m => R.succAbove (jI.succAbove r))
      (fun r => by
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨Fin.succAbove_ne R _, Finset.mem_univ _⟩⟩
        intro h
        rw [← hjI] at h
        exact Fin.succAbove_ne jI r (Fin.succAbove_right_injective h))
      (R.strictMono_succAbove.comp jI.strictMono_succAbove)
    intro r
    exact congrFun huniq r
  congr 1
  · refine Finset.prod_congr rfl fun r _ => ?_
    have hlt_iff : jI.succAbove r < jI ↔ embedAvoidTwo R I hRI r < I :=
      calc jI.succAbove r < jI
          ↔ R.succAbove (jI.succAbove r) < R.succAbove jI := R.strictMono_succAbove.lt_iff_lt.symm
        _ ↔ embedAvoidTwo R I hRI r < I := by rw [hemb r, hjI]
    simp only [hemb r, hjI, hlt_iff]
  · refine Finset.prod_congr rfl fun r₁ _ => Finset.prod_congr rfl fun r₂ _ => ?_
    rw [hemb r₁, hemb r₂]

/-- Mapping coefficients preserves or lowers individual variable degree. -/
lemma degreeOf_map_int_rat_le {k : ℕ} (j : Fin k) (p : MvPolynomial (Fin k) ℤ) :
    (MvPolynomial.map (Int.castRingHom ℚ) p).degreeOf j ≤ p.degreeOf j := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  intro d hd
  exact Finset.le_sup (f := fun s : Fin k →₀ ℕ => s j)
    (MvPolynomial.support_map_subset (f := Int.castRingHom ℚ) (p := p) hd)

lemma degreeOf_two_rat {k : ℕ} (i : Fin k) : (2 : MvPolynomial (Fin k) ℚ).degreeOf i = 0 := by
  rw [← map_ofNat MvPolynomial.C 2]; simp

lemma degreeOf_intCast_rat {k : ℕ} (i : Fin k) (s : ℤ) :
    ((s : MvPolynomial (Fin k) ℚ)).degreeOf i = 0 := by
  rw [← map_intCast (MvPolynomial.C (R := ℚ) (σ := Fin k)) s, MvPolynomial.degreeOf_C]

/-- Zero-cutoff Magog integrand `I_0^{Magog}` (eq. (2.5) / Section 3 of `paper.tex`). -/
noncomputable def magogIntegrand0 (n k : ℕ) : RatField k :=
  intPolyToRat (polyDelta k) /
    ((∏ i : Fin k, ratX i ^ (n + k - 1 - i.val) * (1 - ratX i) ^ (n + k + 1)) *
     ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (1 - ratX i * ratX j))

/-- Helper: pole term `FlipInvUnderWB` reduction for a single Magog pole `j : Fin (m + 1)`. -/
lemma magog_pole_term_flipInvUnderWB {m n D : ℕ} (hDn : D + (m + 2) ≤ n) (R : Fin (m + 2))
    (j : Fin (m + 1)) (M : MvPolynomial (Fin (m + 2)) ℚ) (hM : ∀ i, M.degreeOf i ≤ D) :
    let single (i : Fin (m + 2)) : RatField (m + 2) :=
      ratX i ^ (n + (m + 2) - 1 - i.val) * (1 - ratX i) ^ (n + (m + 2) + 1)
    let singleM (u : Fin (m + 1)) : RatField (m + 1) :=
      ratX u ^ (n + (m + 2) - 1 - (R.succAbove u).val) * (1 - ratX u) ^ (n + (m + 2) + 1)
    let QnoR_M : RatField (m + 1) :=
      ∏ a : Fin (m + 1), ∏ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => a < b),
        (1 - ratX a * ratX b)
    let P_del : Polynomial (RatField (m + 1)) :=
      isolateVarPoly R (MvPolynomial.map (Int.castRingHom ℚ) (polyDelta (m + 2)))
    let restM : RatField (m + 1) := (∏ u : Fin (m + 1), singleM u) * QnoR_M
    FlipInvUnderWB R
      ((toRat M *
        embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩
          (P_del.eval (ratX j)⁻¹ /
            (∏ r ∈ Finset.univ.erase j, (1 - ratX r * (ratX j)⁻¹)) * restM⁻¹)) /
        (single R * (1 - ratX (R.succAbove j) * ratX R))) := by
  intro single singleM QnoR_M P_del restM
  let I : Fin (m + 2) := R.succAbove j
  have hRI : R ≠ I := (Fin.succAbove_ne R j).symm
  let v : Fin (m + 2) → RatField (m + 2) := fun t => if t = R then (ratX I)⁻¹ else ratX t
  have hP_eval : embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (P_del.eval (ratX j)⁻¹) =
      MvPolynomial.eval₂ (Int.castRingHom (RatField (m + 2))) v (polyDelta (m + 2)) := by
    dsimp only [P_del]
    rw [isolateVarPoly_eval, MvPolynomial.hom_eval₂, MvPolynomial.eval₂_map]
    have hring : ((embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩).comp
        (algebraMap ℚ (RatField (m + 1)))).comp (Int.castRingHom ℚ) =
        Int.castRingHom (RatField (m + 2)) := RingHom.ext_int _ _
    rw [hring]
    congr 1; ext t
    by_cases ht : t = R
    · subst ht; simp [v, I, embedRat_ratX]
    · simp only [ht, ↓reduceDIte, ↓reduceIte, embedRat_ratX, v]
      congr 1; exact succAbove_finRemove R t ht
  rcases polyDelta_eval_at_inv R I hRI false false v (ratX_ne_zero I)
      (by simp [v, flipExpr]) (by simp [v, hRI.symm, flipExpr]) with ⟨s, _, hdel_eval⟩
  have hv_avoid : ∀ r : Fin m, v (embedAvoidTwo R I hRI r) = ratX (embedAvoidTwo R I hRI r) := by
    intro r; simp [v, (embedAvoidTwo_ne R I hRI r).1]
  have hQ_eval :
      embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩
        (∏ r ∈ Finset.univ.erase j, (1 - ratX r * (ratX j)⁻¹)) =
      ∏ r : Fin m, ((ratX I - ratX (embedAvoidTwo R I hRI r)) / ratX I) := by
    rw [map_prod]
    symm
    refine Finset.prod_bij (fun r _ => finRemove R (embedAvoidTwo R I hRI r) (embedAvoidTwo_ne R I hRI r).1)
      ?_ ?_ ?_ ?_
    · intro r _
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have h1 := congrArg R.succAbove heq
      rw [succAbove_finRemove] at h1
      exact (embedAvoidTwo_ne R I hRI r).2 h1
    · intro r₁ _ r₂ _ h
      have h1 := congrArg R.succAbove h
      rw [succAbove_finRemove, succAbove_finRemove] at h1
      exact (embedAvoidTwo R I hRI).injective h1
    · intro u hu
      have huI : R.succAbove u ≠ I := fun h => (Finset.mem_erase.mp hu).1 (Fin.succAbove_right_injective h)
      rcases embedAvoidTwo_surj R I hRI (R.succAbove u) (Fin.succAbove_ne R u) huI with ⟨r, hr⟩
      refine ⟨r, Finset.mem_univ r, ?_⟩
      apply Fin.succAbove_right_injective (p := R)
      rw [succAbove_finRemove, hr]
    · intro r _
      simp only [map_sub, map_one, map_mul, map_inv₀, embedRat_ratX]
      change (ratX I - ratX (embedAvoidTwo R I hRI r)) / ratX I =
        1 - ratX (R.succAbove (finRemove R (embedAvoidTwo R I hRI r) _)) * (ratX I)⁻¹
      rw [succAbove_finRemove]
      have hI_nz : ratX I ≠ 0 := ratX_ne_zero I
      field_simp [hI_nz]
  let B_avoid : RatField m :=
    intPolyToRat (polyDelta m) /
      ((∏ r : Fin m,
          ratX r ^ (n + (m + 2) - 1 - (embedAvoidTwo R I hRI r).val) *
            (1 - ratX r) ^ (n + (m + 2) + 1)) *
       ∏ r₁ : Fin m, ∏ r₂ ∈ Finset.univ.filter (fun r₂ : Fin m => r₁ < r₂), (1 - ratX r₁ * ratX r₂))
  have hdel_m : MvPolynomial.eval₂ (Int.castRingHom (RatField (m + 2)))
      (fun r => v (embedAvoidTwo R I hRI r)) (polyDelta m) =
      embedRat (embedAvoidTwo R I hRI) (intPolyToRat (polyDelta m)) := by
    have hcomp : (embedRat (embedAvoidTwo R I hRI)).comp (intPolyToRat (k := m)) =
        MvPolynomial.eval₂Hom (Int.castRingHom (RatField (m + 2)))
          (fun r => v (embedAvoidTwo R I hRI r)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [intPolyToRat]
      · intro r; simp [intPolyToRat, embedRat_toRat, MvPolynomial.rename_X, hv_avoid r]
    exact (RingHom.congr_fun hcomp (polyDelta m)).symm
  have hrestM_split :
      embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ restM =
      single I * (∏ r : Fin m, (1 - ratX I * ratX (embedAvoidTwo R I hRI r))) *
        embedRat (embedAvoidTwo R I hRI)
          ((∏ r : Fin m,
              ratX r ^ (n + (m + 2) - 1 - (embedAvoidTwo R I hRI r).val) *
                (1 - ratX r) ^ (n + (m + 2) + 1)) *
           ∏ r₁ : Fin m, ∏ r₂ ∈ Finset.univ.filter (fun r₂ : Fin m => r₁ < r₂), (1 - ratX r₁ * ratX r₂)) := by
    dsimp only [restM]
    rw [map_mul]
    have hS1 : embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (∏ u : Fin (m + 1), singleM u) =
        single I * embedRat (embedAvoidTwo R I hRI)
          (∏ r : Fin m,
            ratX r ^ (n + (m + 2) - 1 - (embedAvoidTwo R I hRI r).val) *
              (1 - ratX r) ^ (n + (m + 2) + 1)) := by
      rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · simp [singleM, single, I, embedRat_ratX]
      · rw [map_prod]
        symm
        refine Finset.prod_bij (fun r _ => finRemove R (embedAvoidTwo R I hRI r) (embedAvoidTwo_ne R I hRI r).1)
          ?_ ?_ ?_ ?_
        · intro r _
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro heq; have h1 := congrArg R.succAbove heq; rw [succAbove_finRemove] at h1
          exact (embedAvoidTwo_ne R I hRI r).2 h1
        · intro r₁ _ r₂ _ h
          have h1 := congrArg R.succAbove h; rw [succAbove_finRemove, succAbove_finRemove] at h1
          exact (embedAvoidTwo R I hRI).injective h1
        · intro u hu
          have huI : R.succAbove u ≠ I := fun h => (Finset.mem_erase.mp hu).1 (Fin.succAbove_right_injective h)
          rcases embedAvoidTwo_surj R I hRI (R.succAbove u) (Fin.succAbove_ne R u) huI with ⟨r, hr⟩
          refine ⟨r, Finset.mem_univ r, ?_⟩
          apply Fin.succAbove_right_injective (p := R); rw [succAbove_finRemove, hr]
        · intro r _
          simp only [singleM, map_mul, map_pow, map_sub, map_one, embedRat_ratX]
          change ratX (embedAvoidTwo R I hRI r) ^ _ * (1 - ratX (embedAvoidTwo R I hRI r)) ^ _ =
            ratX (R.succAbove (finRemove R (embedAvoidTwo R I hRI r) _)) ^ _ *
              (1 - ratX (R.succAbove (finRemove R (embedAvoidTwo R I hRI r) _))) ^ _
          rw [succAbove_finRemove]
    have hQ1 : embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ QnoR_M =
        (∏ r : Fin m, (1 - ratX I * ratX (embedAvoidTwo R I hRI r))) *
          embedRat (embedAvoidTwo R I hRI)
            (∏ r₁ : Fin m, ∏ r₂ ∈ Finset.univ.filter (fun r₂ : Fin m => r₁ < r₂), (1 - ratX r₁ * ratX r₂)) := by
      dsimp only [QnoR_M]
      simp only [map_prod, map_sub, map_one, map_mul, embedRat_ratX]
      change (∏ a : Fin (m + 1), ∏ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => a < b),
          (1 - ratX (R.succAbove a) * ratX (R.succAbove b))) = _
      rw [prod_pairs_split_second R I hRI (fun p q => 1 - ratX p * ratX q)]
      congr 1
      · refine Finset.prod_congr rfl fun r _ => ?_
        split_ifs <;> ring
    rw [hS1, hQ1, map_mul]; ring
  let N_I : MvPolynomial (Fin (m + 2)) ℚ :=
    MvPolynomial.C (s : ℚ) *
      ((X I - 2) * (1 - 2 * X I) * (1 - X I ^ 2) * (1 - X I * (1 - X I))) *
      ∏ r : Fin m,
        (X I + X (embedAvoidTwo R I hRI r) - 1) * (1 - X I * (1 - X (embedAvoidTwo R I hRI r)))
  have hNI_degR : N_I.degreeOf R = 0 := by
    apply Nat.eq_zero_of_le_zero
    have h0X : ∀ t : Fin (m + 2), t ≠ R → (X t : MvPolynomial (Fin (m + 2)) ℚ).degreeOf R = 0 :=
      fun t ht => by simp [MvPolynomial.degreeOf_X, ht.symm]
    have hI0 : (X I : MvPolynomial (Fin (m + 2)) ℚ).degreeOf R = 0 := h0X I hRI.symm
    have hbase0 : ((X I - 2) * (1 - 2 * X I) * (1 - X I ^ 2) * (1 - X I * (1 - X I)) :
        MvPolynomial (Fin (m + 2)) ℚ).degreeOf R = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
      have ha1 : (X I - 2 : MvPolynomial (Fin (m + 2)) ℚ).degreeOf R ≤ 0 :=
        le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (le_of_eq hI0) (by simp [degreeOf_two_rat]))
      have ha2 : (1 - 2 * X I : MvPolynomial (Fin (m + 2)) ℚ).degreeOf R ≤ 0 :=
        le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
          (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by simp [hI0, degreeOf_two_rat])))
      have ha3 : (1 - X I ^ 2 : MvPolynomial (Fin (m + 2)) ℚ).degreeOf R ≤ 0 :=
        le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
          (le_trans (MvPolynomial.degreeOf_pow_le _ _ _) (by simp [hI0])))
      have ha4 : (1 - X I * (1 - X I) : MvPolynomial (Fin (m + 2)) ℚ).degreeOf R ≤ 0 :=
        le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
          (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by
            have : (1 - X I : MvPolynomial (Fin (m + 2)) ℚ).degreeOf R ≤ 0 :=
              le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp) (le_of_eq hI0))
            omega)))
      have ha12 := le_trans (MvPolynomial.degreeOf_mul_le R _ _) (Nat.add_le_add ha1 ha2)
      have ha123 := le_trans (MvPolynomial.degreeOf_mul_le R _ _) (Nat.add_le_add ha12 ha3)
      omega
    have hprod0 : (∏ r : Fin m,
        ((X I + X (embedAvoidTwo R I hRI r) - 1) *
          (1 - X I * (1 - X (embedAvoidTwo R I hRI r))) : MvPolynomial (Fin (m + 2)) ℚ)).degreeOf R = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine le_trans (MvPolynomial.degreeOf_prod_le _ _ _) ?_
      have hzero : ∀ r : Fin m,
          (((X I + X (embedAvoidTwo R I hRI r) - 1) *
            (1 - X I * (1 - X (embedAvoidTwo R I hRI r))) : MvPolynomial (Fin (m + 2)) ℚ)).degreeOf R = 0 := by
        intro r
        have hJ0 : (X (embedAvoidTwo R I hRI r) : MvPolynomial (Fin (m + 2)) ℚ).degreeOf R = 0 :=
          h0X _ (embedAvoidTwo_ne R I hRI r).1
        apply Nat.eq_zero_of_le_zero
        refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
        have h1 : (X I + X (embedAvoidTwo R I hRI r) - 1 : MvPolynomial (Fin (m + 2)) ℚ).degreeOf R ≤ 0 :=
          le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le
            (le_trans (MvPolynomial.degreeOf_add_le _ _ _) (max_le (le_of_eq hI0) (le_of_eq hJ0))) (by simp))
        have h2 : (1 - X I * (1 - X (embedAvoidTwo R I hRI r)) : MvPolynomial (Fin (m + 2)) ℚ).degreeOf R ≤ 0 :=
          le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
            (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by
              have : (1 - X (embedAvoidTwo R I hRI r) : MvPolynomial (Fin (m + 2)) ℚ).degreeOf R ≤ 0 :=
                le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp) (le_of_eq hJ0))
              omega)))
        omega
      simp [hzero]
    refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
    refine le_trans (Nat.add_le_add (MvPolynomial.degreeOf_mul_le _ _ _) (le_of_eq hprod0)) ?_
    simp [hbase0, degreeOf_intCast_rat]
  have hNI_degI : N_I.degreeOf I ≤ 6 + 2 * m := by
    have hI1 : (X I : MvPolynomial (Fin (m + 2)) ℚ).degreeOf I = 1 := by simp
    have hbase6 : ((X I - 2) * (1 - 2 * X I) * (1 - X I ^ 2) * (1 - X I * (1 - X I)) :
        MvPolynomial (Fin (m + 2)) ℚ).degreeOf I ≤ 6 := by
      have ha1 : (X I - 2 : MvPolynomial (Fin (m + 2)) ℚ).degreeOf I ≤ 1 :=
        le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (le_of_eq hI1) (by simp [degreeOf_two_rat]))
      have ha2 : (1 - 2 * X I : MvPolynomial (Fin (m + 2)) ℚ).degreeOf I ≤ 1 :=
        le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
          (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by simp [hI1, degreeOf_two_rat])))
      have ha3 : (1 - X I ^ 2 : MvPolynomial (Fin (m + 2)) ℚ).degreeOf I ≤ 2 :=
        le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
          (le_trans (MvPolynomial.degreeOf_pow_le _ _ _) (by simp [hI1])))
      have ha4 : (1 - X I * (1 - X I) : MvPolynomial (Fin (m + 2)) ℚ).degreeOf I ≤ 2 :=
        le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
          (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by
            have : (1 - X I : MvPolynomial (Fin (m + 2)) ℚ).degreeOf I ≤ 1 :=
              le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp) (le_of_eq hI1))
            omega)))
      have ha12 := le_trans (MvPolynomial.degreeOf_mul_le I _ _) (Nat.add_le_add ha1 ha2)
      have ha123 := le_trans (MvPolynomial.degreeOf_mul_le I _ _) (Nat.add_le_add ha12 ha3)
      exact le_trans (MvPolynomial.degreeOf_mul_le I _ _) (Nat.add_le_add ha123 ha4)
    have hprod2 : (∏ r : Fin m,
        ((X I + X (embedAvoidTwo R I hRI r) - 1) *
          (1 - X I * (1 - X (embedAvoidTwo R I hRI r))) : MvPolynomial (Fin (m + 2)) ℚ)).degreeOf I ≤ 2 * m := by
      refine le_trans (MvPolynomial.degreeOf_prod_le _ _ _) ?_
      have hterm2 : ∀ r : Fin m,
          (((X I + X (embedAvoidTwo R I hRI r) - 1) *
            (1 - X I * (1 - X (embedAvoidTwo R I hRI r))) : MvPolynomial (Fin (m + 2)) ℚ)).degreeOf I ≤ 2 := by
        intro r
        have hJ0 : (X (embedAvoidTwo R I hRI r) : MvPolynomial (Fin (m + 2)) ℚ).degreeOf I = 0 := by
          simp [MvPolynomial.degreeOf_X, (embedAvoidTwo_ne R I hRI r).2.symm]
        have h1 : (X I + X (embedAvoidTwo R I hRI r) - 1 : MvPolynomial (Fin (m + 2)) ℚ).degreeOf I ≤ 1 :=
          le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le
            (le_trans (MvPolynomial.degreeOf_add_le _ _ _) (max_le (le_of_eq hI1) (by omega))) (by simp))
        have h2 : (1 - X I * (1 - X (embedAvoidTwo R I hRI r)) : MvPolynomial (Fin (m + 2)) ℚ).degreeOf I ≤ 1 :=
          le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
            (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by
              have : (1 - X (embedAvoidTwo R I hRI r) : MvPolynomial (Fin (m + 2)) ℚ).degreeOf I ≤ 0 :=
                le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp) (le_of_eq hJ0))
              omega)))
        exact le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (Nat.add_le_add h1 h2)
      calc ∑ r : Fin m, _ ≤ ∑ _r : Fin m, 2 := Finset.sum_le_sum fun r _ => hterm2 r
        _ = 2 * m := by simp [mul_comm]
    refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
    have h1 : (MvPolynomial.C (s : ℚ) *
        ((X I - 2) * (1 - 2 * X I) * (1 - X I ^ 2) * (1 - X I * (1 - X I))) :
        MvPolynomial (Fin (m + 2)) ℚ).degreeOf I ≤ 6 :=
      le_trans (MvPolynomial.degreeOf_mul_le I (MvPolynomial.C (s : ℚ)) _)
        (by rw [MvPolynomial.degreeOf_C, zero_add]; exact hbase6)
    omega
  have hpole_eq :
      (toRat M *
        embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩
          (P_del.eval (ratX j)⁻¹ /
            (∏ r ∈ Finset.univ.erase j, (1 - ratX r * (ratX j)⁻¹)) * restM⁻¹)) /
        (single R * (1 - ratX (R.succAbove j) * ratX R)) =
      (toRat (M * N_I) /
        (ratX R ^ (n + (m + 2) - 1 - R.val) * (1 - ratX R) ^ (n + (m + 2) + 1) *
         ratX I ^ (n + 2 * (m + 2) - I.val) * (1 - ratX I) ^ (n + (m + 2) + 1) *
         (1 - ratX R * ratX I))) *
        embedRat (embedAvoidTwo R I hRI) B_avoid := by
    have hcancel_prod :
        (∏ r : Fin m,
          ((ratX I - ratX (embedAvoidTwo R I hRI r)) *
           (ratX I + ratX (embedAvoidTwo R I hRI r) - 1) *
           (1 - ratX I * ratX (embedAvoidTwo R I hRI r)) *
           (1 - ratX I * (1 - ratX (embedAvoidTwo R I hRI r)))) / ratX I ^ 2) /
        ((∏ r : Fin m, ((ratX I - ratX (embedAvoidTwo R I hRI r)) / ratX I)) *
         (∏ r : Fin m, (1 - ratX I * ratX (embedAvoidTwo R I hRI r)))) =
        (∏ r : Fin m,
          (ratX I + ratX (embedAvoidTwo R I hRI r) - 1) *
            (1 - ratX I * (1 - ratX (embedAvoidTwo R I hRI r)))) / ratX I ^ m := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      have hpm : ratX I ^ m = ∏ _r : Fin m, ratX I := by simp
      rw [hpm, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hI_nz : ratX I ≠ 0 := ratX_ne_zero I
      have hsub_nz : ratX I - ratX (embedAvoidTwo R I hRI r) ≠ 0 := by
        intro h0
        have heq : ratX I = ratX (embedAvoidTwo R I hRI r) := sub_eq_zero.mp h0
        exact (embedAvoidTwo_ne R I hRI r).2 (ratX_injective heq).symm
      have h1m_nz : 1 - ratX I * ratX (embedAvoidTwo R I hRI r) ≠ 0 := by
        intro h0
        have h1 : (1 - X I * X (embedAvoidTwo R I hRI r) : MvPolynomial (Fin (m + 2)) ℚ) = 0 :=
          (IsFractionRing.injective (MvPolynomial (Fin (m + 2)) ℚ) (RatField (m + 2)))
            (by simpa [map_sub, map_mul, map_one] using h0)
        have h2 := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h1
        simp only [map_sub, map_mul, map_one, eval_X, map_zero] at h2; norm_num at h2
      field_simp [hI_nz, hsub_nz, h1m_nz]
    have hNI_rat : toRat N_I =
        (s : RatField (m + 2)) *
          ((ratX I - 2) * (1 - 2 * ratX I) * (1 - ratX I ^ 2) * (1 - ratX I * (1 - ratX I))) *
          ∏ r : Fin m,
            (ratX I + ratX (embedAvoidTwo R I hRI r) - 1) *
              (1 - ratX I * (1 - ratX (embedAvoidTwo R I hRI r))) := by
      simp [N_I, map_mul, map_prod, map_sub, map_add, map_pow, map_one, map_ofNat]
    have hB_rat : embedRat (embedAvoidTwo R I hRI) B_avoid =
        embedRat (embedAvoidTwo R I hRI) (intPolyToRat (polyDelta m)) /
        embedRat (embedAvoidTwo R I hRI)
          ((∏ r : Fin m,
              ratX r ^ (n + (m + 2) - 1 - (embedAvoidTwo R I hRI r).val) *
                (1 - ratX r) ^ (n + (m + 2) + 1)) *
           ∏ r₁ : Fin m, ∏ r₂ ∈ Finset.univ.filter (fun r₂ : Fin m => r₁ < r₂), (1 - ratX r₁ * ratX r₂)) := by
      simp only [B_avoid, map_div₀]
    rw [map_mul, map_div₀, map_inv₀, hP_eval, hQ_eval, hrestM_split, hdel_eval, hdel_m]
    simp_rw [hv_avoid]
    rw [hB_rat, map_mul toRat, hNI_rat]
    have hexpI : n + 2 * (m + 2) - I.val = (n + (m + 2) - 1 - I.val) + 3 + m := by
      have := I.isLt; omega
    rw [hexpI, pow_add, pow_add]
    let A_prod := ∏ r : Fin m,
      ((ratX I - ratX (embedAvoidTwo R I hRI r)) *
       (ratX I + ratX (embedAvoidTwo R I hRI r) - 1) *
       (1 - ratX I * ratX (embedAvoidTwo R I hRI r)) *
       (1 - ratX I * (1 - ratX (embedAvoidTwo R I hRI r)))) / ratX I ^ 2
    let D1 := ∏ r : Fin m, ((ratX I - ratX (embedAvoidTwo R I hRI r)) / ratX I)
    let D2 := ∏ r : Fin m, (1 - ratX I * ratX (embedAvoidTwo R I hRI r))
    let D_rest := embedRat (embedAvoidTwo R I hRI)
      ((∏ r : Fin m,
          ratX r ^ (n + (m + 2) - 1 - (embedAvoidTwo R I hRI r).val) *
            (1 - ratX r) ^ (n + (m + 2) + 1)) *
       ∏ r₁ : Fin m, ∏ r₂ ∈ Finset.univ.filter (fun r₂ : Fin m => r₁ < r₂), (1 - ratX r₁ * ratX r₂))
    have hstep :
        toRat M *
          ((↑s * ((ratX I - 2) * (1 - 2 * ratX I) * (1 - ratX I ^ 2) * (1 - ratX I * (1 - ratX I)) / ratX I ^ 3) *
            A_prod * embedRat (embedAvoidTwo R I hRI) (intPolyToRat (polyDelta m)) / D1) *
            (single I * D2 * D_rest)⁻¹) /
          (single R * (1 - ratX (R.succAbove j) * ratX R)) =
        (toRat M * ((↑s * ((ratX I - 2) * (1 - 2 * ratX I) * (1 - ratX I ^ 2) * (1 - ratX I * (1 - ratX I)))) *
          (A_prod / (D1 * D2))) /
          (single R * (single I * ratX I ^ 3) * (1 - ratX R * ratX I))) *
        (embedRat (embedAvoidTwo R I hRI) (intPolyToRat (polyDelta m)) / D_rest) := by
      dsimp only [I]; simp only [div_eq_mul_inv, mul_inv]; ring
    change toRat M *
        ((↑s * ((ratX I - 2) * (1 - 2 * ratX I) * (1 - ratX I ^ 2) * (1 - ratX I * (1 - ratX I)) / ratX I ^ 3) *
          A_prod * embedRat (embedAvoidTwo R I hRI) (intPolyToRat (polyDelta m)) / D1) *
          (single I * D2 * D_rest)⁻¹) /
        (single R * (1 - ratX (R.succAbove j) * ratX R)) = _
    rw [hstep, hcancel_prod]
    dsimp only [single, D_rest]
    simp only [div_eq_mul_inv, mul_inv, ← inv_pow]; ring
  rw [hpole_eq]
  have hdeg_R : (M * N_I).degreeOf R ≤ D := by
    have := MvPolynomial.degreeOf_mul_le R M N_I; have := hM R; omega
  have hdeg_I : (M * N_I).degreeOf I ≤ D + 2 * (m + 2) + 2 := by
    have := MvPolynomial.degreeOf_mul_le I M N_I; have := hM I; omega
  exact flipInvUnderWB_twoVar_block R I hRI
    (by have := R.isLt; omega) (by omega) (by have := I.isLt; omega) (by omega)
    false false (M * N_I)
    (by have := R.isLt; have := I.isLt; omega)
    (by have := R.isLt; have := I.isLt; omega) B_avoid

lemma magogIntegrand0_flipInvUnderWB {m n D : ℕ} (hDn : D + (m + 2) ≤ n) (R : Fin (m + 2))
    (M : MvPolynomial (Fin (m + 2)) ℚ) (hM : ∀ i, M.degreeOf i ≤ D) :
    FlipInvUnderWB R (toRat M * magogIntegrand0 n (m + 2)) := by
  let single (i : Fin (m + 2)) : RatField (m + 2) :=
    ratX i ^ (n + (m + 2) - 1 - i.val) * (1 - ratX i) ^ (n + (m + 2) + 1)
  let singleM (j : Fin (m + 1)) : RatField (m + 1) :=
    ratX j ^ (n + (m + 2) - 1 - (R.succAbove j).val) * (1 - ratX j) ^ (n + (m + 2) + 1)
  let QnoR_M : RatField (m + 1) :=
    ∏ a : Fin (m + 1), ∏ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => a < b),
      (1 - ratX a * ratX b)
  let P_del : Polynomial (RatField (m + 1)) :=
    isolateVarPoly R (MvPolynomial.map (Int.castRingHom ℚ) (polyDelta (m + 2)))
  have hP_del_deg : P_del.natDegree ≤ 2 * (m + 2) - 1 := by
    refine le_trans (isolateVarPoly_natDegree_le R _) ?_
    have hmap_deg : (MvPolynomial.map (Int.castRingHom ℚ) (polyDelta (m + 2))).degreeOf R ≤
        (polyDelta (m + 2)).degreeOf R := degreeOf_map_int_rat_le R (polyDelta (m + 2))
    exact le_trans hmap_deg (le_of_eq (degreeOf_polyDelta R))
  rcases poly_simple_pole_pf (F := RatField (m + 1)) (ι := Fin (m + 1))
      (fun j => ratX j) ratX_ne_zero ratX_injective P_del with
    ⟨P_poly, hP_poly_deg, _, hpf⟩
  have hP_poly_le : P_poly.natDegree ≤ m + 2 := by
    have : Fintype.card (Fin (m + 1)) = m + 1 := Fintype.card_fin _
    omega
  have hpf_lift := congrArg (evalRatFuncAtR R) hpf
  simp only [map_div₀, map_add, map_sum, map_prod, map_sub, map_one, map_mul,
    evalRatFuncAtR_poly, evalRatFuncAtR_X, evalRatFuncAtR_C] at hpf_lift
  have hLHS_P : evalPolyAtR R P_del = intPolyToRat (polyDelta (m + 2)) :=
    evalPolyAtR_isolateVarPoly R (MvPolynomial.map (Int.castRingHom ℚ) (polyDelta (m + 2)))
  rw [hLHS_P] at hpf_lift
  have hsingle_split : (∏ i : Fin (m + 2), single i) =
      single R * embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (∏ j : Fin (m + 1), singleM j) := by
    rw [Fin.prod_univ_succAbove _ R]
    congr 1
    simp only [single, singleM, map_prod, map_mul, map_pow, map_sub, map_one, embedRat_ratX]
    rfl
  have hpair_split :
      (∏ p : Fin (m + 2), ∏ q ∈ Finset.univ.filter (fun q : Fin (m + 2) => p < q),
        (1 - ratX p * ratX q)) =
      (∏ j : Fin (m + 1), (1 - ratX (R.succAbove j) * ratX R)) *
        embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ QnoR_M := by
    rw [prod_pairs_split_one R (fun p q => 1 - ratX p * ratX q)]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> ring
    · simp only [QnoR_M, map_prod, map_sub, map_one, map_mul, embedRat_ratX]
      rfl
  have hQR_eq : (∏ j : Fin (m + 1),
      (1 - embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (ratX j) * ratX R)) =
      ∏ j : Fin (m + 1), (1 - ratX (R.succAbove j) * ratX R) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [embedRat_ratX]; rfl
  rw [hQR_eq] at hpf_lift
  let restM : RatField (m + 1) := (∏ j : Fin (m + 1), singleM j) * QnoR_M
  have hdecomp : toRat M * magogIntegrand0 n (m + 2) =
      evalPolyAtR R (isolateVarPoly R M * P_poly * Polynomial.C restM⁻¹) / single R +
      ∑ j : Fin (m + 1),
        (toRat M *
          embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩
            (P_del.eval (ratX j)⁻¹ /
              (∏ r ∈ Finset.univ.erase j, (1 - ratX r * (ratX j)⁻¹)) * restM⁻¹)) /
          (single R * (1 - ratX (R.succAbove j) * ratX R)) := by
    unfold magogIntegrand0
    change toRat M * (intPolyToRat (polyDelta (m + 2)) /
        ((∏ i : Fin (m + 2), single i) *
          ∏ i : Fin (m + 2), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i < j),
            (1 - ratX i * ratX j))) = _
    rw [hsingle_split, hpair_split]
    have hrearr :
        toRat M * (intPolyToRat (polyDelta (m + 2)) /
          (single R * embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (∏ j : Fin (m + 1), singleM j) *
            ((∏ j : Fin (m + 1), (1 - ratX (R.succAbove j) * ratX R)) *
              embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ QnoR_M))) =
        (toRat M / (single R * embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ restM)) *
          (intPolyToRat (polyDelta (m + 2)) / ∏ j : Fin (m + 1), (1 - ratX (R.succAbove j) * ratX R)) := by
      simp only [restM, map_mul, div_eq_mul_inv, mul_inv]; ring
    rw [hrearr, hpf_lift, mul_add, Finset.mul_sum]
    congr 1
    · have h1 : evalPolyAtR R (isolateVarPoly R M * P_poly * Polynomial.C restM⁻¹) =
          toRat M * evalPolyAtR R P_poly * (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ restM)⁻¹ := by
        rw [map_mul, map_mul, evalPolyAtR_isolateVarPoly, evalPolyAtR_C, map_inv₀]
      rw [h1]; simp only [div_eq_mul_inv, mul_inv]; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩
          (P_del.eval (ratX j)⁻¹ / (∏ r ∈ Finset.univ.erase j, (1 - ratX r * (ratX j)⁻¹)) * restM⁻¹) =
          (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (P_del.eval (ratX j)⁻¹) /
            ∏ r ∈ Finset.univ.erase j,
              (1 - embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (ratX r) *
                embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (ratX j)⁻¹)) *
          (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ restM)⁻¹ := by
        simp only [map_mul, map_div₀, map_prod, map_sub, map_one,
          map_inv₀ (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩) restM]
      rw [h1]
      have h2 : embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (ratX j) = ratX (R.succAbove j) :=
        embedRat_ratX _ j
      rw [h2]
      simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hdecomp]
  apply flipInvUnderWB_add
  · have hdeg_poly : (isolateVarPoly R M * P_poly * Polynomial.C restM⁻¹).natDegree ≤ D + (m + 2) := by
      calc (isolateVarPoly R M * P_poly * Polynomial.C restM⁻¹).natDegree
          ≤ (isolateVarPoly R M * P_poly).natDegree + (Polynomial.C restM⁻¹).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ ((isolateVarPoly R M).natDegree + P_poly.natDegree) + 0 :=
            Nat.add_le_add Polynomial.natDegree_mul_le (le_of_eq (Polynomial.natDegree_C restM⁻¹))
        _ ≤ D + (m + 2) := by have := isolateVarPoly_natDegree_le R M; have := hM R; omega
    exact flipInvUnderWB_oneVar_block R (by omega) (by omega) (by have := R.isLt; omega) _ hdeg_poly
  · exact flipInvUnderWB_sum Finset.univ _ fun j _ => magog_pole_term_flipInvUnderWB hDn R j M hM

/-- **Proposition 3.2 (Magog Side, `paper.tex` Section 3)**: for any `D + k ≤ n`, any polynomial
`M` with individual degree `≤ D` in every variable, and any signed permutation `g ∈ W(B_k)`,
`iterRes (wbRatAction g (toRat M * magogIntegrand0 n k)) = iterRes (toRat M * magogIntegrand0 n k)`. -/
theorem prop_3_2_magog_averaging {n k D : ℕ} (hDn : D + k ≤ n)
    (M : MvPolynomial (Fin k) ℚ) (hM : ∀ i, M.degreeOf i ≤ D) (g : WB k) :
    iterRes (wbRatAction g (toRat M * magogIntegrand0 n k)) =
      iterRes (toRat M * magogIntegrand0 n k) := by
  cases k with
  | zero =>
    have hg : g = wbOne 0 := Prod.ext (Equiv.ext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)
    rw [hg, wbRatAction_one]
  | succ k' =>
    -- Express `toRat M * magogIntegrand0 n (k' + 1)` in regular form `P / ((∏ x_i^{e_i}) * Q)`
    let P : MvPolynomial (Fin (k' + 1)) ℚ := M * MvPolynomial.map (Int.castRingHom ℚ) (polyDelta (k' + 1))
    let e : Fin (k' + 1) → ℕ := fun i => n + (k' + 1) - 1 - i.val
    let Q : MvPolynomial (Fin (k' + 1)) ℚ :=
      (∏ i : Fin (k' + 1), (1 - X i) ^ (n + (k' + 1) + 1)) *
      ∏ i : Fin (k' + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (k' + 1) => i < j), (1 - X i * X j)
    have hQ_cc : MvPolynomial.constantCoeff Q ≠ 0 := by
      simp [Q, map_mul, map_prod, map_pow, map_sub, map_one]
    have he : ∀ i : Fin (k' + 1), 1 ≤ e i := fun i => by have := i.isLt; dsimp only [e]; omega
    have hform : toRat M * magogIntegrand0 n (k' + 1) =
        toRat P / ((∏ i : Fin (k' + 1), ratX i ^ e i) * toRat Q) := by
      unfold magogIntegrand0
      simp only [P, Q, e, intPolyToRat, RingHom.comp_apply, map_mul, map_prod, map_pow, map_sub,
        map_one, Finset.prod_mul_distrib]
      ring
    rw [hform]
    refine iterRes_wbAction_eq_of_flipInvUnderWB P Q hQ_cc e he (fun R => ?_) g
    rw [← hform]
    cases k' with
    | zero =>
      -- `k = 1`: no pair product, directly a 1-variable block at `R = 0`
      have hR0 : R = 0 := Fin.ext (by omega)
      subst hR0
      have h1 : toRat M * magogIntegrand0 n 1 =
          evalPolyAtR (0 : Fin 1) (isolateVarPoly 0 P) / (ratX 0 ^ n * (1 - ratX 0) ^ (n + 2)) := by
        rw [hform, evalPolyAtR_isolateVarPoly]
        have hQ1 : toRat Q = (1 - ratX (0 : Fin 1)) ^ (n + 2) := by
          have hemp : Finset.univ.filter (fun j : Fin 1 => (0 : Fin 1) < j) = ∅ := by
            ext j; fin_cases j; simp
          dsimp only [Q]
          rw [Fin.prod_univ_one, Fin.prod_univ_one, hemp, Finset.prod_empty, mul_one]
          simp [ratX]
        rw [Fin.prod_univ_one, hQ1]
        simp [e]
      rw [h1]
      have hP_deg : (isolateVarPoly (0 : Fin 1) P).natDegree ≤ D + 1 := by
        refine le_trans (isolateVarPoly_natDegree_le 0 P) ?_
        change (M * MvPolynomial.map (Int.castRingHom ℚ) (polyDelta 1)).degreeOf (0 : Fin 1) ≤ D + 1
        have h1 := MvPolynomial.degreeOf_mul_le (0 : Fin 1) M (MvPolynomial.map (Int.castRingHom ℚ) (polyDelta 1))
        have h2 := degreeOf_map_int_rat_le (0 : Fin 1) (polyDelta 1)
        have h3 := degreeOf_polyDelta (0 : Fin 1)
        have := hM 0
        omega
      exact flipInvUnderWB_oneVar_block (0 : Fin 1) (by omega) (by omega) (by omega) _ hP_deg
    | succ m =>
      exact magogIntegrand0_flipInvUnderWB hDn R M hM

/-! ## Part 5: Zeilberger Act IV (Gog Averaging and Top-Boundary Vanishing) -/

/-- General-exponent Gog integrand `Φ_k / (∏ x_i^{a_i} (1-x_i)^{b_i} ∏_{i<j} (1-x_i x_j)(1-(1-x_i)x_j))`. -/
noncomputable def gogIntegrandGen (k : ℕ) (a b : Fin k → ℕ) : RatField k :=
  intPolyToRat (polyPhi k) /
    ((∏ i : Fin k, ratX i ^ a i * (1 - ratX i) ^ b i) *
     ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
       (1 - ratX i * ratX j) * (1 - (1 - ratX i) * ratX j))

/-- Zero-cutoff Gog integrand `I_0^{Gog}` (eq. (2.4) / Section 3 of `paper.tex`). -/
noncomputable def gogIntegrand0 (n k : ℕ) : RatField k :=
  gogIntegrandGen k (fun _ => n + 1) (fun i => n + 2 + i.val)

/-- Pole coefficient map `c : Fin (m + 1) × Bool → RatField (m + 1)` for Gog partial fractions at `R`. -/
noncomputable def gogPoleCoeff {m : ℕ} (R : Fin (m + 2)) (jb : Fin (m + 1) × Bool) : RatField (m + 1) :=
  match jb.2 with
  | false => ratX jb.1
  | true => if R.succAbove jb.1 < R then 1 - ratX jb.1 else -ratX jb.1 / (1 - ratX jb.1)

lemma gogPoleCoeff_ne_zero {m : ℕ} (R : Fin (m + 2)) (jb : Fin (m + 1) × Bool) :
    gogPoleCoeff R jb ≠ 0 := by
  rcases jb with ⟨j, b⟩
  cases b
  · exact ratX_ne_zero j
  · dsimp only [gogPoleCoeff]
    split_ifs
    · exact one_sub_ratX_ne_zero j
    · exact div_ne_zero (neg_ne_zero.mpr (ratX_ne_zero j)) (one_sub_ratX_ne_zero j)

lemma gogPoleCoeff_injective {m : ℕ} (R : Fin (m + 2)) :
    Function.Injective (gogPoleCoeff R) := by
  have hx_ne_bar : ∀ i j : Fin (m + 1), (ratX i : RatField (m + 1)) ≠ 1 - ratX j := by
    intro i j h
    have h1 : (X i + X j - 1 : MvPolynomial (Fin (m + 1)) ℚ) = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin (m + 1)) ℚ) (RatField (m + 1))) (by
        simp only [map_sub, map_add, map_one, map_zero]; exact sub_eq_zero.mpr (by linear_combination h))
    have h2 := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h1
    simp only [map_sub, map_add, map_one, eval_X, map_zero] at h2; norm_num at h2
  have hx_ne_neg : ∀ i j : Fin (m + 1), (ratX i : RatField (m + 1)) ≠ -ratX j / (1 - ratX j) := by
    intro i j h
    have hnz := one_sub_ratX_ne_zero j
    have hmul : ratX i * (1 - ratX j) + ratX j = 0 := by
      have h1 := congrArg (fun t => t * (1 - ratX j)) h
      rw [div_mul_cancel₀ _ hnz] at h1; linear_combination h1
    have h1 : (X i * (1 - X j) + X j : MvPolynomial (Fin (m + 1)) ℚ) = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin (m + 1)) ℚ) (RatField (m + 1)))
        (by simpa [map_add, map_mul, map_sub, map_one] using hmul)
    have h2 := congrArg (MvPolynomial.eval (fun _ => (3 : ℚ))) h1
    simp only [map_add, map_mul, map_sub, map_one, eval_X, map_zero] at h2; norm_num at h2
  have hbar_ne_neg : ∀ i j : Fin (m + 1), (1 - ratX i : RatField (m + 1)) ≠ -ratX j / (1 - ratX j) := by
    intro i j h
    have hnz := one_sub_ratX_ne_zero j
    have hmul : (1 - ratX i) * (1 - ratX j) + ratX j = 0 := by
      have h1 := congrArg (fun t => t * (1 - ratX j)) h
      rw [div_mul_cancel₀ _ hnz] at h1; linear_combination h1
    have h1 : ((1 - X i) * (1 - X j) + X j : MvPolynomial (Fin (m + 1)) ℚ) = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin (m + 1)) ℚ) (RatField (m + 1)))
        (by simpa [map_add, map_mul, map_sub, map_one] using hmul)
    have h2 := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h1
    simp only [map_add, map_mul, map_sub, map_one, eval_X, map_zero] at h2; norm_num at h2
  have hneg_inj : ∀ i j : Fin (m + 1),
      (-ratX i / (1 - ratX i) : RatField (m + 1)) = -ratX j / (1 - ratX j) → i = j := by
    intro i j h
    have h1 : (-ratX i) * (1 - ratX j) = (-ratX j) * (1 - ratX i) :=
      (div_eq_div_iff (one_sub_ratX_ne_zero i) (one_sub_ratX_ne_zero j)).mp h
    exact ratX_injective (by linear_combination -h1)
  intro ⟨i, b₁⟩ ⟨j, b₂⟩ h
  cases b₁ <;> cases b₂
  · exact Prod.ext (ratX_injective h) rfl
  · exfalso; dsimp only [gogPoleCoeff] at h; split_ifs at h
    · exact hx_ne_bar i j h
    · exact hx_ne_neg i j h
  · exfalso; dsimp only [gogPoleCoeff] at h; split_ifs at h
    · exact hx_ne_bar j i h.symm
    · exact hx_ne_neg j i h.symm
  · dsimp only [gogPoleCoeff] at h
    split_ifs at h with c1 c2 c2
    · exact Prod.ext (ratX_injective (by linear_combination -h)) rfl
    · exact absurd h (hbar_ne_neg i j)
    · exact absurd h.symm (hbar_ne_neg j i)
    · exact Prod.ext (hneg_inj i j h) rfl

/-- Original un-normalized linear denominator factors in `x = ratX R` for Gog partial fractions. -/
noncomputable def gogLinOrig {m : ℕ} (R : Fin (m + 2)) (jb : Fin (m + 1) × Bool)
    (x : RatField (m + 2)) : RatField (m + 2) :=
  match jb.2 with
  | false => 1 - ratX (R.succAbove jb.1) * x
  | true =>
    if R.succAbove jb.1 < R then 1 - (1 - ratX (R.succAbove jb.1)) * x
    else 1 - (1 - x) * ratX (R.succAbove jb.1)

/-- Helper: general degree bound `≤ 1` for a linear-in-`X I` factor with another variable `X J` (`J ≠ I`). -/
lemma degreeOf_gog_pair_factor_le {k : ℕ} (I J : Fin k) (hJI : J ≠ I) :
    ∀ (p : MvPolynomial (Fin k) ℚ),
      (p = X I - X J ∨ p = X I + X J - 1 ∨ p = 1 - X I * X J ∨ p = 1 - X I * (1 - X J) ∨
       p = 1 - (1 - X I) * X J ∨ p = 1 - (1 - X I) * (1 - X J)) →
      p.degreeOf I ≤ 1 := by
  intro p hp
  have hI1 : (X I : MvPolynomial (Fin k) ℚ).degreeOf I = 1 := by simp
  have hJ0 : (X J : MvPolynomial (Fin k) ℚ).degreeOf I = 0 := by
    simp [MvPolynomial.degreeOf_X, hJI.symm]
  have h1J0 : (1 - X J : MvPolynomial (Fin k) ℚ).degreeOf I ≤ 0 :=
    le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp) (le_of_eq hJ0))
  have h1I1 : (1 - X I : MvPolynomial (Fin k) ℚ).degreeOf I ≤ 1 :=
    le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp) (le_of_eq hI1))
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (le_of_eq hI1) (by omega))
  · exact le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le
      (le_trans (MvPolynomial.degreeOf_add_le _ _ _) (max_le (le_of_eq hI1) (by omega))) (by simp))
  · exact le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
      (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by omega)))
  · exact le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
      (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by omega)))
  · exact le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
      (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by omega)))
  · exact le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
      (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by omega)))

lemma degreeOf_gog_pair_factor_other_eq_zero {k : ℕ} (R I J : Fin k) (hRI : R ≠ I) (hJR : J ≠ R) :
    ∀ (p : MvPolynomial (Fin k) ℚ),
      (p = X I - X J ∨ p = X I + X J - 1 ∨ p = 1 - X I * X J ∨ p = 1 - X I * (1 - X J) ∨
       p = 1 - (1 - X I) * X J ∨ p = 1 - (1 - X I) * (1 - X J)) →
      p.degreeOf R = 0 := by
  intro p hp
  have hI0 : (X I : MvPolynomial (Fin k) ℚ).degreeOf R = 0 := by
    simp [MvPolynomial.degreeOf_X, hRI]
  have hJ0 : (X J : MvPolynomial (Fin k) ℚ).degreeOf R = 0 := by
    simp [MvPolynomial.degreeOf_X, hJR.symm]
  have h1J0 : (1 - X J : MvPolynomial (Fin k) ℚ).degreeOf R ≤ 0 :=
    le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp) (le_of_eq hJ0))
  have h1I0 : (1 - X I : MvPolynomial (Fin k) ℚ).degreeOf R ≤ 0 :=
    le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp) (le_of_eq hI0))
  apply Nat.eq_zero_of_le_zero
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (le_of_eq hI0) (le_of_eq hJ0))
  · exact le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le
      (le_trans (MvPolynomial.degreeOf_add_le _ _ _) (max_le (le_of_eq hI0) (le_of_eq hJ0))) (by simp))
  · exact le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
      (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by omega)))
  · exact le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
      (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by omega)))
  · exact le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
      (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by omega)))
  · exact le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
      (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by omega)))

/-- Nonzero helper for the 6 linear pair factors in `RatField k`. -/
lemma gog_six_pair_factors_ne_zero {k : ℕ} (I J : Fin k) (hIJ : I ≠ J) :
    (ratX I - ratX J ≠ 0) ∧ (ratX I + ratX J - 1 ≠ 0) ∧
    (1 - ratX I * ratX J ≠ 0) ∧ (1 - ratX I * (1 - ratX J) ≠ 0) ∧
    (1 - (1 - ratX I) * ratX J ≠ 0) ∧ (1 - (1 - ratX I) * (1 - ratX J) ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; exact hIJ (ratX_injective (sub_eq_zero.mp h0))
  · intro h0
    have h1 : (X I + X J - 1 : MvPolynomial (Fin k) ℚ) = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (RatField k))
        (by simpa [map_sub, map_add, map_one] using h0)
    have h2 := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h1
    simp only [map_sub, map_add, map_one, eval_X, map_zero] at h2; norm_num at h2
  · intro h0
    have h1 : (1 - X I * X J : MvPolynomial (Fin k) ℚ) = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (RatField k))
        (by simpa [map_sub, map_mul, map_one] using h0)
    have h2 := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h1
    simp only [map_sub, map_mul, map_one, eval_X, map_zero] at h2; norm_num at h2
  · intro h0
    have h1 : (1 - X I * (1 - X J) : MvPolynomial (Fin k) ℚ) = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (RatField k))
        (by simpa [map_sub, map_mul, map_one] using h0)
    have h2 := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h1
    simp only [map_sub, map_mul, map_one, eval_X, map_zero] at h2; norm_num at h2
  · intro h0
    have h1 : (1 - (1 - X I) * X J : MvPolynomial (Fin k) ℚ) = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (RatField k))
        (by simpa [map_sub, map_mul, map_one] using h0)
    have h2 := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h1
    simp only [map_sub, map_mul, map_one, eval_X, map_zero] at h2; norm_num at h2
  · intro h0
    have h1 : (1 - (1 - X I) * (1 - X J) : MvPolynomial (Fin k) ℚ) = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (RatField k))
        (by simpa [map_sub, map_mul, map_one] using h0)
    have h2 := congrArg (MvPolynomial.eval (fun _ => (3 : ℚ))) h1
    simp only [map_sub, map_mul, map_one, eval_X, map_zero] at h2; norm_num at h2

/-- Nonzero helpers for linear single-variable factors in `RatField k`. -/
lemma gog_single_lin_ne_zero {k : ℕ} (I : Fin k) :
    (1 - 2 * ratX I ≠ 0) ∧ (ratX I - 2 ≠ 0) := by
  constructor
  · intro h0
    have h1 : (1 - 2 * X I : MvPolynomial (Fin k) ℚ) = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (RatField k))
        (by simpa [map_sub, map_mul, map_one, map_ofNat] using h0)
    have h2 := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h1
    simp only [map_sub, map_mul, map_one, map_ofNat, eval_X, map_zero] at h2; norm_num at h2
  · intro h0
    have h1 : (X I - 2 : MvPolynomial (Fin k) ℚ) = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (RatField k))
        (by simpa [map_sub, map_ofNat] using h0)
    have h2 := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h1
    simp only [map_sub, map_ofNat, eval_X, map_zero] at h2; norm_num at h2

lemma gog_deg5_polyA {k : ℕ} (R I : Fin k) (hRI : R ≠ I) :
    ((X I - 2) * (1 - X I ^ 2) * (1 - X I * (1 - X I)) :
      MvPolynomial (Fin k) ℚ).degreeOf R = 0 ∧
    ((X I - 2) * (1 - X I ^ 2) * (1 - X I * (1 - X I)) :
      MvPolynomial (Fin k) ℚ).degreeOf I ≤ 5 := by
  have hI0 : (X I : MvPolynomial (Fin k) ℚ).degreeOf R = 0 := by
    simp [MvPolynomial.degreeOf_X, hRI]
  have hI1 : (X I : MvPolynomial (Fin k) ℚ).degreeOf I = 1 := by simp
  constructor
  · apply Nat.eq_zero_of_le_zero
    have a1 : (X I - 2 : MvPolynomial (Fin k) ℚ).degreeOf R ≤ 0 :=
      le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (le_of_eq hI0) (by simp [degreeOf_two_rat]))
    have a2 : (1 - X I ^ 2 : MvPolynomial (Fin k) ℚ).degreeOf R ≤ 0 :=
      le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
        (le_trans (MvPolynomial.degreeOf_pow_le _ _ _) (by simp [hI0])))
    have a3 : (1 - X I * (1 - X I) : MvPolynomial (Fin k) ℚ).degreeOf R ≤ 0 :=
      le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
        (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by
          have : (1 - X I : MvPolynomial (Fin k) ℚ).degreeOf R ≤ 0 :=
            le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp) (le_of_eq hI0))
          omega)))
    have a12 := le_trans (MvPolynomial.degreeOf_mul_le R _ _) (Nat.add_le_add a1 a2)
    exact le_trans (MvPolynomial.degreeOf_mul_le R _ _) (Nat.add_le_add a12 a3)
  · have a1 : (X I - 2 : MvPolynomial (Fin k) ℚ).degreeOf I ≤ 1 :=
      le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (le_of_eq hI1) (by simp [degreeOf_two_rat]))
    have a2 : (1 - X I ^ 2 : MvPolynomial (Fin k) ℚ).degreeOf I ≤ 2 :=
      le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
        (le_trans (MvPolynomial.degreeOf_pow_le _ _ _) (by simp [hI1])))
    have a3 : (1 - X I * (1 - X I) : MvPolynomial (Fin k) ℚ).degreeOf I ≤ 2 :=
      le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
        (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by
          have : (1 - X I : MvPolynomial (Fin k) ℚ).degreeOf I ≤ 1 :=
            le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp) (le_of_eq hI1))
          omega)))
    have a12 := le_trans (MvPolynomial.degreeOf_mul_le I _ _) (Nat.add_le_add a1 a2)
    exact le_trans (MvPolynomial.degreeOf_mul_le I _ _) (Nat.add_le_add a12 a3)

lemma gog_deg5_polyB {k : ℕ} (R I : Fin k) (hRI : R ≠ I) :
    ((1 - 2 * X I) * (1 - X I ^ 2) * (1 - X I * (1 - X I)) :
      MvPolynomial (Fin k) ℚ).degreeOf R = 0 ∧
    ((1 - 2 * X I) * (1 - X I ^ 2) * (1 - X I * (1 - X I)) :
      MvPolynomial (Fin k) ℚ).degreeOf I ≤ 5 := by
  have hI0 : (X I : MvPolynomial (Fin k) ℚ).degreeOf R = 0 := by
    simp [MvPolynomial.degreeOf_X, hRI]
  have hI1 : (X I : MvPolynomial (Fin k) ℚ).degreeOf I = 1 := by simp
  constructor
  · apply Nat.eq_zero_of_le_zero
    have a1 : (1 - 2 * X I : MvPolynomial (Fin k) ℚ).degreeOf R ≤ 0 :=
      le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
        (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by simp [hI0, degreeOf_two_rat])))
    have a2 : (1 - X I ^ 2 : MvPolynomial (Fin k) ℚ).degreeOf R ≤ 0 :=
      le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
        (le_trans (MvPolynomial.degreeOf_pow_le _ _ _) (by simp [hI0])))
    have a3 : (1 - X I * (1 - X I) : MvPolynomial (Fin k) ℚ).degreeOf R ≤ 0 :=
      le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
        (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by
          have : (1 - X I : MvPolynomial (Fin k) ℚ).degreeOf R ≤ 0 :=
            le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp) (le_of_eq hI0))
          omega)))
    have a12 := le_trans (MvPolynomial.degreeOf_mul_le R _ _) (Nat.add_le_add a1 a2)
    exact le_trans (MvPolynomial.degreeOf_mul_le R _ _) (Nat.add_le_add a12 a3)
  · have a1 : (1 - 2 * X I : MvPolynomial (Fin k) ℚ).degreeOf I ≤ 1 :=
      le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
        (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by simp [hI1, degreeOf_two_rat])))
    have a2 : (1 - X I ^ 2 : MvPolynomial (Fin k) ℚ).degreeOf I ≤ 2 :=
      le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
        (le_trans (MvPolynomial.degreeOf_pow_le _ _ _) (by simp [hI1])))
    have a3 : (1 - X I * (1 - X I) : MvPolynomial (Fin k) ℚ).degreeOf I ≤ 2 :=
      le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp)
        (le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (by
          have : (1 - X I : MvPolynomial (Fin k) ℚ).degreeOf I ≤ 1 :=
            le_trans (MvPolynomial.degreeOf_sub_le _ _ _) (max_le (by simp) (le_of_eq hI1))
          omega)))
    have a12 := le_trans (MvPolynomial.degreeOf_mul_le I _ _) (Nat.add_le_add a1 a2)
    exact le_trans (MvPolynomial.degreeOf_mul_le I _ _) (Nat.add_le_add a12 a3)

/-! ### Abstract-Field Cancellation Helpers for the 4 Gog Pole Cases -/

lemma gog_row2_pair_field {K : Type*} [Field K] (x : K) (hx : x ≠ 0) (h12 : 1 - 2 * x ≠ 0) :
    ((x - 2) * (1 - 2 * x) * (1 - x ^ 2) * (1 - x * (1 - x)) / x ^ 3) /
      (1 - (1 - x) * x⁻¹) =
    -((x - 2) * (1 - x ^ 2) * (1 - x * (1 - x))) / x ^ 2 := by
  have hd : 1 - (1 - x) * x⁻¹ = -(1 - 2 * x) / x := by field_simp [hx]; ring
  rw [hd, div_eq_div_iff (div_ne_zero (neg_ne_zero.mpr h12) hx) (pow_ne_zero 2 hx)]
  field_simp [hx]

lemma gog_row4_pair_field {K : Type*} [Field K] (x : K) (h1x : 1 - x ≠ 0) (h12 : 1 - 2 * x ≠ 0) :
    let u := 1 - x
    ((u - 2) * (1 - 2 * u) * (1 - u ^ 2) * (1 - u * (1 - u)) / u ^ 3) /
      (1 - x * u⁻¹) =
    -((u - 2) * (1 - u ^ 2) * (1 - u * (1 - u))) / u ^ 2 := by
  intro u
  have hd : 1 - x * u⁻¹ = (1 - 2 * x) / u := by dsimp only [u]; field_simp [h1x]; ring
  rw [hd, div_eq_div_iff (div_ne_zero h12 h1x) (pow_ne_zero 2 h1x)]
  dsimp only [u]
  field_simp [h1x]; ring

lemma gog_row35_pair_field {K : Type*} [Field K] (x : K) (hx : x ≠ 0) (h2 : x - 2 ≠ 0) :
    ((x - 2) * (1 - 2 * x) * (1 - x ^ 2) * (1 - x * (1 - x)) / x ^ 3) /
      (1 - (1 - x⁻¹) * x) =
    -((1 - 2 * x) * (1 - x ^ 2) * (1 - x * (1 - x))) / x ^ 3 := by
  have hd : 1 - (1 - x⁻¹) * x = -(x - 2) := by field_simp [hx]; ring
  rw [hd, div_eq_div_iff (neg_ne_zero.mpr h2) (pow_ne_zero 3 hx)]
  field_simp [hx]

lemma gog_row5_pair_field {K : Type*} [Field K] (x : K) (hx : x ≠ 0) (h2 : x - 2 ≠ 0) :
    ((x - 2) * (1 - 2 * x) * (1 - x ^ 2) * (1 - x * (1 - x)) / x ^ 3) /
      (1 - x * (1 - x⁻¹)) =
    -((1 - 2 * x) * (1 - x ^ 2) * (1 - x * (1 - x))) / x ^ 3 := by
  have hd : 1 - x * (1 - x⁻¹) = -(x - 2) := by field_simp [hx]; ring
  rw [hd, div_eq_div_iff (neg_ne_zero.mpr h2) (pow_ne_zero 3 hx)]
  field_simp [hx]

lemma gog_rest_inv_field {K : Type*} [Field K] (x y : K) (hx : x ≠ 0)
    (h1 : x - y ≠ 0) (h2 : x + y - 1 ≠ 0) (h3 : 1 - x * y ≠ 0)
    (h4 : 1 - x * (1 - y) ≠ 0) (h5 : 1 - (1 - x) * y ≠ 0) (h6 : 1 - (1 - x) * (1 - y) ≠ 0) :
    let N := (((x - y) * (x + y - 1) * (1 - x * y) * (1 - x * (1 - y))) / x ^ 2) *
             (((1 - (1 - x) * y) * (1 - (1 - x) * (1 - y))) / x)
    (N / (((1 - y * x⁻¹) * (1 - (1 - y) * x⁻¹)) * ((1 - y * x) * (1 - (1 - y) * x))) =
      ((1 - (1 - x) * y) * (1 - (1 - x) * (1 - y))) / x) ∧
    (N / (((1 - y * x⁻¹) * (1 - (1 - y) * x⁻¹)) * ((1 - x * y) * (1 - (1 - x) * y))) =
      ((1 - x * (1 - y)) * (1 - (1 - x) * (1 - y))) / x) ∧
    (N / (((1 - x⁻¹ * y) * (1 - (1 - x⁻¹) * y)) * ((1 - x * y) * (1 - (1 - x) * y))) =
      ((x + y - 1) * (1 - x * (1 - y))) / x) ∧
    (N / (((1 - x⁻¹ * y) * (1 - (1 - x⁻¹) * y)) * ((1 - y * x) * (1 - (1 - y) * x))) =
      ((x + y - 1) * (1 - (1 - x) * y)) / x) := by
  intro N
  have f1 : 1 - y * x⁻¹ = (x - y) / x := by field_simp [hx]
  have f2 : 1 - (1 - y) * x⁻¹ = (x + y - 1) / x := by field_simp [hx]; ring
  have f3 : 1 - x⁻¹ * y = (x - y) / x := by field_simp [hx]
  have f4 : 1 - (1 - x⁻¹) * y = (1 - (1 - x) * (1 - y)) / x := by field_simp [hx]; ring
  have f5 : 1 - y * x = 1 - x * y := by ring
  have f6 : 1 - (1 - y) * x = 1 - x * (1 - y) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [f1, f2, f5, f6, div_eq_div_iff (mul_ne_zero (mul_ne_zero (div_ne_zero h1 hx) (div_ne_zero h2 hx)) (mul_ne_zero h3 h4)) hx]
    dsimp only [N]; field_simp [hx]
  · rw [f1, f2, div_eq_div_iff (mul_ne_zero (mul_ne_zero (div_ne_zero h1 hx) (div_ne_zero h2 hx)) (mul_ne_zero h3 h5)) hx]
    dsimp only [N]; field_simp [hx]
  · rw [f3, f4, div_eq_div_iff (mul_ne_zero (mul_ne_zero (div_ne_zero h1 hx) (div_ne_zero h6 hx)) (mul_ne_zero h3 h5)) hx]
    dsimp only [N]; field_simp [hx]
  · rw [f3, f4, f5, f6, div_eq_div_iff (mul_ne_zero (mul_ne_zero (div_ne_zero h1 hx) (div_ne_zero h6 hx)) (mul_ne_zero h3 h4)) hx]
    dsimp only [N]; field_simp [hx]

lemma gog_rest_row4_field {K : Type*} [Field K] (x y : K) (h1x : 1 - x ≠ 0)
    (h1 : x - y ≠ 0) (h2 : x + y - 1 ≠ 0) (h3 : 1 - x * y ≠ 0)
    (h4 : 1 - x * (1 - y) ≠ 0) (h5 : 1 - (1 - x) * y ≠ 0) (h6 : 1 - (1 - x) * (1 - y) ≠ 0) :
    let u := 1 - x
    let N := (((u - y) * (u + y - 1) * (1 - u * y) * (1 - u * (1 - y))) / u ^ 2) *
             (((1 - (1 - u) * y) * (1 - (1 - u) * (1 - y))) / u)
    (N / (((1 - y * u⁻¹) * (1 - (1 - y) * u⁻¹)) * ((1 - y * x) * (1 - (1 - y) * x))) =
      ((1 - (1 - x) * y) * (1 - (1 - x) * (1 - y))) / u) ∧
    (N / (((1 - y * u⁻¹) * (1 - (1 - y) * u⁻¹)) * ((1 - x * y) * (1 - (1 - x) * y))) =
      ((1 - (1 - x) * (1 - y)) * (1 - x * (1 - y))) / u) ∧
    (N / (((1 - u⁻¹ * y) * (1 - (1 - u⁻¹) * y)) * ((1 - x * y) * (1 - (1 - x) * y))) =
      (-(x - y) * (1 - (1 - x) * (1 - y))) / u) := by
  intro u N
  have f1 : 1 - y * u⁻¹ = -(x + y - 1) / u := by dsimp only [u]; field_simp [h1x]; ring
  have f2 : 1 - (1 - y) * u⁻¹ = -(x - y) / u := by dsimp only [u]; field_simp [h1x]; ring
  have f3 : 1 - u⁻¹ * y = -(x + y - 1) / u := by dsimp only [u]; field_simp [h1x]; ring
  have f4 : 1 - (1 - u⁻¹) * y = (1 - x * (1 - y)) / u := by dsimp only [u]; field_simp [h1x]; ring
  have f5 : 1 - y * x = 1 - x * y := by ring
  have f6 : 1 - (1 - y) * x = 1 - x * (1 - y) := by ring
  have hN : N = (((-(x + y - 1)) * (-(x - y)) * (1 - (1 - x) * y) * (1 - (1 - x) * (1 - y))) / u ^ 2) *
                (((1 - x * y) * (1 - x * (1 - y))) / u) := by dsimp only [N, u]; ring
  have hn1 : -(x - y) ≠ 0 := neg_ne_zero.mpr h1
  have hn2 : -(x + y - 1) ≠ 0 := neg_ne_zero.mpr h2
  refine ⟨?_, ?_, ?_⟩
  · rw [hN, f1, f2, f5, f6, div_eq_div_iff (mul_ne_zero (mul_ne_zero (div_ne_zero hn2 h1x) (div_ne_zero hn1 h1x)) (mul_ne_zero h3 h4)) h1x]
    dsimp only [u]; field_simp [h1x]
  · rw [hN, f1, f2, div_eq_div_iff (mul_ne_zero (mul_ne_zero (div_ne_zero hn2 h1x) (div_ne_zero hn1 h1x)) (mul_ne_zero h3 h5)) h1x]
    dsimp only [u]; field_simp [h1x]
  · rw [hN, f3, f4, div_eq_div_iff (mul_ne_zero (mul_ne_zero (div_ne_zero hn2 h1x) (div_ne_zero h4 h1x)) (mul_ne_zero h3 h5)) h1x]
    dsimp only [u]; field_simp [h1x]

lemma gog_rest_row5_field {K : Type*} [Field K] (x y : K) (hx : x ≠ 0)
    (h1 : x - y ≠ 0) (h2 : x + y - 1 ≠ 0) (h3 : 1 - x * y ≠ 0)
    (h4 : 1 - x * (1 - y) ≠ 0) (h5 : 1 - (1 - x) * y ≠ 0) (h6 : 1 - (1 - x) * (1 - y) ≠ 0) :
    let w := 1 - x⁻¹
    let N := (((x - y) * (x + y - 1) * (1 - x * y) * (1 - x * (1 - y))) / x ^ 2) *
             (((1 - (1 - x) * y) * (1 - (1 - x) * (1 - y))) / x)
    (N / (((1 - y * w) * (1 - (1 - y) * w)) * ((1 - y * x) * (1 - (1 - y) * x))) =
      ((x - y) * (x + y - 1)) / x) ∧
    (N / (((1 - w * y) * (1 - (1 - w) * y)) * ((1 - y * x) * (1 - (1 - y) * x))) =
      ((x + y - 1) * (1 - (1 - x) * y)) / x) ∧
    (N / (((1 - w * y) * (1 - (1 - w) * y)) * ((1 - x * y) * (1 - (1 - x) * y))) =
      ((x + y - 1) * (1 - x * (1 - y))) / x) := by
  intro w N
  have f1 : 1 - y * w = (1 - (1 - x) * (1 - y)) / x := by dsimp only [w]; field_simp [hx]; ring
  have f2 : 1 - (1 - y) * w = (1 - (1 - x) * y) / x := by dsimp only [w]; field_simp [hx]; ring
  have f3 : 1 - w * y = (1 - (1 - x) * (1 - y)) / x := by dsimp only [w]; field_simp [hx]; ring
  have f4 : 1 - (1 - w) * y = (x - y) / x := by dsimp only [w]; field_simp [hx]; ring
  have f5 : 1 - y * x = 1 - x * y := by ring
  have f6 : 1 - (1 - y) * x = 1 - x * (1 - y) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [f1, f2, f5, f6, div_eq_div_iff (mul_ne_zero (mul_ne_zero (div_ne_zero h6 hx) (div_ne_zero h5 hx)) (mul_ne_zero h3 h4)) hx]
    dsimp only [N]; field_simp [hx]
  · rw [f3, f4, f5, f6, div_eq_div_iff (mul_ne_zero (mul_ne_zero (div_ne_zero h6 hx) (div_ne_zero h1 hx)) (mul_ne_zero h3 h4)) hx]
    dsimp only [N]; field_simp [hx]
  · rw [f3, f4, div_eq_div_iff (mul_ne_zero (mul_ne_zero (div_ne_zero h6 hx) (div_ne_zero h1 hx)) (mul_ne_zero h3 h5)) hx]
    dsimp only [N]; field_simp [hx]

/-- Fast degree helper for the product of two linear pair factors without `tauto`. -/
lemma degreeOf_pair_prod_bounds {k : ℕ} (R I J : Fin k) (hRI : R ≠ I) (hJR : J ≠ R) (hJI : J ≠ I)
    (p q : MvPolynomial (Fin k) ℚ)
    (hp : p = X I - X J ∨ p = X I + X J - 1 ∨ p = 1 - X I * X J ∨ p = 1 - X I * (1 - X J) ∨
          p = 1 - (1 - X I) * X J ∨ p = 1 - (1 - X I) * (1 - X J))
    (hq : q = X I - X J ∨ q = X I + X J - 1 ∨ q = 1 - X I * X J ∨ q = 1 - X I * (1 - X J) ∨
          q = 1 - (1 - X I) * X J ∨ q = 1 - (1 - X I) * (1 - X J)) :
    (p * q).degreeOf R = 0 ∧ (p * q).degreeOf I ≤ 2 :=
  ⟨Nat.eq_zero_of_le_zero (le_trans (MvPolynomial.degreeOf_mul_le R p q) (by
      rw [degreeOf_gog_pair_factor_other_eq_zero R I J hRI hJR p hp,
          degreeOf_gog_pair_factor_other_eq_zero R I J hRI hJR q hq])),
   le_trans (MvPolynomial.degreeOf_mul_le I p q) (Nat.add_le_add
      (degreeOf_gog_pair_factor_le I J hJI p hp)
      (degreeOf_gog_pair_factor_le I J hJI q hq))⟩

/-- Pole cancellation data for Table 1 Row 2 (`I < R`, `bpole = false`, `x_R = x_I⁻¹`). -/
lemma gog_pole_cancel_row2 {m : ℕ} (R : Fin (m + 2)) (j : Fin (m + 1))
    (hIR : R.succAbove j < R) :
    let I := R.succAbove j
    let hRI : R ≠ I := (Fin.succAbove_ne R j).symm
    let vI : RatField (m + 2) := ratX I
    let xR_pole : RatField (m + 2) := (ratX I)⁻¹
    ∃ (P_pair : MvPolynomial (Fin (m + 2)) ℚ) (P_rest : Fin m → MvPolynomial (Fin (m + 2)) ℚ),
      P_pair.degreeOf R = 0 ∧ P_pair.degreeOf I ≤ 5 ∧
      (∀ r : Fin m, (P_rest r).degreeOf R = 0 ∧ (P_rest r).degreeOf I ≤ 2) ∧
      (((vI - 2) * (1 - 2 * vI) * (1 - vI ^ 2) * (1 - vI * (1 - vI)) / vI ^ 3) /
          gogLinOrig R (j, true) xR_pole = toRat P_pair / vI ^ 2) ∧
      (∀ r : Fin m,
        let J := embedAvoidTwo R I hRI r
        ((((vI - ratX J) * (vI + ratX J - 1) * (1 - vI * ratX J) * (1 - vI * (1 - ratX J))) / vI ^ 2) *
         (((1 - (1 - vI) * ratX J) * (1 - (1 - vI) * (1 - ratX J))) / vI)) /
        ((if J < R then (1 - ratX J * xR_pole) * (1 - (1 - ratX J) * xR_pole)
          else (1 - xR_pole * ratX J) * (1 - (1 - xR_pole) * ratX J)) *
         (if J < I then (1 - ratX J * ratX I) * (1 - (1 - ratX J) * ratX I)
          else (1 - ratX I * ratX J) * (1 - (1 - ratX I) * ratX J))) =
        toRat (P_rest r) / vI) := by
  intro I hRI vI xR_pole
  have hdeg5 := gog_deg5_polyA R I hRI
  refine ⟨-((X I - 2) * (1 - X I ^ 2) * (1 - X I * (1 - X I))),
    fun r =>
      let J := embedAvoidTwo R I hRI r
      if J < I then (1 - (1 - X I) * X J) * (1 - (1 - X I) * (1 - X J))
      else if J < R then (1 - X I * (1 - X J)) * (1 - (1 - X I) * (1 - X J))
      else (X I + X J - 1) * (1 - X I * (1 - X J)),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [MvPolynomial.degreeOf_neg]; exact hdeg5.1
  · rw [MvPolynomial.degreeOf_neg]; exact hdeg5.2
  · intro r; dsimp only
    have hne := embedAvoidTwo_ne R I hRI r
    split_ifs
    · exact degreeOf_pair_prod_bounds R I _ hRI hne.1 hne.2 _ _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · exact degreeOf_pair_prod_bounds R I _ hRI hne.1 hne.2 _ _
        (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · exact degreeOf_pair_prod_bounds R I _ hRI hne.1 hne.2 _ _
        (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · simp only [gogLinOrig, hIR, ↓reduceIte, map_neg, map_mul, map_sub, map_pow, map_one, map_ofNat,
      vI, xR_pole, I]
    exact gog_row2_pair_field (ratX (R.succAbove j)) (ratX_ne_zero _) (gog_single_lin_ne_zero _).1
  · intro r; dsimp only [vI, xR_pole]
    set J := embedAvoidTwo R I hRI r
    have hnz6 := gog_six_pair_factors_ne_zero I J (embedAvoidTwo_ne R I hRI r).2.symm
    have hall := gog_rest_inv_field (ratX I) (ratX J) (ratX_ne_zero I)
      hnz6.1 hnz6.2.1 hnz6.2.2.1 hnz6.2.2.2.1 hnz6.2.2.2.2.1 hnz6.2.2.2.2.2
    by_cases hJI : J < I
    · have hJR : J < R := lt_trans hJI hIR
      simp only [hJI, hJR, ↓reduceIte, map_mul, map_sub, map_one]
      exact hall.1
    · by_cases hJR : J < R
      · simp only [hJI, hJR, ↓reduceIte, map_mul, map_sub, map_one]
        exact hall.2.1
      · simp only [hJI, hJR, ↓reduceIte, map_mul, map_sub, map_add, map_one]
        exact hall.2.2.1

/-- Pole cancellation data for Table 1 Row 4 (`I < R`, `bpole = true`, `x_R = (1 - x_I)⁻¹`). -/
lemma gog_pole_cancel_row4 {m : ℕ} (R : Fin (m + 2)) (j : Fin (m + 1))
    (hIR : R.succAbove j < R) :
    let I := R.succAbove j
    let hRI : R ≠ I := (Fin.succAbove_ne R j).symm
    let vI : RatField (m + 2) := 1 - ratX I
    let xR_pole : RatField (m + 2) := (1 - ratX I)⁻¹
    ∃ (P_pair : MvPolynomial (Fin (m + 2)) ℚ) (P_rest : Fin m → MvPolynomial (Fin (m + 2)) ℚ),
      P_pair.degreeOf R = 0 ∧ P_pair.degreeOf I ≤ 5 ∧
      (∀ r : Fin m, (P_rest r).degreeOf R = 0 ∧ (P_rest r).degreeOf I ≤ 2) ∧
      (((vI - 2) * (1 - 2 * vI) * (1 - vI ^ 2) * (1 - vI * (1 - vI)) / vI ^ 3) /
          gogLinOrig R (j, false) xR_pole = toRat P_pair / vI ^ 2) ∧
      (∀ r : Fin m,
        let J := embedAvoidTwo R I hRI r
        ((((vI - ratX J) * (vI + ratX J - 1) * (1 - vI * ratX J) * (1 - vI * (1 - ratX J))) / vI ^ 2) *
         (((1 - (1 - vI) * ratX J) * (1 - (1 - vI) * (1 - ratX J))) / vI)) /
        ((if J < R then (1 - ratX J * xR_pole) * (1 - (1 - ratX J) * xR_pole)
          else (1 - xR_pole * ratX J) * (1 - (1 - xR_pole) * ratX J)) *
         (if J < I then (1 - ratX J * ratX I) * (1 - (1 - ratX J) * ratX I)
          else (1 - ratX I * ratX J) * (1 - (1 - ratX I) * ratX J))) =
        toRat (P_rest r) / vI) := by
  intro I hRI vI xR_pole
  have hdeg5 := gog_deg5_polyA R I hRI
  let P5_bar : MvPolynomial (Fin (m + 2)) ℚ :=
    -(wbAction (wbFlip I) ((X I - 2) * (1 - X I ^ 2) * (1 - X I * (1 - X I))))
  have hP5_bar_R : P5_bar.degreeOf R = 0 := by
    dsimp only [P5_bar]; rw [MvPolynomial.degreeOf_neg]
    have := degreeOf_wbAction_rat_le (wbFlip I) ((X I - 2) * (1 - X I ^ 2) * (1 - X I * (1 - X I))) R
    simp only [wbFlip, Equiv.Perm.one_apply] at this
    exact Nat.eq_zero_of_le_zero (le_trans this (le_of_eq hdeg5.1))
  have hP5_bar_I : P5_bar.degreeOf I ≤ 5 := by
    dsimp only [P5_bar]; rw [MvPolynomial.degreeOf_neg]
    have := degreeOf_wbAction_rat_le (wbFlip I) ((X I - 2) * (1 - X I ^ 2) * (1 - X I * (1 - X I))) I
    simp only [wbFlip, Equiv.Perm.one_apply] at this
    exact le_trans this hdeg5.2
  refine ⟨P5_bar,
    fun r =>
      let J := embedAvoidTwo R I hRI r
      if J < I then (1 - (1 - X I) * X J) * (1 - (1 - X I) * (1 - X J))
      else if J < R then (1 - (1 - X I) * (1 - X J)) * (1 - X I * (1 - X J))
      else -(X I - X J) * (1 - (1 - X I) * (1 - X J)),
    hP5_bar_R, hP5_bar_I, ?_, ?_, ?_⟩
  · intro r; dsimp only
    have hne := embedAvoidTwo_ne R I hRI r
    split_ifs
    · exact degreeOf_pair_prod_bounds R I _ hRI hne.1 hne.2 _ _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · exact degreeOf_pair_prod_bounds R I _ hRI hne.1 hne.2 _ _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rw [neg_mul, MvPolynomial.degreeOf_neg, MvPolynomial.degreeOf_neg]
      exact degreeOf_pair_prod_bounds R I _ hRI hne.1 hne.2 _ _
        (Or.inl rfl)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · simp only [gogLinOrig, P5_bar, vI, xR_pole, I, map_neg, map_mul, map_sub, map_pow, map_one,
      map_ofNat, wbAction_X, wbFlip, Equiv.Perm.one_apply, decide_true, flipExpr, ↓reduceIte]
    exact gog_row4_pair_field (ratX (R.succAbove j)) (one_sub_ratX_ne_zero _) (gog_single_lin_ne_zero _).1
  · intro r; dsimp only [vI, xR_pole]
    set J := embedAvoidTwo R I hRI r
    have hnz6 := gog_six_pair_factors_ne_zero I J (embedAvoidTwo_ne R I hRI r).2.symm
    have hall := gog_rest_row4_field (ratX I) (ratX J) (one_sub_ratX_ne_zero I)
      hnz6.1 hnz6.2.1 hnz6.2.2.1 hnz6.2.2.2.1 hnz6.2.2.2.2.1 hnz6.2.2.2.2.2
    by_cases hJI : J < I
    · have hJR : J < R := lt_trans hJI hIR
      simp only [hJI, hJR, ↓reduceIte, map_mul, map_sub, map_one]
      exact hall.1
    · by_cases hJR : J < R
      · simp only [hJI, hJR, ↓reduceIte, map_mul, map_sub, map_one]
        exact hall.2.1
      · simp only [hJI, hJR, ↓reduceIte, map_mul, map_neg, map_sub, map_one]
        exact hall.2.2

/-- Pole cancellation data for Table 1 Row 3 (`R < I`, `bpole = false`, `x_R = x_I⁻¹`). -/
lemma gog_pole_cancel_row3 {m : ℕ} (R : Fin (m + 2)) (j : Fin (m + 1))
    (hRI_lt : R < R.succAbove j) :
    let I := R.succAbove j
    let hRI : R ≠ I := (Fin.succAbove_ne R j).symm
    let vI : RatField (m + 2) := ratX I
    let xR_pole : RatField (m + 2) := (ratX I)⁻¹
    ∃ (P_pair : MvPolynomial (Fin (m + 2)) ℚ) (P_rest : Fin m → MvPolynomial (Fin (m + 2)) ℚ),
      P_pair.degreeOf R = 0 ∧ P_pair.degreeOf I ≤ 5 ∧
      (∀ r : Fin m, (P_rest r).degreeOf R = 0 ∧ (P_rest r).degreeOf I ≤ 2) ∧
      (((vI - 2) * (1 - 2 * vI) * (1 - vI ^ 2) * (1 - vI * (1 - vI)) / vI ^ 3) /
          gogLinOrig R (j, true) xR_pole = toRat P_pair / vI ^ 3) ∧
      (∀ r : Fin m,
        let J := embedAvoidTwo R I hRI r
        ((((vI - ratX J) * (vI + ratX J - 1) * (1 - vI * ratX J) * (1 - vI * (1 - ratX J))) / vI ^ 2) *
         (((1 - (1 - vI) * ratX J) * (1 - (1 - vI) * (1 - ratX J))) / vI)) /
        ((if J < R then (1 - ratX J * xR_pole) * (1 - (1 - ratX J) * xR_pole)
          else (1 - xR_pole * ratX J) * (1 - (1 - xR_pole) * ratX J)) *
         (if J < I then (1 - ratX J * ratX I) * (1 - (1 - ratX J) * ratX I)
          else (1 - ratX I * ratX J) * (1 - (1 - ratX I) * ratX J))) =
        toRat (P_rest r) / vI) := by
  intro I hRI vI xR_pole
  have hnotIR : ¬ (I < R) := not_lt.mpr (le_of_lt hRI_lt)
  have hdeg5 := gog_deg5_polyB R I hRI
  refine ⟨-((1 - 2 * X I) * (1 - X I ^ 2) * (1 - X I * (1 - X I))),
    fun r =>
      let J := embedAvoidTwo R I hRI r
      if J < R then (1 - (1 - X I) * X J) * (1 - (1 - X I) * (1 - X J))
      else if J < I then (X I + X J - 1) * (1 - (1 - X I) * X J)
      else (X I + X J - 1) * (1 - X I * (1 - X J)),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [MvPolynomial.degreeOf_neg]; exact hdeg5.1
  · rw [MvPolynomial.degreeOf_neg]; exact hdeg5.2
  · intro r; dsimp only
    have hne := embedAvoidTwo_ne R I hRI r
    split_ifs
    · exact degreeOf_pair_prod_bounds R I _ hRI hne.1 hne.2 _ _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · exact degreeOf_pair_prod_bounds R I _ hRI hne.1 hne.2 _ _
        (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact degreeOf_pair_prod_bounds R I _ hRI hne.1 hne.2 _ _
        (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · simp only [gogLinOrig, hnotIR, ↓reduceIte, map_neg, map_mul, map_sub, map_pow, map_one,
      map_ofNat, vI, xR_pole, I]
    exact gog_row35_pair_field (ratX (R.succAbove j)) (ratX_ne_zero _) (gog_single_lin_ne_zero _).2
  · intro r; dsimp only [vI, xR_pole]
    set J := embedAvoidTwo R I hRI r
    have hnz6 := gog_six_pair_factors_ne_zero I J (embedAvoidTwo_ne R I hRI r).2.symm
    have hall := gog_rest_inv_field (ratX I) (ratX J) (ratX_ne_zero I)
      hnz6.1 hnz6.2.1 hnz6.2.2.1 hnz6.2.2.2.1 hnz6.2.2.2.2.1 hnz6.2.2.2.2.2
    by_cases hJR : J < R
    · have hJI : J < I := lt_trans hJR hRI_lt
      simp only [hJR, hJI, ↓reduceIte, map_mul, map_sub, map_one]
      exact hall.1
    · by_cases hJI : J < I
      · simp only [hJR, hJI, ↓reduceIte, map_mul, map_sub, map_add, map_one]
        exact hall.2.2.2
      · simp only [hJR, hJI, ↓reduceIte, map_mul, map_sub, map_add, map_one]
        exact hall.2.2.1

/-- Pole cancellation data for Table 1 Row 5 (`R < I`, `bpole = true`, `x_R = 1 - x_I⁻¹`). -/
lemma gog_pole_cancel_row5 {m : ℕ} (R : Fin (m + 2)) (j : Fin (m + 1))
    (hRI_lt : R < R.succAbove j) :
    let I := R.succAbove j
    let hRI : R ≠ I := (Fin.succAbove_ne R j).symm
    let vI : RatField (m + 2) := ratX I
    let xR_pole : RatField (m + 2) := 1 - (ratX I)⁻¹
    ∃ (P_pair : MvPolynomial (Fin (m + 2)) ℚ) (P_rest : Fin m → MvPolynomial (Fin (m + 2)) ℚ),
      P_pair.degreeOf R = 0 ∧ P_pair.degreeOf I ≤ 5 ∧
      (∀ r : Fin m, (P_rest r).degreeOf R = 0 ∧ (P_rest r).degreeOf I ≤ 2) ∧
      (((vI - 2) * (1 - 2 * vI) * (1 - vI ^ 2) * (1 - vI * (1 - vI)) / vI ^ 3) /
          gogLinOrig R (j, false) xR_pole = toRat P_pair / vI ^ 3) ∧
      (∀ r : Fin m,
        let J := embedAvoidTwo R I hRI r
        ((((vI - ratX J) * (vI + ratX J - 1) * (1 - vI * ratX J) * (1 - vI * (1 - ratX J))) / vI ^ 2) *
         (((1 - (1 - vI) * ratX J) * (1 - (1 - vI) * (1 - ratX J))) / vI)) /
        ((if J < R then (1 - ratX J * xR_pole) * (1 - (1 - ratX J) * xR_pole)
          else (1 - xR_pole * ratX J) * (1 - (1 - xR_pole) * ratX J)) *
         (if J < I then (1 - ratX J * ratX I) * (1 - (1 - ratX J) * ratX I)
          else (1 - ratX I * ratX J) * (1 - (1 - ratX I) * ratX J))) =
        toRat (P_rest r) / vI) := by
  intro I hRI vI xR_pole
  have hdeg5 := gog_deg5_polyB R I hRI
  refine ⟨-((1 - 2 * X I) * (1 - X I ^ 2) * (1 - X I * (1 - X I))),
    fun r =>
      let J := embedAvoidTwo R I hRI r
      if J < R then (X I - X J) * (X I + X J - 1)
      else if J < I then (X I + X J - 1) * (1 - (1 - X I) * X J)
      else (X I + X J - 1) * (1 - X I * (1 - X J)),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [MvPolynomial.degreeOf_neg]; exact hdeg5.1
  · rw [MvPolynomial.degreeOf_neg]; exact hdeg5.2
  · intro r; dsimp only
    have hne := embedAvoidTwo_ne R I hRI r
    split_ifs
    · exact degreeOf_pair_prod_bounds R I _ hRI hne.1 hne.2 _ _
        (Or.inl rfl)
        (Or.inr (Or.inl rfl))
    · exact degreeOf_pair_prod_bounds R I _ hRI hne.1 hne.2 _ _
        (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact degreeOf_pair_prod_bounds R I _ hRI hne.1 hne.2 _ _
        (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · simp only [gogLinOrig, map_neg, map_mul, map_sub, map_pow, map_one, map_ofNat, vI, xR_pole, I]
    exact gog_row5_pair_field (ratX (R.succAbove j)) (ratX_ne_zero _) (gog_single_lin_ne_zero _).2
  · intro r; dsimp only [vI, xR_pole]
    set J := embedAvoidTwo R I hRI r
    have hnz6 := gog_six_pair_factors_ne_zero I J (embedAvoidTwo_ne R I hRI r).2.symm
    have hall := gog_rest_row5_field (ratX I) (ratX J) (ratX_ne_zero I)
      hnz6.1 hnz6.2.1 hnz6.2.2.1 hnz6.2.2.2.1 hnz6.2.2.2.2.1 hnz6.2.2.2.2.2
    by_cases hJR : J < R
    · have hJI : J < I := lt_trans hJR hRI_lt
      simp only [hJR, hJI, ↓reduceIte, map_mul, map_sub, map_add, map_one]
      exact hall.1
    · by_cases hJI : J < I
      · simp only [hJR, hJI, ↓reduceIte, map_mul, map_sub, map_add, map_one]
        exact hall.2.1
      · simp only [hJR, hJI, ↓reduceIte, map_mul, map_sub, map_add, map_one]
        exact hall.2.2

/-- Unified pole-term `FlipInvUnderWB` reduction for a single Gog pole `(j, bpole)`. -/
lemma gog_pole_term_flipInvUnderWB {m D : ℕ} (a b : Fin (m + 2) → ℕ) (R : Fin (m + 2))
    (j : Fin (m + 1)) (bpole : Bool)
    (M : MvPolynomial (Fin (m + 2)) ℚ) (hM : ∀ i, M.degreeOf i ≤ D)
    (εR εI : Bool) (t_shift a_u b_u c_v d_v : ℕ)
    (hau : 1 ≤ a_u) (hbu : 1 ≤ b_u) (hcv : 1 ≤ c_v) (hdv : 1 ≤ d_v)
    (hDu : D + c_v + 1 ≤ a_u + b_u)
    (hDv : (D + 2 * (m + 2) + 1) + a_u + 1 ≤ c_v + d_v)
    (hdata :
      let I := R.succAbove j
      let hRI : R ≠ I := (Fin.succAbove_ne R j).symm
      let xR_pole := (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (gogPoleCoeff R (j, bpole)))⁻¹
      let v : Fin (m + 2) → RatField (m + 2) := fun t => if t = R then xR_pole else ratX t
      let u := flipExpr εR (ratX R)
      let vI := flipExpr εI (ratX I)
      (ratX R ^ a R * (1 - ratX R) ^ b R = u ^ a_u * (1 - u) ^ b_u) ∧
      ((ratX I ^ a I * (1 - ratX I) ^ b I) * vI ^ (t_shift + m) = vI ^ c_v * (1 - vI) ^ d_v) ∧
      (gogLinOrig R (j, bpole) (ratX R) = 1 - u * vI) ∧
      (vI ≠ 0) ∧
      (flipExpr εR (v R) = vI⁻¹) ∧
      (flipExpr εI (v I) = vI) ∧
      (∃ (P_pair : MvPolynomial (Fin (m + 2)) ℚ) (P_rest : Fin m → MvPolynomial (Fin (m + 2)) ℚ),
        P_pair.degreeOf R = 0 ∧ P_pair.degreeOf I ≤ 5 ∧
        (∀ r : Fin m, (P_rest r).degreeOf R = 0 ∧ (P_rest r).degreeOf I ≤ 2) ∧
        (((vI - 2) * (1 - 2 * vI) * (1 - vI ^ 2) * (1 - vI * (1 - vI)) / vI ^ 3) /
            gogLinOrig R (j, !bpole) xR_pole = toRat P_pair / vI ^ t_shift) ∧
        (∀ r : Fin m,
          let J := embedAvoidTwo R I hRI r
          ((((vI - ratX J) * (vI + ratX J - 1) * (1 - vI * ratX J) * (1 - vI * (1 - ratX J))) / vI ^ 2) *
           (((1 - (1 - vI) * ratX J) * (1 - (1 - vI) * (1 - ratX J))) / vI)) /
          ((if J < R then (1 - ratX J * xR_pole) * (1 - (1 - ratX J) * xR_pole)
            else (1 - xR_pole * ratX J) * (1 - (1 - xR_pole) * ratX J)) *
           (if J < I then (1 - ratX J * ratX I) * (1 - (1 - ratX J) * ratX I)
            else (1 - ratX I * ratX J) * (1 - (1 - ratX I) * ratX J))) =
          toRat (P_rest r) / vI))) :
    let single (i : Fin (m + 2)) : RatField (m + 2) := ratX i ^ a i * (1 - ratX i) ^ b i
    let singleM (u : Fin (m + 1)) : RatField (m + 1) :=
      ratX u ^ a (R.succAbove u) * (1 - ratX u) ^ b (R.succAbove u)
    let QnoR_M : RatField (m + 1) :=
      ∏ p : Fin (m + 1), ∏ q ∈ Finset.univ.filter (fun q : Fin (m + 1) => p < q),
        (1 - ratX p * ratX q) * (1 - (1 - ratX p) * ratX q)
    let restM : RatField (m + 1) := (∏ u : Fin (m + 1), singleM u) * QnoR_M
    let P_phi : Polynomial (RatField (m + 1)) :=
      isolateVarPoly R (MvPolynomial.map (Int.castRingHom ℚ) (polyPhi (m + 2)))
    FlipInvUnderWB R
      ((toRat M *
        (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (P_phi.eval (gogPoleCoeff R (j, bpole))⁻¹) /
          ∏ jb' ∈ Finset.univ.erase (j, bpole),
            gogLinOrig R jb' (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (gogPoleCoeff R (j, bpole)))⁻¹) *
        (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ restM)⁻¹) /
        (single R * gogLinOrig R (j, bpole) (ratX R))) := by
  intro single singleM QnoR_M restM P_phi
  let I : Fin (m + 2) := R.succAbove j
  have hRI : R ≠ I := (Fin.succAbove_ne R j).symm
  let xR_pole : RatField (m + 2) :=
    (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (gogPoleCoeff R (j, bpole)))⁻¹
  let v : Fin (m + 2) → RatField (m + 2) := fun t => if t = R then xR_pole else ratX t
  let u := flipExpr εR (ratX R)
  let vI := flipExpr εI (ratX I)
  rcases hdata with ⟨hsR, hsI, hlin_uv, hvI_nz, hvR_inv, hvI_eq, P_pair, P_rest, hPpr_R, hPpr_I, hPr_deg, hpair_id, hrest_id⟩
  have hv_avoid : ∀ r : Fin m, v (embedAvoidTwo R I hRI r) = ratX (embedAvoidTwo R I hRI r) :=
    fun r => by simp [v, (embedAvoidTwo_ne R I hRI r).1]
  have hP_eval :
      embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (P_phi.eval (gogPoleCoeff R (j, bpole))⁻¹) =
      MvPolynomial.eval₂ (Int.castRingHom (RatField (m + 2))) v (polyPhi (m + 2)) := by
    dsimp only [P_phi]
    rw [isolateVarPoly_eval, MvPolynomial.hom_eval₂, MvPolynomial.eval₂_map]
    have hring : ((embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩).comp
        (algebraMap ℚ (RatField (m + 1)))).comp (Int.castRingHom ℚ) =
        Int.castRingHom (RatField (m + 2)) := RingHom.ext_int _ _
    rw [hring]
    congr 1; ext t
    by_cases ht : t = R
    · subst ht; simp [v, xR_pole]
    · simp only [ht, ↓reduceDIte, ↓reduceIte, embedRat_ratX, v]
      congr 1; exact succAbove_finRemove R t ht
  have hQ_erase_split :
      (∏ jb' ∈ Finset.univ.erase (j, bpole), gogLinOrig R jb' xR_pole) =
      gogLinOrig R (j, !bpole) xR_pole *
      ∏ r : Fin m,
        let J := embedAvoidTwo R I hRI r
        if J < R then (1 - ratX J * xR_pole) * (1 - (1 - ratX J) * xR_pole)
        else (1 - xR_pole * ratX J) * (1 - (1 - xR_pole) * ratX J) := by
    have hother_mem : (j, !bpole) ∈ Finset.univ.erase (j, bpole) :=
      Finset.mem_erase.mpr ⟨by cases bpole <;> simp, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hother_mem]
    congr 1
    have hS_eq : (Finset.univ.erase (j, bpole)).erase (j, !bpole) =
        (Finset.univ.erase j) ×ˢ (Finset.univ : Finset Bool) := by
      ext ⟨u', bu⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_product]
      by_cases huj : u' = j
      · subst huj; cases bu <;> cases bpole <;> simp
      · simp [huj]
    rw [hS_eq, Finset.prod_product]
    symm
    refine Finset.prod_bij (fun r _ => finRemove R (embedAvoidTwo R I hRI r) (embedAvoidTwo_ne R I hRI r).1)
      ?_ ?_ ?_ ?_
    · intro r _
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq; have h1 := congrArg R.succAbove heq; rw [succAbove_finRemove] at h1
      exact (embedAvoidTwo_ne R I hRI r).2 h1
    · intro r₁ _ r₂ _ h
      have h1 := congrArg R.succAbove h; rw [succAbove_finRemove, succAbove_finRemove] at h1
      exact (embedAvoidTwo R I hRI).injective h1
    · intro u' hu
      have huI : R.succAbove u' ≠ I := fun h => (Finset.mem_erase.mp hu).1 (Fin.succAbove_right_injective h)
      rcases embedAvoidTwo_surj R I hRI (R.succAbove u') (Fin.succAbove_ne R u') huI with ⟨r, hr⟩
      refine ⟨r, Finset.mem_univ r, ?_⟩
      apply Fin.succAbove_right_injective (p := R); rw [succAbove_finRemove, hr]
    · intro r _
      rw [Fintype.prod_bool]
      simp only [gogLinOrig, succAbove_finRemove]
      split_ifs <;> ring
  let B_avoid : RatField m :=
    intPolyToRat (polyPhi m) /
      ((∏ r : Fin m,
          ratX r ^ a (embedAvoidTwo R I hRI r) * (1 - ratX r) ^ b (embedAvoidTwo R I hRI r)) *
       ∏ r₁ : Fin m, ∏ r₂ ∈ Finset.univ.filter (fun r₂ : Fin m => r₁ < r₂),
         (1 - ratX r₁ * ratX r₂) * (1 - (1 - ratX r₁) * ratX r₂))
  have hphi_m :
      MvPolynomial.eval₂ (Int.castRingHom (RatField (m + 2)))
        (fun r => v (embedAvoidTwo R I hRI r)) (polyDelta m) *
      MvPolynomial.eval₂ (Int.castRingHom (RatField (m + 2)))
        (fun r => v (embedAvoidTwo R I hRI r)) (evalZ (polyOmega m)) =
      embedRat (embedAvoidTwo R I hRI) (intPolyToRat (polyPhi m)) := by
    rw [polyPhi_eq_delta_mul_omega m, map_mul, map_mul]
    have hcomp : (embedRat (embedAvoidTwo R I hRI)).comp (intPolyToRat (k := m)) =
        MvPolynomial.eval₂Hom (Int.castRingHom (RatField (m + 2)))
          (fun r => v (embedAvoidTwo R I hRI r)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [intPolyToRat]
      · intro r; simp [intPolyToRat, embedRat_toRat, MvPolynomial.rename_X, hv_avoid r]
    exact congrArg₂ (· * ·) (RingHom.congr_fun hcomp (polyDelta m)).symm
      (RingHom.congr_fun hcomp (evalZ (polyOmega m))).symm
  have hrestM_split :
      embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ restM =
      single I *
      (∏ r : Fin m,
        let J := embedAvoidTwo R I hRI r
        if J < I then (1 - ratX J * ratX I) * (1 - (1 - ratX J) * ratX I)
        else (1 - ratX I * ratX J) * (1 - (1 - ratX I) * ratX J)) *
      embedRat (embedAvoidTwo R I hRI)
        ((∏ r : Fin m,
            ratX r ^ a (embedAvoidTwo R I hRI r) * (1 - ratX r) ^ b (embedAvoidTwo R I hRI r)) *
         ∏ r₁ : Fin m, ∏ r₂ ∈ Finset.univ.filter (fun r₂ : Fin m => r₁ < r₂),
           (1 - ratX r₁ * ratX r₂) * (1 - (1 - ratX r₁) * ratX r₂)) := by
    dsimp only [restM]
    rw [map_mul]
    have hS1 : embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (∏ u' : Fin (m + 1), singleM u') =
        single I * embedRat (embedAvoidTwo R I hRI)
          (∏ r : Fin m,
            ratX r ^ a (embedAvoidTwo R I hRI r) * (1 - ratX r) ^ b (embedAvoidTwo R I hRI r)) := by
      rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · simp [singleM, single, I, embedRat_ratX]
      · rw [map_prod]
        symm
        refine Finset.prod_bij (fun r _ => finRemove R (embedAvoidTwo R I hRI r) (embedAvoidTwo_ne R I hRI r).1)
          ?_ ?_ ?_ ?_
        · intro r _
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro heq; have h1 := congrArg R.succAbove heq; rw [succAbove_finRemove] at h1
          exact (embedAvoidTwo_ne R I hRI r).2 h1
        · intro r₁ _ r₂ _ h
          have h1 := congrArg R.succAbove h; rw [succAbove_finRemove, succAbove_finRemove] at h1
          exact (embedAvoidTwo R I hRI).injective h1
        · intro u' hu
          have huI : R.succAbove u' ≠ I := fun h => (Finset.mem_erase.mp hu).1 (Fin.succAbove_right_injective h)
          rcases embedAvoidTwo_surj R I hRI (R.succAbove u') (Fin.succAbove_ne R u') huI with ⟨r, hr⟩
          refine ⟨r, Finset.mem_univ r, ?_⟩
          apply Fin.succAbove_right_injective (p := R); rw [succAbove_finRemove, hr]
        · intro r _
          simp only [singleM, map_mul, map_pow, map_sub, map_one, embedRat_ratX]
          change ratX (embedAvoidTwo R I hRI r) ^ _ * (1 - ratX (embedAvoidTwo R I hRI r)) ^ _ =
            ratX (R.succAbove (finRemove R (embedAvoidTwo R I hRI r) _)) ^ _ *
              (1 - ratX (R.succAbove (finRemove R (embedAvoidTwo R I hRI r) _))) ^ _
          rw [succAbove_finRemove]
    have hQ1 : embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ QnoR_M =
        (∏ r : Fin m,
          let J := embedAvoidTwo R I hRI r
          if J < I then (1 - ratX J * ratX I) * (1 - (1 - ratX J) * ratX I)
          else (1 - ratX I * ratX J) * (1 - (1 - ratX I) * ratX J)) *
        embedRat (embedAvoidTwo R I hRI)
          (∏ r₁ : Fin m, ∏ r₂ ∈ Finset.univ.filter (fun r₂ : Fin m => r₁ < r₂),
            (1 - ratX r₁ * ratX r₂) * (1 - (1 - ratX r₁) * ratX r₂)) := by
      dsimp only [QnoR_M]
      simp only [map_prod, map_mul, map_sub, map_one, embedRat_ratX]
      change (∏ p : Fin (m + 1), ∏ q ∈ Finset.univ.filter (fun q : Fin (m + 1) => p < q),
          (1 - ratX (R.succAbove p) * ratX (R.succAbove q)) *
            (1 - (1 - ratX (R.succAbove p)) * ratX (R.succAbove q))) = _
      rw [prod_pairs_split_second R I hRI
        (fun p q => (1 - ratX p * ratX q) * (1 - (1 - ratX p) * ratX q))]
    rw [hS1, hQ1, map_mul]; ring
  rcases polyDelta_eval_at_inv R I hRI εR εI v hvI_nz hvR_inv hvI_eq with ⟨s, _, hdel_eval⟩
  have hom_eval := polyOmega_eval_at_inv R I hRI εR εI v hvI_nz hvR_inv hvI_eq
  let N_tot : MvPolynomial (Fin (m + 2)) ℚ :=
    M * (MvPolynomial.C (s : ℚ) * P_pair * ∏ r : Fin m, P_rest r)
  have hN_degR : N_tot.degreeOf R ≤ D := by
    have hprodR : (∏ r : Fin m, P_rest r).degreeOf R = 0 :=
      Nat.eq_zero_of_le_zero (le_trans (MvPolynomial.degreeOf_prod_le _ _ _)
        (by simp [fun r => (hPr_deg r).1]))
    have h1 : (MvPolynomial.C (s : ℚ) * P_pair * ∏ r : Fin m, P_rest r).degreeOf R ≤ 0 := by
      refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
      have hcp : (MvPolynomial.C (s : ℚ) * P_pair : MvPolynomial (Fin (m + 2)) ℚ).degreeOf R ≤ 0 :=
        le_trans (MvPolynomial.degreeOf_mul_le R (MvPolynomial.C (s : ℚ)) P_pair)
          (by rw [MvPolynomial.degreeOf_C, zero_add, hPpr_R])
      omega
    dsimp only [N_tot]
    have := MvPolynomial.degreeOf_mul_le R M (MvPolynomial.C (s : ℚ) * P_pair * ∏ r : Fin m, P_rest r)
    have := hM R; omega
  have hN_degI : N_tot.degreeOf I ≤ D + 2 * (m + 2) + 1 := by
    have hprodI : (∏ r : Fin m, P_rest r).degreeOf I ≤ 2 * m := by
      refine le_trans (MvPolynomial.degreeOf_prod_le _ _ _) ?_
      calc ∑ r : Fin m, (P_rest r).degreeOf I ≤ ∑ _r : Fin m, 2 :=
            Finset.sum_le_sum fun r _ => (hPr_deg r).2
        _ = 2 * m := by simp [mul_comm]
    have h1 : (MvPolynomial.C (s : ℚ) * P_pair * ∏ r : Fin m, P_rest r).degreeOf I ≤ 5 + 2 * m := by
      refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
      have hcp : (MvPolynomial.C (s : ℚ) * P_pair : MvPolynomial (Fin (m + 2)) ℚ).degreeOf I ≤ 5 :=
        le_trans (MvPolynomial.degreeOf_mul_le I (MvPolynomial.C (s : ℚ)) P_pair)
          (by rw [MvPolynomial.degreeOf_C, zero_add]; exact hPpr_I)
      omega
    dsimp only [N_tot]
    have := MvPolynomial.degreeOf_mul_le I M (MvPolynomial.C (s : ℚ) * P_pair * ∏ r : Fin m, P_rest r)
    have := hM I; omega
  have hterm_eq :
      (toRat M *
        (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (P_phi.eval (gogPoleCoeff R (j, bpole))⁻¹) /
          ∏ jb' ∈ Finset.univ.erase (j, bpole),
            gogLinOrig R jb' (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (gogPoleCoeff R (j, bpole)))⁻¹) *
        (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ restM)⁻¹) /
        (single R * gogLinOrig R (j, bpole) (ratX R)) =
      (toRat N_tot / (u ^ a_u * (1 - u) ^ b_u * vI ^ c_v * (1 - vI) ^ d_v * (1 - u * vI))) *
        embedRat (embedAvoidTwo R I hRI) B_avoid := by
    change (toRat M *
      (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (P_phi.eval (gogPoleCoeff R (j, bpole))⁻¹) /
        ∏ jb' ∈ Finset.univ.erase (j, bpole), gogLinOrig R jb' xR_pole) *
      (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ restM)⁻¹) /
      (single R * gogLinOrig R (j, bpole) (ratX R)) = _
    rw [hP_eval, polyPhi_eq_delta_mul_omega (m + 2), eval₂_mul, hdel_eval, hom_eval,
      hQ_erase_split, hrestM_split]
    have hprod_cancel :
        ((∏ r : Fin m,
            ((vI - v (embedAvoidTwo R I hRI r)) * (vI + v (embedAvoidTwo R I hRI r) - 1) *
             (1 - vI * v (embedAvoidTwo R I hRI r)) * (1 - vI * (1 - v (embedAvoidTwo R I hRI r)))) / vI ^ 2) *
         (∏ r : Fin m,
            ((1 - (1 - vI) * v (embedAvoidTwo R I hRI r)) *
             (1 - (1 - vI) * (1 - v (embedAvoidTwo R I hRI r)))) / vI)) /
        ((∏ r : Fin m,
            let J := embedAvoidTwo R I hRI r
            if J < R then (1 - ratX J * xR_pole) * (1 - (1 - ratX J) * xR_pole)
            else (1 - xR_pole * ratX J) * (1 - (1 - xR_pole) * ratX J)) *
         (∏ r : Fin m,
            let J := embedAvoidTwo R I hRI r
            if J < I then (1 - ratX J * ratX I) * (1 - (1 - ratX J) * ratX I)
            else (1 - ratX I * ratX J) * (1 - (1 - ratX I) * ratX J))) =
        (∏ r : Fin m, toRat (P_rest r)) / vI ^ m := by
      simp_rw [hv_avoid]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      have hpm : vI ^ m = ∏ _r : Fin m, vI := by simp
      rw [hpm, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun r _ => hrest_id r
    have hB_rat : embedRat (embedAvoidTwo R I hRI) B_avoid =
        embedRat (embedAvoidTwo R I hRI) (intPolyToRat (polyPhi m)) /
        embedRat (embedAvoidTwo R I hRI)
          ((∏ r : Fin m,
              ratX r ^ a (embedAvoidTwo R I hRI r) * (1 - ratX r) ^ b (embedAvoidTwo R I hRI r)) *
           ∏ r₁ : Fin m, ∏ r₂ ∈ Finset.univ.filter (fun r₂ : Fin m => r₁ < r₂),
             (1 - ratX r₁ * ratX r₂) * (1 - (1 - ratX r₁) * ratX r₂)) := by
      simp only [B_avoid, map_div₀]
    have hN_rat : toRat N_tot =
        toRat M * ((s : RatField (m + 2)) * toRat P_pair * ∏ r : Fin m, toRat (P_rest r)) := by
      simp [N_tot, map_mul, map_prod]
    rw [hB_rat, hN_rat, ← hphi_m]
    have hdenR : single R = u ^ a_u * (1 - u) ^ b_u := hsR
    have hdenI : u ^ a_u * (1 - u) ^ b_u * vI ^ c_v * (1 - vI) ^ d_v * (1 - u * vI) =
        u ^ a_u * (1 - u) ^ b_u * (single I * vI ^ t_shift * vI ^ m) * (1 - u * vI) := by
      have h1 : vI ^ c_v * (1 - vI) ^ d_v = single I * (vI ^ t_shift * vI ^ m) := by
        rw [← pow_add]; exact hsI.symm
      calc u ^ a_u * (1 - u) ^ b_u * vI ^ c_v * (1 - vI) ^ d_v * (1 - u * vI)
          = u ^ a_u * (1 - u) ^ b_u * (vI ^ c_v * (1 - vI) ^ d_v) * (1 - u * vI) := by ring
        _ = u ^ a_u * (1 - u) ^ b_u * (single I * (vI ^ t_shift * vI ^ m)) * (1 - u * vI) := by rw [h1]
        _ = u ^ a_u * (1 - u) ^ b_u * (single I * vI ^ t_shift * vI ^ m) * (1 - u * vI) := by ring
    rw [hdenR, hdenI, hlin_uv]
    set X1 := (vI - 2) * (1 - 2 * vI) * (1 - vI ^ 2) * (1 - vI * (1 - vI)) / vI ^ 3
    set Y1 := gogLinOrig R (j, !bpole) xR_pole
    set X2 := (∏ r : Fin m,
        ((vI - v (embedAvoidTwo R I hRI r)) * (vI + v (embedAvoidTwo R I hRI r) - 1) *
         (1 - vI * v (embedAvoidTwo R I hRI r)) * (1 - vI * (1 - v (embedAvoidTwo R I hRI r)))) / vI ^ 2) *
      (∏ r : Fin m,
        ((1 - (1 - vI) * v (embedAvoidTwo R I hRI r)) *
         (1 - (1 - vI) * (1 - v (embedAvoidTwo R I hRI r)))) / vI)
    set Y2 := (∏ r : Fin m,
        let J := embedAvoidTwo R I hRI r
        if J < R then (1 - ratX J * xR_pole) * (1 - (1 - ratX J) * xR_pole)
        else (1 - xR_pole * ratX J) * (1 - (1 - xR_pole) * ratX J)) *
      (∏ r : Fin m,
        let J := embedAvoidTwo R I hRI r
        if J < I then (1 - ratX J * ratX I) * (1 - (1 - ratX J) * ratX I)
        else (1 - ratX I * ratX J) * (1 - (1 - ratX I) * ratX J))
    set D_rest := embedRat (embedAvoidTwo R I hRI)
      ((∏ r : Fin m,
          ratX r ^ a (embedAvoidTwo R I hRI r) * (1 - ratX r) ^ b (embedAvoidTwo R I hRI r)) *
       ∏ r₁ : Fin m, ∏ r₂ ∈ Finset.univ.filter (fun r₂ : Fin m => r₁ < r₂),
         (1 - ratX r₁ * ratX r₂) * (1 - (1 - ratX r₁) * ratX r₂))
    set N_m := MvPolynomial.eval₂ (Int.castRingHom (RatField (m + 2)))
        (fun r => v (embedAvoidTwo R I hRI r)) (polyDelta m) *
      MvPolynomial.eval₂ (Int.castRingHom (RatField (m + 2)))
        (fun r => v (embedAvoidTwo R I hRI r)) (evalZ (polyOmega m))
    have hstep :
        (toRat M *
          ((s : RatField (m + 2)) * X1 *
            (∏ r : Fin m,
              ((vI - v (embedAvoidTwo R I hRI r)) * (vI + v (embedAvoidTwo R I hRI r) - 1) *
               (1 - vI * v (embedAvoidTwo R I hRI r)) * (1 - vI * (1 - v (embedAvoidTwo R I hRI r)))) / vI ^ 2) *
            MvPolynomial.eval₂ (Int.castRingHom (RatField (m + 2)))
              (fun r => v (embedAvoidTwo R I hRI r)) (polyDelta m) *
            ((∏ r : Fin m,
              ((1 - (1 - vI) * v (embedAvoidTwo R I hRI r)) *
               (1 - (1 - vI) * (1 - v (embedAvoidTwo R I hRI r)))) / vI) *
            MvPolynomial.eval₂ (Int.castRingHom (RatField (m + 2)))
              (fun r => v (embedAvoidTwo R I hRI r)) (evalZ (polyOmega m))) /
            (Y1 * ∏ r : Fin m,
              let J := embedAvoidTwo R I hRI r
              if J < R then (1 - ratX J * xR_pole) * (1 - (1 - ratX J) * xR_pole)
              else (1 - xR_pole * ratX J) * (1 - (1 - xR_pole) * ratX J))) *
          (single I *
            (∏ r : Fin m,
              let J := embedAvoidTwo R I hRI r
              if J < I then (1 - ratX J * ratX I) * (1 - (1 - ratX J) * ratX I)
              else (1 - ratX I * ratX J) * (1 - (1 - ratX I) * ratX J)) * D_rest)⁻¹) /
        (u ^ a_u * (1 - u) ^ b_u * (1 - u * vI)) =
        (toRat M * (s : RatField (m + 2)) * (X1 / Y1) * (X2 / Y2) /
          (u ^ a_u * (1 - u) ^ b_u * single I * (1 - u * vI))) * (N_m / D_rest) := by
      dsimp only [X2, Y2, N_m]; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hstep, hpair_id, hprod_cancel]
    dsimp only [single]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hterm_eq]
  exact flipInvUnderWB_twoVar_block R I hRI hau hbu hcv hdv εR εI N_tot
    (by omega) (by omega) B_avoid

/-- **General Zeilberger Act IV Theorem (`gog_flipInvUnderWB_gen`)**:
for any `m : ℕ`, positive exponents `a b : Fin (m + 2) → ℕ`, coordinate `R : Fin (m + 2)`,
and polynomial multiplier `M` of degree `≤ D` satisfying the Table 1 inequalities for `R`,
`toRat M * gogIntegrandGen (m + 2) a b` satisfies `FlipInvUnderWB R`. -/
theorem gog_flipInvUnderWB_gen {m D : ℕ} (a b : Fin (m + 2) → ℕ) (R : Fin (m + 2))
    (M : MvPolynomial (Fin (m + 2)) ℚ) (hM : ∀ i, M.degreeOf i ≤ D)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i)
    (hpoly : D + (m + 2) + 2 ≤ a R + b R)
    (hlt_uA : ∀ I : Fin (m + 2), I < R → D + (a I + (m + 2)) + 1 ≤ a R + b R)
    (hlt_vA : ∀ I : Fin (m + 2), I < R → (D + 2 * (m + 2) + 1) + a R + 1 ≤ (a I + (m + 2)) + b I)
    (hlt_uB : ∀ I : Fin (m + 2), I < R → D + (b I + (m + 2)) + 1 ≤ a R + b R)
    (hlt_vB : ∀ I : Fin (m + 2), I < R → (D + 2 * (m + 2) + 1) + a R + 1 ≤ (b I + (m + 2)) + a I)
    (hgt_u : ∀ I : Fin (m + 2), R < I → D + (a I + (m + 2) + 1) + 1 ≤ a R + b R)
    (hgt_vA : ∀ I : Fin (m + 2), R < I → (D + 2 * (m + 2) + 1) + a R + 1 ≤ (a I + (m + 2) + 1) + b I)
    (hgt_vB : ∀ I : Fin (m + 2), R < I → (D + 2 * (m + 2) + 1) + b R + 1 ≤ (a I + (m + 2) + 1) + b I) :
    FlipInvUnderWB R (toRat M * gogIntegrandGen (m + 2) a b) := by
  let single (i : Fin (m + 2)) : RatField (m + 2) := ratX i ^ a i * (1 - ratX i) ^ b i
  let singleM (j : Fin (m + 1)) : RatField (m + 1) :=
    ratX j ^ a (R.succAbove j) * (1 - ratX j) ^ b (R.succAbove j)
  let QnoR_M : RatField (m + 1) :=
    ∏ p : Fin (m + 1), ∏ q ∈ Finset.univ.filter (fun q : Fin (m + 1) => p < q),
      (1 - ratX p * ratX q) * (1 - (1 - ratX p) * ratX q)
  let P_phi : Polynomial (RatField (m + 1)) :=
    isolateVarPoly R (MvPolynomial.map (Int.castRingHom ℚ) (polyPhi (m + 2)))
  have hP_phi_deg : P_phi.natDegree ≤ 3 * (m + 2) - 2 := by
    refine le_trans (isolateVarPoly_natDegree_le R _) ?_
    exact le_trans (degreeOf_map_int_rat_le R (polyPhi (m + 2))) (degreeOf_polyPhi_le (by omega) R)
  rcases poly_simple_pole_pf (F := RatField (m + 1)) (ι := Fin (m + 1) × Bool)
      (gogPoleCoeff R) (gogPoleCoeff_ne_zero R) (gogPoleCoeff_injective R) P_phi with
    ⟨P_poly, hP_poly_deg, _, hpf⟩
  have hP_poly_le : P_poly.natDegree ≤ m + 2 := by
    have : Fintype.card (Fin (m + 1) × Bool) = 2 * (m + 1) := by simp; ring
    omega
  let scale (jb : Fin (m + 1) × Bool) : RatField (m + 2) :=
    if jb.2 = true ∧ ¬ (R.succAbove jb.1 < R) then 1 - ratX (R.succAbove jb.1) else 1
  have hlinOrig_eq : ∀ jb x,
      gogLinOrig R jb x = scale jb * (1 - embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (gogPoleCoeff R jb) * x) := by
    intro ⟨j, b'⟩ x
    cases b'
    · simp [gogLinOrig, scale, gogPoleCoeff, embedRat_ratX]
    · by_cases hlt : R.succAbove j < R
      · simp only [gogLinOrig, scale, gogPoleCoeff, hlt, ↓reduceIte, not_true_eq_false, and_false,
          one_mul, map_sub, map_one, embedRat_ratX]; rfl
      · simp only [gogLinOrig, scale, gogPoleCoeff, hlt, ↓reduceIte, true_and, map_div₀, map_neg,
          map_sub, map_one, embedRat_ratX]
        have hnz := one_sub_ratX_ne_zero (R.succAbove j)
        change 1 - (1 - x) * ratX (R.succAbove j) =
          (1 - ratX (R.succAbove j)) * (1 - (-ratX (R.succAbove j) / (1 - ratX (R.succAbove j))) * x)
        field_simp [hnz]; ring
  let scaleM (jb : Fin (m + 1) × Bool) : RatField (m + 1) :=
    if jb.2 = true ∧ ¬ (R.succAbove jb.1 < R) then 1 - ratX jb.1 else 1
  have hscale_emb : ∀ jb, embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (scaleM jb) = scale jb := by
    intro ⟨j, b'⟩; dsimp only [scaleM, scale]; split_ifs <;> simp [embedRat_ratX]
  have hpf_lift := congrArg (evalRatFuncAtR R) hpf
  simp only [map_div₀, map_add, map_sum, map_prod, map_sub, map_one, map_mul,
    evalRatFuncAtR_poly, evalRatFuncAtR_X, evalRatFuncAtR_C] at hpf_lift
  have hLHS_phi : evalPolyAtR R P_phi = intPolyToRat (polyPhi (m + 2)) :=
    evalPolyAtR_isolateVarPoly R (MvPolynomial.map (Int.castRingHom ℚ) (polyPhi (m + 2)))
  rw [hLHS_phi] at hpf_lift
  have hpf_orig :
      intPolyToRat (polyPhi (m + 2)) / (∏ jb : Fin (m + 1) × Bool, gogLinOrig R jb (ratX R)) =
      evalPolyAtR R (P_poly * Polynomial.C (∏ jb : Fin (m + 1) × Bool, scaleM jb)⁻¹) +
      ∑ jb : Fin (m + 1) × Bool,
        (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (P_phi.eval (gogPoleCoeff R jb)⁻¹) /
          ∏ jb' ∈ Finset.univ.erase jb,
            gogLinOrig R jb' (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (gogPoleCoeff R jb))⁻¹) /
          gogLinOrig R jb (ratX R) := by
    have hprod_lin : (∏ jb : Fin (m + 1) × Bool, gogLinOrig R jb (ratX R)) =
        (∏ jb : Fin (m + 1) × Bool, scale jb) *
        ∏ jb : Fin (m + 1) × Bool,
          (1 - embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (gogPoleCoeff R jb) * ratX R) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun jb _ => hlinOrig_eq jb (ratX R)
    rw [hprod_lin, mul_comm (∏ jb, scale jb), ← div_div, hpf_lift, add_div, Finset.sum_div]
    congr 1
    · rw [map_mul, evalPolyAtR_C, map_inv₀, map_prod]
      simp_rw [hscale_emb]; ring
    · refine Finset.sum_congr rfl fun jb _ => ?_
      have hscale_split : (∏ jb' : Fin (m + 1) × Bool, scale jb') =
          scale jb * ∏ jb' ∈ Finset.univ.erase jb, scale jb' :=
        (Finset.mul_prod_erase Finset.univ scale (Finset.mem_univ jb)).symm
      have hden_eq :
          (∏ jb' ∈ Finset.univ.erase jb,
            gogLinOrig R jb' (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (gogPoleCoeff R jb))⁻¹) =
          (∏ jb' ∈ Finset.univ.erase jb, scale jb') *
          embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩
            (∏ jb' ∈ Finset.univ.erase jb, (1 - gogPoleCoeff R jb' * (gogPoleCoeff R jb)⁻¹)) := by
        rw [map_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun jb' _ => ?_
        rw [hlinOrig_eq, map_sub, map_one, map_mul, map_inv₀]
      rw [hden_eq, hlinOrig_eq jb (ratX R), hscale_split]
      simp only [map_prod, map_sub, map_one, map_mul, div_eq_mul_inv, mul_inv]; ring
  have hpair_split :
      (∏ p : Fin (m + 2), ∏ q ∈ Finset.univ.filter (fun q : Fin (m + 2) => p < q),
        (1 - ratX p * ratX q) * (1 - (1 - ratX p) * ratX q)) =
      (∏ jb : Fin (m + 1) × Bool, gogLinOrig R jb (ratX R)) *
        embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ QnoR_M := by
    rw [prod_pairs_split_one R (fun p q => (1 - ratX p * ratX q) * (1 - (1 - ratX p) * ratX q))]
    congr 1
    · rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fintype.prod_bool]
      by_cases hlt : R.succAbove j < R
      · simp only [hlt, ↓reduceIte, gogLinOrig]; ring
      · simp only [hlt, ↓reduceIte, gogLinOrig]; ring
    · simp only [QnoR_M, map_prod, map_mul, map_sub, map_one, embedRat_ratX]; rfl
  have hsingle_split : (∏ i : Fin (m + 2), single i) =
      single R * embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (∏ j : Fin (m + 1), singleM j) := by
    rw [Fin.prod_univ_succAbove _ R]
    congr 1
    simp only [single, singleM, map_prod, map_mul, map_pow, map_sub, map_one, embedRat_ratX]; rfl
  let restM : RatField (m + 1) := (∏ j : Fin (m + 1), singleM j) * QnoR_M
  have hdecomp : toRat M * gogIntegrandGen (m + 2) a b =
      evalPolyAtR R
        (isolateVarPoly R M * (P_poly * Polynomial.C (∏ jb : Fin (m + 1) × Bool, scaleM jb)⁻¹) *
          Polynomial.C restM⁻¹) / single R +
      ∑ jb : Fin (m + 1) × Bool,
        (toRat M *
          (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (P_phi.eval (gogPoleCoeff R jb)⁻¹) /
            ∏ jb' ∈ Finset.univ.erase jb,
              gogLinOrig R jb' (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (gogPoleCoeff R jb))⁻¹) *
          (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ restM)⁻¹) /
          (single R * gogLinOrig R jb (ratX R)) := by
    unfold gogIntegrandGen
    change toRat M * (intPolyToRat (polyPhi (m + 2)) /
        ((∏ i : Fin (m + 2), single i) *
          ∏ i : Fin (m + 2), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i < j),
            (1 - ratX i * ratX j) * (1 - (1 - ratX i) * ratX j))) = _
    rw [hsingle_split, hpair_split]
    have hrearr :
        toRat M * (intPolyToRat (polyPhi (m + 2)) /
          (single R * embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (∏ j : Fin (m + 1), singleM j) *
            ((∏ jb : Fin (m + 1) × Bool, gogLinOrig R jb (ratX R)) *
              embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ QnoR_M))) =
        (toRat M / (single R * embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ restM)) *
          (intPolyToRat (polyPhi (m + 2)) / ∏ jb : Fin (m + 1) × Bool, gogLinOrig R jb (ratX R)) := by
      simp only [restM, map_mul, div_eq_mul_inv, mul_inv]; ring
    rw [hrearr, hpf_orig, mul_add, Finset.mul_sum]
    congr 1
    · have h1 : evalPolyAtR R
          (isolateVarPoly R M * (P_poly * Polynomial.C (∏ jb : Fin (m + 1) × Bool, scaleM jb)⁻¹) *
            Polynomial.C restM⁻¹) =
          toRat M * evalPolyAtR R (P_poly * Polynomial.C (∏ jb : Fin (m + 1) × Bool, scaleM jb)⁻¹) *
            (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ restM)⁻¹ := by
        rw [map_mul, map_mul, evalPolyAtR_isolateVarPoly, evalPolyAtR_C,
          map_inv₀ (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩)]
      rw [h1]; ring
    · refine Finset.sum_congr rfl fun jb _ => ?_; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hdecomp]
  apply flipInvUnderWB_add
  · have hdeg_poly :
        (isolateVarPoly R M * (P_poly * Polynomial.C (∏ jb : Fin (m + 1) × Bool, scaleM jb)⁻¹) *
          Polynomial.C restM⁻¹).natDegree ≤ D + (m + 2) := by
      have h1 : (P_poly * Polynomial.C (∏ jb : Fin (m + 1) × Bool, scaleM jb)⁻¹).natDegree ≤ m + 2 :=
        le_trans Polynomial.natDegree_mul_le (by simp [hP_poly_le])
      have h2 := le_trans (isolateVarPoly_natDegree_le R M) (hM R)
      calc _ ≤ (isolateVarPoly R M * (P_poly * Polynomial.C (∏ jb, scaleM jb)⁻¹)).natDegree +
              (Polynomial.C restM⁻¹).natDegree := Polynomial.natDegree_mul_le
        _ ≤ ((isolateVarPoly R M).natDegree +
              (P_poly * Polynomial.C (∏ jb, scaleM jb)⁻¹).natDegree) + 0 :=
            Nat.add_le_add Polynomial.natDegree_mul_le (le_of_eq (Polynomial.natDegree_C restM⁻¹))
        _ ≤ D + (m + 2) := by omega
    exact flipInvUnderWB_oneVar_block R (ha R) (hb R) hpoly _ hdeg_poly
  · refine flipInvUnderWB_sum Finset.univ _ fun ⟨j, bpole⟩ _ => ?_
    let I : Fin (m + 2) := R.succAbove j
    have hRI : R ≠ I := (Fin.succAbove_ne R j).symm
    rcases lt_or_gt_of_ne hRI.symm with hIR | hRI_lt
    · have hIR' : R.succAbove j < R := hIR
      cases bpole
      · refine gog_pole_term_flipInvUnderWB a b R j false M hM false false 2
          (a R) (b R) (a I + (m + 2)) (b I)
          (ha R) (hb R) (by omega) (hb I) (hlt_uA I hIR) (hlt_vA I hIR) ?_
        have hxR : (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (gogPoleCoeff R (j, false)))⁻¹ =
            (ratX (R.succAbove j))⁻¹ := by simp [gogPoleCoeff, embedRat_ratX]
        refine ⟨rfl, ?_, by simp [gogLinOrig, flipExpr]; ring, ratX_ne_zero I,
          by simp [flipExpr, hxR], by simp [flipExpr], ?_⟩
        · dsimp only [flipExpr, I]; rw [ite_eq_right Bool.false_ne_true, mul_right_comm, ← pow_add]
          congr 1; congr 1; ring
        · simpa only [hxR, flipExpr, Bool.false_eq_true, ↓reduceIte, Bool.not_false] using
            gog_pole_cancel_row2 R j hIR
      · refine gog_pole_term_flipInvUnderWB a b R j true M hM false true 2
          (a R) (b R) (b I + (m + 2)) (a I)
          (ha R) (hb R) (by omega) (ha I) (hlt_uB I hIR) (hlt_vB I hIR) ?_
        have hxR : (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (gogPoleCoeff R (j, true)))⁻¹ =
            (1 - ratX (R.succAbove j))⁻¹ := by
          have h1 : gogPoleCoeff R (j, true) = 1 - ratX j := by
            dsimp only [gogPoleCoeff]; rw [ite_eq_left hIR']
          rw [h1, map_sub, map_one, embedRat_ratX]; rfl
        refine ⟨rfl, ?_, by dsimp only [gogLinOrig, flipExpr]; rw [ite_eq_left hIR', ite_eq_right Bool.false_ne_true, ite_eq_left rfl]; ring,
          one_sub_ratX_ne_zero I, by simp [flipExpr, hxR], by simp [flipExpr], ?_⟩
        · dsimp only [flipExpr, I]
          rw [ite_eq_left rfl, sub_sub_cancel, mul_assoc, ← pow_add, mul_comm (ratX _ ^ _)]
          congr 1; congr 1; ring
        · simpa only [hxR, flipExpr, ↓reduceIte, Bool.not_true] using
            gog_pole_cancel_row4 R j hIR
    · have hnotIR' : ¬ (R.succAbove j < R) := not_lt.mpr (le_of_lt hRI_lt)
      cases bpole
      · refine gog_pole_term_flipInvUnderWB a b R j false M hM false false 3
          (a R) (b R) (a I + (m + 2) + 1) (b I)
          (ha R) (hb R) (by omega) (hb I) (hgt_u I hRI_lt) (hgt_vA I hRI_lt) ?_
        have hxR : (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (gogPoleCoeff R (j, false)))⁻¹ =
            (ratX (R.succAbove j))⁻¹ := by simp [gogPoleCoeff, embedRat_ratX]
        refine ⟨rfl, ?_, by simp [gogLinOrig, flipExpr]; ring, ratX_ne_zero I,
          by simp [flipExpr, hxR], by simp [flipExpr], ?_⟩
        · dsimp only [flipExpr, I]; rw [ite_eq_right Bool.false_ne_true, mul_right_comm, ← pow_add]
          congr 1; congr 1; ring
        · simpa only [hxR, flipExpr, Bool.false_eq_true, ↓reduceIte, Bool.not_false] using
            gog_pole_cancel_row3 R j hRI_lt
      · refine gog_pole_term_flipInvUnderWB a b R j true M hM true false 3
          (b R) (a R) (a I + (m + 2) + 1) (b I)
          (hb R) (ha R) (by omega) (hb I) (by have := hgt_u I hRI_lt; omega) (hgt_vB I hRI_lt) ?_
        have hxR : (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (gogPoleCoeff R (j, true)))⁻¹ =
            1 - (ratX (R.succAbove j))⁻¹ := by
          have h1 : gogPoleCoeff R (j, true) = -ratX j / (1 - ratX j) := by
            dsimp only [gogPoleCoeff]; rw [ite_eq_right hnotIR']
          rw [h1, map_div₀, map_neg, map_sub, map_one, embedRat_ratX]
          have hI_nz := ratX_ne_zero (R.succAbove j)
          have h1I_nz := one_sub_ratX_ne_zero (R.succAbove j)
          change (-ratX (R.succAbove j) / (1 - ratX (R.succAbove j)))⁻¹ = 1 - (ratX (R.succAbove j))⁻¹
          field_simp [hI_nz, h1I_nz]; ring
        refine ⟨by simp [flipExpr, sub_sub_cancel]; ring, ?_,
          by dsimp only [gogLinOrig, flipExpr]; rw [ite_eq_right hnotIR', ite_eq_left rfl, ite_eq_right Bool.false_ne_true],
          ratX_ne_zero I, by simp [flipExpr, hxR], by simp [flipExpr], ?_⟩
        · dsimp only [flipExpr, I]; rw [ite_eq_right Bool.false_ne_true, mul_right_comm, ← pow_add]
          congr 1; congr 1; ring
        · simpa only [hxR, flipExpr, Bool.false_eq_true, ↓reduceIte, Bool.not_true] using
            gog_pole_cancel_row5 R j hRI_lt

/-- **Proposition 3.2 (Gog Side, `paper.tex` Section 3)**: for any `D + k ≤ n`, any polynomial
`M` with individual degree `≤ D` in every variable, and any signed permutation `g ∈ W(B_k)`,
`iterRes (wbRatAction g (toRat M * gogIntegrand0 n k)) = iterRes (toRat M * gogIntegrand0 n k)`. -/
theorem prop_3_2_gog_averaging {n k D : ℕ} (hDn : D + k ≤ n)
    (M : MvPolynomial (Fin k) ℚ) (hM : ∀ i, M.degreeOf i ≤ D) (g : WB k) :
    iterRes (wbRatAction g (toRat M * gogIntegrand0 n k)) =
      iterRes (toRat M * gogIntegrand0 n k) := by
  cases k with
  | zero =>
    have hg : g = wbOne 0 := Prod.ext (Equiv.ext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)
    rw [hg, wbRatAction_one]
  | succ k' =>
    let P : MvPolynomial (Fin (k' + 1)) ℚ := M * MvPolynomial.map (Int.castRingHom ℚ) (polyPhi (k' + 1))
    let e : Fin (k' + 1) → ℕ := fun _ => n + 1
    let Q : MvPolynomial (Fin (k' + 1)) ℚ :=
      (∏ i : Fin (k' + 1), (1 - X i) ^ (n + 2 + i.val)) *
      ∏ i : Fin (k' + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (k' + 1) => i < j),
        (1 - X i * X j) * (1 - (1 - X i) * X j)
    have hQ_cc : MvPolynomial.constantCoeff Q ≠ 0 := by
      simp [Q, map_mul, map_prod, map_pow, map_sub, map_one]
    have he : ∀ i : Fin (k' + 1), 1 ≤ e i := fun _ => by dsimp only [e]; omega
    have hform : toRat M * gogIntegrand0 n (k' + 1) =
        toRat P / ((∏ i : Fin (k' + 1), ratX i ^ e i) * toRat Q) := by
      unfold gogIntegrand0 gogIntegrandGen
      simp only [P, Q, e, intPolyToRat, RingHom.comp_apply, map_mul, map_prod, map_pow, map_sub,
        map_one, Finset.prod_mul_distrib]
      ring
    rw [hform]
    refine iterRes_wbAction_eq_of_flipInvUnderWB P Q hQ_cc e he (fun R => ?_) g
    rw [← hform]
    cases k' with
    | zero =>
      have hR0 : R = 0 := Fin.ext (by omega)
      subst hR0
      have h1 : toRat M * gogIntegrand0 n 1 =
          evalPolyAtR (0 : Fin 1) (isolateVarPoly 0 P) / (ratX 0 ^ (n + 1) * (1 - ratX 0) ^ (n + 2)) := by
        rw [hform, evalPolyAtR_isolateVarPoly]
        have hQ1 : toRat Q = (1 - ratX (0 : Fin 1)) ^ (n + 2) := by
          have hemp : Finset.univ.filter (fun j : Fin 1 => (0 : Fin 1) < j) = ∅ := by
            ext j; fin_cases j; simp
          dsimp only [Q]
          rw [Fin.prod_univ_one, Fin.prod_univ_one, hemp, Finset.prod_empty, mul_one]
          simp [ratX]
        rw [Fin.prod_univ_one, hQ1]
      rw [h1]
      have hP_deg : (isolateVarPoly (0 : Fin 1) P).natDegree ≤ D + 1 := by
        refine le_trans (isolateVarPoly_natDegree_le 0 P) ?_
        change (M * MvPolynomial.map (Int.castRingHom ℚ) (polyPhi 1)).degreeOf (0 : Fin 1) ≤ D + 1
        have h1 := MvPolynomial.degreeOf_mul_le (0 : Fin 1) M (MvPolynomial.map (Int.castRingHom ℚ) (polyPhi 1))
        have h2 := degreeOf_map_int_rat_le (0 : Fin 1) (polyPhi 1)
        have h3 := degreeOf_polyPhi_le (k := 1) (by omega) 0
        have := hM 0
        omega
      exact flipInvUnderWB_oneVar_block (0 : Fin 1) (by omega) (by omega) (by omega) _ hP_deg
    | succ m =>
      exact gog_flipInvUnderWB_gen (D := D) (fun _ => n + 1) (fun i => n + 2 + i.val) R M hM
        (fun _ => by omega) (fun _ => by omega)
        (by omega)
        (fun I _ => by omega) (fun I _ => by omega)
        (fun I hIR => by have : I.val < R.val := hIR; omega) (fun I _ => by omega)
        (fun I _ => by omega) (fun I _ => by omega)
        (fun I hRI => by have : R.val < I.val := hRI; omega)

/-- **Gog Top-Boundary Vanishing (`gog_boundary_iterRes_zero`)**:
used in `GogConstantTerm` for the `n -> n + 1` induction step. When `a 0 = n + 1`, `b 0 = n + 1`,
`b i = n + 2 + i` for `i > 0`, and `k - i ≤ a i` and `a i + k ≤ 2 n` for `i > 0`,
the Gog integrand is anti-invariant under `x_0 ↦ 1 - x_0` while its residue is invariant,
so `iterRes (gogIntegrandGen k a b) = 0`. -/
theorem gog_boundary_iterRes_zero {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (a : Fin k → ℕ)
    (ha0 : a ⟨0, hk⟩ = n + 1)
    (ha_low : ∀ i : Fin k, i.val ≠ 0 → k - i.val ≤ a i)
    (ha_high : ∀ i : Fin k, i.val ≠ 0 → a i + k ≤ 2 * n) :
    iterRes (gogIntegrandGen k a (Function.update (fun i : Fin k => n + 2 + i.val) ⟨0, hk⟩ (n + 1))) = 0 := by
  let r0 : Fin k := ⟨0, hk⟩
  have ha0' : a r0 = n + 1 := ha0
  let b : Fin k → ℕ := Function.update (fun i : Fin k => n + 2 + i.val) r0 (n + 1)
  have hb0 : b r0 = n + 1 := by dsimp only [b]; rw [Function.update_self]
  have hb_ne : ∀ i : Fin k, i ≠ r0 → b i = n + 2 + i.val := fun i hi => by
    dsimp only [b]; rw [Function.update_of_ne hi]
  let F : RatField k := gogIntegrandGen k a b
  -- Step 1: `wbRatAction (wbFlip r0) F = -F`
  have hanti : wbRatAction (wbFlip r0) F = -F := by
    have hphi_anti : wbRatAction (wbFlip r0) (intPolyToRat (polyPhi k)) = -intPolyToRat (polyPhi k) := by
      have h1 := polyPhi_isWBAlternating k (wbFlip r0)
      rw [wbSign_flip r0, Int.cast_neg, Int.cast_one, neg_one_smul] at h1
      have hq : wbAction (R := ℚ) (wbFlip r0) (MvPolynomial.map (Int.castRingHom ℚ) (polyPhi k)) =
          -MvPolynomial.map (Int.castRingHom ℚ) (polyPhi k) := by
        have hcomm : (wbAction (R := ℚ) (wbFlip r0)).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) =
            (MvPolynomial.map (Int.castRingHom ℚ)).comp (wbAction (R := ℤ) (wbFlip r0)).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [wbAction]
          · intro i; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              MvPolynomial.map_X, wbAction_X]
            cases (wbFlip r0).2 i <;> simp [flipExpr]
        have := RingHom.congr_fun hcomm (polyPhi k)
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
        rw [this, h1, map_neg]
      change wbRatAction (wbFlip r0) (toRat (MvPolynomial.map (Int.castRingHom ℚ) (polyPhi k))) = _
      rw [wbRatAction_toRat, hq, map_neg]; rfl
    have hsingle_fix :
        wbRatAction (wbFlip r0) (∏ i : Fin k, ratX i ^ a i * (1 - ratX i) ^ b i) =
        ∏ i : Fin k, ratX i ^ a i * (1 - ratX i) ^ b i := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, map_pow, map_sub, map_one, wbRatAction_ratX]
      by_cases hi : i = r0
      · subst hi
        simp only [wbFlip, Equiv.Perm.one_apply, decide_true, flipExpr, ↓reduceIte, sub_sub_cancel,
          ha0', hb0, mul_comm]
      · simp [wbFlip, hi, flipExpr]
    have hpair_fix :
        wbRatAction (wbFlip r0)
          (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
            (1 - ratX i * ratX j) * (1 - (1 - ratX i) * ratX j)) =
        ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          (1 - ratX i * ratX j) * (1 - (1 - ratX i) * ratX j) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_prod]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have hj0 : j ≠ r0 := by
        intro h; subst h; exact Nat.not_lt_zero i.val hij
      rw [map_mul, map_sub, map_sub, map_one, map_mul, map_mul, map_sub, map_one,
        wbRatAction_ratX, wbRatAction_ratX]
      by_cases hi : i = r0
      · subst hi
        simp only [wbFlip, Equiv.Perm.one_apply, decide_true, hj0, decide_false, flipExpr,
          ↓reduceIte, Bool.false_eq_true, sub_sub_cancel]; ring
      · simp only [wbFlip, Equiv.Perm.one_apply, hi, hj0, decide_false, flipExpr,
          Bool.false_eq_true, ↓reduceIte]
    dsimp only [F, gogIntegrandGen]
    rw [map_div₀, map_mul, hphi_anti, hsingle_fix, hpair_fix, neg_div]
  -- Step 2: `iterRes (wbRatAction (wbFlip r0) F) = iterRes F`
  have hinv : iterRes (wbRatAction (wbFlip r0) F) = iterRes F := by
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        have hr0 : r0 = (0 : Fin 1) := Fin.ext rfl
        have hF1 : F = evalPolyAtR (0 : Fin 1)
            (isolateVarPoly 0 (MvPolynomial.map (Int.castRingHom ℚ) (polyPhi 1))) /
            (ratX 0 ^ (n + 1) * (1 - ratX 0) ^ (n + 1)) := by
          dsimp only [F, gogIntegrandGen]
          rw [evalPolyAtR_isolateVarPoly]
          have hemp : Finset.univ.filter (fun j : Fin 1 => (0 : Fin 1) < j) = ∅ := by
            ext j; fin_cases j; simp
          rw [Fin.prod_univ_one, Fin.prod_univ_one, hemp, Finset.prod_empty, mul_one]
          have ha0' : a (0 : Fin 1) = n + 1 := by rwa [← hr0]
          have hb0' : b (0 : Fin 1) = n + 1 := by rwa [← hr0]
          rw [ha0', hb0']; rfl
        rw [hr0, hF1]
        have hdeg : (isolateVarPoly (0 : Fin 1)
            (MvPolynomial.map (Int.castRingHom ℚ) (polyPhi 1))).natDegree ≤ 1 :=
          le_trans (isolateVarPoly_natDegree_le 0 _)
            (le_trans (degreeOf_map_int_rat_le 0 (polyPhi 1)) (degreeOf_polyPhi_le (k := 1) (by omega) 0))
        exact iterRes_wbFlip_oneVar_poly (0 : Fin 1) (by omega) (by omega) (by omega) _ hdeg
      | succ m =>
        have hflip := gog_flipInvUnderWB_gen (m := m) (D := 0) a b r0 1 (fun _ => by simp)
          (fun i => by
            by_cases hi : i.val = 0
            · have hieq : i = r0 := Fin.ext hi; rw [hieq, ha0]; omega
            · have := ha_low i hi; have := i.isLt; omega)
          (fun i => by
            by_cases hi : i = r0
            · rw [hi, hb0]; omega
            · rw [hb_ne i hi]; omega)
          (by rw [ha0, hb0]; omega)
          (fun I hIR => absurd hIR (Nat.not_lt_zero I.val))
          (fun I hIR => absurd hIR (Nat.not_lt_zero I.val))
          (fun I hIR => absurd hIR (Nat.not_lt_zero I.val))
          (fun I hIR => absurd hIR (Nat.not_lt_zero I.val))
          (fun I hRI => by
            have hI_ne : I.val ≠ 0 := Nat.ne_of_gt hRI
            have hhi := ha_high I hI_ne
            rw [ha0, hb0]; omega)
          (fun I hRI => by
            have hI_ne : I.val ≠ 0 := Nat.ne_of_gt hRI
            have hlo := ha_low I hI_ne
            have hne : I ≠ r0 := fun h => hI_ne (congrArg Fin.val h)
            rw [ha0, hb_ne I hne]; have := I.isLt; omega)
          (fun I hRI => by
            have hI_ne : I.val ≠ 0 := Nat.ne_of_gt hRI
            have hlo := ha_low I hI_ne
            have hne : I ≠ r0 := fun h => hI_ne (congrArg Fin.val h)
            rw [hb0, hb_ne I hne]; have := I.isLt; omega)
        have h1 := hflip (wbOne (m + 2))
        have h1' : toRat (1 : MvPolynomial (Fin (m + 2)) ℚ) * gogIntegrandGen (m + 2) a b = F := by
          rw [map_one, one_mul]
        rw [h1', wbRatAction_one] at h1
        exact h1
  rw [hanti, iterRes_neg] at hinv
  linarith

end BehrendGogMagog
