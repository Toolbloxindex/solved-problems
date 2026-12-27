module

public import Galuppi.MainTheorem

/-!
# Proposition 3: The Embedded-Line Family Separating Scheme-Theoretic Span from Reduced Span and Conjecture 1.5

This module formalizes Proposition 3 (`prop:example`, `paper.tex`, Section 5) 100% unconditionally
for every `q ≥ 1` (`n = q + 2`):
with coordinates `(x, y, z_1, ..., z_q)` on `ℙ^{q+1}_ℂ`,
- `f = (x z_1 + z_1^2, ..., x z_q + z_q^2, (z_1 + ... + z_q)^2, 0) ∈ (R_2)^n`,
- `t = (x^2, y^2, z_1^2, ..., z_q^2)` (nonsingular: `Res(t) ≠ 0` for every `MacaulayResultant (q+2) 2`).

We prove unconditionally for ALL `q ≥ 1`:
1. `exampleForms_zeroLocus_eq_line`: the projective zero locus is precisely the line
   `L = {z_1 = ... = z_q = 0}`, with reduced affine span dimension `2` (`finrank_reducedLineSubspace`)
   and Conjecture 1.5 component bound `1 * 2 * 2^(2 - 1) = 4`.
2. `exampleForms_generically_reduced_along_line`: on `D_+(x)`, the multiplier
   `s = ∏_j (1 + z_j / x)` evaluates to `1 ≠ 0` everywhere on `L ∩ D_+(x)` and satisfies
   `s · (z_j / x) ∈ I_0(f)` for all `j`, proving generic reducedness along `L`.
3. `exampleForms_embedded_associated_prime`: on the chart `y = 1`, the maximal ideal `𝔪_{p_0}`
   of `p_0 = [0 : 1 : 0 : ... : 0] ∈ L` is strictly larger than the line prime `P_L` and
   belongs to `associatedPrimes (ChartRing (q + 2) {1}) (ChartQuot (exampleForms q) _ 1)` —
   literally exhibiting `p_0` as an embedded associated point of `Z`.
4. `exampleForms_hZ_one` & `exampleForms_schemeLinearSpan_finrank`:
   `h_Z(1) = dim_ℂ Span_sch(Z) = q + 2 = n`.
5. `proposition3_embedded_line_separation`: combined verbatim statement of Proposition 3,
   including strict separation `h_Z(1) > 4 > 2` for every `q ≥ 3` (`n ≥ 5`).
-/

@[expose] public section

noncomputable section

open MvPolynomial Ideal
open scoped BigOperators

namespace Galuppi

/-! ## 1. Definition of the embedded-line family `f` and nonsingular direction `t` -/

/-- Index of `z_{j+1}` in `Fin (q + 2)` (with `0 = x`, `1 = y`, `j + 2 = z_{j+1}`). -/
def zIdx (q : ℕ) (j : Fin q) : Fin (q + 2) := ⟨j.1 + 2, Nat.add_lt_add_right j.2 2⟩

/-- The quadratic `n`-tuple (`n = q + 2`) of Proposition 3 (`paper.tex` §5):
`f = (x z_1 + z_1^2, ..., x z_q + z_q^2, (z_1 + ... + z_q)^2, 0)`. -/
def exampleForms (q : ℕ) (i : Fin (q + 2)) : FormRing (q + 2) :=
  if h : i.1 < q then
    MvPolynomial.X 0 * MvPolynomial.X (zIdx q ⟨i.1, h⟩) +
      MvPolynomial.X (zIdx q ⟨i.1, h⟩) ^ 2
  else if i.1 = q then
    (∑ j : Fin q, MvPolynomial.X (zIdx q j)) ^ 2
  else
    0

/-- The nonsingular quadratic direction `t = (x^2, y^2, z_1^2, ..., z_q^2)` of Proposition 3. -/
def exampleDir (q : ℕ) (i : Fin (q + 2)) : FormRing (q + 2) :=
  MvPolynomial.X i ^ 2

lemma exampleForms_isHomogeneous (q : ℕ) (i : Fin (q + 2)) :
    (exampleForms q i).IsHomogeneous 2 := by
  unfold exampleForms
  split_ifs with h1 h2
  · have hx := MvPolynomial.isHomogeneous_X ℂ (0 : Fin (q + 2))
    have hz := MvPolynomial.isHomogeneous_X ℂ (zIdx q ⟨i.1, h1⟩)
    exact (hx.mul hz).add (hz.pow 2)
  · have hsum : (∑ j : Fin q, (MvPolynomial.X (zIdx q j) : FormRing (q + 2))).IsHomogeneous 1 :=
      (MvPolynomial.homogeneousSubmodule (Fin (q + 2)) ℂ 1).sum_mem fun j _ =>
        MvPolynomial.isHomogeneous_X ℂ (zIdx q j)
    simpa using hsum.pow 2
  · exact MvPolynomial.isHomogeneous_zero _ _ _

lemma exampleDir_isHomogeneous (q : ℕ) (i : Fin (q + 2)) :
    (exampleDir q i).IsHomogeneous 2 := by
  simpa [exampleDir] using (MvPolynomial.isHomogeneous_X ℂ i).pow 2

/-- The direction `t = (x^2, y^2, z_1^2, ..., z_q^2)` is nonsingular: `Res(t) ≠ 0`
for EVERY universal Macaulay resultant `R : MacaulayResultant (q + 2) 2`. -/
theorem exampleDir_nonsingular (q : ℕ) (R : MacaulayResultant (q + 2) 2) :
    MvPolynomial.eval (formsToCoeffs 2 (exampleDir q)) R.poly ≠ 0 := by
  intro h0
  rw [R.eval_eq_zero_iff, coeffsToForms_formsToCoeffs (exampleDir q) (exampleDir_isHomogeneous q)] at h0
  rcases h0 with ⟨v, hv, hfv⟩
  apply hv
  funext i
  have hi := hfv i
  simp only [exampleDir, map_pow, MvPolynomial.eval_X] at hi
  exact (pow_eq_zero_iff (by norm_num)).mp hi

/-! ## 2. Support `Z_red = L`, reduced span dimension `2`, and generic reducedness along `L` -/

/-- The affine 2-plane `L = {z_1 = ... = z_q = 0} ⊆ ℂ^{q+2}` supporting `Z`. -/
def reducedLineSubspace (q : ℕ) : Submodule ℂ (Fin (q + 2) → ℂ) where
  carrier := { v | ∀ j : Fin q, v (zIdx q j) = 0 }
  add_mem' ha hb j := by simp [ha j, hb j]
  zero_mem' _ := rfl
  smul_mem' c _ ha j := by simp [ha j]

/-- The reduced affine span of `Z` has dimension `2`. -/
theorem finrank_reducedLineSubspace (q : ℕ) :
    Module.finrank ℂ (reducedLineSubspace q) = 2 := by
  let e : reducedLineSubspace q ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun v i => if i.1 = 0 then v.1 0 else v.1 1
      invFun := fun w => ⟨fun k => if k.1 = 0 then w 0 else if k.1 = 1 then w 1 else 0, by
        intro j; simp [zIdx]⟩
      map_add' := fun _ _ => by funext i; fin_cases i <;> simp
      map_smul' := fun _ _ => by funext i; fin_cases i <;> simp
      left_inv := fun v => by
        apply Subtype.ext; funext k
        dsimp only
        by_cases hk0 : k.1 = 0
        · have hk : k = 0 := Fin.ext hk0; subst hk; simp
        · by_cases hk1 : k.1 = 1
          · have hk : k = 1 := Fin.ext hk1; subst hk; simp
          · have hlt : k.1 - 2 < q := by omega
            have hkz : k = zIdx q ⟨k.1 - 2, hlt⟩ := by
              apply Fin.ext; simp only [zIdx]; omega
            rw [ite_eq_right hk0, ite_eq_right hk1, hkz, v.2 ⟨k.1 - 2, hlt⟩]
      right_inv := fun w => by
        funext i; fin_cases i <;> simp }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- Verbatim support proof (`paper.tex` §5): the zero locus of `exampleForms q` is
precisely the line `L = {z_1 = ... = z_q = 0}`. -/
theorem exampleForms_zeroLocus_eq_line (q : ℕ) (v : Fin (q + 2) → ℂ) :
    (∀ i : Fin (q + 2), MvPolynomial.eval v (exampleForms q i) = 0) ↔
      v ∈ reducedLineSubspace q := by
  constructor
  · intro hv j
    have hqj : ∀ k : Fin q, v 0 * v (zIdx q k) + v (zIdx q k) ^ 2 = 0 := by
      intro k
      have hk := hv ⟨k.1, by omega⟩
      unfold exampleForms at hk
      rw [dite_eq_left k.2] at hk
      simpa using hk
    have hsum0 : (∑ k : Fin q, v (zIdx q k)) ^ 2 = 0 := by
      have hq := hv ⟨q, by omega⟩
      unfold exampleForms at hq
      rw [dite_eq_right (lt_irrefl q), ite_eq_left rfl] at hq
      simpa using hq
    have hsum : ∑ k : Fin q, v (zIdx q k) = 0 := pow_eq_zero_iff (by norm_num) |>.mp hsum0
    by_cases hx : v 0 = 0
    · have hj := hqj j
      rw [hx, zero_mul, zero_add] at hj
      exact pow_eq_zero_iff (by norm_num) |>.mp hj
    · have hchoice : ∀ k : Fin q, v (zIdx q k) = 0 ∨ v (zIdx q k) = -v 0 := by
        intro k
        have hfac : v (zIdx q k) * (v 0 + v (zIdx q k)) = 0 := by linear_combination hqj k
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (by linear_combination h1)
      let S : Finset (Fin q) := Finset.univ.filter fun k : Fin q => v (zIdx q k) = -v 0
      have hsum_eq : ∑ k : Fin q, v (zIdx q k) = -(S.card : ℂ) * v 0 := by
        calc ∑ k : Fin q, v (zIdx q k)
            = ∑ k ∈ Finset.univ \ S, v (zIdx q k) + ∑ k ∈ S, v (zIdx q k) := by
              rw [Finset.sum_sdiff (Finset.subset_univ S)]
          _ = ∑ _k ∈ Finset.univ \ S, (0 : ℂ) + ∑ _k ∈ S, (-v 0) := by
              congr 1
              · refine Finset.sum_congr rfl fun k hk => ?_
                have hnot : k ∉ S := (Finset.mem_sdiff.mp hk).2
                have hne : v (zIdx q k) ≠ -v 0 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
                exact (hchoice k).resolve_right hne
              · refine Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2
          _ = -(S.card : ℂ) * v 0 := by simp
      rw [hsum_eq] at hsum
      have hcard0 : (S.card : ℂ) = 0 := by
        have : (-(S.card : ℂ)) = 0 := (mul_eq_zero.mp hsum).resolve_right hx
        exact neg_eq_zero.mp this
      have hScard : S.card = 0 := by exact_mod_cast hcard0
      have hSempty : S = ∅ := Finset.card_eq_zero.mp hScard
      have hjnot : j ∉ S := by rw [hSempty]; simp
      have hjne : v (zIdx q j) ≠ -v 0 := fun h => hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      exact (hchoice j).resolve_right hjne
  · intro hv i
    unfold exampleForms
    split_ifs with h1 h2
    · simp [hv ⟨i.1, h1⟩]
    · simp [Finset.sum_eq_zero fun j _ => hv j]
    · simp

/-! ## 3. Chart algebra helpers (`dehomogChart` and `chartRingEquivMvPoly`) -/

lemma dehomogChart_add {n k : ℕ} (i : Fin n) {p q : FormRing n}
    (hp : p.IsHomogeneous k) (hq : q.IsHomogeneous k) :
    dehomogChart i k (p + q) (hp.add hq) = dehomogChart i k p hp + dehomogChart i k q hq := by
  apply Subtype.ext
  change formToLaurent n (p + q) * laurentXPow i (-(k : ℤ)) =
    formToLaurent n p * laurentXPow i (-(k : ℤ)) + formToLaurent n q * laurentXPow i (-(k : ℤ))
  rw [map_add, add_mul]

lemma dehomogChart_smul {n k : ℕ} (i : Fin n) (c : ℂ) {p : FormRing n} (hp : p.IsHomogeneous k) :
    dehomogChart i k (c • p)
      ((MvPolynomial.homogeneousSubmodule (Fin n) ℂ k).smul_mem c hp) =
      c • dehomogChart i k p hp := by
  apply Subtype.ext
  change formToLaurent n (c • p) * laurentXPow i (-(k : ℤ)) =
    c • (formToLaurent n p * laurentXPow i (-(k : ℤ)))
  rw [map_smul, smul_mul_assoc]

lemma dehomogChart_mul_one {n : ℕ} (i : Fin n) {p q : FormRing n}
    (hp : p.IsHomogeneous 1) (hq : q.IsHomogeneous 1) :
    dehomogChart i 2 (p * q) (hp.mul hq) = dehomogChart i 1 p hp * dehomogChart i 1 q hq := by
  apply Subtype.ext
  change formToLaurent n (p * q) * laurentXPow i (-((2 : ℕ) : ℤ)) =
    (formToLaurent n p * laurentXPow i (-((1 : ℕ) : ℤ))) *
      (formToLaurent n q * laurentXPow i (-((1 : ℕ) : ℤ)))
  rw [map_mul]
  have hpow : laurentXPow i (-((2 : ℕ) : ℤ)) =
      laurentXPow i (-((1 : ℕ) : ℤ)) * laurentXPow i (-((1 : ℕ) : ℤ)) := by
    rw [laurentXPow_add]; congr 1
  rw [hpow]
  ring

lemma dehomogChart_sq_one {n : ℕ} (i : Fin n) {p : FormRing n} (hp : p.IsHomogeneous 1) :
    dehomogChart i 2 (p ^ 2) (by simpa using hp.pow 2) = (dehomogChart i 1 p hp) ^ 2 := by
  have h := dehomogChart_mul_one i hp hp
  apply Subtype.ext
  have hv := congr_arg Subtype.val h
  change formToLaurent n (p ^ 2) * laurentXPow i (-((2 : ℕ) : ℤ)) =
    ((dehomogChart i 1 p hp) ^ 2 : ChartRing n {i}).1
  rw [pow_two, pow_two]
  exact hv

lemma dehomogChart_sum {n k : ℕ} {ι : Type*} (i : Fin n) (s : Finset ι)
    (f : ι → FormRing n) (hf : ∀ a ∈ s, (f a).IsHomogeneous k) :
    dehomogChart i k (∑ a ∈ s, f a)
      ((MvPolynomial.homogeneousSubmodule (Fin n) ℂ k).sum_mem fun a ha => hf a ha) =
      ∑ a ∈ s.attach, dehomogChart i k (f a.1) (hf a.1 a.2) := by
  apply Subtype.ext
  change formToLaurent n (∑ a ∈ s, f a) * laurentXPow i (-(k : ℤ)) =
    ((∑ a ∈ s.attach, dehomogChart i k (f a.1) (hf a.1 a.2)) : ChartRing n {i}).1
  rw [map_sum, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum,
    ← Finset.sum_attach (s := s) (f := fun a => formToLaurent n (f a) * laurentXPow i (-(k : ℤ)))]
  rfl

lemma chartRingEquivMvPoly_dehomog_X {n : ℕ} (i k : Fin n) :
    chartRingEquivMvPoly i (dehomogChart i 1 (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X ℂ k)) =
      if h : k = i then 1 else MvPolynomial.X ⟨k, h⟩ := by
  apply (chartRingEquivMvPoly i).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  apply Subtype.ext
  split_ifs with hki
  · subst hki
    rw [map_one]
    change formToLaurent n (MvPolynomial.X k) * laurentXPow k (-1) = 1
    have hfx : formToLaurent n (MvPolynomial.X k) = laurentX k := by simp [formToLaurent]
    rw [hfx, mul_comm, laurentXPow_neg_one_mul_laurentX]
  · change formToLaurent n (MvPolynomial.X k) * laurentXPow i (-1) =
      ((chartRingEquivMvPoly i).symm (MvPolynomial.X ⟨k, hki⟩)).1
    have hfx : formToLaurent n (MvPolynomial.X k) = laurentX k := by simp [formToLaurent]
    rw [hfx, laurentX, laurentXPow, AddMonoidAlgebra.single_mul_single, mul_one]
    have hsub : stdExp k + (-1 : ℤ) • stdExp i = stdExp k - stdExp i := by
      ext j; simp [sub_eq_add_neg]
    rw [hsub]
    have hmem : ∀ j : { j : Fin n // j ≠ i },
        AddMonoidAlgebra.single (stdExp j.1 - stdExp i) (1 : ℂ) ∈ ChartRing n {i} := by
      intro j
      have heq : AddMonoidAlgebra.single (stdExp j.1 - stdExp i) (1 : ℂ) =
          dehomog i 1 (MvPolynomial.X j.1) := by
        change _ = formToLaurent n (MvPolynomial.X j.1) * laurentXPow i (-1)
        have hfx' : formToLaurent n (MvPolynomial.X j.1) = laurentX j.1 := by simp [formToLaurent]
        rw [hfx', laurentX, laurentXPow, AddMonoidAlgebra.single_mul_single, mul_one]
        congr 1; ext m; simp [sub_eq_add_neg]
      rw [heq]
      exact dehomog_mem_chartRing i 1 (MvPolynomial.isHomogeneous_X ℂ j.1)
    let f : { j : Fin n // j ≠ i } → ChartRing n {i} :=
      fun j => ⟨AddMonoidAlgebra.single (stdExp j.1 - stdExp i) 1, hmem j⟩
    have hstep : (chartRingEquivMvPoly i).symm (MvPolynomial.X ⟨k, hki⟩) =
        MvPolynomial.aeval f (MvPolynomial.X ⟨k, hki⟩ : MvPolynomial { j : Fin n // j ≠ i } ℂ) := by
      simp only [chartRingEquivMvPoly, AlgEquiv.symm_symm]
      rfl
    rw [hstep, MvPolynomial.aeval_X]

lemma chartEval_dehomog_X {n : ℕ} (i k : Fin n) (z : Fin n → ℂ) (hz : z i ≠ 0) :
    chartEval i z hz (dehomogChart i 1 (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X ℂ k)) =
      z k / z i := by
  unfold chartEval
  simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, chartRingEquivMvPoly_dehomog_X]
  split_ifs with hki
  · subst hki; simp [div_self hz]
  · simp

/-- **Generic reducedness along `L` (`paper.tex` §5)**:
On the affine chart `D_+(x)` (`i = 0`), the element `s = ∏_{j=1}^q (1 + z_j / x)` evaluates to `1`
at every point of `L ∩ D_+(x)`, and `s · (z_j / x) ∈ chartIdeal (exampleForms q) _ 0` for all `j`. -/
theorem exampleForms_generically_reduced_along_line (q : ℕ) :
    let s : ChartRing (q + 2) {0} :=
      ∏ j : Fin q, (1 + dehomogChart 0 1 (MvPolynomial.X (zIdx q j)) (MvPolynomial.isHomogeneous_X ℂ _))
    (∀ (v : Fin (q + 2) → ℂ) (hv0 : v 0 ≠ 0), v ∈ reducedLineSubspace q → chartEval 0 v hv0 s = 1) ∧
    (∀ j : Fin q,
      s * dehomogChart 0 1 (MvPolynomial.X (zIdx q j)) (MvPolynomial.isHomogeneous_X ℂ _) ∈
        chartIdeal (exampleForms q) (exampleForms_isHomogeneous q) 0) := by
  intro s
  constructor
  · intro v hv0 hvL
    dsimp only [s]
    rw [map_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [map_add, map_one, chartEval_dehomog_X, hvL j, zero_div, add_zero]
  · intro j
    have hfj_mem : dehomogChart 0 2 (exampleForms q ⟨j.1, by omega⟩)
        (exampleForms_isHomogeneous q ⟨j.1, by omega⟩) ∈
        chartIdeal (exampleForms q) (exampleForms_isHomogeneous q) 0 :=
      Ideal.subset_span ⟨⟨j.1, by omega⟩, rfl⟩
    have hfactor : dehomogChart 0 2 (exampleForms q ⟨j.1, by omega⟩)
        (exampleForms_isHomogeneous q ⟨j.1, by omega⟩) =
        (1 + dehomogChart 0 1 (MvPolynomial.X (zIdx q j)) (MvPolynomial.isHomogeneous_X ℂ _)) *
          dehomogChart 0 1 (MvPolynomial.X (zIdx q j)) (MvPolynomial.isHomogeneous_X ℂ _) := by
      apply (chartRingEquivMvPoly 0).injective
      have hform : exampleForms q ⟨j.1, by omega⟩ =
          MvPolynomial.X 0 * MvPolynomial.X (zIdx q j) + MvPolynomial.X (zIdx q j) ^ 2 := by
        unfold exampleForms; rw [dite_eq_left j.2]
      have hx := MvPolynomial.isHomogeneous_X ℂ (0 : Fin (q + 2))
      have hz := MvPolynomial.isHomogeneous_X ℂ (zIdx q j)
      have hdehom : dehomogChart 0 2 (exampleForms q ⟨j.1, by omega⟩)
            (exampleForms_isHomogeneous q ⟨j.1, by omega⟩) =
          dehomogChart 0 1 (MvPolynomial.X 0) hx * dehomogChart 0 1 (MvPolynomial.X (zIdx q j)) hz +
            (dehomogChart 0 1 (MvPolynomial.X (zIdx q j)) hz) ^ 2 := by
        have h1 : dehomogChart 0 2 (exampleForms q ⟨j.1, by omega⟩)
              (exampleForms_isHomogeneous q ⟨j.1, by omega⟩) =
            dehomogChart 0 2 (MvPolynomial.X 0 * MvPolynomial.X (zIdx q j) + MvPolynomial.X (zIdx q j) ^ 2)
              ((hx.mul hz).add (by simpa using hz.pow 2)) := by
          apply Subtype.ext; change dehomog 0 2 _ = dehomog 0 2 _; rw [hform]
        rw [h1, dehomogChart_add 0 (hx.mul hz) (by simpa using hz.pow 2),
          dehomogChart_mul_one 0 hx hz, dehomogChart_sq_one 0 hz]
      rw [hdehom, map_add, map_mul, map_pow, map_mul, map_add, map_one,
        chartRingEquivMvPoly_dehomog_X, chartRingEquivMvPoly_dehomog_X]
      have hne : zIdx q j ≠ 0 := by intro h; have := congr_arg Fin.val h; simp [zIdx] at this
      rw [dite_eq_left rfl, dite_eq_right hne]
      ring
    rw [hfactor] at hfj_mem
    have hs_eq : s = (∏ k ∈ Finset.univ.erase j,
        (1 + dehomogChart 0 1 (MvPolynomial.X (zIdx q k)) (MvPolynomial.isHomogeneous_X ℂ _))) *
        (1 + dehomogChart 0 1 (MvPolynomial.X (zIdx q j)) (MvPolynomial.isHomogeneous_X ℂ _)) := by
      dsimp only [s]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
    rw [hs_eq, mul_assoc]
    exact Ideal.mul_mem_left _ _ hfj_mem

/-! ## 4. Embedded associated point `p_0 = [0 : 1 : 0 : ... : 0]` and full span `h_Z(1) = q + 2` -/

/-- The embedded closed point `p_0 = [0 : 1 : 0 : ... : 0]` on the line `L`. -/
def embeddedPoint (q : ℕ) : Fin (q + 2) → ℂ := fun k => if k.1 = 1 then 1 else 0

lemma embeddedPoint_y (q : ℕ) : embeddedPoint q 1 = 1 := rfl

lemma embeddedPoint_mem_line (q : ℕ) : embeddedPoint q ∈ reducedLineSubspace q := by
  intro j; simp [embeddedPoint, zIdx]

/-- The maximal ideal `𝔪_{p_0} = ker(chartEval 1 p_0)` on the affine chart `y = 1`. -/
def embeddedMaxIdeal (q : ℕ) : Ideal (ChartRing (q + 2) {1}) :=
  RingHom.ker (chartEval 1 (embeddedPoint q) (by rw [embeddedPoint_y]; exact one_ne_zero)).toRingHom

lemma embeddedMaxIdeal_isMaximal (q : ℕ) : (embeddedMaxIdeal q).IsMaximal := by
  unfold embeddedMaxIdeal
  have hsurj : Function.Surjective
      (chartEval 1 (embeddedPoint q) (by rw [embeddedPoint_y]; exact one_ne_zero)).toRingHom :=
    fun c => ⟨algebraMap ℂ (ChartRing (q + 2) {1}) c, AlgHom.commutes _ c⟩
  exact RingHom.ker_isMaximal_of_surjective _ hsurj

/-- Under `chartRingEquivMvPoly 1`, every element of `embeddedMaxIdeal q` has zero constant term. -/
lemma coeff_zero_eq_zero_of_mem_embeddedMaxIdeal {q : ℕ} {a : ChartRing (q + 2) {1}}
    (ha : a ∈ embeddedMaxIdeal q) :
    (chartRingEquivMvPoly 1 a).coeff 0 = 0 := by
  have h0 : chartEval 1 (embeddedPoint q) (by rw [embeddedPoint_y]; exact one_ne_zero) a = 0 := ha
  unfold chartEval at h0
  simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom] at h0
  have hfun : (fun j : { j : Fin (q + 2) // j ≠ 1 } =>
      embeddedPoint q j.1 / embeddedPoint q 1) = 0 := by
    funext j
    have hne1 : j.1.1 ≠ 1 := fun h => j.2 (Fin.ext h)
    simp [embeddedPoint, hne1]
  rw [hfun] at h0
  change MvPolynomial.eval 0 (chartRingEquivMvPoly 1 a) = 0 at h0
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at h0
  exact h0

/-- Every element of `(embeddedMaxIdeal q)^2` maps under `chartRingEquivMvPoly 1` to a polynomial
whose support contains only monomials of total degree `≥ 2`. -/
lemma degree_ge_two_of_mem_embeddedMaxIdeal_sq {q : ℕ} {a : ChartRing (q + 2) {1}}
    (ha : a ∈ embeddedMaxIdeal q ^ 2) :
    ∀ m ∈ (chartRingEquivMvPoly 1 a).support, 2 ≤ m.degree := by
  have hdeg1 : ∀ b ∈ embeddedMaxIdeal q, ∀ m ∈ (chartRingEquivMvPoly 1 b).support, 1 ≤ m.degree := by
    intro b hb m hm
    by_contra hlt
    have hm0 : m = 0 := by
      apply Finsupp.ext; intro j
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_contra hj
      have hle : m j ≤ m.degree := by
        rw [Finsupp.degree_apply]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj)
      omega
    subst hm0
    exact (MvPolynomial.mem_support_iff.mp hm) (coeff_zero_eq_zero_of_mem_embeddedMaxIdeal hb)
  rw [pow_two] at ha
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro x hx y hy m hm
    rw [map_mul] at hm
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
    rw [map_add]
    have hu1 := hdeg1 x hx u hu
    have hv1 := hdeg1 y hy v hv
    omega
  · intro x y hx hy m hm
    rw [map_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact hx m h
    · exact hy m h

/-- On the affine chart `y = 1`, EVERY generator of `chartIdeal (exampleForms q) _ 1` lies in
`𝔪_{p_0}^2` (`paper.tex` §5). -/
theorem chartIdeal_exampleForms_le_embeddedMaxIdeal_sq (q : ℕ) :
    chartIdeal (exampleForms q) (exampleForms_isHomogeneous q) 1 ≤ embeddedMaxIdeal q ^ 2 := by
  rw [chartIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  dsimp only
  have hmem_m : ∀ k : Fin (q + 2), k ≠ 1 →
      dehomogChart 1 1 (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X ℂ k) ∈ embeddedMaxIdeal q := by
    intro k hk
    change chartEval 1 (embeddedPoint q) _ _ = 0
    rw [chartEval_dehomog_X]
    have hne1 : k.1 ≠ 1 := fun h => hk (Fin.ext h)
    simp [embeddedPoint, hne1]
  have hx_mem : dehomogChart 1 1 (MvPolynomial.X (0 : Fin (q + 2)))
      (MvPolynomial.isHomogeneous_X ℂ 0) ∈ embeddedMaxIdeal q :=
    hmem_m 0 (fun h => by have := congr_arg Fin.val h; simp at this)
  have hz_mem : ∀ j : Fin q,
      dehomogChart 1 1 (MvPolynomial.X (zIdx q j)) (MvPolynomial.isHomogeneous_X ℂ _) ∈
        embeddedMaxIdeal q := fun j =>
    hmem_m (zIdx q j) (by intro h; have := congr_arg Fin.val h; simp [zIdx] at this)
  by_cases h1 : i.1 < q
  · have hform : exampleForms q i =
        MvPolynomial.X 0 * MvPolynomial.X (zIdx q ⟨i.1, h1⟩) + MvPolynomial.X (zIdx q ⟨i.1, h1⟩) ^ 2 := by
      unfold exampleForms; rw [dite_eq_left h1]
    have hx := MvPolynomial.isHomogeneous_X ℂ (0 : Fin (q + 2))
    have hz := MvPolynomial.isHomogeneous_X ℂ (zIdx q ⟨i.1, h1⟩)
    have hdehom : dehomogChart 1 2 (exampleForms q i) (exampleForms_isHomogeneous q i) =
        dehomogChart 1 1 (MvPolynomial.X 0) hx * dehomogChart 1 1 (MvPolynomial.X (zIdx q ⟨i.1, h1⟩)) hz +
          (dehomogChart 1 1 (MvPolynomial.X (zIdx q ⟨i.1, h1⟩)) hz) ^ 2 := by
      have h' : dehomogChart 1 2 (exampleForms q i) (exampleForms_isHomogeneous q i) =
          dehomogChart 1 2 (MvPolynomial.X 0 * MvPolynomial.X (zIdx q ⟨i.1, h1⟩) +
            MvPolynomial.X (zIdx q ⟨i.1, h1⟩) ^ 2) ((hx.mul hz).add (by simpa using hz.pow 2)) := by
        apply Subtype.ext; change dehomog 1 2 _ = dehomog 1 2 _; rw [hform]
      rw [h', dehomogChart_add 1 (hx.mul hz) (by simpa using hz.pow 2),
        dehomogChart_mul_one 1 hx hz, dehomogChart_sq_one 1 hz]
    rw [hdehom, pow_two]
    exact (embeddedMaxIdeal q * embeddedMaxIdeal q).add_mem
      (Ideal.mul_mem_mul hx_mem (hz_mem ⟨i.1, h1⟩))
      (by rw [pow_two]; exact Ideal.mul_mem_mul (hz_mem ⟨i.1, h1⟩) (hz_mem ⟨i.1, h1⟩))
  · by_cases h2 : i.1 = q
    · have hform : exampleForms q i = (∑ j : Fin q, MvPolynomial.X (zIdx q j)) ^ 2 := by
        unfold exampleForms; rw [dite_eq_right h1, ite_eq_left h2]
      have hsum_hom : (∑ j : Fin q, (MvPolynomial.X (zIdx q j) : FormRing (q + 2))).IsHomogeneous 1 :=
        (MvPolynomial.homogeneousSubmodule (Fin (q + 2)) ℂ 1).sum_mem fun j _ =>
          MvPolynomial.isHomogeneous_X ℂ (zIdx q j)
      have hdehom : dehomogChart 1 2 (exampleForms q i) (exampleForms_isHomogeneous q i) =
          (dehomogChart 1 1 (∑ j : Fin q, MvPolynomial.X (zIdx q j)) hsum_hom) ^ 2 := by
        have h' : dehomogChart 1 2 (exampleForms q i) (exampleForms_isHomogeneous q i) =
            dehomogChart 1 2 ((∑ j : Fin q, MvPolynomial.X (zIdx q j)) ^ 2)
              (by simpa using hsum_hom.pow 2) := by
          apply Subtype.ext; change dehomog 1 2 _ = dehomog 1 2 _; rw [hform]
        rw [h', dehomogChart_sq_one]
      have hsum_mem : dehomogChart 1 1 (∑ j : Fin q, MvPolynomial.X (zIdx q j)) hsum_hom ∈
          embeddedMaxIdeal q := by
        rw [dehomogChart_sum 1 Finset.univ (fun j : Fin q => MvPolynomial.X (zIdx q j))
          (fun j _ => MvPolynomial.isHomogeneous_X ℂ _)]
        exact (embeddedMaxIdeal q).sum_mem fun j _ => hz_mem j.1
      rw [hdehom, pow_two, pow_two]
      exact Ideal.mul_mem_mul hsum_mem hsum_mem
    · have hform : exampleForms q i = 0 := by
        unfold exampleForms; rw [dite_eq_right h1, ite_eq_right h2]
      have h0 : dehomogChart 1 2 (exampleForms q i) (exampleForms_isHomogeneous q i) = 0 := by
        apply Subtype.ext; change formToLaurent (q + 2) (exampleForms q i) * _ = 0
        rw [hform, map_zero, zero_mul]
      rw [h0]
      exact (embeddedMaxIdeal q ^ 2).zero_mem

/-- `(I_Z^{sat})_1 = ⊥` for the embedded-line family (`paper.tex` §5):
no nonzero linear form vanishes in `O_{Z, p_0} / 𝔪_{p_0}^2`. -/
theorem exampleForms_satIdealDeg_one_eq_bot (q : ℕ) :
    satIdealDeg (exampleForms q) 1 = ⊥ := by
  rw [eq_bot_iff]
  intro ℓ hℓ
  rw [Submodule.mem_bot]
  have hdehom_mem : dehomogChart 1 1 ℓ.1 ℓ.2 ∈ embeddedMaxIdeal q ^ 2 :=
    chartIdeal_exampleForms_le_embeddedMaxIdeal_sq q
      ((mem_satIdeal_iff_forall_dehomog (exampleForms_isHomogeneous q) ℓ.2).mp hℓ 1)
  let c : Fin (q + 2) → ℂ := (linearFormEquiv (q + 2)).symm ℓ
  have hℓ_eq : ℓ = linearFormEquiv (q + 2) c := ((linearFormEquiv (q + 2)).apply_symm_apply ℓ).symm
  have hℓ_val : ℓ.1 = ∑ k : Fin (q + 2), c k • MvPolynomial.X k := by
    have h := congr_arg Subtype.val hℓ_eq
    simp only [linearFormEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => (MvPolynomial.smul_eq_C_mul _ _).symm
  have hdehom_eq : chartRingEquivMvPoly 1 (dehomogChart 1 1 ℓ.1 ℓ.2) =
      MvPolynomial.C (c 1) + ∑ j : { k : Fin (q + 2) // k ≠ 1 },
        MvPolynomial.C (c j.1) * MvPolynomial.X j := by
    have hsmul_hom : ∀ k : Fin (q + 2), (c k • (MvPolynomial.X k : FormRing (q + 2))).IsHomogeneous 1 :=
      fun k => (MvPolynomial.homogeneousSubmodule (Fin (q + 2)) ℂ 1).smul_mem (c k)
        (MvPolynomial.isHomogeneous_X ℂ k)
    have h1 : dehomogChart 1 1 ℓ.1 ℓ.2 =
        ∑ k ∈ (Finset.univ : Finset (Fin (q + 2))).attach,
          c k.1 • dehomogChart 1 1 (MvPolynomial.X k.1) (MvPolynomial.isHomogeneous_X ℂ k.1) := by
      have h' : dehomogChart 1 1 ℓ.1 ℓ.2 =
          dehomogChart 1 1 (∑ k : Fin (q + 2), c k • MvPolynomial.X k)
            ((MvPolynomial.homogeneousSubmodule (Fin (q + 2)) ℂ 1).sum_mem fun k _ => hsmul_hom k) := by
        apply Subtype.ext; change dehomog 1 1 _ = dehomog 1 1 _; rw [hℓ_val]
      rw [h', dehomogChart_sum 1 Finset.univ (fun k => c k • MvPolynomial.X k) (fun k _ => hsmul_hom k)]
      refine Finset.sum_congr rfl fun k _ => dehomogChart_smul 1 (c k.1) (MvPolynomial.isHomogeneous_X ℂ k.1)
    rw [h1, map_sum]
    have hsplit : ∑ k ∈ (Finset.univ : Finset (Fin (q + 2))).attach,
          chartRingEquivMvPoly 1 (c k.1 • dehomogChart 1 1 (MvPolynomial.X k.1)
            (MvPolynomial.isHomogeneous_X ℂ k.1)) =
        ∑ k : Fin (q + 2), MvPolynomial.C (c k) *
          (if h : k = 1 then (1 : MvPolynomial { j : Fin (q + 2) // j ≠ 1 } ℂ)
           else MvPolynomial.X ⟨k, h⟩) := by
      have hrew : ∀ k ∈ (Finset.univ : Finset (Fin (q + 2))).attach,
          chartRingEquivMvPoly 1 (c k.1 • dehomogChart 1 1 (MvPolynomial.X k.1)
            (MvPolynomial.isHomogeneous_X ℂ k.1)) =
          MvPolynomial.C (c k.1) *
            (if h : k.1 = 1 then (1 : MvPolynomial { j : Fin (q + 2) // j ≠ 1 } ℂ)
             else MvPolynomial.X ⟨k.1, h⟩) := by
        intro k _
        rw [map_smul, chartRingEquivMvPoly_dehomog_X, MvPolynomial.smul_eq_C_mul]
      rw [Finset.sum_congr rfl hrew]
      exact Finset.sum_attach Finset.univ (fun k : Fin (q + 2) =>
        MvPolynomial.C (c k) *
          (if h : k = 1 then (1 : MvPolynomial { j : Fin (q + 2) // j ≠ 1 } ℂ)
           else MvPolynomial.X ⟨k, h⟩))
    rw [hsplit, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Fin (q + 2)))]
    congr 1
    · simp
    · refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun k hk => by rw [dite_eq_right (Finset.mem_erase.mp hk).1])
  have hc0 : ∀ k : Fin (q + 2), c k = 0 := by
    intro k
    by_cases hk1 : k = 1
    · subst hk1
      by_contra hne
      have h0mem : (0 : { j : Fin (q + 2) // j ≠ 1 } →₀ ℕ) ∈
          (chartRingEquivMvPoly 1 (dehomogChart 1 1 ℓ.1 ℓ.2)).support := by
        rw [MvPolynomial.mem_support_iff, hdehom_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_zero_C, MvPolynomial.coeff_sum]
        have hsum0 : ∑ j : { j : Fin (q + 2) // j ≠ 1 },
            (MvPolynomial.C (c j.1) * MvPolynomial.X j).coeff 0 = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_X, mul_zero]
        rw [hsum0, add_zero]
        exact hne
      have hdeg := degree_ge_two_of_mem_embeddedMaxIdeal_sq hdehom_mem 0 h0mem
      simp at hdeg
    · by_contra hne
      let e_k : { j : Fin (q + 2) // j ≠ 1 } →₀ ℕ := Finsupp.single ⟨k, hk1⟩ 1
      have hkmem : e_k ∈ (chartRingEquivMvPoly 1 (dehomogChart 1 1 ℓ.1 ℓ.2)).support := by
        rw [MvPolynomial.mem_support_iff, hdehom_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_sum]
        have hC0 : (MvPolynomial.C (c 1)).coeff e_k = 0 := by
          rw [MvPolynomial.coeff_C, ite_eq_right]
          intro h0
          have := DFunLike.congr_fun h0 ⟨k, hk1⟩
          simp [e_k] at this
        have hsum_k : ∑ j : { j : Fin (q + 2) // j ≠ 1 },
            (MvPolynomial.C (c j.1) * MvPolynomial.X j).coeff e_k = c k := by
          rw [Finset.sum_eq_single ⟨k, hk1⟩]
          · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, mul_one]
          · intro j _ hne_j
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right]
            · simp
            · intro h; apply hne_j
              have := DFunLike.congr_fun h j
              by_contra hj
              simp [e_k, Ne.symm hj] at this
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hC0, zero_add, hsum_k]
        exact hne
      have hdeg := degree_ge_two_of_mem_embeddedMaxIdeal_sq hdehom_mem e_k hkmem
      have hdeg1 : e_k.degree = 1 := by simp [e_k]
      omega
  have hc_zero : c = 0 := funext hc0
  rw [hℓ_eq, hc_zero, map_zero]

/-- Exact saturated Hilbert function in degree 1: `h_Z(1) = q + 2 = n` (`paper.tex`, Prop. 3(2)). -/
theorem exampleForms_hZ_one (q : ℕ) : hZ (exampleForms q) 1 = q + 2 := by
  rw [hZ, exampleForms_satIdealDeg_one_eq_bot, (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq,
    ← (linearFormEquiv (q + 2)).finrank_eq, Module.finrank_fin_fun]

/-- Exact affine dimension of the scheme-theoretic linear span: `dim Span_sch(Z) = q + 2 = n`. -/
theorem exampleForms_schemeLinearSpan_finrank (q : ℕ) :
    Module.finrank ℂ (schemeLinearSpan (exampleForms q)) = q + 2 := by
  rw [finrank_schemeLinearSpan_eq_hZ_one, exampleForms_hZ_one]

/-- The prime ideal `P_L = (z_1 / y, ..., z_q / y)` of the supporting line `L` on chart `y = 1`. -/
def lineChartPrime (q : ℕ) : Ideal (ChartRing (q + 2) {1}) :=
  Ideal.span (Set.range fun j : Fin q =>
    dehomogChart 1 1 (MvPolynomial.X (zIdx q j)) (MvPolynomial.isHomogeneous_X ℂ _))

/-- `P_L < 𝔪_{p_0}`: the maximal ideal at `p_0` strictly contains the line ideal `P_L`. -/
lemma lineChartPrime_lt_embeddedMaxIdeal (q : ℕ) :
    lineChartPrime q < embeddedMaxIdeal q := by
  refine lt_of_le_of_ne ?_ ?_
  · rw [lineChartPrime, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    change chartEval 1 (embeddedPoint q) _ _ = 0
    rw [chartEval_dehomog_X]
    simp [embeddedPoint, zIdx]
  · intro heq
    have hx_mem : dehomogChart 1 1 (MvPolynomial.X (0 : Fin (q + 2)))
        (MvPolynomial.isHomogeneous_X ℂ 0) ∈ lineChartPrime q := by
      rw [heq]
      change chartEval 1 (embeddedPoint q) _ _ = 0
      rw [chartEval_dehomog_X]
      simp [embeddedPoint]
    let p_line : Fin (q + 2) → ℂ := fun k => if k.1 = 0 ∨ k.1 = 1 then 1 else 0
    have hp1 : p_line 1 ≠ 0 := by simp [p_line]
    have hvan : ∀ a ∈ lineChartPrime q, chartEval 1 p_line hp1 a = 0 := by
      intro a ha
      rw [lineChartPrime] at ha
      refine Submodule.span_induction ?_ (map_zero _) (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
        (fun r x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) ha
      rintro _ ⟨j, rfl⟩
      rw [chartEval_dehomog_X]
      simp [p_line, zIdx]
    have hx0 := hvan _ hx_mem
    rw [chartEval_dehomog_X] at hx0
    simp [p_line] at hx0

/-- **Embedded associated point proof (`paper.tex`, Prop. 3(2))**:
For every `q ≥ 1`, the maximal ideal `𝔪_{p_0}` of `p_0 = [0 : 1 : 0 : ... : 0]` literally belongs
to `associatedPrimes (ChartRing (q + 2) {1}) (ChartQuot (exampleForms q) _ 1)` (with `P_L < 𝔪_{p_0}`),
certifying `p_0` as an embedded associated point of `Z`. -/
theorem exampleForms_embedded_associated_prime (q : ℕ) (hq : 1 ≤ q) :
    embeddedMaxIdeal q ∈
      associatedPrimes (ChartRing (q + 2) {1})
        (ChartQuot (exampleForms q) (exampleForms_isHomogeneous q) 1) := by
  classical
  let B := ChartRing (q + 2) {1}
  let I := chartIdeal (exampleForms q) (exampleForms_isHomogeneous q) 1
  let Q := ChartQuot (exampleForms q) (exampleForms_isHomogeneous q) 1
  let uX : B := dehomogChart 1 1 (MvPolynomial.X (0 : Fin (q + 2))) (MvPolynomial.isHomogeneous_X ℂ 0)
  let uZ : Fin q → B := fun j =>
    dehomogChart 1 1 (MvPolynomial.X (zIdx q j)) (MvPolynomial.isHomogeneous_X ℂ _)
  have hrel1 : ∀ j : Fin q, uX * uZ j + uZ j ^ 2 ∈ I := by
    intro j
    have hmem : dehomogChart 1 2 (exampleForms q ⟨j.1, by omega⟩)
        (exampleForms_isHomogeneous q ⟨j.1, by omega⟩) ∈ I :=
      Ideal.subset_span ⟨⟨j.1, by omega⟩, rfl⟩
    have hform : exampleForms q ⟨j.1, by omega⟩ =
        MvPolynomial.X 0 * MvPolynomial.X (zIdx q j) + MvPolynomial.X (zIdx q j) ^ 2 := by
      unfold exampleForms; rw [dite_eq_left j.2]
    have hx := MvPolynomial.isHomogeneous_X ℂ (0 : Fin (q + 2))
    have hz := MvPolynomial.isHomogeneous_X ℂ (zIdx q j)
    have hdehom : dehomogChart 1 2 (exampleForms q ⟨j.1, by omega⟩)
          (exampleForms_isHomogeneous q ⟨j.1, by omega⟩) = uX * uZ j + uZ j ^ 2 := by
      have h' : dehomogChart 1 2 (exampleForms q ⟨j.1, by omega⟩)
            (exampleForms_isHomogeneous q ⟨j.1, by omega⟩) =
          dehomogChart 1 2 (MvPolynomial.X 0 * MvPolynomial.X (zIdx q j) + MvPolynomial.X (zIdx q j) ^ 2)
            ((hx.mul hz).add (by simpa using hz.pow 2)) := by
        apply Subtype.ext; change dehomog 1 2 _ = dehomog 1 2 _; rw [hform]
      rw [h', dehomogChart_add 1 (hx.mul hz) (by simpa using hz.pow 2),
        dehomogChart_mul_one 1 hx hz, dehomogChart_sq_one 1 hz]
    rwa [hdehom] at hmem
  have hrel2 : (∑ j : Fin q, uZ j) ^ 2 ∈ I := by
    have hmem : dehomogChart 1 2 (exampleForms q ⟨q, by omega⟩)
        (exampleForms_isHomogeneous q ⟨q, by omega⟩) ∈ I :=
      Ideal.subset_span ⟨⟨q, by omega⟩, rfl⟩
    have hform : exampleForms q ⟨q, by omega⟩ = (∑ j : Fin q, MvPolynomial.X (zIdx q j)) ^ 2 := by
      unfold exampleForms; rw [dite_eq_right (lt_irrefl q), ite_eq_left rfl]
    have hsum_hom : (∑ j : Fin q, (MvPolynomial.X (zIdx q j) : FormRing (q + 2))).IsHomogeneous 1 :=
      (MvPolynomial.homogeneousSubmodule (Fin (q + 2)) ℂ 1).sum_mem fun j _ =>
        MvPolynomial.isHomogeneous_X ℂ (zIdx q j)
    have hdehom : dehomogChart 1 2 (exampleForms q ⟨q, by omega⟩)
          (exampleForms_isHomogeneous q ⟨q, by omega⟩) = (∑ j : Fin q, uZ j) ^ 2 := by
      have h' : dehomogChart 1 2 (exampleForms q ⟨q, by omega⟩)
            (exampleForms_isHomogeneous q ⟨q, by omega⟩) =
          dehomogChart 1 2 ((∑ j : Fin q, MvPolynomial.X (zIdx q j)) ^ 2)
            (by simpa using hsum_hom.pow 2) := by
        apply Subtype.ext; change dehomog 1 2 _ = dehomog 1 2 _; rw [hform]
      rw [h', dehomogChart_sq_one 1 hsum_hom,
        dehomogChart_sum 1 Finset.univ (fun j : Fin q => MvPolynomial.X (zIdx q j))
          (fun j _ => MvPolynomial.isHomogeneous_X ℂ _)]
      congr 1
      exact Finset.sum_attach Finset.univ (fun j => uZ j)
    rwa [hdehom] at hmem
  have hprime_not_mem : ∀ P ∈ associatedPrimes B Q, P ≠ embeddedMaxIdeal q →
      uX + uZ ⟨0, hq⟩ ∉ P := by
    intro P hP hPne
    have hPprime : P.IsPrime := hP.1
    have hI_le_P : I ≤ P := by
      obtain ⟨m, rfl⟩ := hP.2
      intro a ha
      apply Ideal.le_radical
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
      change Ideal.Quotient.mk I a * m = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul]
    have huX_not : uX ∉ P := by
      intro huX
      have huZ_all : ∀ j : Fin q, uZ j ∈ P := by
        intro j
        have hsq : uZ j ^ 2 ∈ P := by
          have := P.sub_mem (hI_le_P (hrel1 j)) (P.mul_mem_right (uZ j) huX)
          simpa using this
        exact hPprime.mem_of_pow_mem 2 hsq
      have hle : embeddedMaxIdeal q ≤ P := by
        intro a ha
        let e := chartRingEquivMvPoly (n := q + 2) 1
        have ha0 : (e a).coeff 0 = 0 := coeff_zero_eq_zero_of_mem_embeddedMaxIdeal ha
        have hsum_eq : a = ∑ m ∈ (e a).support, e.symm (MvPolynomial.monomial m ((e a).coeff m)) := by
          apply e.injective
          rw [map_sum]
          simp only [AlgEquiv.apply_symm_apply]
          exact (e a).as_sum
        rw [hsum_eq]
        refine P.sum_mem fun m hm => ?_
        have hm_ne : m ≠ 0 := fun h0 => (MvPolynomial.mem_support_iff.mp hm) (h0 ▸ ha0)
        obtain ⟨v, hv⟩ : ∃ v : { k : Fin (q + 2) // k ≠ 1 }, m v ≠ 0 := by
          by_contra hall; push Not at hall; exact hm_ne (Finsupp.ext hall)
        have hX_mem : e.symm (MvPolynomial.X v) ∈ P := by
          have hv_eq : e.symm (MvPolynomial.X v) =
              dehomogChart 1 1 (MvPolynomial.X v.1) (MvPolynomial.isHomogeneous_X ℂ v.1) := by
            apply e.injective
            rw [AlgEquiv.apply_symm_apply, chartRingEquivMvPoly_dehomog_X, dite_eq_right v.2]
          rw [hv_eq]
          by_cases hv0 : v.1.1 = 0
          · have hv0' : v.1 = 0 := Fin.ext hv0
            have hdeq : dehomogChart 1 1 (MvPolynomial.X v.1) (MvPolynomial.isHomogeneous_X ℂ v.1) = uX := by
              apply Subtype.ext; change dehomog 1 1 _ = dehomog 1 1 _; rw [hv0']
            rw [hdeq]; exact huX
          · have hv1 : v.1.1 ≠ 1 := fun h => v.2 (Fin.ext h)
            have hlt : v.1.1 - 2 < q := by omega
            have hvz : v.1 = zIdx q ⟨v.1.1 - 2, hlt⟩ := by apply Fin.ext; simp only [zIdx]; omega
            have hdeq : dehomogChart 1 1 (MvPolynomial.X v.1) (MvPolynomial.isHomogeneous_X ℂ v.1) =
                uZ ⟨v.1.1 - 2, hlt⟩ := by
              apply Subtype.ext
              exact congr_arg (fun k : Fin (q + 2) => dehomog 1 1 (MvPolynomial.X k)) hvz
            rw [hdeq]; exact huZ_all ⟨v.1.1 - 2, hlt⟩
        have hmon_fac : MvPolynomial.monomial m ((e a).coeff m) =
            MvPolynomial.X v * MvPolynomial.monomial (m - Finsupp.single v 1) ((e a).coeff m) := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
          congr 2
          apply Finsupp.ext; intro w
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hwv : w = v
          · subst hwv; rw [ite_eq_left rfl]; omega
          · rw [ite_eq_right (Ne.symm hwv)]; omega
        rw [hmon_fac, map_mul]
        exact P.mul_mem_right _ hX_mem
      exact hPne ((embeddedMaxIdeal_isMaximal q).eq_of_le hPprime.ne_top hle).symm
    have hsum_mem : ∑ j : Fin q, uZ j ∈ P :=
      hPprime.mem_of_pow_mem 2 (hI_le_P hrel2)
    have hchoice : ∀ j : Fin q, uZ j ∈ P ∨ uX + uZ j ∈ P := by
      intro j
      have hfac : uZ j * (uX + uZ j) ∈ P := by
        have h := hI_le_P (hrel1 j)
        have heq : uZ j * (uX + uZ j) = uX * uZ j + uZ j ^ 2 := by ring
        rwa [heq]
      exact hPprime.mem_or_mem hfac
    let S : Finset (Fin q) := Finset.univ.filter fun j : Fin q => uZ j ∉ P
    have hcard_uX : algebraMap ℂ B (S.card : ℂ) * uX ∈ P := by
      have h1 : ∑ j ∈ S, (uX + uZ j) ∈ P := P.sum_mem fun j hj =>
        (hchoice j).resolve_left (Finset.mem_filter.mp hj).2
      have h2 : ∑ j ∈ Finset.univ \ S, uZ j ∈ P := P.sum_mem fun j hj => by
        have hnot := (Finset.mem_sdiff.mp hj).2
        by_contra hnotP
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnotP⟩)
      have heq : algebraMap ℂ B (S.card : ℂ) * uX =
          (∑ j ∈ S, (uX + uZ j)) + (∑ j ∈ Finset.univ \ S, uZ j) - (∑ j : Fin q, uZ j) := by
        rw [Finset.sum_add_distrib, add_assoc, add_comm (∑ j ∈ S, uZ j),
          Finset.sum_sdiff (Finset.subset_univ S), add_sub_cancel_right, Finset.sum_const,
          nsmul_eq_mul, map_natCast]
      rw [heq]
      exact P.sub_mem (P.add_mem h1 h2) hsum_mem
    have hScard0 : S.card = 0 := by
      by_contra hne
      have hc_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hne
      have huX_mem : uX ∈ P := by
        have h := P.mul_mem_left (algebraMap ℂ B (S.card : ℂ)⁻¹) hcard_uX
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at h
      exact huX_not huX_mem
    have hSempty : S = ∅ := Finset.card_eq_zero.mp hScard0
    have huZ0 : uZ ⟨0, hq⟩ ∈ P := by
      by_contra hnot
      have hmem : (⟨0, hq⟩ : Fin q) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      rw [hSempty] at hmem; exact Finset.notMem_empty _ hmem
    intro hadd
    have huX_mem : uX ∈ P := by
      have := P.sub_mem hadd huZ0
      simpa using this
    exact huX_not huX_mem
  by_contra hnot_ass
  have hnot_zd : uX + uZ ⟨0, hq⟩ ∉ ⋃ P ∈ associatedPrimes B Q, (P : Set B) := by
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop, not_exists, not_and]
    intro P hP
    exact hprime_not_mem P hP (fun heq => hnot_ass (heq ▸ hP))
  rw [biUnion_associatedPrimes_eq_zero_divisors B Q] at hnot_zd
  have hprod0 : (uX + uZ ⟨0, hq⟩) • (Ideal.Quotient.mk I (uZ ⟨0, hq⟩) : Q) = 0 := by
    change Ideal.Quotient.mk I (uX + uZ ⟨0, hq⟩) * Ideal.Quotient.mk I (uZ ⟨0, hq⟩) = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    have heq : (uX + uZ ⟨0, hq⟩) * uZ ⟨0, hq⟩ = uX * uZ ⟨0, hq⟩ + uZ ⟨0, hq⟩ ^ 2 := by ring
    rw [heq]
    exact hrel1 ⟨0, hq⟩
  have huZ0_zero : (Ideal.Quotient.mk I (uZ ⟨0, hq⟩) : Q) = 0 := by
    by_contra hne
    exact hnot_zd ⟨Ideal.Quotient.mk I (uZ ⟨0, hq⟩), hne, hprod0⟩
  have huZ0_mem : uZ ⟨0, hq⟩ ∈ embeddedMaxIdeal q ^ 2 :=
    chartIdeal_exampleForms_le_embeddedMaxIdeal_sq q (Ideal.Quotient.eq_zero_iff_mem.mp huZ0_zero)
  have hz_ne1 : zIdx q ⟨0, hq⟩ ≠ 1 := by
    intro h; have := congr_arg Fin.val h; simp [zIdx] at this
  have he_uZ0 : chartRingEquivMvPoly 1 (uZ ⟨0, hq⟩) = MvPolynomial.X ⟨zIdx q ⟨0, hq⟩, hz_ne1⟩ := by
    dsimp only [uZ]
    rw [chartRingEquivMvPoly_dehomog_X, dite_eq_right hz_ne1]
  have hsupp : Finsupp.single (⟨zIdx q ⟨0, hq⟩, hz_ne1⟩ : { k : Fin (q + 2) // k ≠ 1 }) 1 ∈
      (chartRingEquivMvPoly 1 (uZ ⟨0, hq⟩)).support := by
    rw [he_uZ0, MvPolynomial.mem_support_iff, MvPolynomial.coeff_X]
    simp
  have hdeg := degree_ge_two_of_mem_embeddedMaxIdeal_sq huZ0_mem _ hsupp
  simp at hdeg

/-! ## 5. Combined Verbatim Proposition 3 (`prop:example`) -/

/-- **Verbatim Proposition 3 (`paper.tex`, Proposition 3, Separation from reduced-span and
Conjecture 1.5 component bounds)** — 100% unconditional for all `q ≥ 1` (`n = q + 2`). -/
theorem proposition3_embedded_line_separation (q : ℕ) (hq : 1 ≤ q) :
    -- (0) Nonsingular direction `t = (x^2, y^2, z_1^2, ..., z_q^2)`
    (∀ R : MacaulayResultant (q + 2) 2,
      MvPolynomial.eval (formsToCoeffs 2 (exampleDir q)) R.poly ≠ 0) ∧
    -- (1) Support is the line `L`, reduced affine span dim = 2, Conj. 1.5 bound = 4
    (∀ v : Fin (q + 2) → ℂ,
      (∀ i, MvPolynomial.eval v (exampleForms q i) = 0) ↔ v ∈ reducedLineSubspace q) ∧
    Module.finrank ℂ (reducedLineSubspace q) = 2 ∧
    1 * 2 * 2 ^ (2 - 1) = 4 ∧
    -- (2) Embedded associated point `p_0 ∈ L` and full scheme-theoretic span `h_Z(1) = q + 2 = n`
    lineChartPrime q < embeddedMaxIdeal q ∧
    embeddedMaxIdeal q ∈
      associatedPrimes (ChartRing (q + 2) {1})
        (ChartQuot (exampleForms q) (exampleForms_isHomogeneous q) 1) ∧
    hZ (exampleForms q) 1 = q + 2 ∧
    Module.finrank ℂ (schemeLinearSpan (exampleForms q)) = q + 2 ∧
    -- Strict separation for all `n ≥ 5` (`q ≥ 3`)
    (3 ≤ q → 4 < hZ (exampleForms q) 1 ∧ 2 < hZ (exampleForms q) 1) :=
  ⟨exampleDir_nonsingular q,
   exampleForms_zeroLocus_eq_line q,
   finrank_reducedLineSubspace q,
   by norm_num,
   lineChartPrime_lt_embeddedMaxIdeal q,
   exampleForms_embedded_associated_prime q hq,
   exampleForms_hZ_one q,
   exampleForms_schemeLinearSpan_finrank q,
   fun hq3 => by rw [exampleForms_hZ_one]; omega⟩

end Galuppi
