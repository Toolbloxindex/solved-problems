module

public import AyyerGlauber.Residues
public import Mathlib.Data.ZMod.Basic

/-!
# Primitive Occupation Localization and Exact Integer Stationary Weights

This module proves that every scaled stationary probability `Z_L * v_L(η)` lies in the
integer polynomial ring `ℤ[α_1, ..., α_L, β_1, ..., β_L]` without any denominator `2^L`:

1. Exact occupation-moment recurrence:
   `s(S) P(S) = ∑_{i ∈ S} β_i P(S \ {i}) + ∑_{i ∈ S, i > 0} d_i P((S \ {i}) ∪ {i-1})`,
   which inverts only primitive subset sums `s(S)`.
2. Multiplicative closure of primitive integer polynomials (Gauss's Lemma via reduction mod `p`)
   and the localization subring `D0Subring L = D_0⁻¹ R ⊆ Frac(R)`.
3. Inclusion-exclusion expressing `v_L(η)` as an integer linear combination of occupation moments
   `P(S)`, yielding `v_L(η) ∈ D_0⁻¹ R`.
4. The Gauss intersection theorem `D_0⁻¹ R ∩ ℚ[α, β] = ℤ[α, β]`, establishing
   `Z_L * v_L(η) ∈ ℤ[α, β]` for every configuration `η` and exact `2^L`-divisibility of the
   Hadamard sums of `Z_L * W(S)`.
-/

@[expose] public section

namespace AyyerGlauber

noncomputable section

-- ============================================================================
-- 1. Occupation Moments and Exact Stationarity Recurrence
-- ============================================================================

/-- Occupation indicator `η_i ∈ {0, 1}` in a commutative ring. -/
def occBit {R : Type*} [CommRing R] (b : Bool) : R :=
  if b then 1 else 0

/-- Occupation monomial `∏_{i ∈ S} η_i`. -/
def occProd {R : Type*} [CommRing R] {L : ℕ} (S : Finset (Fin L)) (η : Config L) : R :=
  ∏ i ∈ S, occBit (η i)

/-- Occupation moment `P(S) = ∑_η (∏_{i ∈ S} η_i) v(η)`. -/
def occMoment {R : Type*} [CommRing R] {L : ℕ}
    (v : Config L → R) (S : Finset (Fin L)) : R :=
  ∑ η : Config L, occProd S η * v η

lemma occBit_mul_self {R : Type*} [CommRing R] (b : Bool) :
    occBit (R := R) b * occBit b = occBit b := by
  cases b <;> simp [occBit]

lemma occProd_empty {R : Type*} [CommRing R] {L : ℕ} (η : Config L) :
    occProd (R := R) (∅ : Finset (Fin L)) η = 1 := by
  simp [occProd]

lemma occMoment_empty {R : Type*} [CommRing R] {L : ℕ} (v : Config L → R) :
    occMoment v ∅ = ∑ η : Config L, v η := by
  simp [occMoment, occProd_empty]

lemma occMoment_stationaryDist_empty (L : ℕ) :
    occMoment (stationaryDist L) ∅ = 1 := by
  rw [occMoment_empty, stationaryDist_sum]

lemma flipRatePoly_mul_occBit_diff (L : ℕ) (η : Config L) (i : Fin L) :
    flipRatePoly L η i * (occBit (! η i) - occBit (η i)) =
      βPoly L i + dPoly L i * occBit (leftSpin η i) - sPoly L i * occBit (η i) := by
  unfold flipRatePoly sPoly dPoly
  cases η i <;> cases leftSpin η i <;> simp [occBit]

lemma occProd_flipSite {R : Type*} [CommRing R] {L : ℕ}
    (S : Finset (Fin L)) (η : Config L) (i : Fin L) :
    occProd (R := R) S (flipSite η i) - occProd S η =
      if i ∈ S then (occBit (! η i) - occBit (η i)) * occProd (S.erase i) η else 0 := by
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    have h1 : occProd (R := R) S (flipSite η i) =
        occBit (! η i) * occProd (S.erase i) η := by
      unfold occProd
      rw [← Finset.mul_prod_erase S _ hi, flipSite_self]
      congr 1
      refine Finset.prod_congr rfl ?_
      intro j hj
      rw [flipSite_of_ne η (Finset.ne_of_mem_erase hj)]
    have h2 : occProd (R := R) S η = occBit (η i) * occProd (S.erase i) η := by
      unfold occProd
      rw [← Finset.mul_prod_erase S _ hi]
    rw [h1, h2]
    ring
  · rw [ite_eq_right hi]
    have hprod : occProd (R := R) S (flipSite η i) = occProd S η := by
      unfold occProd
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      rw [flipSite_of_ne η hne]
    rw [hprod, sub_self]

lemma occBit_leftSpin_mul_occProd_erase {R : Type*} [CommRing R] {L : ℕ}
    (S : Finset (Fin L)) (η : Config L) (i : Fin L) :
    occBit (R := R) (leftSpin η i) * occProd (S.erase i) η =
      if h : 0 < i.val then
        occProd (insert ⟨i.val - 1, by omega⟩ (S.erase i)) η
      else 0 := by
  by_cases h : 0 < i.val
  · rw [dite_eq_left h]
    have hne : i.val ≠ 0 := by omega
    unfold leftSpin
    rw [ite_eq_right hne]
    let pred : Fin L := ⟨i.val - 1, by omega⟩
    change occBit (R := R) (η pred) * occProd (S.erase i) η =
      occProd (insert pred (S.erase i)) η
    by_cases hmem : pred ∈ S.erase i
    · rw [Finset.insert_eq_of_mem hmem]
      unfold occProd
      rw [← Finset.mul_prod_erase (S.erase i) _ hmem, ← mul_assoc, occBit_mul_self]
    · unfold occProd
      rw [Finset.prod_insert hmem]
  · rw [dite_eq_right h]
    have h0 : i.val = 0 := by omega
    unfold leftSpin
    rw [ite_eq_left h0]
    simp [occBit]

/-- Exact action of the polynomial generator on an occupation monomial `occProd S`. -/
lemma generatorActionPoly_occProd (L : ℕ) (S : Finset (Fin L)) (η : Config L) :
    generatorActionR (flipRatePoly L) (occProd S) η =
      -(sSumPoly L S) * occProd S η +
        (∑ i ∈ S, βPoly L i * occProd (S.erase i) η) +
        ∑ i ∈ S, if h : 0 < i.val then
          dPoly L i * occProd (insert ⟨i.val - 1, by omega⟩ (S.erase i)) η else 0 := by
  unfold generatorActionR
  have hsum :
      (∑ i : Fin L, flipRatePoly L η i * (occProd S (flipSite η i) - occProd S η)) =
        ∑ i ∈ S, flipRatePoly L η i *
          ((occBit (! η i) - occBit (η i)) * occProd (S.erase i) η) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl ?_
      intro i hi
      rw [occProd_flipSite, ite_eq_left hi]
    · intro i _ hi
      rw [occProd_flipSite, ite_eq_right hi, mul_zero]
  rw [hsum]
  have hterm : ∀ i ∈ S,
      flipRatePoly L η i * ((occBit (! η i) - occBit (η i)) * occProd (S.erase i) η) =
        (-(sPoly L i * occProd S η) + βPoly L i * occProd (S.erase i) η) +
          if h : 0 < i.val then
            dPoly L i * occProd (insert ⟨i.val - 1, by omega⟩ (S.erase i)) η
          else 0 := by
    intro i hi
    have hprod_i : occBit (R := RatePoly L) (η i) * occProd (S.erase i) η = occProd S η := by
      unfold occProd
      exact Finset.mul_prod_erase S (fun j => occBit (η j)) hi
    calc
      flipRatePoly L η i * ((occBit (! η i) - occBit (η i)) * occProd (S.erase i) η)
          = (flipRatePoly L η i * (occBit (! η i) - occBit (η i))) * occProd (S.erase i) η := by
              ring
      _ = (βPoly L i + dPoly L i * occBit (leftSpin η i) - sPoly L i * occBit (η i)) *
            occProd (S.erase i) η := by
              rw [flipRatePoly_mul_occBit_diff]
      _ = -(sPoly L i * (occBit (η i) * occProd (S.erase i) η)) +
            βPoly L i * occProd (S.erase i) η +
            dPoly L i * (occBit (leftSpin η i) * occProd (S.erase i) η) := by ring
      _ = (-(sPoly L i * occProd S η) + βPoly L i * occProd (S.erase i) η) +
            if h : 0 < i.val then
              dPoly L i * occProd (insert ⟨i.val - 1, by omega⟩ (S.erase i)) η
            else 0 := by
              rw [hprod_i, occBit_leftSpin_mul_occProd_erase]
              split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ← Finset.sum_mul, sSumPoly]
  ring

lemma generatorAction_occProd (L : ℕ) (S : Finset (Fin L)) (η : Config L) :
    generatorActionR (flipRate L) (occProd S) η =
      -(sSumFrac L S) * occProd S η +
        (∑ i ∈ S, βFrac L i * occProd (S.erase i) η) +
        ∑ i ∈ S, if h : 0 < i.val then
          dFrac L i * occProd (insert ⟨i.val - 1, by omega⟩ (S.erase i)) η else 0 := by
  have hbit : ∀ b : Bool,
      algebraMap (RatePoly L) (RateField L) (occBit b) = occBit b := by
    intro b; cases b <;> simp [occBit]
  have hprod : ∀ (T : Finset (Fin L)) (τ : Config L),
      algebraMap (RatePoly L) (RateField L) (occProd T τ) = occProd T τ := by
    intro T τ
    simp [occProd, map_prod, hbit]
  have h := congrArg (algebraMap (RatePoly L) (RateField L))
    (generatorActionPoly_occProd L S η)
  simpa [generatorActionR, flipRate, sSumFrac, βFrac, dFrac, map_sum, map_add, map_sub,
    map_mul, map_neg, apply_dite, hprod] using h

/-- Exact occupation-moment stationarity recurrence inverting only subset sums `s(S)`. -/
theorem occMoment_stationaryDist_recurrence (L : ℕ) (S : Finset (Fin L)) :
    sSumFrac L S * occMoment (stationaryDist L) S =
      (∑ i ∈ S, βFrac L i * occMoment (stationaryDist L) (S.erase i)) +
      ∑ i ∈ S, if h : 0 < i.val then
        dFrac L i * occMoment (stationaryDist L) (insert ⟨i.val - 1, by omega⟩ (S.erase i))
      else 0 := by
  have h0 : ∑ η : Config L, occProd S η * (generatorMatrix L).mulVec (stationaryDist L) η = 0 := by
    simp [stationaryDist_mulVec]
  rw [generatorMatrix, sum_mul_generatorMatrixR_mulVec] at h0
  have h1 :
      (∑ η : Config L, generatorActionR (flipRate L) (occProd S) η * stationaryDist L η) =
        -(sSumFrac L S) * occMoment (stationaryDist L) S +
          (∑ i ∈ S, βFrac L i * occMoment (stationaryDist L) (S.erase i)) +
          ∑ i ∈ S, if h : 0 < i.val then
            dFrac L i * occMoment (stationaryDist L) (insert ⟨i.val - 1, by omega⟩ (S.erase i))
          else 0 := by
    calc
      (∑ η : Config L, generatorActionR (flipRate L) (occProd S) η * stationaryDist L η)
          = ∑ η : Config L,
              ((-(sSumFrac L S) * (occProd S η * stationaryDist L η) +
                ∑ i ∈ S, βFrac L i * (occProd (S.erase i) η * stationaryDist L η)) +
                ∑ i ∈ S, if h : 0 < i.val then
                  dFrac L i * (occProd (insert ⟨i.val - 1, by omega⟩ (S.erase i)) η *
                    stationaryDist L η)
                else 0) := by
            refine Finset.sum_congr rfl ?_
            intro η _
            rw [generatorAction_occProd, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
            congr 1
            · congr 1
              · ring
              · refine Finset.sum_congr rfl ?_; intro i _; ring
            · refine Finset.sum_congr rfl ?_
              intro i _
              split_ifs <;> ring
      _ = -(sSumFrac L S) * occMoment (stationaryDist L) S +
            (∑ i ∈ S, βFrac L i * occMoment (stationaryDist L) (S.erase i)) +
            ∑ i ∈ S, if h : 0 < i.val then
              dFrac L i * occMoment (stationaryDist L) (insert ⟨i.val - 1, by omega⟩ (S.erase i))
            else 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1
            · congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [← Finset.mul_sum]; rfl
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl ?_
              intro i _
              by_cases h : 0 < i.val
              · simp only [dite_eq_left h, ← Finset.mul_sum]; rfl
              · simp [dite_eq_right h]
  rw [h1] at h0
  linear_combination -h0

lemma subsetWeight_erase_lt {L : ℕ} {S : Finset (Fin L)} {i : Fin L} (hi : i ∈ S) :
    subsetWeight (S.erase i) < subsetWeight S := by
  unfold subsetWeight
  have h := Finset.sum_erase_add S (fun j : Fin L => j.val + 1) hi
  omega

lemma subsetWeight_insert_pred_erase_lt {L : ℕ} {S : Finset (Fin L)} {i : Fin L}
    (hi : i ∈ S) (hpos : 0 < i.val) :
    subsetWeight (insert ⟨i.val - 1, by omega⟩ (S.erase i)) < subsetWeight S := by
  let pred : Fin L := ⟨i.val - 1, by omega⟩
  change subsetWeight (insert pred (S.erase i)) < subsetWeight S
  by_cases hmem : pred ∈ S.erase i
  · rw [Finset.insert_eq_of_mem hmem]
    exact subsetWeight_erase_lt hi
  · unfold subsetWeight
    rw [Finset.sum_insert hmem]
    have h := Finset.sum_erase_add S (fun j : Fin L => j.val + 1) hi
    have hp : pred.val = i.val - 1 := rfl
    omega

-- ============================================================================
-- 2. Primitive Integer Polynomials, Gauss's Lemma, and D_0 Localization
-- ============================================================================

/-- An integer multivariate polynomial is primitive if it does not vanish modulo any prime `p`. -/
def IsPrimitive {σ : Type*} (H : MvPolynomial σ ℤ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → MvPolynomial.map (Int.castRingHom (ZMod p)) H ≠ 0

lemma IsPrimitive.ne_zero {σ : Type*} {H : MvPolynomial σ ℤ} (hH : IsPrimitive H) :
    H ≠ 0 := by
  intro h0
  apply hH 2 Nat.prime_two
  simp [h0]

lemma isPrimitive_one {σ : Type*} : IsPrimitive (1 : MvPolynomial σ ℤ) := by
  intro p hp h
  have : Fact p.Prime := ⟨hp⟩
  rw [map_one] at h
  exact one_ne_zero h

lemma IsPrimitive.mul {σ : Type*} {H₁ H₂ : MvPolynomial σ ℤ}
    (h1 : IsPrimitive H₁) (h2 : IsPrimitive H₂) : IsPrimitive (H₁ * H₂) := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  rw [map_mul]
  exact mul_ne_zero (h1 p hp) (h2 p hp)

lemma isPrimitive_sSumPoly (L : ℕ) {S : Finset (Fin L)} (hS : S.Nonempty) :
    IsPrimitive (sSumPoly L S) := by
  obtain ⟨i₀, hi₀⟩ := hS
  intro p hp hzero
  have : Fact p.Prime := ⟨hp⟩
  have hcoeff := congrArg (fun p => p.coeff (Finsupp.single (αIdx i₀) 1)) hzero
  rw [MvPolynomial.coeff_map, coeff_sSumPoly_αIdx L S i₀ hi₀, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    map_one] at hcoeff
  exact one_ne_zero hcoeff

/-- Prime Gauss divisibility lemma on `MvPolynomial σ ℤ`:
if `H` is primitive and a prime `p` divides `H * B`, then `p` divides `B`. -/
lemma dvd_of_primitive_mul_dvd_C_prime {σ : Type*}
    {H B : MvPolynomial σ ℤ} (hH : IsPrimitive H) {p : ℕ} (hp : Nat.Prime p)
    (hdvd : MvPolynomial.C (p : ℤ) ∣ H * B) :
    MvPolynomial.C (p : ℤ) ∣ B := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q, hQ⟩ := hdvd
  let φ : MvPolynomial σ ℤ →+* MvPolynomial σ (ZMod p) :=
    MvPolynomial.map (Int.castRingHom (ZMod p))
  have hφ : φ H * φ B = 0 := by
    rw [← map_mul, hQ, map_mul]
    have hp0 : φ (MvPolynomial.C (p : ℤ)) = 0 := by
      simp [φ]
    rw [hp0, zero_mul]
  have hφB : φ B = 0 := (mul_eq_zero.mp hφ).resolve_left (hH p hp)
  have hcoeff_dvd : ∀ m, (p : ℤ) ∣ B.coeff m := by
    intro m
    have hm := congrArg (fun p => p.coeff m) hφB
    rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hm
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (B.coeff m) p).mp (by simpa using hm)
  classical
  let B' : MvPolynomial σ ℤ :=
    ∑ m ∈ B.support, MvPolynomial.monomial m (B.coeff m / (p : ℤ))
  refine ⟨B', ?_⟩
  ext m
  rw [MvPolynomial.coeff_C_mul]
  simp only [B', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hm : m ∈ B.support
  · rw [ite_eq_left hm]
    exact (Int.mul_ediv_cancel' (hcoeff_dvd m)).symm
  · rw [ite_eq_right hm, mul_zero]
    simpa [MvPolynomial.mem_support_iff] using hm

/-- General integer Gauss cancellation: if `H` is primitive and `n * A = H * B` (`n > 0`),
then `n ∣ B` in `MvPolynomial σ ℤ`. -/
lemma dvd_of_primitive_mul_eq_C_nat_mul {σ : Type*}
    {H : MvPolynomial σ ℤ} (hH : IsPrimitive H) :
    ∀ (n : ℕ), 0 < n → ∀ (A B : MvPolynomial σ ℤ),
      MvPolynomial.C (n : ℤ) * A = H * B → MvPolynomial.C (n : ℤ) ∣ B := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn A B heq
    by_cases hn1 : n = 1
    · subst hn1
      simp
    · let p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      let m := n / p
      have hpm : p * m = n := Nat.mul_div_cancel' hpdvd
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hpdvd) hp.pos
      have hm_lt : m < n := Nat.div_lt_self hn hp.one_lt
      have hCn : (MvPolynomial.C (n : ℤ) : MvPolynomial σ ℤ) =
          MvPolynomial.C (p : ℤ) * MvPolynomial.C (m : ℤ) := by
        rw [← map_mul, ← Nat.cast_mul, hpm]
      have hpdvd_HB : MvPolynomial.C (p : ℤ) ∣ H * B := by
        refine ⟨MvPolynomial.C (m : ℤ) * A, ?_⟩
        rw [← heq, hCn, mul_assoc]
      obtain ⟨B', hB'⟩ := dvd_of_primitive_mul_dvd_C_prime hH hp hpdvd_HB
      have hCp_ne : (MvPolynomial.C (p : ℤ) : MvPolynomial σ ℤ) ≠ 0 := by
        intro h0
        have := congrArg (fun p => p.coeff 0) h0
        rw [MvPolynomial.coeff_zero_C, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Nat.cast_eq_zero] at this
        exact hp.ne_zero this
      have hstep : MvPolynomial.C (m : ℤ) * A = H * B' := by
        apply mul_left_cancel₀ hCp_ne
        calc
          MvPolynomial.C (p : ℤ) * (MvPolynomial.C (m : ℤ) * A)
              = MvPolynomial.C (n : ℤ) * A := by rw [hCn, mul_assoc]
          _ = H * B := heq
          _ = MvPolynomial.C (p : ℤ) * (H * B') := by rw [hB']; ring
      obtain ⟨P, hP⟩ := ih m hm_lt hm_pos A B' hstep
      refine ⟨P, ?_⟩
      rw [hB', hP, hCn, mul_assoc]

/-- The primitive localization subring `D_0⁻¹ R ⊆ RateField L` consisting of fractions with
primitive integer polynomial denominators. -/
def D0Subring (L : ℕ) : Subring (RateField L) where
  carrier := {x : RateField L |
    ∃ (A H : RatePoly L), IsPrimitive H ∧
      x = algebraMap (RatePoly L) (RateField L) A / algebraMap (RatePoly L) (RateField L) H}
  mul_mem' := by
    rintro _ _ ⟨A₁, H₁, hH₁, rfl⟩ ⟨A₂, H₂, hH₂, rfl⟩
    refine ⟨A₁ * A₂, H₁ * H₂, hH₁.mul hH₂, ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]
  one_mem' := ⟨1, 1, isPrimitive_one, by simp⟩
  add_mem' := by
    rintro _ _ ⟨A₁, H₁, hH₁, rfl⟩ ⟨A₂, H₂, hH₂, rfl⟩
    have h1 : algebraMap (RatePoly L) (RateField L) H₁ ≠ 0 := fun h =>
      hH₁.ne_zero ((IsFractionRing.injective (RatePoly L) (RateField L)) (by simpa using h))
    have h2 : algebraMap (RatePoly L) (RateField L) H₂ ≠ 0 := fun h =>
      hH₂.ne_zero ((IsFractionRing.injective (RatePoly L) (RateField L)) (by simpa using h))
    refine ⟨A₁ * H₂ + A₂ * H₁, H₁ * H₂, hH₁.mul hH₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ h1 h2]
    ring
  zero_mem' := ⟨0, 1, isPrimitive_one, by simp⟩
  neg_mem' := by
    rintro _ ⟨A, H, hH, rfl⟩
    refine ⟨-A, H, hH, ?_⟩
    rw [map_neg, neg_div]

lemma algebraMap_mem_D0Subring (L : ℕ) (P : RatePoly L) :
    algebraMap (RatePoly L) (RateField L) P ∈ D0Subring L :=
  ⟨P, 1, isPrimitive_one, by simp⟩

lemma inv_sSumFrac_mem_D0Subring (L : ℕ) {S : Finset (Fin L)} (hS : S.Nonempty) :
    (sSumFrac L S)⁻¹ ∈ D0Subring L :=
  ⟨1, sSumPoly L S, isPrimitive_sSumPoly L hS, by simp [sSumFrac, one_div]⟩

/-- Every stationary occupation moment `P(S)` belongs to `D_0⁻¹ R`. -/
theorem occMoment_stationaryDist_mem_D0Subring (L : ℕ) (S : Finset (Fin L)) :
    occMoment (stationaryDist L) S ∈ D0Subring L := by
  suffices h : ∀ n (T : Finset (Fin L)), subsetWeight T = n →
      occMoment (stationaryDist L) T ∈ D0Subring L by
    exact h (subsetWeight S) S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hT
    by_cases hEmpty : T = ∅
    · subst hEmpty
      rw [occMoment_stationaryDist_empty]
      exact (D0Subring L).one_mem
    · have hne : T.Nonempty := Finset.ne_empty_iff_nonempty.mp hEmpty
      have hrec := occMoment_stationaryDist_recurrence L T
      have heq : occMoment (stationaryDist L) T =
          (sSumFrac L T)⁻¹ *
            ((∑ i ∈ T, βFrac L i * occMoment (stationaryDist L) (T.erase i)) +
              ∑ i ∈ T, if h : 0 < i.val then
                dFrac L i * occMoment (stationaryDist L) (insert ⟨i.val - 1, by omega⟩ (T.erase i))
              else 0) := by
        rw [← hrec, ← mul_assoc, inv_mul_cancel₀ (sSumFrac_ne_zero L hne), one_mul]
      rw [heq]
      refine (D0Subring L).mul_mem (inv_sSumFrac_mem_D0Subring L hne) ?_
      refine (D0Subring L).add_mem ?_ ?_
      · refine sum_mem ?_
        intro i hi
        refine (D0Subring L).mul_mem (algebraMap_mem_D0Subring L (βPoly L i)) ?_
        exact ih _ (hT ▸ subsetWeight_erase_lt hi) _ rfl
      · refine sum_mem ?_
        intro i hi
        by_cases hpos : 0 < i.val
        · rw [dite_eq_left hpos]
          refine (D0Subring L).mul_mem (algebraMap_mem_D0Subring L (dPoly L i)) ?_
          exact ih _ (hT ▸ subsetWeight_insert_pred_erase_lt hi hpos) _ rfl
        · rw [dite_eq_right hpos]
          exact (D0Subring L).zero_mem

-- ============================================================================
-- 3. Inclusion-Exclusion and Membership of v_L(η) in D_0⁻¹ R
-- ============================================================================

/-- Sites where `η` takes value `true` (occupied). -/
def onesSet {L : ℕ} (η : Config L) : Finset (Fin L) :=
  Finset.univ.filter (fun i => η i = true)

/-- Sites where `η` takes value `false` (empty). -/
def zerosSet {L : ℕ} (η : Config L) : Finset (Fin L) :=
  Finset.univ.filter (fun i => η i = false)

lemma indicator_eq_sum_occProd {R : Type*} [CommRing R] {L : ℕ} (η τ : Config L) :
    (if τ = η then (1 : R) else 0) =
      ∑ T ∈ (zerosSet η).powerset, (-1 : R) ^ T.card * occProd (onesSet η ∪ T) τ := by
  classical
  have hprod_ind :
      (if τ = η then (1 : R) else 0) =
        ∏ i : Fin L, if η i then occBit (R := R) (τ i) else 1 - occBit (R := R) (τ i) := by
    by_cases h : τ = η
    · subst h
      rw [ite_eq_left rfl]
      symm
      refine Finset.prod_eq_one ?_
      intro i _
      cases τ i <;> simp [occBit]
    · rw [ite_eq_right h]
      have hex : ∃ i : Fin L, τ i ≠ η i := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      cases h1 : η i₀ <;> cases h2 : τ i₀ <;> simp_all [occBit]
  rw [hprod_ind]
  have hsplit :
      (∏ i : Fin L, if η i then occBit (R := R) (τ i) else 1 - occBit (R := R) (τ i)) =
        (∏ i ∈ onesSet η, occBit (R := R) (τ i)) *
          ∏ i ∈ zerosSet η, (-occBit (R := R) (τ i) + 1) := by
    have hf := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin L)))
      (p := fun i => η i = true)
      (f := fun i => if η i then occBit (R := R) (τ i) else 1 - occBit (R := R) (τ i))
    rw [← hf]
    have hzeros : Finset.univ.filter (fun i : Fin L => ¬ η i = true) = zerosSet η := by
      ext i
      simp [zerosSet]
    rw [hzeros]
    congr 1
    · refine Finset.prod_congr rfl ?_
      intro i hi
      have hti : η i = true := (Finset.mem_filter.mp hi).2
      simp [hti]
    · refine Finset.prod_congr rfl ?_
      intro i hi
      have hfi : η i = false := (Finset.mem_filter.mp hi).2
      simp [hfi]; ring
  rw [hsplit, Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro T hT
  have hTsub : T ⊆ zerosSet η := Finset.mem_powerset.mp hT
  have hdisj : Disjoint (onesSet η) T := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi1 hi2
    have h1 : η i = true := (Finset.mem_filter.mp hi1).2
    have h2 : η i = false := (Finset.mem_filter.mp (hTsub hi2)).2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hneg : (∏ i ∈ T, -occBit (R := R) (τ i)) = (-1 : R) ^ T.card * occProd T τ := by
    rw [Finset.prod_neg, occProd]
  have hunion : occProd (R := R) (onesSet η) τ * occProd T τ = occProd (onesSet η ∪ T) τ := by
    unfold occProd
    rw [Finset.prod_union hdisj]
  simp only [Finset.prod_const_one, mul_one, hneg]
  change occProd (R := R) (onesSet η) τ * ((-1 : R) ^ T.card * occProd T τ) =
    (-1 : R) ^ T.card * occProd (onesSet η ∪ T) τ
  rw [← hunion]
  ring

/-- Inclusion-exclusion: every weight `v(η)` is an integer combination of occupation moments. -/
theorem eval_eq_sum_occMoment {R : Type*} [CommRing R] {L : ℕ}
    (v : Config L → R) (η : Config L) :
    v η = ∑ T ∈ (zerosSet η).powerset,
      (-1 : R) ^ T.card * occMoment v (onesSet η ∪ T) := by
  calc
    v η = ∑ τ : Config L, (if τ = η then (1 : R) else 0) * v τ := by
          rw [Finset.sum_eq_single η]
          · simp
          · intro τ _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ η) h
    _ = ∑ τ : Config L,
          (∑ T ∈ (zerosSet η).powerset, (-1 : R) ^ T.card * occProd (onesSet η ∪ T) τ) * v τ := by
          refine Finset.sum_congr rfl ?_
          intro τ _
          rw [indicator_eq_sum_occProd η τ]
    _ = ∑ T ∈ (zerosSet η).powerset,
          (-1 : R) ^ T.card * occMoment v (onesSet η ∪ T) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro T _
          unfold occMoment
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro τ _; ring

/-- Every rational stationary probability `v_L(η)` belongs to `D_0⁻¹ R`. -/
theorem stationaryDist_mem_D0Subring (L : ℕ) (η : Config L) :
    stationaryDist L η ∈ D0Subring L := by
  rw [eval_eq_sum_occMoment (stationaryDist L) η]
  refine sum_mem ?_
  intro T _
  refine (D0Subring L).mul_mem ?_ (occMoment_stationaryDist_mem_D0Subring L (onesSet η ∪ T))
  exact pow_mem ((D0Subring L).neg_mem (D0Subring L).one_mem) T.card

-- ============================================================================
-- 4. Gauss Intersection `D_0⁻¹ R ∩ ℚ[α, β] = ℤ[α, β]` and Integer Weights
-- ============================================================================

/-- Gauss intersection theorem: an element lying in both `D_0⁻¹ R` and `ℚ[α, β]` is an integer
polynomial in `ℤ[α, β]`. -/
theorem mem_range_algebraMap_of_mem_D0_of_mem_QPoly (L : ℕ) {x : RateField L}
    (hxD : x ∈ D0Subring L) (hxQ : ∃ Q : QPoly L, x = qPolyToRateField L Q) :
    ∃ P : RatePoly L, x = algebraMap (RatePoly L) (RateField L) P := by
  obtain ⟨A, H, hH, hxAH⟩ := hxD
  obtain ⟨Q, rfl⟩ := hxQ
  obtain ⟨n, B, hn_pos, hB⟩ := exists_pos_nat_mul_eq_map_int Q
  have hCn_map : qPolyToRateField L (MvPolynomial.C (n : ℚ)) =
      algebraMap (RatePoly L) (RateField L) (MvPolynomial.C (n : ℤ)) := by
    have h1 : (MvPolynomial.C (n : ℚ) : QPoly L) =
        MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.C (n : ℤ)) := by
      simp
    rw [h1, qPolyToRateField_map_int]
  have hB_field : algebraMap (RatePoly L) (RateField L) (MvPolynomial.C (n : ℤ)) *
      qPolyToRateField L Q = algebraMap (RatePoly L) (RateField L) B := by
    rw [← hCn_map, ← map_mul, hB, qPolyToRateField_map_int]
  have hH_ne : algebraMap (RatePoly L) (RateField L) H ≠ 0 := fun h =>
    hH.ne_zero ((IsFractionRing.injective (RatePoly L) (RateField L)) (by simpa using h))
  have hcross_field :
      algebraMap (RatePoly L) (RateField L) (MvPolynomial.C (n : ℤ) * A) =
        algebraMap (RatePoly L) (RateField L) (H * B) := by
    rw [map_mul, map_mul, ← hB_field, hxAH]
    field_simp [hH_ne]
  have hcross : MvPolynomial.C (n : ℤ) * A = H * B :=
    IsFractionRing.injective (RatePoly L) (RateField L) hcross_field
  obtain ⟨P, hP⟩ := dvd_of_primitive_mul_eq_C_nat_mul hH n hn_pos A B hcross
  refine ⟨P, ?_⟩
  have hn_ne : algebraMap (RatePoly L) (RateField L) (MvPolynomial.C (n : ℤ)) ≠ 0 := by
    intro h0
    have h1 : (MvPolynomial.C (n : ℤ) : RatePoly L) = 0 :=
      IsFractionRing.injective (RatePoly L) (RateField L) (by simpa using h0)
    have h2 := congrArg (fun p => p.coeff 0) h1
    simp only [MvPolynomial.coeff_C, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      Nat.cast_eq_zero] at h2
    omega
  apply mul_left_cancel₀ hn_ne
  rw [hB_field, hP, map_mul]

/-- Every scaled stationary probability `Z_L * v_L(η)` is an integer polynomial in `RatePoly L`. -/
theorem partitionPoly_mul_stationaryDist_mem_RatePoly (L : ℕ) (η : Config L) :
    ∃ P : RatePoly L,
      algebraMap (RatePoly L) (RateField L) (partitionPoly L) * stationaryDist L η =
        algebraMap (RatePoly L) (RateField L) P := by
  refine mem_range_algebraMap_of_mem_D0_of_mem_QPoly L ?_
    (partitionPoly_mul_stationaryDist_mem_QPoly L η)
  exact (D0Subring L).mul_mem (algebraMap_mem_D0Subring L (partitionPoly L))
    (stationaryDist_mem_D0Subring L η)

/-- Exact integer polynomial stationary weights `w_L(η) = Z_L * v_L(η) ∈ ℤ[α, β]`. -/
def stationaryWeightsInt (L : ℕ) (η : Config L) : RatePoly L :=
  Classical.choose (partitionPoly_mul_stationaryDist_mem_RatePoly L η)

/-- Defining identity `w_L(η) = Z_L * v_L(η)` inside `RateField L`. -/
theorem algebraMap_stationaryWeightsInt (L : ℕ) (η : Config L) :
    algebraMap (RatePoly L) (RateField L) (stationaryWeightsInt L η) =
      algebraMap (RatePoly L) (RateField L) (partitionPoly L) * stationaryDist L η :=
  (Classical.choose_spec (partitionPoly_mul_stationaryDist_mem_RatePoly L η)).symm

/-- Integer scaled spin moments `Z_L * W(S) ∈ ℤ[α, β]`. -/
def scaledSpinMomentInt (L : ℕ) (S : Finset (Fin L)) : RatePoly L :=
  spinMoment (stationaryWeightsInt L) S

theorem algebraMap_scaledSpinMomentInt (L : ℕ) (S : Finset (Fin L)) :
    algebraMap (RatePoly L) (RateField L) (scaledSpinMomentInt L S) =
      algebraMap (RatePoly L) (RateField L) (partitionPoly L) * stationarySpinMoment L S := by
  have hspin : ∀ τ : Config L,
      algebraMap (RatePoly L) (RateField L) (spinProd S τ) = spinProd S τ := by
    intro τ
    unfold spinProd
    rw [map_prod]
    refine Finset.prod_congr rfl ?_
    intro i _
    cases τ i <;> simp [spinSign]
  rw [scaledSpinMomentInt, spinMoment, map_sum, ← spinMoment_stationaryDist, spinMoment,
    Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro τ _
  rw [map_mul, hspin τ, algebraMap_stationaryWeightsInt]
  ring

/-- Exact `2^L`-divisibility of the Hadamard sums of integer scaled spin moments `Z_L * W(S)`. -/
theorem two_pow_mul_stationaryWeightsInt (L : ℕ) (η : Config L) :
    (2 : RatePoly L) ^ L * stationaryWeightsInt L η =
      ∑ S : Finset (Fin L), spinProd S η * scaledSpinMomentInt L S :=
  (hadamard_inversion (stationaryWeightsInt L) η).symm

theorem two_pow_dvd_hadamard_scaledSpinMomentInt (L : ℕ) (η : Config L) :
    (2 : RatePoly L) ^ L ∣ ∑ S : Finset (Fin L), spinProd S η * scaledSpinMomentInt L S :=
  ⟨stationaryWeightsInt L η, (two_pow_mul_stationaryWeightsInt L η).symm⟩

end

end AyyerGlauber
