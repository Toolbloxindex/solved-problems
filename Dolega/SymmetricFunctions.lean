module

public import Dolega.SpechtFrobenius
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

/-!
# Bigraded Frobenius Series, Plethysm, and Integral-Form Macdonald Cumulants

This module develops the formal power series, polynomial, and rational-function machinery needed
to pass from bigraded `S_n`-representations to Dołęga's multivariate `(q, t)`-Kostka polynomials:

1. Bidegree exponents `biExp i j : Fin 2 →₀ ℕ`, the polynomial rings `PolyQT := MvPolynomial (Fin 2) ℂ`
   and `PolyQTNat := MvPolynomial (Fin 2) ℕ`, and the rational function field
   `QT := FractionRing PolyQT` (`ℂ(q, t)`).
2. Canonical ring equivalence `MvPolynomial (Fin 2) (SymmFunc ℂ) ≃+* SymmFunc PolyQT` and
   injective embedding `toSymmFuncQT : MvPolynomial (Fin 2) (SymmFunc ℂ) →+* SymmFunc QT`.
3. `BigradedRep n` (`ℕ × ℕ`-bigraded `S_n`-representations over `ℂ` with finite-dimensional
   bidegree pieces), bigraded Frobenius series `frobSeries` in `MvPowerSeries (Fin 2) (SymmFunc ℂ)`,
   finite-dimensional polynomial `frobPoly`, nonnegative integer Schur-multiplicity polynomials
   `schurMultPoly : PartOf n → PolyQTNat`, and exact-complex Euler characteristic vanishing.
4. Formal power series identity `(1 - q)^d * geomQ ^ d = 1` matching the `q`-graded Hilbert series
   of `MvPolynomial (Fin d) ℂ`.
5. The field involution `tInvQT : QT ≃+* QT` (`q ↦ q, t ↦ t⁻¹`), the plethystic automorphism
   `plethysmOneSubT : SymmFunc QT ≃ₐ[QT] SymmFunc QT` (`p_k ↦ (1 - t^k) p_k`), the plethystic
   Schur basis `schurPlethysmBasis n` of `SymmFuncDeg QT n`, the integral-form transform
   `toIntegralForm α H = t^{n(α)} H[X(1 - t); q, t⁻¹]`, and the algebraic bridge
   `integralForm_cumulant_positivity` from Theorem 1 to Corollary 2 (Dołęga Conjecture 1.6).
-/

open scoped BigOperators
open scoped Classical

namespace Dolega

/-! ## Section 1: Bidegree Exponents and `(q, t)` Coefficient Rings -/

/-- Bidegree exponent `(i, j)` in variables `q` (index `0`) and `t` (index `1`). -/
noncomputable def biExp (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

@[simp] lemma biExp_apply_zero (i j : ℕ) : biExp i j 0 = i := by
  simp [biExp]

@[simp] lemma biExp_apply_one (i j : ℕ) : biExp i j 1 = j := by
  simp [biExp]

lemma biExp_eta (e : Fin 2 →₀ ℕ) : biExp (e 0) (e 1) = e := by
  ext k
  fin_cases k <;> simp [biExp]

lemma biExp_injective {i₁ j₁ i₂ j₂ : ℕ} (h : biExp i₁ j₁ = biExp i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨(biExp_apply_zero i₁ j₁).symm.trans ((congrArg (fun f : Fin 2 →₀ ℕ => f 0) h).trans (biExp_apply_zero i₂ j₂)),
   (biExp_apply_one i₁ j₁).symm.trans ((congrArg (fun f : Fin 2 →₀ ℕ => f 1) h).trans (biExp_apply_one i₂ j₂))⟩

lemma biExp_add (i₁ j₁ i₂ j₂ : ℕ) :
    biExp (i₁ + i₂) (j₁ + j₂) = biExp i₁ j₁ + biExp i₂ j₂ := by
  ext k
  fin_cases k <;> simp [biExp]

@[simp] lemma biExp_zero : biExp 0 0 = 0 := by
  simp [biExp]

/-- Complex polynomials `ℂ[q, t]`, where `q = X 0` and `t = X 1`. -/
abbrev PolyQT := MvPolynomial (Fin 2) ℂ

/-- Polynomials with nonnegative integer coefficients `ℤ_{≥ 0}[q, t]`. -/
abbrev PolyQTNat := MvPolynomial (Fin 2) ℕ

/-- The rational function field `ℂ(q, t)`. -/
abbrev QT := FractionRing PolyQT

/-- The grading variable `q` in `ℂ[q, t]`. -/
noncomputable def qPoly : PolyQT := MvPolynomial.X 0

/-- The grading variable `t` in `ℂ[q, t]`. -/
noncomputable def tPoly : PolyQT := MvPolynomial.X 1

/-- The grading variable `q` in `ℂ(q, t)`. -/
noncomputable def qQT : QT := algebraMap PolyQT QT qPoly

/-- The grading variable `t` in `ℂ(q, t)`. -/
noncomputable def tQT : QT := algebraMap PolyQT QT tPoly

/-- Canonical ring embedding `ℂ →+* QT`. -/
noncomputable def complexToQT : ℂ →+* QT :=
  (algebraMap PolyQT QT).comp MvPolynomial.C

/-- Canonical ring embedding `ℤ_{≥ 0}[q, t] →+* ℂ(q, t)`. -/
noncomputable def polyQTNatToQT : PolyQTNat →+* QT :=
  (algebraMap PolyQT QT).comp (MvPolynomial.map (Nat.castRingHom ℂ))

lemma algebraMap_polyQT_QT_injective : Function.Injective (algebraMap PolyQT QT) :=
  IsFractionRing.injective PolyQT QT

lemma polyQTNatToQT_injective : Function.Injective polyQTNatToQT := by
  intro p q h
  have h1 : MvPolynomial.map (Nat.castRingHom ℂ) p = MvPolynomial.map (Nat.castRingHom ℂ) q :=
    algebraMap_polyQT_QT_injective h
  ext e
  have h2 := congrArg (·.coeff e) h1
  simp only [MvPolynomial.coeff_map, eq_natCast, Nat.cast_inj] at h2
  exact h2

lemma complexToQT_injective : Function.Injective complexToQT :=
  algebraMap_polyQT_QT_injective.comp (MvPolynomial.C_injective (Fin 2) ℂ)

lemma qPoly_ne_zero : qPoly ≠ 0 := by
  intro h
  have h0 := congrArg (MvPolynomial.eval ![1, 0]) h
  simp [qPoly] at h0

lemma tPoly_ne_zero : tPoly ≠ 0 :=
  MvPolynomial.X_ne_zero (1 : Fin 2)

lemma qPoly_sub_one_ne_zero : qPoly - 1 ≠ 0 := by
  intro h
  have h0 := congrArg (MvPolynomial.eval ![0, 0]) h
  simp [qPoly] at h0

lemma one_sub_tPoly_pow_ne_zero (k : ℕ+) : (1 : PolyQT) - tPoly ^ (k : ℕ) ≠ 0 := by
  intro h
  have h0 := congrArg (MvPolynomial.eval ![0, 0]) h
  have hk : (k : ℕ) ≠ 0 := k.pos.ne'
  simp [tPoly, zero_pow hk] at h0

lemma qQT_ne_zero : qQT ≠ 0 := by
  intro h
  apply qPoly_ne_zero
  apply algebraMap_polyQT_QT_injective
  simpa [qQT] using h

lemma tQT_ne_zero : tQT ≠ 0 :=
  fun h => tPoly_ne_zero (algebraMap_polyQT_QT_injective (h.trans (map_zero (algebraMap PolyQT QT)).symm))

lemma qQT_sub_one_ne_zero : qQT - 1 ≠ 0 := by
  intro h
  apply qPoly_sub_one_ne_zero
  apply algebraMap_polyQT_QT_injective
  simpa [qQT, map_sub, map_one] using h

lemma one_sub_tQT_pow_ne_zero (k : ℕ+) : (1 : QT) - tQT ^ (k : ℕ) ≠ 0 := by
  intro h
  apply one_sub_tPoly_pow_ne_zero k
  apply algebraMap_polyQT_QT_injective
  simpa [tQT, map_sub, map_one, map_pow] using h

/-- Predicate asserting that a rational function `x ∈ ℂ(q, t)` lies in `ℤ_{≥ 0}[q, t]`. -/
def IsNonnegIntPoly (x : QT) : Prop :=
  ∃ P : PolyQTNat, polyQTNatToQT P = x

/-! ## Section 2: Relating `MvPolynomial (Fin 2) (SymmFunc ℂ)` and `SymmFunc QT` -/

/-- Forward ring homomorphism `MvPolynomial (Fin 2) (SymmFunc ℂ) →+* SymmFunc PolyQT`. -/
noncomputable def polyQTToSymmFuncHom :
    MvPolynomial (Fin 2) (SymmFunc ℂ) →+* SymmFunc PolyQT :=
  MvPolynomial.eval₂Hom (MvPolynomial.map MvPolynomial.C)
    (fun i : Fin 2 => MvPolynomial.C (MvPolynomial.X i))

/-- Inverse ring homomorphism `SymmFunc PolyQT →+* MvPolynomial (Fin 2) (SymmFunc ℂ)`. -/
noncomputable def symmFuncToPolyQTHom :
    SymmFunc PolyQT →+* MvPolynomial (Fin 2) (SymmFunc ℂ) :=
  MvPolynomial.eval₂Hom (MvPolynomial.map MvPolynomial.C)
    (fun k : ℕ+ => MvPolynomial.C (pGen k))

/-- Canonical ring isomorphism `MvPolynomial (Fin 2) (SymmFunc ℂ) ≃+* SymmFunc PolyQT`. -/
noncomputable def polyQTToSymmFuncEquiv :
    MvPolynomial (Fin 2) (SymmFunc ℂ) ≃+* SymmFunc PolyQT where
  toFun := polyQTToSymmFuncHom
  invFun := symmFuncToPolyQTHom
  map_mul' := map_mul polyQTToSymmFuncHom
  map_add' := map_add polyQTToSymmFuncHom
  left_inv x := by
    induction x using MvPolynomial.induction_on with
    | C f =>
      simp only [polyQTToSymmFuncHom, symmFuncToPolyQTHom, MvPolynomial.eval₂Hom_C]
      induction f using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a k ha =>
        simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
        rw [ha]; rfl
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a i ha =>
      simp only [map_mul, polyQTToSymmFuncHom, symmFuncToPolyQTHom,
        MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, MvPolynomial.map_X] at ha ⊢
      rw [ha]
  right_inv y := by
    induction y using MvPolynomial.induction_on with
    | C p =>
      simp only [polyQTToSymmFuncHom, symmFuncToPolyQTHom, MvPolynomial.eval₂Hom_C]
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a i ha =>
        simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', ha]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a k ha =>
      simp only [map_mul, polyQTToSymmFuncHom, symmFuncToPolyQTHom,
        MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, pGen, MvPolynomial.map_X] at ha ⊢
      rw [ha]

/-- Canonical injective ring homomorphism `MvPolynomial (Fin 2) (SymmFunc ℂ) →+* SymmFunc QT`. -/
noncomputable def toSymmFuncQT :
    MvPolynomial (Fin 2) (SymmFunc ℂ) →+* SymmFunc QT :=
  (MvPolynomial.map (algebraMap PolyQT QT)).comp polyQTToSymmFuncHom

lemma toSymmFuncQT_injective : Function.Injective toSymmFuncQT := by
  intro x y h
  apply polyQTToSymmFuncEquiv.injective
  refine MvPolynomial.ext _ _ fun e => ?_
  have he := congrArg (·.coeff e) h
  simp only [toSymmFuncQT, RingHom.comp_apply, MvPolynomial.coeff_map] at he
  exact algebraMap_polyQT_QT_injective he

@[simp] lemma toSymmFuncQT_C (f : SymmFunc ℂ) :
    toSymmFuncQT (MvPolynomial.C f) = MvPolynomial.map complexToQT f := by
  change MvPolynomial.map (algebraMap PolyQT QT) (polyQTToSymmFuncHom (MvPolynomial.C f)) = _
  rw [polyQTToSymmFuncHom, MvPolynomial.eval₂Hom_C, MvPolynomial.map_map]
  rfl

@[simp] lemma toSymmFuncQT_X_zero :
    toSymmFuncQT (MvPolynomial.X 0) = MvPolynomial.C qQT := by
  change MvPolynomial.map (algebraMap PolyQT QT) (polyQTToSymmFuncHom (MvPolynomial.X 0)) = _
  simp [polyQTToSymmFuncHom, qQT, qPoly]

@[simp] lemma toSymmFuncQT_X_one :
    toSymmFuncQT (MvPolynomial.X 1) = MvPolynomial.C tQT := by
  change MvPolynomial.map (algebraMap PolyQT QT) (polyQTToSymmFuncHom (MvPolynomial.X 1)) = _
  simp [polyQTToSymmFuncHom, tQT, tPoly]

lemma toSymmFuncQT_monomial (i j : ℕ) (f : SymmFunc ℂ) :
    toSymmFuncQT (MvPolynomial.monomial (biExp i j) f) =
      MvPolynomial.C (qQT ^ i * tQT ^ j) * MvPolynomial.map complexToQT f := by
  have hmon : MvPolynomial.monomial (biExp i j) f =
      MvPolynomial.C f * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j := by
    rw [MvPolynomial.monomial_eq, biExp, Finsupp.prod_add_index']
    · simp [Finsupp.prod_single_index, mul_assoc]
    · intro _; simp
    · intro _ _ _; rw [pow_add]
  rw [hmon, map_mul, map_mul, map_pow, map_pow, toSymmFuncQT_C,
    toSymmFuncQT_X_zero, toSymmFuncQT_X_one, ← map_pow, ← map_pow, mul_assoc, ← map_mul, mul_comm]

lemma toSymmFuncQT_map_polyQTNat (P : PolyQTNat) :
    toSymmFuncQT (MvPolynomial.map (algebraMap ℕ (SymmFunc ℂ)) P) =
      MvPolynomial.C (polyQTNatToQT P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [polyQTNatToQT, eq_natCast, map_natCast]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a i ha =>
    fin_cases i
    · simp [map_mul, ha, polyQTNatToQT, qQT, qPoly]
    · simp [map_mul, ha, polyQTNatToQT, tQT, tPoly]

/-! ## Section 3: Bigraded `S_n`-Representations and Frobenius Series -/

/-- A `ℕ × ℕ`-bigraded `S_n`-representation over `ℂ` whose `(i, j)`-bidegree piece is
finite-dimensional over `ℂ`. -/
structure BigradedRep (n : ℕ) where
  space : ℕ → ℕ → Type*
  [addCommGroup : ∀ i j, AddCommGroup (space i j)]
  [module : ∀ i j, Module ℂ (space i j)]
  [finite : ∀ i j, Module.Finite ℂ (space i j)]
  rep : ∀ i j, Representation ℂ (Equiv.Perm (Fin n)) (space i j)

attribute [instance] BigradedRep.addCommGroup BigradedRep.module BigradedRep.finite

/-- The zero bigraded `S_n`-representation. -/
def BigradedRep.zero (n : ℕ) : BigradedRep.{0} n where
  space _ _ := PUnit
  rep _ _ := 1

/-- Bigraded Frobenius series `Frob_{q,t}(M) ∈ MvPowerSeries (Fin 2) (SymmFunc ℂ)`. -/
noncomputable def BigradedRep.frobSeries {n : ℕ} (M : BigradedRep n) :
    MvPowerSeries (Fin 2) (SymmFunc ℂ) :=
  fun e => frobRep (M.rep (e 0) (e 1))

@[simp] lemma BigradedRep.coeff_frobSeries {n : ℕ} (M : BigradedRep n) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e M.frobSeries = frobRep (M.rep (e 0) (e 1)) :=
  rfl

/-- `M` vanishes outside `q`-degree `≤ Q` and `t`-degree `≤ T`. -/
def BigradedRep.HasBounds {n : ℕ} (M : BigradedRep n) (Q T : ℕ) : Prop :=
  ∀ i j, Q < i ∨ T < j → Subsingleton (M.space i j)

/-- `M` is finite-dimensional overall (only finitely many nonzero bidegrees). -/
def BigradedRep.IsFiniteDim {n : ℕ} (M : BigradedRep n) : Prop :=
  ∃ Q T, M.HasBounds Q T

/-- `M` is concentrated in `t`-degrees `0 ≤ deg_t ≤ T`. -/
def BigradedRep.HasTDegreeBound {n : ℕ} (M : BigradedRep n) (T : ℕ) : Prop :=
  ∀ i j, T < j → Subsingleton (M.space i j)

lemma BigradedRep.zero_isFiniteDim (n : ℕ) : (BigradedRep.zero n).IsFiniteDim :=
  ⟨0, 0, fun _ _ _ => (inferInstance : Subsingleton PUnit)⟩

lemma BigradedRep.zero_hasTDegreeBound (n T : ℕ) : (BigradedRep.zero n).HasTDegreeBound T :=
  fun _ _ _ => (inferInstance : Subsingleton PUnit)

lemma BigradedRep.zero_frobSeries (n : ℕ) : (BigradedRep.zero n).frobSeries = 0 := by
  refine MvPowerSeries.ext fun e => ?_
  have : Subsingleton ((BigradedRep.zero n).space (e 0) (e 1)) :=
    (inferInstance : Subsingleton PUnit)
  exact frobRep_subsingleton ((BigradedRep.zero n).rep (e 0) (e 1))

lemma BigradedRep.frobSeries_eq_of_iso {n : ℕ} (M N : BigradedRep n)
    (h : ∀ i j, Nonempty (Representation.Equiv (M.rep i j) (N.rep i j))) :
    M.frobSeries = N.frobSeries := by
  refine MvPowerSeries.ext fun e => ?_
  obtain ⟨iso⟩ := h (e 0) (e 1)
  exact frobRep_iso iso

/-- The bigraded Frobenius polynomial of a finite-dimensional bigraded `S_n`-representation. -/
noncomputable def BigradedRep.frobPoly {n : ℕ} (M : BigradedRep n) (hfin : M.IsFiniteDim) :
    MvPolynomial (Fin 2) (SymmFunc ℂ) :=
  let Q := Classical.choose hfin
  let T := Classical.choose (Classical.choose_spec hfin)
  ∑ i ∈ Finset.range (Q + 1), ∑ j ∈ Finset.range (T + 1),
    MvPolynomial.monomial (biExp i j) (frobRep (M.rep i j))

lemma BigradedRep.coeff_frobPoly {n : ℕ} (M : BigradedRep n) (hfin : M.IsFiniteDim)
    (e : Fin 2 →₀ ℕ) :
    (M.frobPoly hfin).coeff e = frobRep (M.rep (e 0) (e 1)) := by
  unfold BigradedRep.frobPoly
  set Q := Classical.choose hfin
  set T := Classical.choose (Classical.choose_spec hfin)
  have hQT : M.HasBounds Q T := Classical.choose_spec (Classical.choose_spec hfin)
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hle : e 0 ≤ Q ∧ e 1 ≤ T
  · rw [Finset.sum_eq_single (e 0)]
    · rw [Finset.sum_eq_single (e 1)]
      · rw [biExp_eta]; simp
      · intro j _ hne
        rw [ite_eq_right]
        intro heq
        exact hne (biExp_injective (heq.trans (biExp_eta e).symm)).2
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle.2)) hnot
    · intro i _ hne
      apply Finset.sum_eq_zero
      intro j _
      rw [ite_eq_right]
      intro heq
      exact hne (biExp_injective (heq.trans (biExp_eta e).symm)).1
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle.1)) hnot
  · have hgt : Q < e 0 ∨ T < e 1 := by omega
    have : Subsingleton (M.space (e 0) (e 1)) := hQT (e 0) (e 1) hgt
    rw [frobRep_subsingleton]
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [ite_eq_right]
    intro heq
    have ⟨hi0, hj0⟩ := biExp_injective (heq.trans (biExp_eta e).symm)
    rw [Finset.mem_range] at hi hj
    omega

lemma BigradedRep.frobPoly_coe {n : ℕ} (M : BigradedRep n) (hfin : M.IsFiniteDim) :
    (M.frobPoly hfin : MvPowerSeries (Fin 2) (SymmFunc ℂ)) = M.frobSeries := by
  ext e
  rw [MvPolynomial.coeff_coe, M.coeff_frobPoly hfin e, M.coeff_frobSeries e]

/-- The bigraded Frobenius characteristic viewed in `SymmFunc QT`. -/
noncomputable def BigradedRep.frobQT {n : ℕ} (M : BigradedRep n) (hfin : M.IsFiniteDim) :
    SymmFunc QT :=
  toSymmFuncQT (M.frobPoly hfin)

lemma BigradedRep.zero_frobPoly (n : ℕ) :
    (BigradedRep.zero n).frobPoly (BigradedRep.zero_isFiniteDim n) = 0 := by
  apply MvPolynomial.coe_injective (Fin 2) (SymmFunc ℂ)
  rw [BigradedRep.frobPoly_coe, BigradedRep.zero_frobSeries, MvPolynomial.coe_zero]

lemma BigradedRep.zero_frobQT (n : ℕ) :
    (BigradedRep.zero n).frobQT (BigradedRep.zero_isFiniteDim n) = 0 := by
  simp [BigradedRep.frobQT, BigradedRep.zero_frobPoly]

/-- The canonical natural-number multiplicity of `SpechtModule ν` in a finite-dimensional
`S_n`-representation `ρ`. -/
noncomputable def spechtMult {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) (ν : PartOf n) : ℕ :=
  Module.finrank ℂ (Representation.IntertwiningMap (spechtRep ν) ρ)

lemma frobRep_eq_sum_spechtMult {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) :
    frobRep ρ = ∑ ν : PartOf n, (spechtMult ρ ν : ℂ) • schur ν :=
  frobRep_eq_sum_schur ρ

lemma spechtMult_eq_zero_of_subsingleton {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] [Subsingleton V] (ρ : Representation ℂ (Equiv.Perm (Fin n)) V)
    (ν : PartOf n) :
    spechtMult ρ ν = 0 := by
  have hsum : ∑ μ : PartOf n, (spechtMult ρ μ : ℂ) • schur μ = 0 := by
    rw [← frobRep_eq_sum_spechtMult, frobRep_subsingleton]
  have hzero : (spechtMult ρ ν : ℂ) = 0 :=
    Fintype.linearIndependent_iff.mp (schur_linearIndependent n)
      (fun μ => (spechtMult ρ μ : ℂ)) hsum ν
  exact Nat.cast_eq_zero.mp hzero

/-- The Schur multiplicity polynomial `P_ν(q, t) ∈ ℤ_{≥ 0}[q, t]` of a finite-dimensional
bigraded `S_n`-representation `M`. -/
noncomputable def BigradedRep.schurMultPoly {n : ℕ} (M : BigradedRep n) (hfin : M.IsFiniteDim)
    (ν : PartOf n) : PolyQTNat :=
  let Q := Classical.choose hfin
  let T := Classical.choose (Classical.choose_spec hfin)
  ∑ i ∈ Finset.range (Q + 1), ∑ j ∈ Finset.range (T + 1),
    MvPolynomial.monomial (biExp i j) (spechtMult (M.rep i j) ν)

lemma BigradedRep.coeff_schurMultPoly {n : ℕ} (M : BigradedRep n) (hfin : M.IsFiniteDim)
    (ν : PartOf n) (e : Fin 2 →₀ ℕ) :
    (M.schurMultPoly hfin ν).coeff e = spechtMult (M.rep (e 0) (e 1)) ν := by
  unfold BigradedRep.schurMultPoly
  set Q := Classical.choose hfin
  set T := Classical.choose (Classical.choose_spec hfin)
  have hQT : M.HasBounds Q T := Classical.choose_spec (Classical.choose_spec hfin)
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hle : e 0 ≤ Q ∧ e 1 ≤ T
  · rw [Finset.sum_eq_single (e 0)]
    · rw [Finset.sum_eq_single (e 1)]
      · rw [biExp_eta]; simp
      · intro j _ hne
        rw [ite_eq_right]
        intro heq
        exact hne (biExp_injective (heq.trans (biExp_eta e).symm)).2
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle.2)) hnot
    · intro i _ hne
      apply Finset.sum_eq_zero
      intro j _
      rw [ite_eq_right]
      intro heq
      exact hne (biExp_injective (heq.trans (biExp_eta e).symm)).1
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle.1)) hnot
  · have hgt : Q < e 0 ∨ T < e 1 := by omega
    have : Subsingleton (M.space (e 0) (e 1)) := hQT (e 0) (e 1) hgt
    rw [spechtMult_eq_zero_of_subsingleton]
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [ite_eq_right]
    intro heq
    have ⟨hi0, hj0⟩ := biExp_injective (heq.trans (biExp_eta e).symm)
    rw [Finset.mem_range] at hi hj
    omega

lemma BigradedRep.schurMultPoly_coeff_eq_zero_of_tBound {n : ℕ} (M : BigradedRep n)
    (hfin : M.IsFiniteDim) {T : ℕ} (hT : M.HasTDegreeBound T) (ν : PartOf n)
    {e : Fin 2 →₀ ℕ} (he : T < e 1) :
    (M.schurMultPoly hfin ν).coeff e = 0 := by
  rw [M.coeff_schurMultPoly hfin ν e]
  have : Subsingleton (M.space (e 0) (e 1)) := hT (e 0) (e 1) he
  exact spechtMult_eq_zero_of_subsingleton (M.rep (e 0) (e 1)) ν

/-- Schur function `s_ν` embedded in `SymmFunc QT`. -/
noncomputable def schurQT {n : ℕ} (ν : PartOf n) : SymmFunc QT :=
  MvPolynomial.map complexToQT (schur ν)

lemma BigradedRep.frobPoly_eq_sum_schur {n : ℕ} (M : BigradedRep n) (hfin : M.IsFiniteDim) :
    M.frobPoly hfin =
      ∑ ν : PartOf n,
        MvPolynomial.map (algebraMap ℕ (SymmFunc ℂ)) (M.schurMultPoly hfin ν) *
          MvPolynomial.C (schur ν) := by
  refine MvPolynomial.ext _ _ fun e => ?_
  rw [M.coeff_frobPoly hfin e, frobRep_eq_sum_spechtMult, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl ?_
  intro ν _
  rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, M.coeff_schurMultPoly hfin ν e]
  simp [Algebra.smul_def, mul_comm]

lemma BigradedRep.frobQT_eq_sum_schur {n : ℕ} (M : BigradedRep n) (hfin : M.IsFiniteDim) :
    M.frobQT hfin =
      ∑ ν : PartOf n,
        MvPolynomial.C (polyQTNatToQT (M.schurMultPoly hfin ν)) * schurQT ν := by
  rw [BigradedRep.frobQT, M.frobPoly_eq_sum_schur hfin, map_sum]
  refine Finset.sum_congr rfl ?_
  intro ν _
  rw [map_mul, toSymmFuncQT_map_polyQTNat, toSymmFuncQT_C, schurQT]

/-- Exact complex Euler characteristic for bigraded `S_n`-representations: if a finite complex
of `BigradedRep n` is exact in every bidegree `(i, j)`, its alternating sum of Frobenius series
vanishes. -/
theorem BigradedRep.frobSeries_exact_complex {n L : ℕ} (hL : 0 < L)
    (C : Fin (L + 1) → BigradedRep n)
    (d : ∀ (i j : ℕ) (k : Fin L), (C k.castSucc).space i j →ₗ[ℂ] (C k.succ).space i j)
    (h_inter : ∀ i j k (g : Equiv.Perm (Fin n)) (v : (C k.castSucc).space i j),
      d i j k ((C k.castSucc).rep i j g v) = (C k.succ).rep i j g (d i j k v))
    (h_inj : ∀ i j, Function.Injective (d i j ⟨0, hL⟩))
    (h_exact : ∀ i j (k : Fin L) (hk : k.1 + 1 < L),
      LinearMap.ker (d i j ⟨k.1 + 1, hk⟩) = LinearMap.range (d i j k))
    (h_surj : ∀ i j, Function.Surjective (d i j ⟨L - 1, by omega⟩)) :
    ∑ k : Fin (L + 1), ((-1 : ℤ) ^ (k : ℕ) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) *
      (C k).frobSeries = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  refine MvPowerSeries.ext fun e => ?_
  rw [MvPowerSeries.coeff_zero, map_sum]
  have h1 : ∀ k : Fin (m + 2),
      MvPowerSeries.coeff e
        (((-1 : ℤ) ^ (k : ℕ) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) * (C k).frobSeries) =
      (-1 : ℂ) ^ (k : ℕ) • frobRep ((C k).rep (e 0) (e 1)) := by
    intro k
    have hC : ((-1 : ℤ) ^ (k : ℕ) : MvPowerSeries (Fin 2) (SymmFunc ℂ)) =
        MvPowerSeries.C (((-1 : ℂ) ^ (k : ℕ) : ℂ) • (1 : SymmFunc ℂ)) := by
      simp [map_pow, Algebra.smul_def]
    rw [hC, MvPowerSeries.coeff_C_mul, BigradedRep.coeff_frobSeries]
    simp [Algebra.smul_def]
  simp_rw [h1]
  exact frobRep_exact_complex (m := m + 1)
    (fun k => (C k).space (e 0) (e 1))
    (fun k => (C k).rep (e 0) (e 1))
    (fun k => d (e 0) (e 1) k)
    (fun k g v => h_inter (e 0) (e 1) k g v)
    (fun _ => h_inj (e 0) (e 1))
    (fun _ => h_surj (e 0) (e 1))
    (fun h => by omega)
    (fun k hk => (h_exact (e 0) (e 1) ⟨k, by omega⟩ hk).symm)

/-! ## Section 4: Hilbert Series of `MvPolynomial (Fin d) ℂ` -/

/-- The geometric series `1 + q + q^2 + ...` in `MvPowerSeries (Fin 2) ℂ`. -/
noncomputable def geomQ : MvPowerSeries (Fin 2) ℂ :=
  fun e => if e 1 = 0 then 1 else 0

lemma one_sub_X0_mul_geomQ :
    ((1 : MvPowerSeries (Fin 2) ℂ) - MvPowerSeries.X 0) * geomQ = 1 := by
  ext e
  rw [sub_mul, one_mul, map_sub, MvPowerSeries.coeff_one]
  have hX : MvPowerSeries.coeff e (MvPowerSeries.X 0 * geomQ) =
      if 0 < e 0 ∧ e 1 = 0 then 1 else 0 := by
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
    by_cases h0 : Finsupp.single (0 : Fin 2) 1 ≤ e
    · have h0' : 0 < e 0 := by
        have := h0 0
        simp at this
        omega
      rw [ite_eq_left h0, one_mul]
      have h1 : (e - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = e 1 := by simp
      change (if (e - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = 0 then (1 : ℂ) else 0) = _
      rw [h1]
      by_cases he1 : e 1 = 0
      · simp [h0', he1]
      · simp [he1]
    · rw [ite_eq_right h0]
      have h0' : e 0 = 0 := by
        by_contra hne
        apply h0
        intro k
        fin_cases k
        · simp; omega
        · simp
      simp [h0']
  rw [hX]
  change (if e 1 = 0 then (1 : ℂ) else 0) - (if 0 < e 0 ∧ e 1 = 0 then 1 else 0) =
    if e = 0 then 1 else 0
  by_cases he1 : e 1 = 0
  · by_cases he0 : e 0 = 0
    · have he : e = 0 := by
        ext k; fin_cases k <;> simp [he0, he1]
      simp [he]
    · have hne : e ≠ 0 := fun h => he0 (by simp [h])
      have hpos : 0 < e 0 := Nat.pos_of_ne_zero he0
      simp [hne, hpos, he1]
  · have hne : e ≠ 0 := fun h => he1 (by simp [h])
    simp [hne, he1]

/-- `(1 - q)^d * geomQ ^ d = 1` in `MvPowerSeries (Fin 2) ℂ` for every `d : ℕ`. -/
theorem one_sub_X0_pow_mul_geomQ_pow (d : ℕ) :
    ((1 : MvPowerSeries (Fin 2) ℂ) - MvPowerSeries.X 0) ^ d * geomQ ^ d = 1 := by
  rw [← mul_pow, one_sub_X0_mul_geomQ, one_pow]

/-- Explicit `Fintype` instance on weak compositions of `k` into `d` parts. -/
noncomputable instance instFintypeTupleSum (d k : ℕ) :
    Fintype {α : Fin d → ℕ // ∑ j, α j = k} :=
  Fintype.ofEquiv {α : Fin d → Fin (k + 1) // ∑ j, (α j).1 = k}
    { toFun := fun ⟨α, hα⟩ => ⟨fun j => (α j).1, hα⟩
      invFun := fun ⟨α, hα⟩ => ⟨fun j => ⟨α j, Nat.lt_succ_of_le (by
        have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega)⟩, hα⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- The `e`-th coefficient of `geomQ ^ d` vanishes whenever `e 1 ≠ 0` and equals the number of
monomials of total degree `e 0` in `d` variables when `e 1 = 0`. -/
lemma coeff_geomQ_pow (d : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (geomQ ^ d) =
      if e 1 = 0 then (Fintype.card {α : Fin d → ℕ // ∑ k, α k = e 0} : ℂ) else 0 := by
  induction d generalizing e with
  | zero =>
    simp only [pow_zero, MvPowerSeries.coeff_one]
    by_cases he1 : e 1 = 0
    · rw [ite_eq_left he1]
      by_cases he0 : e 0 = 0
      · have he : e = 0 := by ext k; fin_cases k <;> simp [he0, he1]
        rw [ite_eq_left he]
        have hcard : Fintype.card {α : Fin 0 → ℕ // ∑ k, α k = e 0} = 1 := by
          rw [Fintype.card_eq_one_iff]
          exact ⟨⟨Fin.elim0, by simp [he0]⟩, fun ⟨f, _⟩ => Subtype.ext (funext fun x => x.elim0)⟩
        rw [hcard, Nat.cast_one]
      · have hne : e ≠ 0 := fun h => he0 (by simp [h])
        rw [ite_eq_right hne]
        have : IsEmpty {α : Fin 0 → ℕ // ∑ k, α k = e 0} :=
          ⟨fun ⟨_, h⟩ => he0 (by simpa using h.symm)⟩
        rw [Fintype.card_eq_zero, Nat.cast_zero]
    · have hne : e ≠ 0 := fun h => he1 (by simp [h])
      simp [hne, he1]
  | succ d ih =>
    rw [pow_succ', MvPowerSeries.coeff_mul]
    by_cases he1 : e 1 = 0
    · rw [ite_eq_left he1]
      -- Antidiagonal sum over `a + b = e` with `a 1 = 0` and `b 1 = 0`
      have hterm : ∀ p ∈ Finset.antidiagonal e,
          MvPowerSeries.coeff p.1 geomQ * MvPowerSeries.coeff p.2 (geomQ ^ d) =
            (Fintype.card {α : Fin d → ℕ // ∑ k, α k = p.2 0} : ℂ) := by
        intro p hp
        rw [Finset.mem_antidiagonal] at hp
        have hsum1 : p.1 1 + p.2 1 = 0 := by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hp
          simpa [he1] using this
        have ha1 : p.1 1 = 0 := by omega
        have hb1 : p.2 1 = 0 := by omega
        rw [ih p.2, ite_eq_left hb1]
        change (if p.1 1 = 0 then (1 : ℂ) else 0) * _ = _
        rw [ite_eq_left ha1, one_mul]
      rw [Finset.sum_congr rfl hterm]
      -- Biject `antidiagonal e` with `Finset.range (e 0 + 1)` via `a ↦ (biExp a 0, biExp (e 0 - a) 0)`
      have hbij :
          ∑ p ∈ Finset.antidiagonal e,
            (Fintype.card {α : Fin d → ℕ // ∑ k, α k = p.2 0} : ℂ) =
          ∑ a ∈ Finset.range (e 0 + 1),
            (Fintype.card {α : Fin d → ℕ // ∑ k, α k = e 0 - a} : ℂ) := by
        refine Finset.sum_bij (fun p _ => p.1 0) ?_ ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_antidiagonal] at hp
          have h0 : p.1 0 + p.2 0 = e 0 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hp; simpa using this
          exact Finset.mem_range.mpr (by omega)
        · intro p₁ hp₁ p₂ hp₂ h0
          rw [Finset.mem_antidiagonal] at hp₁ hp₂
          have hp1_1 : p₁.1 1 = 0 ∧ p₁.2 1 = 0 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hp₁; simp [he1] at this; omega
          have hp2_1 : p₂.1 1 = 0 ∧ p₂.2 1 = 0 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hp₂; simp [he1] at this; omega
          have hp1_0 : p₁.1 0 + p₁.2 0 = e 0 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hp₁; simpa using this
          have hp2_0 : p₂.1 0 + p₂.2 0 = e 0 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hp₂; simpa using this
          apply Prod.ext
          · ext k; fin_cases k
            · exact h0
            · simp [hp1_1.1, hp2_1.1]
          · ext k; fin_cases k
            · simp; omega
            · simp [hp1_1.2, hp2_1.2]
        · intro a ha
          rw [Finset.mem_range] at ha
          refine ⟨(biExp a 0, biExp (e 0 - a) 0), ?_, by simp⟩
          rw [Finset.mem_antidiagonal]
          ext k; fin_cases k
          · simp; omega
          · simp [he1]
        · intro p hp
          rw [Finset.mem_antidiagonal] at hp
          have h0 : p.1 0 + p.2 0 = e 0 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hp; simpa using this
          have hsub : p.2 0 = e 0 - p.1 0 := by omega
          rw [hsub]
      rw [hbij, ← Nat.cast_sum]
      congr 1
      -- Cardinality identity: splitting `α : Fin (d + 1) → ℕ` into `(α 0, α ∘ Fin.succ)`
      let equiv : {α : Fin (d + 1) → ℕ // ∑ k, α k = e 0} ≃
          Σ a : Fin (e 0 + 1), {β : Fin d → ℕ // ∑ k, β k = e 0 - a.1} :=
        { toFun := fun ⟨α, hα⟩ =>
            have h0le : α 0 ≤ e 0 := by
              rw [Fin.sum_univ_succ] at hα; omega
            ⟨⟨α 0, Nat.lt_succ_of_le h0le⟩,
              ⟨fun k => α k.succ, by rw [Fin.sum_univ_succ] at hα; exact Nat.eq_sub_of_add_eq' hα⟩⟩
          invFun := fun ⟨a, ⟨β, hβ⟩⟩ =>
            ⟨Fin.cons a.1 β, by
              rw [Fin.sum_univ_succ, Fin.cons_zero]
              simp only [Fin.cons_succ, hβ]
              have := a.2; omega⟩
          left_inv := fun ⟨α, _⟩ => by
            apply Subtype.ext
            funext k
            refine Fin.cases ?_ ?_ k <;> simp
          right_inv := fun ⟨a, ⟨β, _⟩⟩ => by
            apply Sigma.ext
            · apply Fin.ext; simp
            · apply heq_of_eq
              apply Subtype.ext
              funext k; simp }
      rw [Fintype.card_congr equiv, Fintype.card_sigma, Fin.sum_univ_eq_sum_range
        (fun a => Fintype.card {β : Fin d → ℕ // ∑ k, β k = e 0 - a}) (e 0 + 1)]
    · rw [ite_eq_right he1]
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.mem_antidiagonal] at hp
      have hsum1 : p.1 1 + p.2 1 = e 1 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hp; simpa using this
      by_cases ha1 : p.1 1 = 0
      · have hb1 : p.2 1 ≠ 0 := by omega
        rw [ih p.2, ite_eq_right hb1, mul_zero]
      · change (if p.1 1 = 0 then (1 : ℂ) else 0) * _ = 0
        rw [ite_eq_right ha1, zero_mul]

/-- Lifting `geomQ` to `MvPowerSeries (Fin 2) (SymmFunc ℂ)`. -/
noncomputable def geomQSymm : MvPowerSeries (Fin 2) (SymmFunc ℂ) :=
  MvPowerSeries.map MvPolynomial.C geomQ

lemma one_sub_X0_pow_mul_geomQSymm_pow (d : ℕ) :
    ((1 : MvPowerSeries (Fin 2) (SymmFunc ℂ)) - MvPowerSeries.X 0) ^ d * geomQSymm ^ d = 1 := by
  have h := congrArg (MvPowerSeries.map (MvPolynomial.C : ℂ →+* SymmFunc ℂ))
    (one_sub_X0_pow_mul_geomQ_pow d)
  simpa [geomQSymm, map_mul, map_pow, map_sub, map_one, MvPowerSeries.map_X] using h

lemma coeff_geomQSymm_pow (d : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (geomQSymm ^ d) =
      MvPolynomial.C (MvPowerSeries.coeff e (geomQ ^ d)) := by
  rw [geomQSymm, ← map_pow, MvPowerSeries.coeff_map]

/-! ## Section 5: `t`-Inversion `t ↦ t⁻¹` and `t`-Degree Reversal Positivity -/

/-- The polynomial-to-`QT` evaluation sending `q ↦ q`, `t ↦ t⁻¹`. -/
noncomputable def tInvPolyHom : PolyQT →+* QT :=
  MvPolynomial.eval₂Hom complexToQT (fun i : Fin 2 => if i = 0 then qQT else tQT⁻¹)

@[simp] lemma tInvPolyHom_C (c : ℂ) : tInvPolyHom (MvPolynomial.C c) = complexToQT c :=
  MvPolynomial.eval₂Hom_C complexToQT _ c

@[simp] lemma tInvPolyHom_qPoly : tInvPolyHom qPoly = qQT :=
  (MvPolynomial.eval₂Hom_X' complexToQT _ (0 : Fin 2)).trans (ite_eq_left rfl)

@[simp] lemma tInvPolyHom_tPoly : tInvPolyHom tPoly = tQT⁻¹ :=
  (MvPolynomial.eval₂Hom_X' complexToQT _ (1 : Fin 2)).trans
    (ite_eq_right (fun h => Nat.one_ne_zero (congrArg Fin.val h)))

/-- `t`-degree reversal of a polynomial `P ∈ ℂ[q, t]` with respect to a bound `N`:
replaces every monomial `c q^i t^j` (`j ≤ N`) with `c q^i t^{N - j}`. -/
noncomputable def tRevPoly {R : Type*} [CommSemiring R] (N : ℕ) (P : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R :=
  ∑ e ∈ P.support, MvPolynomial.monomial (biExp (e 0) (N - e 1)) (P.coeff e)

lemma algebraMap_tRevPoly_eq {N : ℕ} (P : PolyQT)
    (hN : ∀ e ∈ P.support, e 1 ≤ N) :
    algebraMap PolyQT QT (tRevPoly N P) = tQT ^ N * tInvPolyHom P := by
  rw [tRevPoly, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e he
  have he1 : e 1 ≤ N := hN e he
  have hmon_lhs : MvPolynomial.monomial (biExp (e 0) (N - e 1)) (P.coeff e) =
      MvPolynomial.C (P.coeff e) * qPoly ^ (e 0) * tPoly ^ (N - e 1) := by
    rw [MvPolynomial.monomial_eq, biExp, Finsupp.prod_add_index']
    · simp [Finsupp.prod_single_index, qPoly, tPoly, mul_assoc]
    · intro _; simp
    · intro _ _ _; rw [pow_add]
  have hmon_rhs : MvPolynomial.monomial e (P.coeff e) =
      MvPolynomial.C (P.coeff e) * qPoly ^ (e 0) * tPoly ^ (e 1) := by
    rw [show MvPolynomial.monomial e (P.coeff e) =
        MvPolynomial.monomial (biExp (e 0) (e 1)) (P.coeff e) by rw [biExp_eta]]
    rw [MvPolynomial.monomial_eq, biExp, Finsupp.prod_add_index']
    · simp [Finsupp.prod_single_index, qPoly, tPoly, mul_assoc]
    · intro _; simp
    · intro _ _ _; rw [pow_add]
  rw [hmon_lhs, hmon_rhs]
  simp only [map_mul, map_pow, tInvPolyHom_C, tInvPolyHom_qPoly, tInvPolyHom_tPoly]
  change complexToQT (P.coeff e) * qQT ^ e 0 * tQT ^ (N - e 1) =
    tQT ^ N * (complexToQT (P.coeff e) * qQT ^ e 0 * (tQT⁻¹) ^ e 1)
  have hpow : tQT ^ N * (tQT⁻¹) ^ e 1 = tQT ^ (N - e 1) := by
    have hsplit : N = (N - e 1) + e 1 := (Nat.sub_add_cancel he1).symm
    conv_lhs => rw [hsplit, pow_add]
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ tQT_ne_zero, one_pow, mul_one]
  calc
    complexToQT (P.coeff e) * qQT ^ e 0 * tQT ^ (N - e 1)
        = complexToQT (P.coeff e) * qQT ^ e 0 * (tQT ^ N * (tQT⁻¹) ^ e 1) := by
          rw [hpow]
    _ = tQT ^ N * (complexToQT (P.coeff e) * qQT ^ e 0 * (tQT⁻¹) ^ e 1) := by
          ring

lemma tInvPolyHom_injective : Function.Injective tInvPolyHom := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  let N : ℕ := P.support.sup (fun e => e 1)
  have hN : ∀ e ∈ P.support, e 1 ≤ N := fun e he => Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 1) he
  have hrev0 : tRevPoly N P = 0 := by
    apply algebraMap_polyQT_QT_injective
    rw [algebraMap_tRevPoly_eq P hN, hP, mul_zero, map_zero]
  ext e
  by_cases he : e ∈ P.support
  · have hc := congrArg (·.coeff (biExp (e 0) (N - e 1))) hrev0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, tRevPoly, MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single e] at hc
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl] at hc
      exact hc
    · intro e' he' hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      have h01 := biExp_injective heq
      have h1' : e' 1 = e 1 :=
        ((Nat.sub_sub_self (hN e' he')).symm.trans (congrArg (N - ·) h01.2)).trans
          (Nat.sub_sub_self (hN e he))
      exact hne (Finsupp.ext fun k => Fin.cases h01.1 (fun j => Fin.cases h1' (fun j => Fin.elim0 j) j) k)
    · intro hnot; exact absurd he hnot
  · have hzero : P.coeff e = 0 := Classical.byContradiction fun hne => he (MvPolynomial.mem_support_iff.mpr hne)
    exact hzero

lemma tInvPolyHom_isUnit (y : nonZeroDivisors PolyQT) : IsUnit (tInvPolyHom y) := by
  have hy : (y : PolyQT) ≠ 0 := nonZeroDivisors.ne_zero y.2
  have hne : tInvPolyHom y ≠ 0 := fun h => hy (tInvPolyHom_injective (h.trans (map_zero tInvPolyHom).symm))
  exact isUnit_iff_ne_zero.mpr hne

/-- The field homomorphism `tInvQTHom : QT →+* QT` sending `q ↦ q`, `t ↦ t⁻¹`. -/
noncomputable def tInvQTHom : QT →+* QT :=
  IsLocalization.lift (M := nonZeroDivisors PolyQT) (g := tInvPolyHom) tInvPolyHom_isUnit

@[simp] lemma tInvQTHom_algebraMap (p : PolyQT) :
    tInvQTHom (algebraMap PolyQT QT p) = tInvPolyHom p :=
  IsLocalization.lift_eq _ p

@[simp] lemma tInvQTHom_complexToQT (c : ℂ) : tInvQTHom (complexToQT c) = complexToQT c := by
  simp [complexToQT]

@[simp] lemma tInvQTHom_qQT : tInvQTHom qQT = qQT := by
  simp [qQT]

@[simp] lemma tInvQTHom_tQT : tInvQTHom tQT = tQT⁻¹ := by
  simp [tQT]

lemma tInvQTHom_involutive (x : QT) : tInvQTHom (tInvQTHom x) = x := by
  have hcomp : tInvQTHom.comp tInvQTHom = RingHom.id QT := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors PolyQT)
    apply MvPolynomial.ringHom_ext
    · intro c
      change tInvQTHom (tInvQTHom (complexToQT c)) = complexToQT c
      simp
    · intro i
      fin_cases i
      · change tInvQTHom (tInvQTHom qQT) = qQT
        simp
      · change tInvQTHom (tInvQTHom tQT) = tQT
        simp [map_inv₀]
  exact RingHom.congr_fun hcomp x

/-- The field automorphism `tInvQT : QT ≃+* QT` sending `q ↦ q`, `t ↦ t⁻¹`. -/
noncomputable def tInvQT : QT ≃+* QT where
  toFun := tInvQTHom
  invFun := tInvQTHom
  map_mul' := map_mul tInvQTHom
  map_add' := map_add tInvQTHom
  left_inv := tInvQTHom_involutive
  right_inv := tInvQTHom_involutive

@[simp] lemma tInvQT_complexToQT (c : ℂ) : tInvQT (complexToQT c) = complexToQT c :=
  tInvQTHom_complexToQT c

@[simp] lemma tInvQT_qQT : tInvQT qQT = qQT :=
  tInvQTHom_qQT

@[simp] lemma tInvQT_tQT : tInvQT tQT = tQT⁻¹ :=
  tInvQTHom_tQT

/-- Key `t`-degree reversal lemma: if `P ∈ ℤ_{≥ 0}[q, t]` has `t`-degree `≤ N`, then
`t^N * P(q, t⁻¹)` equals `tRevPoly N P ∈ ℤ_{≥ 0}[q, t]`. -/
theorem t_reversal_nonneg_poly {N : ℕ} (P : PolyQTNat)
    (hN : ∀ e, N < e 1 → P.coeff e = 0) :
    tQT ^ N * tInvQT (polyQTNatToQT P) = polyQTNatToQT (tRevPoly N P) := by
  let Pℂ : PolyQT := MvPolynomial.map (Nat.castRingHom ℂ) P
  have hNℂ : ∀ e ∈ Pℂ.support, e 1 ≤ N := by
    intro e he
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at he
    by_contra hgt
    push Not at hgt
    rw [hN e hgt, map_zero] at he
    exact he rfl
  have hmap_rev : MvPolynomial.map (Nat.castRingHom ℂ) (tRevPoly N P) = tRevPoly N Pℂ := by
    ext e
    rw [MvPolynomial.coeff_map, tRevPoly, tRevPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
    have hsupp : Pℂ.support = P.support := by
      ext e'
      simp [Pℂ, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    rw [hsupp, map_sum]
    refine Finset.sum_congr rfl ?_
    intro e' _
    simp only [MvPolynomial.coeff_monomial, apply_ite (Nat.castRingHom ℂ), map_zero,
      Pℂ, MvPolynomial.coeff_map]
  change tQT ^ N * tInvQTHom (algebraMap PolyQT QT Pℂ) =
    algebraMap PolyQT QT (MvPolynomial.map (Nat.castRingHom ℂ) (tRevPoly N P))
  rw [tInvQTHom_algebraMap, hmap_rev, algebraMap_tRevPoly_eq Pℂ hNℂ]

/-- Coefficient-wise `t ↦ t⁻¹` automorphism on `SymmFunc QT`, fixing `p_k` and `s_ν`. -/
noncomputable def tInvSymmFunc : SymmFunc QT ≃+* SymmFunc QT where
  toFun := MvPolynomial.map tInvQT.toRingHom
  invFun := MvPolynomial.map tInvQT.symm.toRingHom
  map_mul' := map_mul (MvPolynomial.map tInvQT.toRingHom)
  map_add' := map_add (MvPolynomial.map tInvQT.toRingHom)
  left_inv f := by
    rw [MvPolynomial.map_map]
    have : tInvQT.symm.toRingHom.comp tInvQT.toRingHom = RingHom.id QT := by
      ext x; exact tInvQT.symm_apply_apply x
    rw [this, MvPolynomial.map_id]
  right_inv f := by
    rw [MvPolynomial.map_map]
    have : tInvQT.toRingHom.comp tInvQT.symm.toRingHom = RingHom.id QT := by
      ext x; exact tInvQT.apply_symm_apply x
    rw [this, MvPolynomial.map_id]

@[simp] lemma tInvSymmFunc_C (c : QT) :
    tInvSymmFunc (MvPolynomial.C c) = MvPolynomial.C (tInvQT c) :=
  MvPolynomial.map_C tInvQT.toRingHom c

@[simp] lemma tInvSymmFunc_pGen (k : ℕ+) :
    tInvSymmFunc (pGen k) = pGen k :=
  MvPolynomial.map_X tInvQT.toRingHom k

lemma tInvSymmFunc_schurQT {n : ℕ} (ν : PartOf n) :
    tInvSymmFunc (schurQT ν) = schurQT ν := by
  change MvPolynomial.map tInvQT.toRingHom (MvPolynomial.map complexToQT (schur ν)) =
    MvPolynomial.map complexToQT (schur ν)
  rw [MvPolynomial.map_map]
  have hcomp : tInvQT.toRingHom.comp complexToQT = complexToQT :=
    RingHom.ext fun c => tInvQT_complexToQT c
  rw [hcomp]

/-! ## Section 6: Plethystic Automorphism `f ↦ f[X(1 - t)]` and Plethystic Schur Basis -/

/-- Forward plethystic `QT`-algebra homomorphism `p_k ↦ (1 - t^k) p_k`. -/
noncomputable def plethysmOneSubTHom : SymmFunc QT →ₐ[QT] SymmFunc QT :=
  MvPolynomial.aeval (fun k : ℕ+ => MvPolynomial.C (1 - tQT ^ (k : ℕ)) * pGen k)

/-- Inverse plethystic `QT`-algebra homomorphism `p_k ↦ (1 - t^k)⁻¹ p_k`. -/
noncomputable def plethysmOneSubTInvHom : SymmFunc QT →ₐ[QT] SymmFunc QT :=
  MvPolynomial.aeval (fun k : ℕ+ => MvPolynomial.C ((1 - tQT ^ (k : ℕ))⁻¹) * pGen k)

/-- The plethystic `QT`-algebra automorphism `f(X) ↦ f[X(1 - t)]` on `SymmFunc QT`. -/
noncomputable def plethysmOneSubT : SymmFunc QT ≃ₐ[QT] SymmFunc QT :=
  AlgEquiv.ofAlgHom plethysmOneSubTHom plethysmOneSubTInvHom
    (by
      apply MvPolynomial.algHom_ext
      intro k
      change plethysmOneSubTHom (plethysmOneSubTInvHom (pGen k)) = pGen k
      simp only [plethysmOneSubTHom, plethysmOneSubTInvHom, pGen, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (one_sub_tQT_pow_ne_zero k), map_one, one_mul])
    (by
      apply MvPolynomial.algHom_ext
      intro k
      change plethysmOneSubTInvHom (plethysmOneSubTHom (pGen k)) = pGen k
      simp only [plethysmOneSubTHom, plethysmOneSubTInvHom, pGen, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (one_sub_tQT_pow_ne_zero k), map_one, one_mul])

@[simp] lemma plethysmOneSubT_pGen (k : ℕ+) :
    plethysmOneSubT (pGen k) = MvPolynomial.C (1 - tQT ^ (k : ℕ)) * pGen k := by
  simp [plethysmOneSubT, plethysmOneSubTHom, pGen]

@[simp] lemma plethysmOneSubT_C (c : QT) :
    plethysmOneSubT (MvPolynomial.C c) = MvPolynomial.C c := by
  change plethysmOneSubT (algebraMap QT (SymmFunc QT) c) = algebraMap QT (SymmFunc QT) c
  exact plethysmOneSubT.commutes c

lemma plethysmOneSubT_pPart {n : ℕ} (μ : Nat.Partition n) :
    plethysmOneSubT (pPart (K := QT) μ) =
      (∏ k ∈ (partToFinsupp μ).support, (1 - tQT ^ (k : ℕ)) ^ (partToFinsupp μ k)) •
        pPart (K := QT) μ := by
  unfold pPart
  rw [MvPolynomial.monomial_eq, map_one, one_mul]
  rw [Finsupp.prod, map_prod]
  have h1 : ∀ k ∈ (partToFinsupp μ).support,
      plethysmOneSubT ((MvPolynomial.X k : SymmFunc QT) ^ (partToFinsupp μ k)) =
        MvPolynomial.C ((1 - tQT ^ (k : ℕ)) ^ (partToFinsupp μ k)) *
          (MvPolynomial.X k : SymmFunc QT) ^ (partToFinsupp μ k) := by
    intro k _
    rw [map_pow]
    change (plethysmOneSubT (pGen k)) ^ _ = _
    rw [plethysmOneSubT_pGen, mul_pow, ← map_pow]
    rfl
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← map_prod, MvPolynomial.C_mul']

lemma plethysmOneSubT_mem_symmFuncDeg {n : ℕ} {f : SymmFunc QT}
    (hf : f ∈ SymmFuncDeg QT n) :
    plethysmOneSubT f ∈ SymmFuncDeg QT n := by
  rw [SymmFuncDeg, Submodule.mem_span_range_iff_exists_fun] at hf ⊢
  obtain ⟨c, rfl⟩ := hf
  refine ⟨fun μ => c μ * ∏ k ∈ (partToFinsupp μ).support, (1 - tQT ^ (k : ℕ)) ^ (partToFinsupp μ k), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro μ _
  rw [map_smul, plethysmOneSubT_pPart, smul_smul]

/-- The plethystic Schur function `s_ν[X(1 - t)] ∈ SymmFunc QT`. -/
noncomputable def schurPlethysm {n : ℕ} (ν : PartOf n) : SymmFunc QT :=
  plethysmOneSubTHom (schurQT ν)

lemma schurQT_mem_symmFuncDeg {n : ℕ} (ν : PartOf n) :
    schurQT ν ∈ SymmFuncDeg QT n := by
  have hmem := schur_mem_symmFuncDeg ν
  rw [SymmFuncDeg, Submodule.mem_span_range_iff_exists_fun] at hmem ⊢
  obtain ⟨c, hc⟩ := hmem
  refine ⟨fun μ => complexToQT (c μ), ?_⟩
  rw [schurQT, ← hc, map_sum]
  refine Finset.sum_congr rfl ?_
  intro μ _
  rw [← MvPolynomial.C_mul', ← MvPolynomial.C_mul', map_mul, MvPolynomial.map_C]
  have hp : MvPolynomial.map complexToQT (pPart (K := ℂ) μ) = pPart (K := QT) μ := by
    simp [pPart, MvPolynomial.map_monomial]
  rw [hp]

lemma schurPlethysm_mem_symmFuncDeg {n : ℕ} (ν : PartOf n) :
    schurPlethysm ν ∈ SymmFuncDeg QT n :=
  plethysmOneSubT_mem_symmFuncDeg (schurQT_mem_symmFuncDeg ν)

/-- `{s_ν}` in `SymmFuncDeg QT n` spans `SymmFuncDeg QT n` over `QT`. -/
lemma schurQT_spans_symmFuncDeg (n : ℕ) :
    Submodule.span QT (Set.range (fun ν : PartOf n => (⟨schurQT ν, schurQT_mem_symmFuncDeg ν⟩ : SymmFuncDeg QT n))) = ⊤ := by
  rw [eq_top_iff]
  intro ⟨f, hf⟩ _
  rw [SymmFuncDeg, Submodule.mem_span_range_iff_exists_fun] at hf
  obtain ⟨c, rfl⟩ := hf
  have hgen : ∀ μ : Nat.Partition n,
      (⟨pPart (K := QT) μ, pPart_mem_symmFuncDeg μ⟩ : SymmFuncDeg QT n) ∈
        Submodule.span QT (Set.range (fun ν : PartOf n =>
          (⟨schurQT ν, schurQT_mem_symmFuncDeg ν⟩ : SymmFuncDeg QT n))) := by
    intro μ
    -- Express `pPart (K := ℂ) μ` in the basis `schurBasis n`
    have hrepr := (schurBasis n).sum_repr ⟨pPart (K := ℂ) μ, pPart_mem_symmFuncDeg μ⟩
    have hval : ∑ ν : PartOf n, ((schurBasis n).repr ⟨pPart (K := ℂ) μ, pPart_mem_symmFuncDeg μ⟩ ν) •
        schur ν = pPart (K := ℂ) μ := by
      have h1 := congrArg Subtype.val hrepr
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      simpa only [SetLike.val_smul, schurBasis_apply] using h1
    have hmap : ∑ ν : PartOf n,
        complexToQT ((schurBasis n).repr ⟨pPart (K := ℂ) μ, pPart_mem_symmFuncDeg μ⟩ ν) •
        schurQT ν = pPart (K := QT) μ := by
      have hm := congrArg (MvPolynomial.map complexToQT) hval
      rw [map_sum] at hm
      have hp : MvPolynomial.map complexToQT (pPart (K := ℂ) μ) = pPart (K := QT) μ := by
        simp [pPart, MvPolynomial.map_monomial]
      rw [hp] at hm
      rw [← hm]
      refine Finset.sum_congr rfl ?_
      intro ν _
      rw [← MvPolynomial.C_mul', ← MvPolynomial.C_mul', map_mul, MvPolynomial.map_C, schurQT]
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun ν => complexToQT ((schurBasis n).repr ⟨pPart (K := ℂ) μ, pPart_mem_symmFuncDeg μ⟩ ν), ?_⟩
    apply Subtype.ext
    simpa using hmap
  have hsum : (⟨∑ μ : Nat.Partition n, c μ • pPart (K := QT) μ,
      Submodule.sum_mem _ (fun μ _ => Submodule.smul_mem _ _ (pPart_mem_symmFuncDeg μ))⟩ :
      SymmFuncDeg QT n) =
      ∑ μ : Nat.Partition n, c μ • (⟨pPart (K := QT) μ, pPart_mem_symmFuncDeg μ⟩ : SymmFuncDeg QT n) := by
    apply Subtype.ext; simp
  rw [hsum]
  exact Submodule.sum_mem _ (fun μ _ => Submodule.smul_mem _ _ (hgen μ))

/-- `{s_ν}` is a `QT`-basis of `SymmFuncDeg QT n`. -/
noncomputable def schurQTBasis (n : ℕ) : Module.Basis (PartOf n) QT (SymmFuncDeg QT n) := by
  haveI : FiniteDimensional QT (SymmFuncDeg QT n) := Module.Finite.of_basis (pPartBasis QT n)
  have hcard : Fintype.card (PartOf n) = Module.finrank QT (SymmFuncDeg QT n) := by
    rw [finrank_symmFuncDeg QT n, Fintype.card_congr (partOfEquivNatPartition n)]
  have hli : LinearIndependent QT (fun ν : PartOf n =>
      (⟨schurQT ν, schurQT_mem_symmFuncDeg ν⟩ : SymmFuncDeg QT n)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (schurQT_spans_symmFuncDeg n).ge hcard
  exact Module.Basis.mk hli (schurQT_spans_symmFuncDeg n).ge

/-- `plethysmOneSubT` restricted to `SymmFuncDeg QT n` as a `QT`-linear equivalence. -/
noncomputable def plethysmOneSubTDegEquiv (n : ℕ) :
    SymmFuncDeg QT n ≃ₗ[QT] SymmFuncDeg QT n :=
  LinearEquiv.ofLinearMap
    { toFun := fun f => ⟨plethysmOneSubT f.1, plethysmOneSubT_mem_symmFuncDeg f.2⟩
      map_add' := fun a b => Subtype.ext (map_add plethysmOneSubT a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul plethysmOneSubT c a.1) }
    { toFun := fun f => ⟨plethysmOneSubT.symm f.1, by
        have hf := f.2
        unfold SymmFuncDeg at hf ⊢
        rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
        obtain ⟨c, hc⟩ := hf
        refine ⟨fun μ => c μ * (∏ k ∈ (partToFinsupp μ).support,
            (1 - tQT ^ (k : ℕ)) ^ (partToFinsupp μ k))⁻¹, ?_⟩
        rw [← hc, map_sum]
        refine Finset.sum_congr rfl ?_
        intro μ _
        rw [map_smul]
        have hinv : plethysmOneSubT.symm (pPart (K := QT) μ) =
            (∏ k ∈ (partToFinsupp μ).support, (1 - tQT ^ (k : ℕ)) ^ (partToFinsupp μ k))⁻¹ •
              pPart (K := QT) μ := by
          apply plethysmOneSubT.injective
          rw [AlgEquiv.apply_symm_apply, map_smul, plethysmOneSubT_pPart, smul_smul]
          have hne : (∏ k ∈ (partToFinsupp μ).support, (1 - tQT ^ (k : ℕ)) ^ (partToFinsupp μ k)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (one_sub_tQT_pow_ne_zero k)
          rw [inv_mul_cancel₀ hne, one_smul]
        rw [hinv, smul_smul]⟩
      map_add' := fun a b => Subtype.ext (map_add plethysmOneSubT.symm a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul plethysmOneSubT.symm c a.1) }
    (by ext ⟨f, hf⟩; simp)
    (by ext ⟨f, hf⟩; simp)

/-- The plethystic Schur basis `{s_ν[X(1 - t)]}_{ν ⊢ n}` of `SymmFuncDeg QT n` over `QT`. -/
noncomputable def schurPlethysmBasis (n : ℕ) : Module.Basis (PartOf n) QT (SymmFuncDeg QT n) :=
  (schurQTBasis n).map (plethysmOneSubTDegEquiv n)

lemma schurPlethysmBasis_apply {n : ℕ} (ν : PartOf n) :
    (schurPlethysmBasis n ν : SymmFunc QT) = schurPlethysm ν := by
  simp [schurPlethysmBasis, schurQTBasis, plethysmOneSubTDegEquiv, schurPlethysm]
  rfl

lemma symmFuncDeg_sum_val {K : Type*} [Field K] {n : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → K) (v : ι → SymmFuncDeg K n) :
    ((∑ i : ι, c i • v i : SymmFuncDeg K n) : SymmFunc K) =
      ∑ i : ι, MvPolynomial.C (c i) * (v i : SymmFunc K) := by
  rw [AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by rw [SetLike.val_smul, MvPolynomial.C_mul']

/-- Uniqueness of plethystic Schur expansion: if `F = ∑ ν, c_ν s_ν[X(1 - t)]` and
`F = ∑ ν, d_ν s_ν[X(1 - t)]`, then `c = d`. -/
lemma schurPlethysm_coeff_unique {n : ℕ} (c d : PartOf n → QT)
    (h : ∑ ν : PartOf n, MvPolynomial.C (c ν) * schurPlethysm ν =
         ∑ ν : PartOf n, MvPolynomial.C (d ν) * schurPlethysm ν) :
    c = d := by
  have heq : (∑ ν : PartOf n, c ν • schurPlethysmBasis n ν : SymmFuncDeg QT n) =
             (∑ ν : PartOf n, d ν • schurPlethysmBasis n ν : SymmFuncDeg QT n) := by
    apply Subtype.ext
    rw [symmFuncDeg_sum_val, symmFuncDeg_sum_val]
    simp_rw [schurPlethysmBasis_apply]
    exact h
  funext ν
  have hrepr := congrArg (fun x => (schurPlethysmBasis n).repr x ν) heq
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrepr
  exact hrepr

lemma schurPlethysm_linearIndependent (n : ℕ) :
    LinearIndependent QT (schurPlethysm (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : ∑ ν : PartOf n, MvPolynomial.C (g ν) * schurPlethysm ν =
      ∑ ν : PartOf n, MvPolynomial.C (0 : QT) * schurPlethysm ν := by
    simp only [map_zero, zero_mul, Finset.sum_const_zero]
    have hsm : ∑ ν : PartOf n, MvPolynomial.C (g ν) * schurPlethysm ν =
        ∑ ν : PartOf n, g ν • schurPlethysm ν :=
      Finset.sum_congr rfl fun ν _ => MvPolynomial.C_mul'
    rw [hsm, hg]
  exact congrFun (schurPlethysm_coeff_unique g 0 h0)

/-! ## Section 7: Integral-Form Macdonald Transform and Cumulant Positivity Bridge -/

/-- The plethystic relation `J_α(X; q, t) = t^{n(α)} H̃_α[X(1 - t); q, t⁻¹]` turning a
modified Macdonald polynomial into Macdonald's integral form. -/
noncomputable def toIntegralForm (α : IntPartition) (H : SymmFunc QT) : SymmFunc QT :=
  MvPolynomial.C (tQT ^ α.nStat) * plethysmOneSubTHom (MvPolynomial.map tInvQTHom H)

/-- Normalized modified Macdonald cumulant in `SymmFunc QT` for any family `H : IntPartition → SymmFunc QT`. -/
noncomputable def normalizedCumulant {r : ℕ} (lam : Fin r → IntPartition)
    (H : IntPartition → SymmFunc QT) : SymmFunc QT :=
  MvPolynomial.C (((qQT - 1) ^ (r - 1))⁻¹) *
    ∑ π : SetPart r, MvPolynomial.C (mobiusTop π : QT) *
      ∏ B ∈ π.parts, H (blockSum lam B)

/-- The algebraic bridge from Theorem 1 to Corollary 2 (Dołęga's Conjecture 1.6):
given a finite-dimensional bigraded `S_n`-representation `M` with `t`-degree bound
`N = ∑ i, n(λ_i)` whose bigraded Frobenius characteristic equals `normalizedCumulant lam H`,
the normalized integral-form cumulant `normalizedCumulant lam (fun α => toIntegralForm α (H α))`
expands in `{s_ν[X(1 - t)]}_{ν ⊢ n}` with every coefficient belonging to `ℤ_{≥ 0}[q, t]`. -/
theorem integralForm_cumulant_positivity {r : ℕ} (lam : Fin r → IntPartition)
    (H : IntPartition → SymmFunc QT)
    (M : BigradedRep (∑ i : Fin r, (lam i).size))
    (hfin : M.IsFiniteDim)
    (hT : M.HasTDegreeBound (∑ i : Fin r, (lam i).nStat))
    (hfrob : M.frobQT hfin = normalizedCumulant lam H) :
    normalizedCumulant lam (fun α => toIntegralForm α (H α)) =
      ∑ ν : PartOf (∑ i : Fin r, (lam i).size),
        MvPolynomial.C (polyQTNatToQT
          (tRevPoly (∑ i : Fin r, (lam i).nStat) (M.schurMultPoly hfin ν))) *
        schurPlethysm ν := by
  set N : ℕ := ∑ i : Fin r, (lam i).nStat
  -- Apply `plethysmOneSubT ∘ tInvSymmFunc` and multiply by `C (tQT ^ N)` to both sides of `hfrob`.
  have hboth := congrArg (fun F => MvPolynomial.C (tQT ^ N) * plethysmOneSubT (tInvSymmFunc F)) hfrob
  -- Simplify LHS:
  have hlhs : MvPolynomial.C (tQT ^ N) * plethysmOneSubT (tInvSymmFunc (M.frobQT hfin)) =
      ∑ ν : PartOf (∑ i : Fin r, (lam i).size),
        MvPolynomial.C (polyQTNatToQT (tRevPoly N (M.schurMultPoly hfin ν))) *
        schurPlethysm ν := by
    rw [M.frobQT_eq_sum_schur hfin, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro ν _
    rw [map_mul, tInvSymmFunc_C, tInvSymmFunc_schurQT, map_mul, plethysmOneSubT_C,
      ← mul_assoc, ← map_mul, t_reversal_nonneg_poly (M.schurMultPoly hfin ν)
        (fun e he => M.schurMultPoly_coeff_eq_zero_of_tBound hfin hT ν he)]
    rfl
  -- Simplify RHS:
  have hrhs : MvPolynomial.C (tQT ^ N) * plethysmOneSubT (tInvSymmFunc (normalizedCumulant lam H)) =
      normalizedCumulant lam (fun α => toIntegralForm α (H α)) := by
    unfold normalizedCumulant
    have hqfix : tInvQT (((qQT - 1) ^ (r - 1))⁻¹) = ((qQT - 1) ^ (r - 1))⁻¹ := by
      simp [map_inv₀, map_pow, map_sub, map_one]
    rw [map_mul, tInvSymmFunc_C, hqfix, map_mul, plethysmOneSubT_C, mul_left_comm]
    refine congrArg (MvPolynomial.C (((qQT - 1) ^ (r - 1))⁻¹) * ·) ?_
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro π _
    have hmob : tInvQT (mobiusTop π : QT) = (mobiusTop π : QT) := by
      simp [map_intCast]
    rw [map_mul, tInvSymmFunc_C, hmob, map_mul, plethysmOneSubT_C,
      map_prod, map_prod]
    -- Distribute `tQT ^ N` across `B ∈ π.parts` using `∑ B ∈ π.parts, n(λ_B) = N`.
    have hNsum : N = ∑ B ∈ π.parts, (blockSum lam B).nStat := (sum_nStat_blockSum lam π).symm
    have htprod : (MvPolynomial.C (tQT ^ N) : SymmFunc QT) =
        ∏ B ∈ π.parts, (MvPolynomial.C (tQT ^ (blockSum lam B).nStat) : SymmFunc QT) := by
      rw [hNsum, ← Finset.prod_pow_eq_pow_sum, map_prod]
    calc
      MvPolynomial.C (tQT ^ N) *
          (MvPolynomial.C (mobiusTop π : QT) *
            ∏ B ∈ π.parts, plethysmOneSubT (tInvSymmFunc (H (blockSum lam B))))
          = MvPolynomial.C (mobiusTop π : QT) *
              (MvPolynomial.C (tQT ^ N) *
                ∏ B ∈ π.parts, plethysmOneSubT (tInvSymmFunc (H (blockSum lam B)))) := by
            ring
      _ = MvPolynomial.C (mobiusTop π : QT) *
            ∏ B ∈ π.parts, toIntegralForm (blockSum lam B) (H (blockSum lam B)) := by
            rw [htprod, ← Finset.prod_mul_distrib]
            rfl
  rw [hlhs, hrhs] at hboth
  exact hboth.symm

end Dolega
