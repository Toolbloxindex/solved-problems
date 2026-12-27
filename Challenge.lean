module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.Center
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Push
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.HahnSeries.Basic
public import Mathlib.RingTheory.HahnSeries.Addition
public import Mathlib.RingTheory.HahnSeries.Multiplication

/-!
# Determinant-Normalized Spin-1/2 Evaluation of an Existing Universal K-Matrix for the Centrally Extended q-Onsager Algebra

Challenge interface for Theorem 1 (settling Conjecture 3.1 of Baseilhac, Gainutdinov, and Lemarthe,
`arXiv:2511.15876v3`) and Corollary 2 (all-spin fusion factorization and evaluated coaction
consequences of Conjecture 6.1 of Lemarthe, Baseilhac, and Gainutdinov, *SIGMA* 22 (2026), 026)
from [Zenodo DOI 10.5281/zenodo.25012300](https://doi.org/10.5281/zenodo.25012300).
-/

@[expose] public section

open Finset Matrix HahnSeries

noncomputable section

namespace BaseilhacQOnsager

/-- Standing deformation and boundary parameters over a field `K`.
The deformation parameter `q` is nonzero and not a root of unity, `qhalf` is a chosen
square root of `q`, and `kp, km` are nonzero boundary parameters. -/
structure QOnsagerParams (K : Type*) [Field K] where
  q : K
  qhalf : K
  kp : K
  km : K
  two_ne_zero : (2 : K) ≠ 0
  q_ne_zero : q ≠ 0
  qhalf_sq : qhalf ^ 2 = q
  q_not_root_of_unity : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1
  kp_ne_zero : kp ≠ 0
  km_ne_zero : km ≠ 0

namespace QOnsagerParams

variable {K : Type*} [Field K] (p : QOnsagerParams K)

/-- Boundary parameter `ρ = k_+ k_- (q + q⁻¹)^2`. -/
def rho : K := p.kp * p.km * (p.q + p.q⁻¹) ^ 2

/-- Constant-matrix prefactor `α = (q + q⁻¹) / (q - q⁻¹)`. -/
def alpha : K := (p.q + p.q⁻¹) / (p.q - p.q⁻¹)

/-- Leading constant term `F_0 = -ρ q^{1/2} / (q - q⁻¹)^2` of `F(u) = μ_{1/2}(q u^2) Γ(u)`. -/
def F0 : K := -(p.rho * p.qhalf) / (p.q - p.q⁻¹) ^ 2

/-- Trigonometric weight `c(x) = x - x⁻¹`. -/
def cVal (x : K) : K := x - x⁻¹

end QOnsagerParams

/-- Formal Laurent series `R((u⁻¹))` with coefficients in an arbitrary (possibly
noncommutative) ring `R`, indexed by `ℤ` so that `coeff n` is the coefficient of `u^{-n}`. -/
abbrev LaurentNC (R : Type*) [Zero R] := HahnSeries ℤ R

/-- Power series predicate: zero for all negative `u⁻¹`-exponents (i.e. lies in `R[[u⁻¹]]`). -/
def IsPowerSeries {R : Type*} [Zero R] (f : LaurentNC R) : Prop :=
  ∀ n : ℤ, n < 0 → f.coeff n = 0

/-- Even Laurent series predicate: zero at every odd `u⁻¹`-exponent (i.e. lies in `R((u⁻²))`). -/
def IsEvenSeries {R : Type*} [Zero R] (f : LaurentNC R) : Prop :=
  ∀ n : ℤ, Odd n → f.coeff n = 0

/-- Even power series predicate: lies in `R[[u⁻²]]`. -/
def IsEvenPowerSeries {R : Type*} [Zero R] (f : LaurentNC R) : Prop :=
  IsPowerSeries f ∧ IsEvenSeries f

/-- Central Laurent series predicate: every coefficient belongs to the center `Z(B)`. -/
def IsCentralSeries {B : Type*} [Ring B] (f : LaurentNC B) : Prop :=
  ∀ n : ℤ, f.coeff n ∈ Subring.center B

/-- Construct a formal power series in `LaurentNC R` from a sequence `ℕ → R`. -/
def ofNatSeq {R : Type*} [Zero R] (c : ℕ → R) : LaurentNC R :=
  HahnSeries.ofSuppBddBelow (fun n : ℤ => if 0 ≤ n then c n.toNat else 0)
    ⟨0, fun n hn => by
      by_contra hlt
      exact hn (ite_eq_right (not_le.mpr (lt_of_not_ge hlt)))⟩

/-- Spectral rescaling automorphism `f(u) ↦ f(c u)` on `LaurentNC R`, multiplying
the `u^{-n}`-coefficient by `c^{-n}`. -/
def scaleArg {K R : Type*} [Field K] [Ring R] [Algebra K R] (c : K) (hc : c ≠ 0) :
    LaurentNC R →ₐ[K] LaurentNC R where
  toFun f :=
    { coeff n := (c ^ (-n : ℤ)) • f.coeff n
      isPWO_support' := f.isPWO_support.mono fun n hn =>
        (HahnSeries.mem_support _ _).mpr fun h0 =>
          Function.mem_support.mp hn
            ((congrArg (fun x => (c ^ (-n : ℤ)) • x) h0).trans (smul_zero _)) }
  map_one' := HahnSeries.ext (funext fun n => by
    change (c ^ (-n : ℤ)) • (1 : LaurentNC R).coeff n = (1 : LaurentNC R).coeff n
    by_cases hn : n = 0
    · subst hn
      rw [neg_zero, zpow_zero, one_smul]
    · rw [HahnSeries.coeff_one, ite_eq_right hn, smul_zero])
  map_mul' f g := by
    ext n
    change (c ^ (-n : ℤ)) • (f * g).coeff n = _
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.smul_sum]
    refine Finset.sum_congr ?_ ?_
    · ext ⟨i, j⟩
      rw [Finset.mem_antidiagonal, Finset.mem_antidiagonal]
      refine and_congr ?_ (and_congr ?_ Iff.rfl)
      · exact not_congr ⟨fun h => by
            change f.coeff i = 0 at h
            change (c ^ (-i : ℤ)) • f.coeff i = 0
            rw [h, smul_zero],
          fun h => by
            change (c ^ (-i : ℤ)) • f.coeff i = 0 at h
            change f.coeff i = 0
            rw [← one_smul K (f.coeff i), ← inv_mul_cancel₀ (zpow_ne_zero (-i : ℤ) hc),
              mul_smul, h, smul_zero]⟩
      · exact not_congr ⟨fun h => by
            change g.coeff j = 0 at h
            change (c ^ (-j : ℤ)) • g.coeff j = 0
            rw [h, smul_zero],
          fun h => by
            change (c ^ (-j : ℤ)) • g.coeff j = 0 at h
            change g.coeff j = 0
            rw [← one_smul K (g.coeff j), ← inv_mul_cancel₀ (zpow_ne_zero (-j : ℤ) hc),
              mul_smul, h, smul_zero]⟩
    · rintro ⟨i, j⟩ hij
      rw [Finset.mem_antidiagonal] at hij
      change (c ^ (-n : ℤ)) • (f.coeff i * g.coeff j) =
        ((c ^ (-i : ℤ)) • f.coeff i) * ((c ^ (-j : ℤ)) • g.coeff j)
      rw [← hij.2.2, neg_add, zpow_add₀ hc, mul_smul, smul_mul_assoc, mul_smul_comm]
  map_zero' := HahnSeries.ext (funext fun _ => smul_zero _)
  map_add' _ _ := HahnSeries.ext (funext fun _ => smul_add _ _ _)
  commutes' r := HahnSeries.ext (funext fun n => by
    change (c ^ (-n : ℤ)) • (algebraMap K (LaurentNC R) r).coeff n =
      (algebraMap K (LaurentNC R) r).coeff n
    by_cases hn : n = 0
    · subst hn
      rw [neg_zero, zpow_zero, one_smul]
    · rw [HahnSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn,
        smul_zero])

/-- Entrywise power-series predicate for matrices over `LaurentNC R`. -/
def matIsPowerSeries {ι R : Type*} [Zero R] (M : Matrix ι ι (LaurentNC R)) : Prop :=
  ∀ i j, IsPowerSeries (M i j)

lemma isPWO_biUnion_finset {α Γ : Type*} [PartialOrder Γ] (s : Finset α)
    (f : α → Set Γ) (hf : ∀ a ∈ s, (f a).IsPWO) :
    (⋃ a ∈ s, f a).IsPWO := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hEq : (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x := by
      ext y; simp
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Canonical ring isomorphism `Matrix ι ι (LaurentNC R) ≃+* LaurentNC (Matrix ι ι R)`. -/
def matrixLaurentEquiv {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R] :
    Matrix ι ι (LaurentNC R) ≃+* LaurentNC (Matrix ι ι R) where
  toFun M :=
    { coeff n := Matrix.of fun i j => (M i j).coeff n
      isPWO_support' :=
        (isPWO_biUnion_finset Finset.univ (fun p : ι × ι => (M p.1 p.2).support)
          (fun p _ => (M p.1 p.2).isPWO_support)).mono fun n hn =>
          Set.mem_iUnion₂.mpr (by
            by_contra hnone
            apply hn
            ext i j
            by_contra hij
            exact hnone ⟨(i, j), Finset.mem_univ _, hij⟩) }
  invFun F := Matrix.of fun i j =>
    { coeff n := F.coeff n i j
      isPWO_support' := F.isPWO_support.mono fun _ hn =>
        (HahnSeries.mem_support _ _).mpr fun hF0 =>
          Function.mem_support.mp hn (Matrix.ext_iff.mpr hF0 i j) }
  left_inv _ := Matrix.ext fun _ _ => HahnSeries.ext (funext fun _ => rfl)
  right_inv _ := HahnSeries.ext (funext fun _ => Matrix.ext fun _ _ => rfl)
  map_add' _ _ := HahnSeries.ext (funext fun _ => Matrix.ext fun _ _ => rfl)
  map_mul' M N := by
    ext n i j
    change ((M * N) i j).coeff n = _
    rw [Matrix.mul_apply, HahnSeries.coeff_sum, HahnSeries.coeff_mul, Matrix.sum_apply]
    conv_rhs => arg 2; ext x; rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_subset ?_ ?_
    · rintro ⟨a, b⟩ hab
      rw [Finset.mem_antidiagonal] at hab ⊢
      exact ⟨fun h0 => hab.1 (congrFun (congrFun h0 i) k),
        fun h0 => hab.2.1 (congrFun (congrFun h0 k) j), hab.2.2⟩
    · rintro ⟨a, b⟩ hab hnot
      rw [Finset.mem_antidiagonal] at hab hnot
      by_cases h1 : (M i k).coeff a = 0
      · rw [h1, zero_mul]
      · by_cases h2 : (N k j).coeff b = 0
        · rw [h2, mul_zero]
        · exact False.elim (hnot ⟨h1, h2, hab.2.2⟩)

/-- Entrywise spectral rescaling `M(u) ↦ M(c u)` on matrices over `LaurentNC B`. -/
def matScaleArg {K B ι : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Ring B] [Algebra K B]
    (c : K) (hc : c ≠ 0) :
    Matrix ι ι (LaurentNC B) →+* Matrix ι ι (LaurentNC B) :=
  (scaleArg c hc).toRingHom.mapMatrix

/-- Lift a scalar matrix in `M_ι(K)` to `M_ι(B)` via `algebraMap K B`. -/
def liftMat {K B ι : Type*} [CommSemiring K] [Semiring B] [Algebra K B]
    (M : Matrix ι ι K) : Matrix ι ι B :=
  M.map (algebraMap K B)

/-- Lift a scalar matrix in `M_ι(K)` to constant Laurent series in `M_ι(LaurentNC B)`. -/
def liftLaurentMat {K B ι : Type*} [CommSemiring K] [Ring B] [Algebra K B]
    (M : Matrix ι ι K) : Matrix ι ι (LaurentNC B) :=
  M.map (algebraMap K (LaurentNC B))

/-- Standard 2x2 matrix unit `E = e_{12}`. -/
def matE (K : Type*) [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K :=
  !![0, 1; 0, 0]

/-- Standard 2x2 matrix unit `F = e_{21}`. -/
def matF (K : Type*) [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K :=
  !![0, 0; 1, 0]

/-- Finite Cartan diagonal matrix `T = diag(q, q⁻¹)`. -/
def matT {K : Type*} [Field K] (q : K) : Matrix (Fin 2) (Fin 2) K :=
  !![q, 0; 0, q⁻¹]

/-- Inverse Cartan diagonal matrix `T⁻¹ = diag(q⁻¹, q)`. -/
def matTInv {K : Type*} [Field K] (q : K) : Matrix (Fin 2) (Fin 2) K :=
  !![q⁻¹, 0; 0, q]

/-- Spectral orientation `w = u` or `w = u⁻¹` for the evaluated coactions `D_i(w)`. -/
inductive Orientation where
  | u
  | uInv
  deriving DecidableEq

/-- Leading (`u^1`, index `-1`) scalar matrix coefficient `M_0` of `D_0(w)`. -/
def leadMat0 {K : Type*} [Field K] (p : QOnsagerParams K) :
    Orientation → Matrix (Fin 2) (Fin 2) K
  | .u => p.km • matF K
  | .uInv => p.kp • matE K

/-- Leading (`u^1`, index `-1`) scalar matrix coefficient `M_1` of `D_1(w)`. -/
def leadMat1 {K : Type*} [Field K] (p : QOnsagerParams K) :
    Orientation → Matrix (Fin 2) (Fin 2) K
  | .u => p.kp • matE K
  | .uInv => p.km • matF K

/-- Trailing (`u⁻¹`, index `+1`) scalar matrix coefficient `N_0` of `D_0(w)`. -/
def trailMat0 {K : Type*} [Field K] (p : QOnsagerParams K) :
    Orientation → Matrix (Fin 2) (Fin 2) K
  | .u => p.kp • matE K
  | .uInv => p.km • matF K

/-- Trailing (`u⁻¹`, index `+1`) scalar matrix coefficient `N_1` of `D_1(w)`. -/
def trailMat1 {K : Type*} [Field K] (p : QOnsagerParams K) :
    Orientation → Matrix (Fin 2) (Fin 2) K
  | .u => p.km • matF K
  | .uInv => p.kp • matE K

/-- Evaluated spin-1/2 coaction `D_0(w) = w k_- F + W_0 T + w⁻¹ k_+ E` in `M_2(B((u⁻¹)))`. -/
def D0 {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) (W0 : B) (o : Orientation) :
    Matrix (Fin 2) (Fin 2) (LaurentNC B) :=
  matrixLaurentEquiv.symm
    (HahnSeries.single (-1 : ℤ) (liftMat (B := B) (leadMat0 p o))
     + HahnSeries.single (0 : ℤ) (W0 • liftMat (B := B) (matT p.q))
     + HahnSeries.single (1 : ℤ) (liftMat (B := B) (trailMat0 p o)))

/-- Evaluated spin-1/2 coaction `D_1(w) = w k_+ E + W_1 T⁻¹ + w⁻¹ k_- F` in `M_2(B((u⁻¹)))`. -/
def D1 {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) (W1 : B) (o : Orientation) :
    Matrix (Fin 2) (Fin 2) (LaurentNC B) :=
  matrixLaurentEquiv.symm
    (HahnSeries.single (-1 : ℤ) (liftMat (B := B) (leadMat1 p o))
     + HahnSeries.single (0 : ℤ) (W1 • liftMat (B := B) (matTInv p.q))
     + HahnSeries.single (1 : ℤ) (liftMat (B := B) (trailMat1 p o)))

/-- Constant (`u^0`) term of the fundamental current K-operator:
`K_{0,const} = ((q + q⁻¹)/(q - q⁻¹)) * [[0, k_+], [k_-, 0]]`. -/
def K0Const {K : Type*} [Field K] (p : QOnsagerParams K) : Matrix (Fin 2) (Fin 2) K :=
  p.alpha • !![0, p.kp; p.km, 0]

/-- `K`-algebra embedding `LaurentNC (Subalgebra.center K B) →ₐ[K] LaurentNC B`. -/
def centerAlgLaurentHom {K B : Type*} [Field K] [Ring B] [Algebra K B] :
    LaurentNC (Subalgebra.center K B) →ₐ[K] LaurentNC B where
  toFun f := f.map (Subalgebra.center K B).val.toZeroHom
  map_one' := HahnSeries.map_one (Subalgebra.center K B).val.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (Subalgebra.center K B).val.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero (Subalgebra.center K B).val.toZeroHom
  map_add' _ _ := HahnSeries.map_add (Subalgebra.center K B).val.toAddMonoidHom
  commutes' r := by
    rw [HahnSeries.algebraMap_apply, HahnSeries.algebraMap_apply]
    exact (HahnSeries.map_C (algebraMap K (Subalgebra.center K B) r)
      (Subalgebra.center K B).val.toRingHom).trans
      (congrArg HahnSeries.C ((Subalgebra.center K B).val.commutes r))

/-- Lift a central Laurent series in `LaurentNC B` to `LaurentNC (Subalgebra.center K B)`. -/
def liftToCenterAlg (K : Type*) {B : Type*} [Field K] [Ring B] [Algebra K B]
    (f : LaurentNC B) (hf : IsCentralSeries f) :
    LaurentNC (Subalgebra.center K B) where
  coeff n := ⟨f.coeff n, hf n⟩
  isPWO_support' := f.isPWO_support.mono fun _ hn =>
    (HahnSeries.mem_support _ _).mpr fun h0 =>
      Function.mem_support.mp hn (Subtype.ext h0)

/-- The structural conclusions of Terwilliger's multiplication theorem:
1. The center `Z(B) = Subalgebra.center K B` is isomorphic as a `K`-algebra to a polynomial
   algebra `MvPolynomial σ K`.
2. `B` is generated as a `K`-algebra by `W0`, `W1`, and `Z(B)`. -/
structure TerwilligerAlgebra (K B : Type*) [Field K] [Ring B] [Algebra K B]
    (W0 W1 : B) where
  centerVars : Type
  centerEquiv : Subalgebra.center K B ≃ₐ[K] MvPolynomial centerVars K
  generated : Algebra.adjoin K ({W0, W1} ∪ (Subalgebra.center K B : Set B)) = ⊤

/-- First-leg operator `X_1 = X ⊗ I_2` on `Fin 2 × Fin 2` over any ring `R`. -/
def leg1 {R : Type*} [Zero R] (X : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  Matrix.of fun (i₁, i₂) (j₁, j₂) => if i₂ = j₂ then X i₁ j₁ else 0

/-- Second-leg operator `X_2 = I_2 ⊗ X` on `Fin 2 × Fin 2` over any ring `R`. -/
def leg2 {R : Type*} [Zero R] (X : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  Matrix.of fun (i₁, i₂) (j₁, j₂) => if i₁ = j₁ then X i₂ j₂ else 0

/-- Permutation (flip) operator `P(e_a ⊗ e_b) = e_b ⊗ e_a` on `Fin 2 × Fin 2`. -/
def flipP (K : Type*) [Zero K] [One K] :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  Matrix.of fun (i₁, i₂) (j₁, j₂) => if i₁ = j₂ ∧ i₂ = j₁ then 1 else 0

/-- Rank-one antisymmetrizer `P^- = (1/2) (I_4 - P)` on `Fin 2 × Fin 2`. -/
def projMinus (K : Type*) [Field K] :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  (2 : K)⁻¹ • (1 - flipP K)

/-- Singlet column vector `s = e_1 ⊗ e_2 - e_2 ⊗ e_1`. -/
def singletVec (K : Type*) [Ring K] : (Fin 2 × Fin 2) → K
  | (0, 1) => 1
  | (1, 0) => -1
  | _ => 0

/-- Dual singlet row vector `s^* = (1/2) (e_1^* ⊗ e_2^* - e_2^* ⊗ e_1^*)`. -/
def singletDual (K : Type*) [Field K] : (Fin 2 × Fin 2) → K
  | (0, 1) => (2 : K)⁻¹
  | (1, 0) => -(2 : K)⁻¹
  | _ => 0

/-- Singlet contraction `s^* X s` for any 4x4 matrix `X` over a `K`-algebra `R`
(requiring no commutativity of `R`). -/
def singletContract {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) : R :=
  ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2, (singletDual K a * singletVec K b) • X a b

/-- Fundamental six-vertex R-matrix `R(z)` evaluated at a scalar `z ∈ K^\times`. -/
def RmatScalar {K : Type*} [Field K] (p : QOnsagerParams K) (z : K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  Matrix.of fun a b =>
    if a = (0, 0) ∧ b = (0, 0) then QOnsagerParams.cVal (p.q * z)
    else if a = (1, 1) ∧ b = (1, 1) then QOnsagerParams.cVal (p.q * z)
    else if a = (0, 1) ∧ b = (0, 1) then QOnsagerParams.cVal z
    else if a = (1, 0) ∧ b = (1, 0) then QOnsagerParams.cVal z
    else if a = (0, 1) ∧ b = (1, 0) then QOnsagerParams.cVal p.q
    else if a = (1, 0) ∧ b = (0, 1) then QOnsagerParams.cVal p.q
    else 0

/-- Six-vertex R-matrix `R(q u^2)` as a formal Laurent series matrix over `K`. -/
def RmatQU2 {K : Type*} [Field K] (p : QOnsagerParams K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (LaurentNC K) :=
  Matrix.of fun a b =>
    if a = (0, 0) ∧ b = (0, 0) then
      HahnSeries.single (-2 : ℤ) (p.q ^ 2) - HahnSeries.single (2 : ℤ) ((p.q⁻¹) ^ 2)
    else if a = (1, 1) ∧ b = (1, 1) then
      HahnSeries.single (-2 : ℤ) (p.q ^ 2) - HahnSeries.single (2 : ℤ) ((p.q⁻¹) ^ 2)
    else if a = (0, 1) ∧ b = (0, 1) then
      HahnSeries.single (-2 : ℤ) p.q - HahnSeries.single (2 : ℤ) p.q⁻¹
    else if a = (1, 0) ∧ b = (1, 0) then
      HahnSeries.single (-2 : ℤ) p.q - HahnSeries.single (2 : ℤ) p.q⁻¹
    else if a = (0, 1) ∧ b = (1, 0) then
      HahnSeries.C (p.q - p.q⁻¹)
    else if a = (1, 0) ∧ b = (0, 1) then
      HahnSeries.C (p.q - p.q⁻¹)
    else 0

/-- Lift a scalar Laurent series `LaurentNC K` into `LaurentNC B`. -/
def liftScalarLaurent {K B : Type*} [Field K] [Ring B] [Algebra K B] :
    LaurentNC K →+* LaurentNC B where
  toFun f := f.map (algebraMap K B).toZeroHom
  map_zero' := HahnSeries.map_zero (algebraMap K B).toZeroHom
  map_one' := HahnSeries.map_one (algebraMap K B).toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add (algebraMap K B).toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul (algebraMap K B).toNonUnitalRingHom

/-- Six-vertex R-matrix `R(q u^2)` lifted to `M_4(LaurentNC B)`. -/
def liftRmatQU2 {K B : Type*} [Field K] [Ring B] [Algebra K B] (p : QOnsagerParams K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (LaurentNC B) :=
  (RmatQU2 p).map (liftScalarLaurent (B := B))

/-- Current quantum determinant `Γ(u) = tr_{12}(P^- K_{0,1}(u) R(q u^2) K_{0,2}(u q))`. -/
def quantumDet {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) (K0 : Matrix (Fin 2) (Fin 2) (LaurentNC B)) :
    LaurentNC B :=
  Matrix.trace
    (liftLaurentMat (B := B) (projMinus K) * leg1 K0 * liftRmatQU2 (B := B) p *
      leg2 (matScaleArg p.q p.q_ne_zero K0))

/-- Recursive formal exponential series `exp(∑_{k ≥ 1} L_k x^k)` over a field of char 0:
`e_0 = 1`, `e_{n+1} = (n+1)⁻¹ ∑_{k=0}^n (k+1) L_{k+1} e_{n-k}`. -/
def expSeriesSeq {K : Type*} [Field K] (L : ℕ → K) : ℕ → K
  | 0 => 1
  | n + 1 =>
    ((n + 1 : ℕ) : K)⁻¹ *
      ∑ k ∈ (Finset.range (n + 1)).attach,
        ((k.1 + 1 : ℕ) : K) * L (k.1 + 1) * expSeriesSeq L (n - k.1)
termination_by n => n
decreasing_by
  exact Nat.lt_succ_of_le (Nat.sub_le n k.1)

/-- Log-series coefficients `((q^{2k} + q^{-2k}) / (1 + q^{2k})) * (q^{-2k} / k)` of
`μ_{1/2}(q u^2)` from Eq. (1.4) of the manuscript. -/
def muHalfLogSeq {K : Type*} [Field K] (p : QOnsagerParams K) : ℕ → K
  | 0 => 0
  | k + 1 =>
    ((p.q ^ (2 * (k + 1)) + (p.q⁻¹) ^ (2 * (k + 1))) / (1 + p.q ^ (2 * (k + 1)))) *
      ((p.q⁻¹) ^ (2 * (k + 1)) / ((k + 1 : ℕ) : K))

/-- Explicit scalar universal R-matrix factor `μ_{1/2}(q u^2) ∈ u^{-2} K[[u^{-4}]]`
from Eq. (1.4) of the manuscript. -/
def muHalfQU2 {K : Type*} [Field K] (p : QOnsagerParams K) : LaurentNC K :=
  HahnSeries.single (2 : ℤ) (p.qhalf ^ (-3 : ℤ)) *
    ofNatSeq (fun n => if n % 4 = 0 then expSeriesSeq (muHalfLogSeq p) (n / 4) else 0)

/-- Exact algebraic setup for Theorem 1 (`BGL Conjecture 3.1`): a noncommutative `K`-algebra
`B` with Terwilliger's structural property, the fundamental current K-operator `K_0(u)`, and
a nonzero universal K-matrix `UK` whose counit evaluation `e` and spin-1/2 Laurent evaluation
`Kbold(u)` obey the evaluated defining relations `(K1)` and `(K3)`. -/
structure UniversalKSetup {K : Type*} [Field K] (p : QOnsagerParams K) where
  B : Type
  [ringB : Ring B]
  [algB : Algebra K B]
  W0 : B
  W1 : B
  terwilliger : TerwilligerAlgebra K B W0 W1
  K0 : Matrix (Fin 2) (Fin 2) (LaurentNC B)
  K0_isPowerSeries : matIsPowerSeries K0
  K0_coeff_zero : (matrixLaurentEquiv K0).coeff 0 = liftMat (B := B) (K0Const p)
  K0_intertwine_0 : K0 * D0 p W0 .uInv = D0 p W0 .u * K0
  K0_intertwine_1 : K0 * D1 p W1 .uInv = D1 p W1 .u * K0
  K0_reflection :
    liftLaurentMat (B := B) (RmatScalar p p.q⁻¹) * leg1 K0 * liftRmatQU2 (B := B) p *
      leg2 (matScaleArg p.q p.q_ne_zero K0) =
    leg2 (matScaleArg p.q p.q_ne_zero K0) * liftRmatQU2 (B := B) p * leg1 K0 *
      liftLaurentMat (B := B) (RmatScalar p p.q⁻¹)
  gamma_central : IsCentralSeries (quantumDet p K0)
  gamma_even : IsEvenSeries (quantumDet p K0)
  Completion : Type
  [addCommGroupComp : AddCommGroup Completion]
  [moduleComp : Module B Completion]
  UK : Completion
  UK_ne_zero : UK ≠ 0
  counitEval : B
  counit_central : ∀ b : B, counitEval * b = b * counitEval
  counit_idem : counitEval ^ 2 = counitEval
  counit_fix : counitEval • UK = UK
  Kbold : Matrix (Fin 2) (Fin 2) (LaurentNC B)
  Kbold_intertwine_0 : Kbold * D0 p W0 .uInv = D0 p W0 .u * Kbold
  Kbold_intertwine_1 : Kbold * D1 p W1 .uInv = D1 p W1 .u * Kbold
  Kbold_singlet_coproduct :
    HahnSeries.C counitEval =
      liftScalarLaurent (B := B) (muHalfQU2 p) *
        singletContract (K := K)
          (leg1 (matScaleArg p.q p.q_ne_zero Kbold) * liftRmatQU2 (B := B) p * leg2 Kbold)

attribute [instance] UniversalKSetup.ringB UniversalKSetup.algB
  UniversalKSetup.addCommGroupComp UniversalKSetup.moduleComp

/-- Recursive all-spin fusion hierarchy (BGL Corollary 3.2; LBG Conjecture 6.1, Eqs. (6.1)-(6.3)). -/
structure FusionHierarchy {K : Type*} [Field K] {p : QOnsagerParams K}
    (S : UniversalKSetup p) where
  OpSpace : ℕ → Type
  [addCommGroupOp : ∀ n, AddCommGroup (OpSpace n)]
  [moduleOp : ∀ n, Module (LaurentNC (Subalgebra.center K S.B)) (OpSpace n)]
  KboldSpin : ∀ n, OpSpace n
  K0Spin : ∀ n, OpSpace n
  fusionScalar : ℕ → LaurentNC K
  fusionScalar_even : ∀ n, IsEvenPowerSeries (fusionScalar n)
  fusionScalar_unit0 : ∀ n, (fusionScalar n).coeff 0 ≠ 0
  base_step : ∀ f : LaurentNC (Subalgebra.center K S.B),
    S.Kbold = (centerAlgLaurentHom f) • S.K0 → KboldSpin 0 = f • K0Spin 0
  fusion_step : ∀ (n : ℕ) (f_n f_half : LaurentNC (Subalgebra.center K S.B)),
    KboldSpin n = f_n • K0Spin n →
    S.Kbold = (centerAlgLaurentHom f_half) • S.K0 →
    KboldSpin (n + 1) =
      (liftScalarLaurent (B := Subalgebra.center K S.B) (fusionScalar n) *
        f_n * scaleArg (p.q ^ (n + 1)) (pow_ne_zero (n + 1) p.q_ne_zero) f_half) •
      K0Spin (n + 1)

attribute [instance] FusionHierarchy.addCommGroupOp FusionHierarchy.moduleOp

/-- Recursive central normalization series `ν^{(j)}(u)` for spin `j = (n + 1)/2`. -/
def fusedNu {K : Type*} [Field K] {p : QOnsagerParams K} {S : UniversalKSetup p}
    (H : FusionHierarchy S) (ν : LaurentNC (Subalgebra.center K S.B)) :
    ℕ → LaurentNC (Subalgebra.center K S.B)
  | 0 => ν
  | n + 1 =>
    liftScalarLaurent (B := Subalgebra.center K S.B) (H.fusionScalar n) *
      fusedNu H ν n * scaleArg (p.q ^ (n + 1)) (pow_ne_zero (n + 1) p.q_ne_zero) ν

/-- Mapping a Laurent series over `B` through a ring homomorphism `φ : B →+* A`. -/
def mapLaurent {B A : Type*} [Ring B] [Ring A] (φ : B →+* A) :
    LaurentNC B →+* LaurentNC A where
  toFun f := f.map φ.toZeroHom
  map_zero' := HahnSeries.map_zero φ.toZeroHom
  map_one' := HahnSeries.map_one φ.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add φ.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom

/-- Mapping a 2x2 Laurent matrix over `B` through `φ : B →+* A`. -/
def mapLaurentMat {B A : Type*} [Ring B] [Ring A] (φ : B →+* A) :
    Matrix (Fin 2) (Fin 2) (LaurentNC B) →+* Matrix (Fin 2) (Fin 2) (LaurentNC A) :=
  (mapLaurent φ).mapMatrix

/-- Scalar Laurent factor `u^2 q + u^{-2} q⁻¹` appearing in LBG Lemma 5.12 and Eq. (6.4). -/
def coactionScaleFactor {K : Type*} [Field K] (p : QOnsagerParams K) : LaurentNC K :=
  HahnSeries.single (-2 : ℤ) p.q + HahnSeries.single (2 : ℤ) p.q⁻¹

/-- Evaluated coaction setup for Corollary 2(ii) (LBG Conjecture 6.1, Eq. (6.4)). -/
structure CoactionSetup {K : Type*} [Field K] {p : QOnsagerParams K}
    (S : UniversalKSetup p) where
  A : Type
  [ringA : Ring A]
  [algA : Algebra K A]
  ι₁ : S.B →ₐ[K] A
  δw : S.B →ₐ[K] A
  L_minus : Matrix (Fin 2) (Fin 2) (LaurentNC A)
  L_plus : Matrix (Fin 2) (Fin 2) (LaurentNC A)
  L_minus_lead_unit : IsUnit (matrixLaurentEquiv L_minus).leadingCoeff
  L_plus_lead_unit : IsUnit (matrixLaurentEquiv L_plus).leadingCoeff
  rhsScalar : LaurentNC A
  K2_eval :
    mapLaurentMat δw.toRingHom S.Kbold =
      rhsScalar • (L_minus * mapLaurentMat ι₁.toRingHom S.K0 * L_plus)
  lbg_lemma_5_12 :
    liftScalarLaurent (B := A) (coactionScaleFactor p) • mapLaurentMat δw.toRingHom S.K0 =
      L_minus * mapLaurentMat ι₁.toRingHom S.K0 * L_plus

attribute [instance] CoactionSetup.ringA CoactionSetup.algA

end BaseilhacQOnsager

end

open BaseilhacQOnsager

set_option warn.sorry false

/-- **Theorem 1 (Spin-1/2 Universal K-Matrix Evaluation; BGL Conjecture 3.1)**:
Over any field `K` containing a square root `r_0` of `F_0⁻¹`:
1. The counit evaluation satisfies `e = 1`.
2. The fundamental current operator `K_0(u)` has a unique power-series inverse in `M_2(B[[u⁻¹]])`.
3. There exists an invertible even central power series `ν(u) ∈ Z(B)[[u⁻²]]^\times` such that
   `K(u) = ν(u) K_0(u)` and `μ_{1/2}(q u^2) ν(u) ν(u q) Γ(u) = 1`.
4. The normalization equation `μ_{1/2}(q u^2) f(u) f(u q) Γ(u) = 1` has exact two
   solutions in `Z(B)((u⁻¹))`, namely `±ν(u)`, both lying in `Z(B)[[u⁻²]]^\times`. -/
theorem theorem_1_bgl_conjecture_3_1 {K : Type*} [Field K]
    (p : QOnsagerParams K) (S : UniversalKSetup p)
    {r0 : K} (hr0_sq : r0 ^ 2 = p.F0⁻¹) :
    S.counitEval = 1 ∧
    (∃! K0inv : Matrix (Fin 2) (Fin 2) (LaurentNC S.B),
      matIsPowerSeries K0inv ∧ S.K0 * K0inv = 1 ∧ K0inv * S.K0 = 1) ∧
    ∃ ν : LaurentNC (Subalgebra.center K S.B),
      IsEvenPowerSeries ν ∧
      (∃ νinv : LaurentNC (Subalgebra.center K S.B),
        IsEvenPowerSeries νinv ∧ ν * νinv = 1 ∧ νinv * ν = 1) ∧
      S.Kbold = (centerAlgLaurentHom ν) • S.K0 ∧
      (let μZ := liftScalarLaurent (B := Subalgebra.center K S.B) (muHalfQU2 p)
       let ΓZ := liftToCenterAlg K (quantumDet p S.K0) S.gamma_central
       μZ * ν * scaleArg p.q p.q_ne_zero ν * ΓZ = 1) ∧
      ν ≠ -ν ∧
      (∀ f : LaurentNC (Subalgebra.center K S.B),
        let μZ := liftScalarLaurent (B := Subalgebra.center K S.B) (muHalfQU2 p)
        let ΓZ := liftToCenterAlg K (quantumDet p S.K0) S.gamma_central
        μZ * f * scaleArg p.q p.q_ne_zero f * ΓZ = 1 ↔ f = ν ∨ f = -ν) := by sorry

/-- **Theorem 1 over `ℂ` (`BGL Conjecture 3.1`)**: over the complex numbers, the square root
`r_0^2 = F_0⁻¹` exists automatically by algebraic closure. -/
theorem theorem_1_bgl_conjecture_3_1_complex
    (p : QOnsagerParams ℂ) (S : UniversalKSetup p) :
    S.counitEval = 1 ∧
    (∃! K0inv : Matrix (Fin 2) (Fin 2) (LaurentNC S.B),
      matIsPowerSeries K0inv ∧ S.K0 * K0inv = 1 ∧ K0inv * S.K0 = 1) ∧
    ∃ ν : LaurentNC (Subalgebra.center ℂ S.B),
      IsEvenPowerSeries ν ∧
      (∃ νinv : LaurentNC (Subalgebra.center ℂ S.B),
        IsEvenPowerSeries νinv ∧ ν * νinv = 1 ∧ νinv * ν = 1) ∧
      S.Kbold = (centerAlgLaurentHom ν) • S.K0 ∧
      (let μZ := liftScalarLaurent (B := Subalgebra.center ℂ S.B) (muHalfQU2 p)
       let ΓZ := liftToCenterAlg ℂ (quantumDet p S.K0) S.gamma_central
       μZ * ν * scaleArg p.q p.q_ne_zero ν * ΓZ = 1) ∧
      ν ≠ -ν ∧
      (∀ f : LaurentNC (Subalgebra.center ℂ S.B),
        let μZ := liftScalarLaurent (B := Subalgebra.center ℂ S.B) (muHalfQU2 p)
        let ΓZ := liftToCenterAlg ℂ (quantumDet p S.K0) S.gamma_central
        μZ * f * scaleArg p.q p.q_ne_zero f * ΓZ = 1 ↔ f = ν ∨ f = -ν) := by sorry

/-- **Corollary 2 (All-Spin Fusion Factorization and Evaluated Coaction; LBG Conjecture 6.1)**:
Combines Theorem 1 with all-spin fusion propagation and the evaluated coaction identity. -/
theorem corollary_2_fusion_factorization {K : Type*} [Field K]
    (p : QOnsagerParams K) (S : UniversalKSetup p)
    {r0 : K} (hr0_sq : r0 ^ 2 = p.F0⁻¹)
    (H : FusionHierarchy S) (C : CoactionSetup S) :
    ∃ ν : LaurentNC (Subalgebra.center K S.B),
      IsEvenPowerSeries ν ∧
      (∃ νinv, IsEvenPowerSeries νinv ∧ ν * νinv = 1 ∧ νinv * ν = 1) ∧
      S.Kbold = (centerAlgLaurentHom ν) • S.K0 ∧
      (∀ n : ℕ,
        IsEvenPowerSeries (fusedNu H ν n) ∧
        (∃ inv, IsEvenPowerSeries inv ∧ fusedNu H ν n * inv = 1 ∧ inv * fusedNu H ν n = 1) ∧
        H.KboldSpin n = (fusedNu H ν n) • H.K0Spin n) ∧
      (IsUnit (C.L_minus * mapLaurentMat C.ι₁.toRingHom S.K0 * C.L_plus) ∧
        mapLaurent C.δw.toRingHom (centerAlgLaurentHom ν) =
          liftScalarLaurent (B := C.A) (coactionScaleFactor p) * C.rhsScalar) := by sorry

/-- **Non-Vacuity Certificate**: There exist explicit rational parameters `p : QOnsagerParams ℚ`
and a concrete model `S : UniversalKSetup p` satisfying every hypothesis of Theorem 1 with
`S.counitEval = 1` and an even central power series `ν` with `ν.coeff 0 = 1`. -/
theorem exists_nonvacuous_universal_k_model :
    ∃ (p : QOnsagerParams ℚ) (S : UniversalKSetup p),
      S.counitEval = 1 ∧
      ∃ ν : LaurentNC (Subalgebra.center ℚ S.B),
        IsEvenPowerSeries ν ∧
        S.Kbold = (centerAlgLaurentHom ν) • S.K0 ∧
        ν.coeff 0 = 1 := by sorry
