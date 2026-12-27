module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

/-!
# Ultra-Log-Concavity of Independent Sets of Delta-Matroids and Multimatroids

Statements of the main theorems, corollaries, variable-placement obstructions, and
four-element benchmark examples from *Ultra-Log-Concavity of Independent Sets of
Delta-Matroids and Multimatroids via Sign-Averaged Lorentzian Polynomials*
(Version 2.0, https://doi.org/10.5281/zenodo.25388541).
-/

@[expose] public section

namespace DeltaMatroidULC

open Finset MvPolynomial Finsupp Matrix

/-- A finite matroid on a finite ground set `α`, specified by its rank function axioms. -/
structure FinMatroid (α : Type*) [Fintype α] [DecidableEq α] where
  rk : Finset α → ℕ
  rk_empty : rk ∅ = 0
  rk_mono : ∀ ⦃S T : Finset α⦄, S ⊆ T → rk S ≤ rk T
  rk_insert_le : ∀ (S : Finset α) (x : α), rk (insert x S) ≤ rk S + 1
  rk_submod : ∀ (S T : Finset α), rk (S ∪ T) + rk (S ∩ T) ≤ rk S + rk T

namespace FinMatroid

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A subset is independent iff its rank equals its cardinality. -/
def Indep (M : FinMatroid α) (S : Finset α) : Prop := M.rk S = S.card

instance (M : FinMatroid α) : DecidablePred M.Indep :=
  fun S => inferInstanceAs (Decidable (M.rk S = S.card))

/-- A basis of `M` is an independent set of cardinality equal to `M.rk univ`. -/
def IsBasis (M : FinMatroid α) (B : Finset α) : Prop :=
  M.Indep B ∧ B.card = M.rk Finset.univ

instance (M : FinMatroid α) : DecidablePred M.IsBasis :=
  fun B => inferInstanceAs (Decidable (M.Indep B ∧ B.card = M.rk Finset.univ))

end FinMatroid

/-- The signed ground set `[n, \bar{n}]` represented as `Fin n × Bool`,
where `(i, true)` is `i` and `(i, false)` is `\bar{i}`. -/
abbrev SignedElem (n : ℕ) := Fin n × Bool

/-- Full transversal `\widehat{X} = X ∪ {\bar{i} : i ∉ X}` associated to `X ⊆ Fin n`. -/
def fullTransversal {n : ℕ} (X : Finset (Fin n)) : Finset (SignedElem n) :=
  Finset.univ.image (fun i => (i, decide (i ∈ X)))

/-- A subset `S ⊆ [n, \bar{n}]` is admissible if it contains at most one element from each pair. -/
def IsAdmissible {n : ℕ} (S : Finset (SignedElem n)) : Prop :=
  ∀ i : Fin n, ¬((i, true) ∈ S ∧ (i, false) ∈ S)

instance {n : ℕ} : DecidablePred (@IsAdmissible n) :=
  fun S => inferInstanceAs (Decidable (∀ i : Fin n, ¬((i, true) ∈ S ∧ (i, false) ∈ S)))

/-- The finset `AdS_n` of all admissible subsets of `[n, \bar{n}]`. -/
def admissibleSets (n : ℕ) : Finset (Finset (SignedElem n)) :=
  Finset.univ.filter IsAdmissible

/-- Coordinate projection `π S ⊆ Fin n` of a subset `S ⊆ [n, \bar{n}]`. -/
def pi {n : ℕ} (S : Finset (SignedElem n)) : Finset (Fin n) := S.image Prod.fst

/-- A delta-matroid `D = (Fin n, F)` defined by Bouchet's exact symmetric exchange axiom,
where `j = i` is permitted. -/
structure DeltaMatroid (n : ℕ) where
  feasible : Finset (Finset (Fin n))
  nonempty : feasible.Nonempty
  symm_exchange : ∀ X ∈ feasible, ∀ Y ∈ feasible, ∀ i ∈ symmDiff X Y,
    ∃ j ∈ symmDiff X Y, symmDiff X ({i, j} : Finset (Fin n)) ∈ feasible

namespace DeltaMatroid

variable {n : ℕ}

/-- The intersection-maximum rank function `h(S) = max_{X ∈ F} |S ∩ \widehat{X}|`. -/
def h (D : DeltaMatroid n) (S : Finset (SignedElem n)) : ℕ :=
  (D.feasible.image (fun X => (S ∩ fullTransversal X).card)).max'
    (D.nonempty.image _)

/-- The nullity `ν(S) = |S| - h(S)`. -/
def nu (D : DeltaMatroid n) (S : Finset (SignedElem n)) : ℕ :=
  S.card - D.h S

/-- An admissible set `S` is independent in `D` iff `ν(S) = 0`. -/
def IsIndep (D : DeltaMatroid n) (S : Finset (SignedElem n)) : Prop :=
  IsAdmissible S ∧ D.nu S = 0

instance (D : DeltaMatroid n) : DecidablePred D.IsIndep :=
  fun S => inferInstanceAs (Decidable (IsAdmissible S ∧ D.nu S = 0))

/-- The trace count `b_A = |{X ∩ A : X ∈ F}|`. -/
def traceCount (D : DeltaMatroid n) (A : Finset (Fin n)) : ℕ :=
  (D.feasible.image (fun X => X ∩ A)).card

/-- The count `a_k` of independent admissible sets of cardinality `k`. -/
def indepCount (D : DeltaMatroid n) (k : ℕ) : ℕ :=
  ((admissibleSets n).filter (fun S => S.card = k ∧ D.IsIndep S)).card

end DeltaMatroid

/-- A subset `S ⊆ Ω` is a subtransversal with respect to `classOf : Ω → Fin n` if it meets
each skew class in at most one element. -/
def IsSubtransversal {n : ℕ} {Ω : Type*} (classOf : Ω → Fin n) (S : Finset Ω) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, classOf x = classOf y → x = y

instance {n : ℕ} {Ω : Type*} [DecidableEq Ω] (classOf : Ω → Fin n) :
    DecidablePred (IsSubtransversal classOf) :=
  fun S => inferInstanceAs (Decidable (∀ x ∈ S, ∀ y ∈ S, classOf x = classOf y → x = y))

/-- A multimatroid on a finite ground set `Ω` partitioned into `n` nonempty skew classes
`U_i = classOf⁻¹(i)`, satisfying Bouchet's exact rank axioms. -/
structure Multimatroid (n : ℕ) (Ω : Type*) [Fintype Ω] [DecidableEq Ω] where
  classOf : Ω → Fin n
  classOf_surj : Function.Surjective classOf
  rk : Finset Ω → ℕ
  rk_empty : rk ∅ = 0
  rk_mono : ∀ ⦃S T : Finset Ω⦄, IsSubtransversal classOf T → S ⊆ T → rk S ≤ rk T
  rk_insert_le : ∀ ⦃S : Finset Ω⦄ ⦃x : Ω⦄,
    IsSubtransversal classOf (insert x S) → rk (insert x S) ≤ rk S + 1
  rk_submod : ∀ ⦃S T : Finset Ω⦄,
    IsSubtransversal classOf (S ∪ T) → rk (S ∪ T) + rk (S ∩ T) ≤ rk S + rk T
  rk_skew_pair : ∀ ⦃S : Finset Ω⦄ ⦃x y : Ω⦄,
    IsSubtransversal classOf S → classOf x = classOf y → x ≠ y →
    (∀ s ∈ S, classOf s ≠ classOf x) →
    2 * rk S + 1 ≤ rk (insert x S) + rk (insert y S)

namespace Multimatroid

variable {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Nullity `ν(S) = |S| - r(S)` on subtransversals. -/
def nu (M : Multimatroid n Ω) (S : Finset Ω) : ℕ := S.card - M.rk S

/-- A subtransversal `S` is independent iff `ν(S) = 0`. -/
def IsIndep (M : Multimatroid n Ω) (S : Finset Ω) : Prop :=
  IsSubtransversal M.classOf S ∧ M.nu S = 0

instance (M : Multimatroid n Ω) : DecidablePred M.IsIndep :=
  fun S => inferInstanceAs (Decidable (IsSubtransversal M.classOf S ∧ M.nu S = 0))

/-- The finset of all subtransversals of `M`. -/
def subtransversals (M : Multimatroid n Ω) : Finset (Finset Ω) :=
  Finset.univ.filter (IsSubtransversal M.classOf)

/-- Independent-set count `a_k` for a multimatroid. -/
def indepCount (M : Multimatroid n Ω) (k : ℕ) : ℕ :=
  (M.subtransversals.filter (fun S => S.card = k ∧ M.IsIndep S)).card

end Multimatroid

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real matrix has at most one positive eigenvalue iff it is symmetric (Hermitian) and
at most one of its spectral eigenvalues (`Matrix.IsHermitian.eigenvalues`) is strictly positive. -/
def AtMostOnePosEig (H : Matrix ι ι ℝ) : Prop :=
  ∃ hH : H.IsHermitian, (Finset.univ.filter (fun k => 0 < hH.eigenvalues k)).card ≤ 1

/-- A real matrix has exactly one positive eigenvalue. -/
def ExactlyOnePosEig (H : Matrix ι ι ℝ) : Prop :=
  ∃ hH : H.IsHermitian, (Finset.univ.filter (fun k => 0 < hH.eigenvalues k)).card = 1

end Spectral

section Lorentzian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- M-convexity of a finite set of exponent vectors `S ⊆ ℕ^ι`. -/
def MConvex (S : Finset (ι →₀ ℕ)) : Prop :=
  ∀ α ∈ S, ∀ β ∈ S, ∀ i : ι, β i < α i →
    ∃ j : ι, α j < β j ∧ α - Finsupp.single i 1 + Finsupp.single j 1 ∈ S

/-- Partial derivative as an `ℝ`-linear endomorphism of `MvPolynomial ι ℝ`. -/
noncomputable def pderivLin (i : ι) : Module.End ℝ (MvPolynomial ι ℝ) :=
  (MvPolynomial.pderiv (R := ℝ) i).toLinearMap

omit [Fintype ι] [DecidableEq ι] in
lemma pderivLin_comm (i j : ι) : Commute (pderivLin i) (pderivLin j) := by
  apply LinearMap.ext
  intro P
  exact MvPolynomial.pderiv_comm i j P

/-- Iterated partial derivative operator `∂^γ` for a multi-index `γ : ι →₀ ℕ`. -/
noncomputable def pderivMultiOp (γ : ι →₀ ℕ) : Module.End ℝ (MvPolynomial ι ℝ) :=
  Finset.univ.noncommProd (fun i => (pderivLin i) ^ (γ i)) (by
    intro i _ j _ _
    exact (pderivLin_comm i j).pow_pow (γ i) (γ j))

/-- Iterated partial derivative `∂^γ P`. -/
noncomputable def pderivMulti (γ : ι →₀ ℕ) (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  pderivMultiOp γ P

/-- Polynomial Hessian `(∇² P)(v)` evaluated at `v : ι → ℝ`. -/
noncomputable def hessianAt (P : MvPolynomial ι ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => MvPolynomial.eval v (MvPolynomial.pderiv i (MvPolynomial.pderiv j P))

/-- Constant Hessian matrix of a polynomial (exact Hessian of a homogeneous quadratic). -/
noncomputable def quadHessian (P : MvPolynomial ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)).coeff 0

/-- Exact Branden-Huh definition of homogeneous Lorentzian polynomials. -/
def IsLorentzian (d : ℕ) (P : MvPolynomial ι ℝ) : Prop :=
  P.IsHomogeneous d ∧
  (∀ α, 0 ≤ P.coeff α) ∧
  MConvex P.support ∧
  (2 ≤ d → ∀ γ : ι →₀ ℕ, γ.degree = d - 2 →
    AtMostOnePosEig (quadHessian (pderivMulti γ P)))

end Lorentzian

section Polynomials

variable {n : ℕ}

/-- Omitted-pair homogeneous degree-`n` polynomial `∑_{A ⊆ Fin n} c A z^{|A|} ∏_{i ∉ A} x_i`. -/
noncomputable def omittedPoly (c : Finset (Fin n) → ℝ) : MvPolynomial (Option (Fin n)) ℝ :=
  ∑ A : Finset (Fin n),
    C (c A) * (X none ^ A.card * ∏ i ∈ Finset.univ \ A, X (some i))

/-- Coefficient of `z^{|A|} ∏_{i ∉ A} x_i` in the weighted `q`-polynomial `G_{M, q, λ}` of a
multimatroid `M`. -/
noncomputable def multimatroidCoeff {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (M : Multimatroid n Ω) (q : ℝ) (w : Ω → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ S ∈ M.subtransversals.filter (fun S => S.image M.classOf = A),
    q ^ (M.nu S) * ∏ s ∈ S, w s

/-- The weighted `q`-polynomial `G_{M, q, λ}(z, x)` of a multimatroid. -/
noncomputable def multimatroidPoly {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (M : Multimatroid n Ω) (q : ℝ) (w : Ω → ℝ) : MvPolynomial (Option (Fin n)) ℝ :=
  omittedPoly (multimatroidCoeff M q w)

/-- Weighted `k`-th coefficient `a_k(q, λ) = [z^k u^{n-k}] G_{M, q, λ}(z, u, ..., u)`. -/
noncomputable def multimatroidAK {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (M : Multimatroid n Ω) (q : ℝ) (w : Ω → ℝ) (k : ℕ) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = k),
    multimatroidCoeff M q w A

/-- Fully signed degree-`n` independent-set polynomial
`F_D(z, w) = ∑_{S indep} z^{n - |S|} ∏_{s ∈ S} w_s` on `Option (SignedElem n)`. -/
noncomputable def signedPoly (D : DeltaMatroid n) : MvPolynomial (Option (SignedElem n)) ℝ :=
  ∑ S ∈ (admissibleSets n).filter D.IsIndep,
    X (none : Option (SignedElem n)) ^ (n - S.card) * ∏ s ∈ S, X (some s)

/-- A family `F ⊆ 2^{Fin n}` is a face of the Boolean cube `{0, 1}^n` if there exist
disjoint sets `posFix, negFix ⊆ Fin n` such that `F = {X | posFix ⊆ X ∧ Disjoint negFix X}`. -/
def IsCubeFace (F : Finset (Finset (Fin n))) : Prop :=
  ∃ posFix negFix : Finset (Fin n), Disjoint posFix negFix ∧
    F = Finset.univ.filter (fun X : Finset (Fin n) => posFix ⊆ X ∧ Disjoint negFix X)

/-- Selected-pair degree-`n` polynomial `P_D(z, w) = ∑_{S ⊆ Fin n} b_S z^{n - |S|} ∏_{i ∈ S} w_i`. -/
noncomputable def selectedPoly {n : ℕ} (D : DeltaMatroid n) : MvPolynomial (Option (Fin n)) ℝ :=
  ∑ S : Finset (Fin n),
    C (D.traceCount S : ℝ) * (X (none : Option (Fin n)) ^ (n - S.card) * ∏ i ∈ S, X (Option.some i))

end Polynomials

section Enveloping

variable {n : ℕ}

/-- Projection linear map `env(y)_i = y_i - y_{\bar{i}}` from `ℝ^{[n, \bar{n}]}` to `ℝ^n`. -/
def envLin (n : ℕ) : (SignedElem n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun y i := y (i, true) - y (i, false)
  map_add' y₁ y₂ := by ext i; simp; ring
  map_smul' c y := by ext i; simp; ring

/-- Vertex `2 · 1_X - 1_E ∈ {-1, 1}^n` of a delta-matroid polytope. -/
def deltaVertex (X : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ X then 1 else -1

/-- Indicator vector `1_B ∈ {0, 1}^{[n, \bar{n}]}` of a subset `B ⊆ [n, \bar{n}]`. -/
def setIndicator {α : Type*} [DecidableEq α] (B : Finset α) : α → ℝ :=
  fun s => if s ∈ B then 1 else 0

/-- The matroid base polytope `P(M) = conv {1_B : B basis of M} ⊆ ℝ^{[n, \bar{n}]}`. -/
def basePolytope (M : FinMatroid (SignedElem n)) : Set (SignedElem n → ℝ) :=
  convexHull ℝ {y | ∃ B : Finset (SignedElem n), M.IsBasis B ∧ y = setIndicator B}

/-- The delta-matroid polytope `P(D) = conv {2·1_X - 1_E : X ∈ F} ⊆ ℝ^n`. -/
def deltaPolytope (D : DeltaMatroid n) : Set (Fin n → ℝ) :=
  convexHull ℝ {x | ∃ X ∈ D.feasible, x = deltaVertex X}

/-- A matroid `M` on `[n, \bar{n}]` is an enveloping matroid of `D` if `env(P(M)) = P(D)`. -/
def IsEnvelopingMatroid (D : DeltaMatroid n) (M : FinMatroid (SignedElem n)) : Prop :=
  envLin n '' basePolytope M = deltaPolytope D

/-- A matroid `M` on `[n, \bar{n}]` is a sheltering matroid of `D` if `M` agrees with `D`
on independence of every admissible set. -/
def IsShelteringMatroid (D : DeltaMatroid n) (M : FinMatroid (SignedElem n)) : Prop :=
  ∀ S : Finset (SignedElem n), IsAdmissible S → (M.Indep S ↔ D.IsIndep S)

end Enveloping

end DeltaMatroidULC

open DeltaMatroidULC

set_option warn.sorry false

/-- Theorem 1 (Multimatroids): For every multimatroid `M` on `Ω` with `n` nonempty skew classes,
every `q ∈ [0, 1]`, and arbitrary nonnegative weights `w ≥ 0`, the degree-`n` omitted-class
weighted `q`-polynomial `G_{M, q, w}` is Lorentzian, and for `n ≥ 2` its Hessian at every
strictly positive point has exactly one positive eigenvalue. -/
theorem multimatroid_weighted_lorentzian_thm :
    ∀ {n : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω] (M : Multimatroid n Ω)
      {q : ℝ}, 0 ≤ q → q ≤ 1 → ∀ {w : Ω → ℝ}, (∀ s, 0 ≤ w s) →
      IsLorentzian n (multimatroidPoly M q w) ∧
      (2 ≤ n → ∀ v : Option (Fin n) → ℝ, (∀ a, 0 < v a) →
        ExactlyOnePosEig (hessianAt (multimatroidPoly M q w) v)) := by sorry

/-- Theorem 1 (Delta-matroids) and exact specializations: For every delta-matroid `D`, every
`q ∈ [0, 1]`, and arbitrary nonnegative sign weights `w ≥ 0`, the degree-`n` omitted-pair
weighted `q`-polynomial `G_{D, q, w}` is Lorentzian (with exactly one positive Hessian
eigenvalue at every strictly positive point for `n ≥ 2`). At `q = 0` and `w = 1`, it equals
`∑_{A ⊆ E} b_A z^{|A|} x^{E \ A}` and specializes at `x_i = u` to `∑_k a_k z^k u^{n - k}`. -/
theorem delta_matroid_weighted_lorentzian_thm :
    ∀ {n : ℕ} (D : DeltaMatroid n),
      (∀ {q : ℝ}, 0 ≤ q → q ≤ 1 → ∀ {w : SignedElem n → ℝ}, (∀ s, 0 ≤ w s) →
        let G := omittedPoly (fun A =>
          ∑ S ∈ (admissibleSets n).filter (fun S => pi S = A),
            q ^ (D.nu S) * ∏ s ∈ S, w s)
        IsLorentzian n G ∧
        (2 ≤ n → ∀ v : Option (Fin n) → ℝ, (∀ a, 0 < v a) →
          ExactlyOnePosEig (hessianAt G v))) ∧
      omittedPoly (fun A =>
        ∑ S ∈ (admissibleSets n).filter (fun S => pi S = A),
          (0 : ℝ) ^ (D.nu S) * ∏ _s ∈ S, (1 : ℝ)) =
        omittedPoly (fun A => (D.traceCount A : ℝ)) ∧
      (∀ z u : ℝ,
        MvPolynomial.eval (fun a : Option (Fin n) => match a with | none => z | Option.some _ => u)
          (omittedPoly (fun A => (D.traceCount A : ℝ))) =
        ∑ k ∈ Finset.range (n + 1), (D.indepCount k : ℝ) * z ^ k * u ^ (n - k)) := by sorry

/-- Corollary 1.1: Unconditional resolution of all three parts of Larson's Conjecture 1.5
for arbitrary delta-matroids and multimatroids, together with weighted ultra-log-concavity
for all `q ∈ [0, 1]` and `w ≥ 0`, and sharp equality characterizations for single-feasible-set
and full-cube delta-matroids. -/
theorem larson_conjecture_delta_and_multimatroid :
    (∀ {n : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω] (M : Multimatroid n Ω)
      {q : ℝ}, 0 ≤ q → q ≤ 1 → ∀ {w : Ω → ℝ}, (∀ s, 0 ≤ w s) →
      ∀ {k : ℕ}, 1 ≤ k → k ≤ n - 1 →
        (k : ℝ) * ((n - k : ℕ) : ℝ) * (multimatroidAK M q w k) ^ 2 ≥
          ((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) *
            multimatroidAK M q w (k - 1) * multimatroidAK M q w (k + 1)) ∧
    (∀ {n : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω] (M : Multimatroid n Ω)
      {k : ℕ}, 1 ≤ k → k ≤ n - 1 →
        let a : ℕ → ℝ := fun j => (M.indepCount j : ℝ)
        (a k) ^ 2 ≥ ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) * a (k + 1) * a (k - 1) ∧
        (a k) ^ 2 ≥ ((2 * n - k + 1 : ℕ) : ℝ) / ((2 * n - k : ℕ) : ℝ) *
          (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1) ∧
        (a k) ^ 2 ≥ ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) *
          (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1)) ∧
    (∀ {n : ℕ} (D : DeltaMatroid n) {k : ℕ}, 1 ≤ k → k ≤ n - 1 →
      let a : ℕ → ℝ := fun j => (D.indepCount j : ℝ)
      (a k) ^ 2 ≥ ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) * a (k + 1) * a (k - 1) ∧
      (a k) ^ 2 ≥ ((2 * n - k + 1 : ℕ) : ℝ) / ((2 * n - k : ℕ) : ℝ) *
        (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1) ∧
      (a k) ^ 2 ≥ ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) *
        (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1) ∧
      (k + 1) * (n - k + 1) * D.indepCount (k - 1) * D.indepCount (k + 1) ≤
        k * (n - k) * (D.indepCount k) ^ 2) ∧
    (∀ {n : ℕ} (D : DeltaMatroid n), D.feasible.card = 1 →
      (∀ k, D.indepCount k = Nat.choose n k) ∧
      ∀ k, 1 ≤ k → k ≤ n - 1 →
        k * (n - k) * (D.indepCount k) ^ 2 =
          (k + 1) * (n - k + 1) * D.indepCount (k - 1) * D.indepCount (k + 1)) ∧
    (∀ {n : ℕ} (D : DeltaMatroid n), D.feasible = Finset.univ →
      (∀ k, D.indepCount k = 2 ^ k * Nat.choose n k) ∧
      ∀ k, 1 ≤ k → k ≤ n - 1 →
        k * (n - k) * (D.indepCount k) ^ 2 =
          (k + 1) * (n - k + 1) * D.indepCount (k - 1) * D.indepCount (k + 1)) := by sorry

/-- Theorem 2: Necessity of omitted-pair variable placement.
(a) For `n ≥ 2`, the fully signed form `F_D` is Lorentzian (equivalently, its Hessian at every
strictly positive point has exactly one positive eigenvalue) iff `D.feasible` is a face of the
Boolean cube `{0, 1}^n`.
(b) There exists an enveloped delta-matroid `D` on `10` elements with independent-set counts
`(1, 20, 178, 922, 3044, 6602, 9470, 8878, 5227, 1754, 256)` whose selected-pair polynomial
`P_D` is not Lorentzian and whose undifferentiated Hessian fails `AtMostOnePosEig` at a
strictly positive point. -/
theorem variable_placement_obstructions :
    (∀ {n : ℕ}, 2 ≤ n → ∀ (D : DeltaMatroid n),
      (IsLorentzian n (signedPoly D) ↔ IsCubeFace D.feasible) ∧
      ((∀ v : Option (SignedElem n) → ℝ, (∀ a, 0 < v a) →
        ExactlyOnePosEig (hessianAt (signedPoly D) v)) ↔ IsCubeFace D.feasible)) ∧
    (∃ D : DeltaMatroid 10,
      (∃ M : FinMatroid (SignedElem 10), IsEnvelopingMatroid D M) ∧
      (D.indepCount 0 = 1 ∧ D.indepCount 1 = 20 ∧ D.indepCount 2 = 178 ∧
        D.indepCount 3 = 922 ∧ D.indepCount 4 = 3044 ∧ D.indepCount 5 = 6602 ∧
        D.indepCount 6 = 9470 ∧ D.indepCount 7 = 8878 ∧ D.indepCount 8 = 5227 ∧
        D.indepCount 9 = 1754 ∧ D.indepCount 10 = 256) ∧
      ¬ IsLorentzian 10 (selectedPoly D) ∧
      (∃ v : Option (Fin 10) → ℝ, (∀ a, 0 < v a) ∧
        ¬ AtMostOnePosEig (hessianAt (selectedPoly D) v))) := by sorry

/-- Section 5 benchmark four-element examples:
(a) Morales's non-normal delta-matroid (all even subsets of `Fin 4` together with `{3}`)
has independent-set counts `(1, 8, 24, 32, 9)` and admits a 63-basis enveloping matroid.
(b) Duchamp's 9-set delta-matroid on `Fin 4` has independent-set counts `(1, 8, 24, 29, 9)`
and admits neither a sheltering nor an enveloping matroid, and the same holds for every
twist of Duchamp's delta-matroid. -/
theorem morales_enveloped_and_duchamp_nonsheltered :
    (∀ D : DeltaMatroid 4,
      D.feasible = Finset.univ.filter (fun X : Finset (Fin 4) => Even X.card ∨ X = {3}) →
      (D.indepCount 0 = 1 ∧ D.indepCount 1 = 8 ∧ D.indepCount 2 = 24 ∧
        D.indepCount 3 = 32 ∧ D.indepCount 4 = 9) ∧
      ∃ M : FinMatroid (SignedElem 4),
        IsEnvelopingMatroid D M ∧ (Finset.univ.filter M.IsBasis).card = 63) ∧
    (∀ D : DeltaMatroid 4,
      D.feasible = {∅, {3}, {1, 2}, {0, 2}, {0, 1}, {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2, 3}} →
      (D.indepCount 0 = 1 ∧ D.indepCount 1 = 8 ∧ D.indepCount 2 = 24 ∧
        D.indepCount 3 = 29 ∧ D.indepCount 4 = 9) ∧
      (¬ ∃ M : FinMatroid (SignedElem 4), IsShelteringMatroid D M) ∧
      (¬ ∃ M : FinMatroid (SignedElem 4), IsEnvelopingMatroid D M) ∧
      (∀ T : Finset (Fin 4), ∀ D₁ : DeltaMatroid 4,
        D₁.feasible = D.feasible.image (fun X => symmDiff X T) →
        (¬ ∃ M : FinMatroid (SignedElem 4), IsShelteringMatroid D₁ M) ∧
        (¬ ∃ M : FinMatroid (SignedElem 4), IsEnvelopingMatroid D₁ M))) := by sorry
