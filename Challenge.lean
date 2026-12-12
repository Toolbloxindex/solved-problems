module

public import Mathlib.Analysis.Matrix.Order

/-!
# Entanglement-breaking indices of PPT channels

This is the statement for [the real and complex PPT^3 result](https://doi.org/10.5281/zenodo.25118710).
The Choi matrix has the input index first and no dimension factor. PPT means
positive semidefiniteness after partial transpose. Here each partial transpose
even fixes the Choi matrix. Separability uses finite sums over the specified
scalar field, with nonnegative real weights. For complex scalars, `0 ≤ z`
requires a zero imaginary part and a nonnegative real part.

Powers are iterates, starting with the identity at exponent zero. The index is
the least *positive* exponent at which all finite reference systems give
separable outputs. The dimension may depend on the requested index.
-/

@[expose] public section

namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

/-- Square matrices over `K` whose rows and columns are indexed by `A`. -/
abbrev Sq (A K : Type) := Matrix A A K

/-- Linear maps from matrices on `A` to matrices on `B`, over the same field. -/
abbrev Ch (A B K : Type) [Field K] := Sq A K →ₗ[K] Sq B K

/-- Real linear maps between the two spaces of real square matrices. -/
abbrev MapR (A B : Type) := Ch A B ℝ

/-- Matrices on two copies of the system indexed by `D`. -/
abbrev Big (D K : Type) := Sq (D × D) K

/-- A linear endomorphism of the d-by-d matrices. Channel laws are imposed by `ChannelFacts`. -/
abbrev Channel (d : ℕ) (K : Type) [Field K] := Ch (Fin d) (Fin d) K

/-- Matrices on the input and output of a d-dimensional channel, in that order. -/
abbrev ChoiMatrix (d : ℕ) (K : Type) := Big (Fin d) K

section
variable {K A B C : Type} [RCLike K]

/-- The outer product of a vector with its adjoint, without normalization. -/
def proj {ι : Type} (x : ι → K) := vecMulVec x (star x)

/-- The tensor product of the two unnormalized rank-at-most-one positive matrices. -/
def atom (u : A → K) (v : B → K) := proj u ⊗ₖ proj v

/-- The cone of finite nonnegative real combinations of product outer products. -/
inductive Sep : Sq (A × B) K → Prop where
  | zero : Sep 0
  | pure (u : A → K) (v : B → K) : Sep (atom u v)
  | add {X Y} : Sep X → Sep Y → Sep (X+Y)
  | scale {c : ℝ} {X} : 0 ≤ c → Sep X → Sep (c • X)

/-- Partial transpose on the first factor, without conjugation. -/
def pt₁ (X : Sq (A × B) K) := Matrix.of fun u v : A × B => X (v.1,u.2) (u.1,v.2)

/-- Partial transpose on the second factor, without conjugation. -/
def pt₂ (X : Sq (A × B) K) := Matrix.of fun u v : A × B => X (u.1,v.2) (v.1,u.2)

variable [Fintype A] [DecidableEq A]

/-- The unnormalized Choi matrix whose input block `(i,j)` is the image of the matrix unit Eᵢⱼ. -/
def choi (P : Ch A B K) : Sq (A × B) K :=
  Matrix.of fun u v => P (Matrix.single u.1 v.1 1) u.2 v.2

/-- The linear map with Choi matrix `X`, obtained by linear extension from matrix units. -/
def act (X : Sq (A × B) K) : Ch A B K where
  toFun Y := Matrix.of fun a b => ∑ i, ∑ j, Y i j * X (i,a) (j,b)
  map_add' Y Z := by ext; simp [add_mul, sum_add_distrib]
  map_smul' c Y := by ext; simp [mul_sum, mul_assoc]

/-- Apply `P` to every block while leaving the reference factor `C` unchanged. -/
def amplify (P : Ch A B K) (X : Sq (C × A) K) : Sq (C × B) K :=
  Matrix.of fun u v => P (Matrix.of fun i j => X (u.1,i) (v.1,j)) u.2 v.2

/-- Every amplification by a finite reference system preserves positive semidefiniteness. -/
def CompletelyPositive (P : Ch A B K) :=
  ∀ (n : ℕ) (X : Sq (Fin n × A) K), X.PosSemidef → (amplify P X).PosSemidef

/-- Complete positivity and preservation of the trace of every matrix. -/
def CPTP [Fintype B] (P : Ch A B K) :=
  CompletelyPositive P ∧ ∀ X, trace (P X) = trace X

/-- Every positive semidefinite input with any finite reference yields a separable output. -/
def BreaksEntanglement (P : Ch A B K) :=
  ∀ (n : ℕ) (X : Sq (Fin n × A) K), X.PosSemidef → Sep (amplify P X)

/-- The Choi matrix of the n-fold composition, with the identity map at zero. -/
def powerChoi (P : Ch A A K) (n : ℕ) := choi (P ^ n)

/-- Choi separability first holds across the step from `k` to `k+1`, and `k+1` is
the least positive entanglement-breaking exponent in the operational definition. -/
structure ExactIndex {d : ℕ} (P : Ch (Fin d) (Fin d) K) (k : ℕ) : Prop where
  fails : ¬ Sep (powerChoi P k)
  succeeds : Sep (powerChoi P (k+1))
  least : IsLeast {m : ℕ | 0 < m ∧ BreaksEntanglement (P ^ m)} (k+1)

/-- Entrywise inclusion of real matrices into complex matrices as a ring homomorphism. -/
def cx {n : Type} [Fintype n] [DecidableEq n] : Matrix n n ℝ →+* Matrix n n ℂ :=
  Complex.ofRealHom.mapMatrix

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Extend a real map complex linearly by embedding its Choi coefficients in ℂ. -/
def complexify (P : MapR D D) := act (cx (choi P))

end

variable {d : ℕ} {K : Type} [RCLike K]

/-- The entries of every image of a matrix unit lie in the image of ℚ in `K`. -/
def RationalEntries (P : Channel d K) : Prop :=
  ∀ i j a b, ∃ q : ℚ, P (Matrix.single i j 1) a b = (q : K)

/-- A Hermitian matrix with nonnegative quadratic form on every product vector. -/
def BlockPositive (W : ChoiMatrix d K) : Prop :=
  W.IsHermitian ∧ ∀ u v : Fin d → K, 0 ≤ trace (W * (proj u ⊗ₖ proj v))

/-- A rational unital CPTP map with positive definite Choi matrix. Both partial
transposes fix this matrix and are positive semidefinite. -/
structure ChannelFacts (P : Channel d K) : Prop where
  rational : RationalEntries P
  cptp : CPTP P
  unital : P 1 = 1
  definite : (choi P).PosDef
  ipt : pt₁ (choi P) = choi P ∧ pt₂ (choi P) = choi P
  ppt : (pt₁ (choi P)).PosSemidef ∧ (pt₂ (choi P)).PosSemidef

/-- The channel laws, exact index `k+1`, and a rational block-positive witness
whose trace pairing with the Choi matrix at exponent `k` equals minus one. -/
structure Certified (P : Channel d K) (k : ℕ) : Prop extends ChannelFacts P where
  index : ExactIndex P k
  witness : ∃ W : ChoiMatrix d K, BlockPositive W ∧ trace (W * powerChoi P k) = -1 ∧
    ∀ i j, ∃ q : ℚ, W i j = (q : K)

end
end PPT

open PPT Matrix
open scoped ComplexOrder
noncomputable section

-- Only the seven Challenge statements below have intentional proof holes.
set_option warn.sorry false

/-- For every k, a real channel and its complexification both have index k+1. -/
theorem simultaneous_index (k : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Channel d ℝ,
      Certified P k ∧ Certified (complexify P) k ∧
      ∀ X, complexify P (cx X) = cx (P X) := by sorry

/-- For k at least three, both maps are unital with positive definite Choi matrices. -/
theorem unital_posdef_unbounded_index (k : ℕ) (_hk : 3 ≤ k) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Channel d ℝ,
      Certified P k ∧ Certified (complexify P) k ∧
      P 1 = 1 ∧ complexify P 1 = 1 ∧
      (choi P).PosDef ∧ (choi (complexify P)).PosDef := by sorry

/-- Real PPT channels attain every exact index k+1 for k at least three. -/
theorem pptk_unbounded_index_real (k : ℕ) (hk : 3 ≤ k) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Channel d ℝ, Certified P k ∧
      ¬ Sep (powerChoi P k) ∧ Sep (powerChoi P (k+1)) ∧
      IsLeast {m : ℕ | 0 < m ∧ BreaksEntanglement (P ^ m)} (k+1) := by sorry

/-- Complexifications of real PPT channels attain every exact index k+1 for k at least three. -/
theorem pptk_unbounded_index_complex (k : ℕ) (hk : 3 ≤ k) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Channel d ℂ, Certified P k ∧
      (∃ R : Channel d ℝ, Certified R k ∧ P = complexify R) ∧
      ¬ Sep (powerChoi P k) ∧ Sep (powerChoi P (k+1)) ∧
      IsLeast {m : ℕ | 0 < m ∧ BreaksEntanglement (P ^ m)} (k+1) := by sorry

/-- A real PPT channel fails to break entanglement at the third power and has index four. -/
theorem ppt3_disproved_real :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Channel d ℝ, Certified P 3 ∧
      ¬ Sep (powerChoi P 3) ∧ ¬ BreaksEntanglement (P ^ 3) ∧
      Sep (powerChoi P 4) ∧ IsLeast {m : ℕ | 0 < m ∧ BreaksEntanglement (P ^ m)} 4 := by sorry

/-- A complex PPT channel fails to break entanglement at the third power and has index four. -/
theorem ppt3_disproved_complex :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Channel d ℂ, Certified P 3 ∧
      ¬ Sep (powerChoi P 3) ∧ ¬ BreaksEntanglement (P ^ 3) ∧
      Sep (powerChoi P 4) ∧ IsLeast {m : ℕ | 0 < m ∧ BreaksEntanglement (P ^ m)} 4 := by sorry

/-- For each exponent N, one real channel and its complexification both fail at N. -/
theorem no_uniform_eb_bound (N : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Channel d ℝ,
      Certified P N ∧ Certified (complexify P) N ∧
      ¬ BreaksEntanglement (P ^ N) ∧ ¬ BreaksEntanglement (complexify P ^ N) ∧
      ¬ Sep (powerChoi P N) ∧ ¬ Sep (powerChoi (complexify P) N) := by sorry

end
