module

public import Mathlib.Analysis.Matrix.Order

/-!
# A rational IPT channel of index three in dimension ten

Statements for [the dimension-ten construction](https://doi.org/10.5281/zenodo.25113569).
We use the unnormalized Choi matrix, with the input index first. Both partial
transposes fix this matrix (IPT), so it stays positive semidefinite under
partial transpose (PPT). Powers count repeated applications of a single map.

One real channel and its complexification share a rational witness. It pairs
nonnegatively with product projectors over either field and to minus one with
each square's Choi matrix. The cubes break entanglement for all finite
reference systems.
-/

@[expose] public section

namespace QCh
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

/-- The basis indices of the ten-dimensional system. -/
abbrev D := Fin 10

/-- An input index followed by an output index. -/
abbrev Cell := D × D

/-- Matrices on the system. -/
abbrev Mat (R : Type) := Matrix D D R

/-- Matrices on two copies of the system. -/
abbrev Big (R : Type) := Matrix Cell Cell R

/-- Linear endomorphisms of the matrix space. The channel laws are imposed by `CPTP`. -/
abbrev Chan (K : Type) [instK : Field K] := Mat K →ₗ[K] Mat K

variable {K : Type} [instK : RCLike K]

/-- The outer product of a vector with its adjoint, without normalization. -/
def proj {ι : Type} (x : ι → K) := vecMulVec x (star x)

/-- A product of two such outer products. -/
def atom (u v : D → K) := kroneckerMap (fun x y => x * y) (proj u) (proj v)

/-- The cone of finite sums of nonnegatively weighted product projectors. -/
inductive Sep : Big K → Prop where
  | zero : Sep 0
  | pure (u v : D → K) : Sep (atom u v)
  | add {A B} : Sep A → Sep B → Sep (A+B)
  | scale {c : ℝ} {A} : 0 ≤ c → Sep A → Sep (c • A)

/-- Partial transpose on the input, without conjugation. -/
def pt₁ (C : Big K) : Big K := Matrix.of fun u v => C (v.1,u.2) (u.1,v.2)

/-- Partial transpose on the output, without conjugation. -/
def pt₂ (C : Big K) : Big K := Matrix.of fun u v => C (u.1,v.2) (v.1,u.2)

/-- The input block indexed by `(i,j)` is the image of the matrix unit Eᵢⱼ. -/
def choi (P : Chan K) : Big K :=
  Matrix.of fun u v => P (Matrix.single u.1 v.1 1) u.2 v.2

/-- Reconstruct the map from its Choi matrix by linearity. -/
def act (C : Big K) : Chan K where
  toFun X := Matrix.of fun a b => ∑ i, ∑ j, X i j * C (i,a) (j,b)
  map_add' X Y := by ext i j; simp [add_mul, sum_add_distrib]
  map_smul' c X := by ext i j; simp [mul_sum, mul_assoc]

/-- Entrywise inclusion of real matrices into complex matrices. -/
def cx {n : Type} [ft : Fintype n] [deq : DecidableEq n] : Matrix n n ℝ →+* Matrix n n ℂ :=
  Complex.ofRealHom.mapMatrix

/-- Apply the map to each block, leaving the reference system unchanged. -/
def amplify {n : ℕ} (P : Chan K) (A : Matrix (Fin n × D) (Fin n × D) K) :
    Matrix (Fin n × D) (Fin n × D) K :=
  Matrix.of fun u v => P (Matrix.of fun i j => A (u.1,i) (v.1,j)) u.2 v.2

/-- All finite amplifications preserve positive semidefiniteness. -/
def CompletelyPositive (P : Chan K) :=
  ∀ (n : ℕ) (A : Matrix (Fin n × D) (Fin n × D) K), A.PosSemidef → (amplify P A).PosSemidef

/-- Complete positivity and trace preservation on all matrices. -/
def CPTP (P : Chan K) :=
  CompletelyPositive P ∧ ∀ X, trace (P X) = trace X

/-- A channel with positive definite Choi matrix fixed by both partial transposes.
The last two fields state the PPT conditions explicitly. -/
structure ChannelProperties {K : Type} [instK : RCLike K] (P : Chan K) : Prop where
  pd : (choi P).PosDef
  cptp : CPTP P
  input : pt₁ (choi P) = choi P
  output : pt₂ (choi P) = choi P
  ppt₁ : (pt₁ (choi P)).PosSemidef
  ppt₂ : (pt₂ (choi P)).PosSemidef

/-- The input-first Choi matrix of an iterated channel. -/
def powerChoi (P : Chan K) (n : ℕ) : Big K :=
  Matrix.of fun u v => (P : Mat K → Mat K)^[n] (Matrix.single u.1 v.1 1) u.2 v.2

/-- For every finite reference dimension, every positive semidefinite input
gives a finite sum of tensor products of positive semidefinite matrices. -/
def BreaksEntanglement (P : Chan K) :=
  ∀ (n : ℕ) (A : Matrix (Fin n × D) (Fin n × D) K), A.PosSemidef →
    ∃ (ι : Type) (_ft : Fintype ι) (X : ι → Matrix (Fin n) (Fin n) K) (Y : ι → Mat K),
      (∀ i, (X i).PosSemidef) ∧ (∀ i, (Y i).PosSemidef) ∧
        amplify P A = ∑ i, kroneckerMap (fun x y => x * y) (X i) (Y i)

/-- Embed the real Choi coefficients in ℂ and extend complex linearly. -/
def complexify (P : Chan ℝ) : Chan ℂ := act (cx (choi P))

/-- The image of each matrix unit has rational entries. -/
def RationalEntries (P : Chan K) : Prop :=
  ∀ i j a b, ∃ q : ℚ, P (Matrix.single i j 1) a b = (q : K)

/-- A Hermitian witness with nonnegative trace pairing on every product projector.
Over ℂ, the inequality requires a real value with nonnegative real part. -/
def BlockPositive (W : Big K) : Prop :=
  W.IsHermitian ∧ ∀ u v : D → K, 0 ≤ trace (W * atom u v)

/-- The square has entangled Choi matrix, the cube has separable Choi matrix,
and three is the least positive entanglement-breaking exponent. -/
structure ExactIndexThree (P : Chan K) : Prop where
  square : ¬ Sep (powerChoi P 2)
  cube : Sep (powerChoi P 3)
  least : IsLeast {n : ℕ | 0 < n ∧ BreaksEntanglement (P ^ n)} 3

end
end QCh

open QCh Matrix
open scoped ComplexOrder
noncomputable section

set_option warn.sorry false

/-- One rational channel and one rational witness certify index three over both fields. -/
theorem dim10_ipt2_real_and_complex :
    ∃ (P : Chan ℝ) (W : Big ℝ),
      RationalEntries P ∧ ChannelProperties P ∧
      RationalEntries (complexify P) ∧ ChannelProperties (complexify P) ∧
      (∀ X, complexify P (cx X) = cx (P X)) ∧
      (∀ i j, ∃ q : ℚ, W i j = (q : ℝ) ∧ cx W i j = (q : ℂ)) ∧
      BlockPositive W ∧ BlockPositive (cx W) ∧
      trace (W * powerChoi P 2) = -1 ∧
      trace (cx W * powerChoi (complexify P) 2) = -1 ∧
      ExactIndexThree P ∧ ExactIndexThree (complexify P) := by sorry

/-- A real PPT channel whose square fails to break entanglement. -/
theorem dim10_ppt2_disproved_real :
    ∃ P : Chan ℝ, RationalEntries P ∧ ChannelProperties P ∧
      ¬ BreaksEntanglement (P ^ 2) ∧ ExactIndexThree P := by sorry

/-- A complex PPT channel whose square fails to break entanglement. -/
theorem dim10_ppt2_disproved_complex :
    ∃ P : Chan ℂ, RationalEntries P ∧ ChannelProperties P ∧
      ¬ BreaksEntanglement (P ^ 2) ∧ ExactIndexThree P := by sorry

end
