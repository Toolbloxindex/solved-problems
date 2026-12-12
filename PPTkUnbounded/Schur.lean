module
public import PPTkUnbounded.Envelope

/-! The rows matrix sums over the output labels of one question. When its
total is bounded by K, completing a matrix square shows that subtracting
the Gram matrix through the inverse of K leaves a positive remainder. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A I Q : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

lemma RM.inverse {K : M A} (h : RM K) (hp : K.PosDef) : RM (K⁻¹) := by
  choose x eq using h
  let X : Sq A ℚ := Matrix.of x
  let φ : Sq A ℚ →+* M A := (algebraMap ℚ ℝ).mapMatrix
  have he : φ X = K := by ext i j; exact eq i j
  have u : IsUnit X.det := by
    rw [isUnit_iff_ne_zero]
    intro f
    have g := (isUnit_iff_isUnit_det K).mp hp.isUnit
    rw [← he, ← RingHom.map_det, f, map_zero] at g
    exact g.ne_zero rfl
  have e : φ X⁻¹ = K⁻¹ := by
    symm; apply Matrix.inv_eq_left_inv
    rw [← he, ← map_mul, nonsing_inv_mul _ u, map_one]
  rw [← e]
  exact fun i j => ⟨X⁻¹ i j,rfl⟩

def axes (A I : Type) [DecidableEq A] : Matrix A (A × I) ℝ :=
  Matrix.of fun a p => if a = p.1 then 1 else 0

def rows (X : M (A × I)) := axes A I * X

omit [DecidableEq I] in
lemma rows_entry (X : M (A × I)) (a b : A) (j : I) :
    rows X a (b,j) = ∑ i, X (a,i) (b,j) := by
  simp [rows, axes, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [sum_comm]; simp

omit [DecidableEq I] in
lemma rows_total (X : M (A × I)) : rows X * (axes A I)ᵀ = total X := by
  ext a b
  simp [axes, Matrix.mul_apply, Fintype.sum_prod_type, rows_entry, total, Matrix.sum_apply]
  rw [sum_comm]

def rest (K : M A) (X : M (A × I)) := X - (rows X)ᵀ * K⁻¹ * rows X

lemma rest_psd {K : M A} {X : M (A × I)} (h : K.PosDef) (p : X.PosSemidef)
    (l : total X ≤ K) : (rest K X).PosSemidef := by
  let L := (rows X)ᵀ * K⁻¹
  let D := 1 - L * axes A I
  have a : (D * X * Dᵀ).PosSemidef := p.mul_mul_conjTranspose_same D
  have b : (L * (K - total X) * Lᵀ).PosSemidef :=
    (Matrix.le_iff.mp l).mul_mul_conjTranspose_same L
  have inv : L * K = (rows X)ᵀ := by
    rw [show L = (rows X)ᵀ * K⁻¹ from rfl, Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det K).mp h.isUnit), Matrix.mul_one]
  have e : X * (axes A I)ᵀ = (rows X)ᵀ := by rw [rows, transpose_mul, show Xᵀ = X from p.1]
  have d : D * X = X - L * rows X := by
    rw [show D = 1 - L * axes A I from rfl, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc]; rfl
  have f : D * X * (axes A I)ᵀ = (rows X)ᵀ - L * total X := by
    rw [d, Matrix.sub_mul, e, Matrix.mul_assoc, rows_total]
  have id : D * X * Dᵀ + L * (K - total X) * Lᵀ = rest K X := by
    rw [show Dᵀ = 1 - (axes A I)ᵀ * Lᵀ by rw [show D = 1 - L * axes A I from rfl,
      transpose_sub, transpose_one, transpose_mul], Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, f, Matrix.mul_sub L K, inv, sub_add_cancel, d]
    rfl
  rw [← id]
  exact a.add b
