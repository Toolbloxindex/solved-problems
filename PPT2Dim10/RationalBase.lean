module

public import PPT2Dim10.Positive

@[expose] public section

namespace QCh
open Matrix Finset
open scoped Kronecker
noncomputable section

def qr {n : Type} [Fintype n] [DecidableEq n] : Matrix n n ℚ →+* Matrix n n ℝ :=
  (algebraMap ℚ ℝ).mapMatrix
@[simp] lemma qr_apply {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℚ) (i j : n) :
    qr A i j = (A i j : ℝ) := rfl
lemma qr_trans {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℚ) :
    qr Aᵀ = (qr A)ᵀ := rfl
lemma qr_scale (A : Big ℚ) (c : ℚ) : qr (c • A) = (c:ℝ) • qr A := by
  ext i j
  simp
lemma qr_tensor (A B : Mat ℚ) : qr (A ⊗ₖ B) = qr A ⊗ₖ qr B := by
  ext i j
  simp

def bQ : Mat ℚ := Matrix.of fun i j => (B i j : ℚ)
def coeffQ (A : Four) : Big ℚ := Matrix.of fun u v => (A u.1 v.1 u.2 v.2 : ℚ)

lemma qr_b : qr bQ = bmat := by
  ext i j
  simp [bQ, bmat, m10]

lemma qr_coeff (A : Four) : qr (coeffQ A) = big A := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [coeffQ]

lemma qr_inv : qr bQ⁻¹ = bmat⁻¹ := by
  have hb : IsUnit bQ.det := by
    rw [isUnit_iff_ne_zero]
    intro h
    have e := (isUnit_iff_isUnit_det bmat).mp B_unit
    rw [← qr_b] at e
    have g : (qr bQ).det = (algebraMap ℚ ℝ) bQ.det := (RingHom.map_det _ _).symm
    rw [g, h, map_zero] at e
    exact e.ne_zero rfl
  apply Eq.symm
  apply Matrix.inv_eq_left_inv
  rw [← qr_b, ← map_mul, nonsing_inv_mul _ hb, map_one]

end
end QCh
