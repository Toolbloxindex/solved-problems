module

public import PPT2Dim10.RationalBase

@[expose] public section

namespace QCh
open Matrix Finset
open scoped Kronecker
noncomputable section

def gainQ : ℚ := (kap : ℚ)⁻¹
def conjQ (c : ℚ) (X Y : Mat ℚ) (A : Four) : Big ℚ :=
  c • ((X ⊗ₖ Y) * coeffQ A * (X ⊗ₖ Y)ᵀ)
def choiQ := conjQ gainQ (bQ⁻¹)ᵀ bQ L

def actQ (C : Big ℚ) : Chan ℚ where
  toFun X := Matrix.of fun a b => ∑ i, ∑ j, X i j * C (i,a) (j,b)
  map_add' X Y := by ext; simp [add_mul, sum_add_distrib]
  map_smul' c X := by ext; simp [mul_sum, mul_assoc]
def PhiQ := actQ choiQ

def scoreQ : ℚ := trace (coeffQ pulled * coeffQ square)
def WQ := conjQ (-(gainQ^2 * scoreQ))⁻¹ bQ (bQ⁻¹)ᵀ pulled

lemma qr_conj (c : ℚ) (X Y : Mat ℚ) (A : Four) :
    qr (conjQ c X Y A) = (c:ℝ) • localMap (qr X) (qr Y) (big A) := by
  rw [conjQ, qr_scale, map_mul, map_mul, qr_trans, qr_tensor, qr_coeff, localMap]

lemma qr_gain : (gainQ : ℝ) = gain := by
  rw [gainQ, Rat.cast_inv, Rat.cast_intCast]

theorem rational_choi : qr choiQ = choi Phi := by
  rw [choiQ, qr_conj, qr_trans, qr_inv, qr_b, qr_gain, choi_phi, phys, pow_one]

lemma qr_act (C : Big ℚ) (X : Mat ℚ) : qr (actQ C X) = act (qr C) (qr X) := by
  ext i j
  simp [actQ, act_apply]

theorem rational_channel (X : Mat ℚ) : qr (PhiQ X) = Phi (qr X) := by
  rw [PhiQ, qr_act, rational_choi, act_choi]

lemma qr_score (A B : Four) :
    (↑(trace (coeffQ A * coeffQ B)) : ℝ) = trace (big A * big B) := by
  have ht (X : Big ℚ) : (↑X.trace : ℝ) = trace (qr X) := by simp [trace]
  rw [ht, map_mul, qr_coeff, qr_coeff]

lemma qr_scalar (c d : ℚ) : (↑((-(c^2 * d))⁻¹) : ℝ) = (-((c:ℝ)^2 * (d:ℝ)))⁻¹ := by
  simp only [Rat.cast_inv, Rat.cast_neg, Rat.cast_mul, Rat.cast_pow]

theorem rational_witness : qr WQ = W := by
  have e : (scoreQ : ℝ) = score := qr_score pulled square
  rw [WQ, qr_conj, qr_b, qr_trans, qr_inv, qr_scalar, qr_gain, e, W, raw]

end
end QCh
