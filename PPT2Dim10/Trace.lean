module

public import PPT2Dim10.Statements

@[expose] public section

/-! Marginals, positivity of the square and rational Choi coordinates. -/
namespace QCh
open Matrix
open scoped ComplexOrder
noncomputable section

def outputTrace {K : Type} [AddCommMonoid K] (C : Big K) : Mat K :=
  Matrix.of fun i j => ∑ a, C (i,a) (j,a)

lemma outputTrace_choi {K : Type} [RCLike K] {P : Chan K} (h : CPTP P) :
    outputTrace (choi P) = 1 := by
  ext i j
  change trace (P (Matrix.single i j 1)) = _
  rw [h.2]
  simp [trace, Matrix.one_apply, Matrix.single_apply, ite_and, eq_comm]

theorem partial_trace_real : outputTrace (choi Phi) = 1 := outputTrace_choi cptp_real
theorem partial_trace_complex : outputTrace (choi PhiC) = 1 := outputTrace_choi cptp_complex

lemma square_psd {K : Type} [RCLike K] {P : Chan K} (h : ChannelProperties P) :
    (choi (twice P)).PosSemidef := by
  have e : choi (twice P) = amplify P (choi P) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rfl
  rw [e]
  exact h.cptp.1 10 _ h.pd.posSemidef

lemma square_ipt {K : Type} [RCLike K] {P : Chan K} (h : IPT (choi P)) :
    IPT (choi (twice P)) := by
  rw [twice, choi_comp]
  exact h.contract h

/-- Input-first Choi coordinates over the field of rational numbers. -/
def rationalChoi (P : Chan ℚ) : Big ℚ :=
  Matrix.of fun u v => P (Matrix.single u.1 v.1 1) u.2 v.2

lemma rationalChoi_actQ (C : Big ℚ) : rationalChoi (actQ C) = C := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [rationalChoi, actQ, Matrix.single_apply, ite_and]

theorem choiQ_eq : rationalChoi PhiQ = choiQ := rationalChoi_actQ choiQ

lemma qr_comp {Q : Chan ℚ} {P : Chan ℝ} (h : ∀ X, qr (Q X) = P (qr X)) :
    qr (rationalChoi (Q.comp Q)) = choi (twice P) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have he : qr (Matrix.single i j (1 : ℚ)) = Matrix.single i j 1 := by
    ext r s
    simp [Matrix.single_apply]
    split <;> simp
  change qr (Q (Q (Matrix.single i j 1))) a b = _
  rw [h, h, he]
  rfl

theorem qr_square : qr (rationalChoi (PhiQ.comp PhiQ)) = choi (twice Phi) :=
  qr_comp rational_channel

end
end QCh
