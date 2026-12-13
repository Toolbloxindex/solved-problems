module

public import PPT2Dim10.Rational
public import PPT2Dim10.Cube
public import PPT2Dim10.Pairing

@[expose] public section

namespace QCh
open Matrix
open scoped Kronecker ComplexOrder
noncomputable section

/-- All four channel properties in Choi coordinates. -/
structure ChannelProperties {K : Type} [instK : RCLike K] (P : Chan K) : Prop where
  pd : (choi P).PosDef
  cptp : CPTP P
  input : pt₁ (choi P) = choi P
  output : pt₂ (choi P) = choi P
  ppt₁ : (pt₁ (choi P)).PosSemidef
  ppt₂ : (pt₂ (choi P)).PosSemidef

theorem channel_real : ChannelProperties Phi :=
  ⟨phi_pd, cptp_real, phi_ipt.eq.1, phi_ipt.eq.2,
    phi_ipt.eq.1.symm ▸ phi_pd.posSemidef, phi_ipt.eq.2.symm ▸ phi_pd.posSemidef⟩

theorem channel_complex : ChannelProperties PhiC :=
  ⟨phiC_pd, cptp_complex, phiC_ipt.eq.1, phiC_ipt.eq.2,
    phiC_ipt.eq.1.symm ▸ phiC_pd.posSemidef, phiC_ipt.eq.2.symm ▸ phiC_pd.posSemidef⟩

lemma block_quadratic (h : Block W) (u v : D → ℝ) :
    0 ≤ prodVec u v ⬝ᵥ W *ᵥ prodVec u v := by
  have g := h u v
  rwa [atom_eq, trace_proj, star_trivial] at g

lemma complex_quadratic (h : Block W) (u v : D → ℂ) :
    0 ≤ (star (prodVec u v) ⬝ᵥ WC *ᵥ prodVec u v).re := by
  have g := block_complex W_ipt h u v
  rw [atom_eq, trace_proj] at g
  exact g

private lemma complex_trace_of {C : Big ℝ} (t : IPT C) (g : Block C) {M : Big ℂ} (h : Sep M) :
    0 ≤ trace (cx C * M) := by
  induction h with
  | zero => rw [mul_zero, trace_zero]
  | pure u v =>
    have e := block_complex t g u v
    rw [pair_real t, Complex.ofReal_re] at e
    rw [pair_real t]
    exact Complex.zero_le_real.mpr e
  | add _ _ h k => rw [mul_add, trace_add]; exact add_nonneg h k
  | scale h _ ih =>
    rw [Matrix.mul_smul, trace_smul, Complex.real_smul]
    exact mul_nonneg (Complex.zero_le_real.mpr h) ih

lemma complex_trace (g : Block W) {M : Big ℂ} (h : Sep M) :
    0 ≤ trace (WC * M) :=
  complex_trace_of W_ipt g h

lemma pair_lift (h : trace (W * choi (twice Phi)) = -1) :
    trace (WC * choi (twice PhiC)) = -1 := by
  rw [WC, choi_twoC, ← map_mul, cx_trace, h]
  simp

lemma negative_real_excludes (h : Block W) (e : trace (W * choi (twice Phi)) = -1) :
    ¬ Sep (choi (twice Phi)) := by
  intro s
  have ht := nonneg_real h s
  rw [e] at ht
  norm_num at ht

lemma negative_complex_excludes (h : Block W) (e : trace (WC * choi (twice PhiC)) = -1) :
    ¬ Sep (choi (twice PhiC)) := by
  intro s
  have ht : 0 ≤ (trace (WC * choi (twice PhiC))).re := nonneg_complex h W_ipt s
  rw [e] at ht
  norm_num at ht

lemma cube_lift (s : Sep (choi (thrice Phi))) : Sep (choi (thrice PhiC)) := by
  rw [choi_threeC]
  exact s.cx

theorem qr_complex_channel (X : Mat ℚ) : cx (qr (PhiQ X)) = PhiC (cx (qr X)) := by
  rw [phiC_extends, rational_channel]

theorem qr_complex_witness : cx (qr WQ) = WC := by rw [rational_witness]; rfl

end
end QCh
