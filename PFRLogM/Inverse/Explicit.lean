module

public import PFRLogM.Inverse.Quant
public import PFRLogM.Inverse.Cover
public import PFRLogM.Inverse.Phase

@[expose] public section

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

def qphase (M : MatrixMap p n) (u x : V p n) : ZMod p := quadPart M x + dot u x

theorem inverse_explicit (hp : 3 ≤ p) {C : ℝ} (hc : 1 ≤ C) (hC : Cover p C)
    {η : ℝ} (hη : 0 < η) (hhalf : η ≤ 1/2) {f : V p n → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : η^8 ≤ cube f) :
    ∃ (M : MatrixMap p n) (u : V p n),
      η^(147 + 5*(Nat.clog 2 p:ℝ) + 1920*C) ≤ ‖𝔼 x, f x * expc (qphase M u x)‖ := by
  let a := η^8/2
  let r := a^4/2
  let K := 16384/r^10
  have ha : 0 < a := by unfold a; positivity
  have hr : 0 < r := by unfold r; positivity
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨M,w,hw⟩ := large_linearMean hf (pair_cover hC) ha hr (by unfold r; ring)
    (by unfold a; linarith)
  obtain ⟨u,he⟩ := phase_sq hp hf M w
  refine ⟨M,u,?_⟩
  have hh : (𝔼 x, f x * expc (qphase M u x)) = ft (chirp f M) u := by
    simp only [ft,qphase,expc_add,chirp,χ,mul_assoc]
  rw [hh]
  obtain ⟨ha',hr',hk'⟩ := k_bound hη hhalf (a := a) (r := r) rfl rfl
  have hR := r_bound (p := p) hc hη hhalf hk.le hk'
  have pp : 0 < p := (Fact.out : p.Prime).pos
  have hh' := (mean_bound hη hhalf ha' hr' (by positivity) hR).trans hw
  have hs := (pow_le_pow_left₀ (by positivity) hh' 3).trans he
  apply le_of_sq_le_sq _ (norm_nonneg _)
  refine le_trans ?_ hs
  rw [← Real.rpow_mul_natCast hη.le,← Real.rpow_mul_natCast hη.le]
  apply Real.rpow_le_rpow_of_exponent_ge hη (by linarith)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 p)]

end
end PFRLogM.Inverse
