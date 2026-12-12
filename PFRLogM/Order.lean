module

public import PFRLogM.Constants

@[expose] public section

namespace PFRLogM

theorem penalty_continuous {G : Type*} [AddCommGroup G] [Fintype G]
    {τ : Dist G → ℝ} (ht : TwoSidedAdmissible τ) :
    ContinuousOn (liftSimplex τ) (simplex G) := by
  have hn : TwoSidedAdmissible (fun X => -τ X) := by
    refine ⟨fun X g => by rw [ht.trans_inv],?_⟩
    intro ι _ μ
    have hh := ht.cond_bound μ
    unfold condPenalty at hh ⊢
    simp only [mul_neg, Finset.sum_neg_distrib,neg_sub_neg]
    rw [abs_sub_comm]
    exact hh
  rw [continuousOn_iff_lower_upperSemicontinuousOn]
  refine ⟨lowerSemicontinuousOn_admissible ht.toOneSidedAdmissible,?_⟩
  have he : liftSimplex (fun X => -τ X) = fun v => -liftSimplex τ v := by
    funext v
    unfold liftSimplex
    split <;> simp
  have hu := lowerSemicontinuousOn_admissible hn.toOneSidedAdmissible
  rw [he] at hu
  intro v hv y hy
  exact (hu v hv (-y) (neg_lt_neg hy)).mono fun _ h => neg_lt_neg_iff.mp h

/-- Uniform two-sided multiples of log base two, from modulus 16 onwards. -/
theorem logarithmic_order (m : ℕ) (hm : 16 ≤ m) :
    Real.logb 2 m / 4 ≤ B m ∧ B m ≤ 217 * Real.logb 2 m ∧
    Real.logb 2 m / 4 ≤ Bplus m ∧ Bplus m ≤ 217 * Real.logb 2 m := by
  have h₀ : 4 ≤ Real.logb 2 (m:ℝ) := by
    have h := logb2_le_logb2 (show (0:ℝ) < 2^4 by norm_num) (show (2:ℝ)^4 ≤ m by exact_mod_cast hm)
    rw [logb2_two_pow] at h
    norm_num at h
    exact h
  have h₁ : Real.logb 2 m / 4 ≤ Real.logb 2 (Nat.sqrt m) := by
    have hp : 1 ≤ Nat.sqrt m := Nat.sqrt_pos.mpr (by omega)
    have hle : m ≤ (2*Nat.sqrt m)^2 :=
      (Nat.lt_succ_sqrt' m).le.trans (Nat.pow_le_pow_left (by omega) _)
    have hh := logb2_le_logb2 (show (0:ℝ) < m by positivity)
      (show (m:ℝ) ≤ (2*(Nat.sqrt m:ℝ))^2 by exact_mod_cast hle)
    rw [logb2_pow,logb2_mul (by norm_num) (by positivity),Real.logb_self_eq_one (by norm_num)] at hh
    push_cast at hh
    linarith
  have h₂ : 188*(Nat.clog 2 m:ℝ)-73 ≤ 217 * Real.logb 2 m := by
    have hpow := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < m)
    have hh := logb2_lt_logb2 (show (0:ℝ) < 2^(Nat.clog 2 m).pred by positivity)
      (show (2:ℝ)^(Nat.clog 2 m).pred < (m:ℝ) by exact_mod_cast hpow)
    rw [logb2_two_pow] at hh
    have hn : Nat.clog 2 m = (Nat.clog 2 m).pred+1 :=
      (Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide) (by omega : 1 < m))).symm
    rw [hn]
    push_cast
    linarith
  obtain ⟨⟨a,b⟩,c,d⟩ := log_constants (by omega : 2 ≤ m)
  exact ⟨h₁.trans a,b.trans h₂,h₁.trans c,d.trans h₂⟩

end PFRLogM
