module

public import PFRLogM.Mixed
public import PFRLogM.Conclusions

@[expose] public section

namespace PFRLogM
noncomputable section
open scoped Pointwise
universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]

namespace Ternary

set_option maxHeartbeats 2000000 in
/-- Exact elimination in unscaled entropy units. All coefficients are rational. -/
theorem certificate (h k a d u v w z t z' t' kp km mp mm : ℝ)
    (budget : w+z'+t' ≤ 3*(h+k))
    (ez : 0 ≤ z'-z) (_et : 0 ≤ t'-t)
    (d₁ : k-rate*(u-h) ≤ w-u)
    (d₂ : k-rate*(a+d-2*h) ≤ z-(v-u))
    (d₃ : k-rate*(v-2*h) ≤ t-(3*h-v))
    (step₁ : transition k z' (2*u-w-(z'-z)) (z'-z)
      (2*u-w-(z'-z)-h+2*k) (a+d-2*h+z'-(v-u)))
    (step₂ : transition k t' (2*(v-u)-z-(t'-t)) (t'-t)
      (a+d-2*h+(v-u)-(2*(v-u)-z-(t'-t))) (h+2*k-t'))
    (hp : k+(1-rate)*(a-h) ≤ kp)
    (hm : k+(1-rate)*(d-h) ≤ km)
    (hs : kp+km ≤ 4*k)
    (hp' : kp+(a-h) ≤ 2*mp)
    (hm' : km+(d-h) ≤ 2*mm)
    (h₁ : k+(1-rate)*mp ≤ w-h)
    (h₂ : k+(1-rate)*mm ≤ t+2*v-5*h)
    (hd : k ≤ d-h) : k ≤ 0 := by
  unfold transition at step₁ step₂
  unfold rate at d₁ d₂ d₃ step₁ step₂ hp hm h₁ h₂
  linarith only [budget,ez,d₁,d₂,d₃,add_le_add step₁ step₂,hp,hm,hs,hp',hm',h₁,h₂,hd]

theorem extremal_zero (ht : HasTorsion 3 G) {τ : Dist G → ℝ} {X Y : Dist G}
    (a : Extremal τ rate X Y) : D X Y = 0 := by
  obtain ⟨he,hf,h₁,h₂⟩ := ternary_transitions ht a
  obtain ⟨d₁,d₂,d₃⟩ := three_tests ht a
  have hb := sum_budget ht X Y
  rw [show H (X.conv Y) = meanH X Y + D X Y by unfold meanH D; ring] at hb
  exact le_antisymm (certificate (meanH X Y) (D X Y) (H2 X Y) (Hd X Y) (H3 X Y) (Ho X Y)
    _ _ _ _ _ _ _ _ _ hb he hf d₁ d₂ d₃ h₁ h₂ (Kp_lower a) (Km_lower a) (K_joint X Y)
    (Mp_sub X Y) (Mm_sub X Y) (mixed_plus a) (mixed_minus ht a) (d_lower a)) (D_nonneg X Y)

end Ternary

theorem ternary_binary (ht : HasTorsion 3 G) : BinaryBound G (747/50) := by
  refine binary_of_extremal (by norm_num) (fun τ X Y h => ?_)
  rw [show ((747/50 : ℝ)⁻¹) = Ternary.rate by unfold Ternary.rate; norm_num] at h
  exact Ternary.extremal_zero ht h

theorem ternary_upper :
    ValidDiagBound.{u} 3 (747/50) ∧ ValidSumBound.{u} 3 (747/50) :=
  BinaryBound.both (by norm_num) (fun _ _ _ ht => ternary_binary ht)

theorem ternary_cover {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (ht : HasTorsion 3 G) {A : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hd : ((A+A).card : ℝ) ≤ K * A.card ∨ ((A-A).card : ℝ) ≤ K * A.card) :
    ∃ (S : AddSubgroup G) (X : Finset G), (Dist.subgroupFinset S).card ≤ A.card ∧
      (X.card : ℝ) ≤ 3 * K ^ (797/50:ℝ) ∧ ∀ a ∈ A, ∃ x ∈ X, a-x ∈ S := by
  have h := cover_both (by decide : 2 ≤ 3) ht ternary_upper hA hd
  have he : maxPrimeFactor 3 = 3 := by simpa using maxPrimeFactor_prime_pow (a := 1) Nat.prime_three le_rfl
  rw [he,show (1+747/50 : ℝ) = 797/50 by norm_num] at h
  exact_mod_cast h

theorem f3_cover {n : ℕ} {A : Finset (Fin n → ZMod 3)} (hA : A.Nonempty) {K : ℝ}
    (hd : ((A+A).card : ℝ) ≤ K * A.card ∨ ((A-A).card : ℝ) ≤ K * A.card) :
    ∃ (S : AddSubgroup (Fin n → ZMod 3)) (X : Finset (Fin n → ZMod 3)),
      (Dist.subgroupFinset S).card ≤ A.card ∧
      (X.card : ℝ) ≤ 3 * K ^ (797/50:ℝ) ∧ ∀ a ∈ A, ∃ x ∈ X, a-x ∈ S := by
  apply ternary_cover _ hA hd
  apply hasTorsion_pi
  intro g
  rw [nsmul_eq_mul, ZMod.natCast_self,zero_mul]

end
end PFRLogM
