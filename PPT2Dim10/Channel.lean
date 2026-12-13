module

public import PPT2Dim10.Choi
public import PPT2Dim10.Seed

@[expose] public section

namespace QCh
open Matrix Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 1200000

abbrev bmat := m10 B
abbrev gain : ℝ := (kap : ℝ)⁻¹
lemma gain_pos : 0 < gain := inv_pos.mpr constants.2.1
lemma left_inv : bmat⁻¹ * bmat = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det bmat).mp B_unit)
lemma right_inv : bmat * bmat⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det bmat).mp B_unit)

def phys (n : ℕ) (C : Big ℝ) := gain^n • localMap (bmat⁻¹)ᵀ bmat C
def Phi : Chan ℝ := gain • ((ad bmat).comp ((act (big L)).comp (ad bmat⁻¹)))

theorem phi_apply (X : Mat ℝ) :
    Phi X = gain • ad bmat (act (big L) (ad bmat⁻¹ X)) := rfl

lemma choi_smul {K : Type} [RCLike K] (c : K) (P : Chan K) :
    choi (c • P) = c • choi P := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [choi]

lemma phys_choi (n : ℕ) (C : Big ℝ) :
    choi (gain^n • ((ad bmat).comp ((act C).comp (ad bmat⁻¹)))) = phys n C := by
  unfold phys
  rw [choi_smul, ← choi_local, transpose_transpose]

theorem choi_phi : choi Phi = phys 1 (big L) := by
  simpa only [pow_one, Phi] using phys_choi 1 (big L)

lemma apply_two (X : Mat ℝ) :
    Phi (Phi X) = gain^2 • ad bmat (act (big square) (ad bmat⁻¹ X)) := by
  rw [phi_apply, phi_apply, map_smul, ad_comp, left_inv, ad_apply 1, Matrix.one_mul,
    transpose_one, Matrix.mul_one, map_smul, map_smul, smul_smul, sq, act_compose]
  rfl

lemma apply_three (X : Mat ℝ) :
    Phi (Phi (Phi X)) = gain^3 • ad bmat (act (big cube) (ad bmat⁻¹ X)) := by
  rw [phi_apply, apply_two, map_smul, ad_comp, left_inv, ad_apply 1, Matrix.one_mul,
    transpose_one, Matrix.mul_one, map_smul, map_smul, smul_smul, pow_succ' gain 2, act_compose]
  rfl

theorem choi_two : choi (twice Phi) = phys 2 (big square) := by
  rw [← phys_choi]
  exact congrArg choi (LinearMap.ext apply_two)

theorem choi_three : choi (thrice Phi) = phys 3 (big cube) := by
  rw [← phys_choi]
  exact congrArg choi (LinearMap.ext apply_three)

lemma trace_ad (Y : Mat ℝ) :
    trace (ad bmat Y) = ∑ i, ∑ j, Y i j * (bmatᵀ * bmat) i j := by
  rw [ad_apply, trace_mul_cycle]
  simp only [trace, diag_apply, Matrix.mul_apply, sum_mul, mul_sum, transpose_apply]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma trace_unscaled (Y : Mat ℝ) :
    trace (ad bmat (act (big L) Y)) = (kap:ℝ) * trace (ad bmat Y) := by
  have he (i j : D) : ∑ a, ∑ b, big L (i,a) (j,b) * (bmatᵀ * bmat) a b =
      (kap : ℝ) * (bmatᵀ * bmat) i j := by
    have e := eq_of_test balance
    have e' := congrArg (fun M : Mat ℝ => M i j) e
    simp only [mat_apply, trZ, total_cast, Int.cast_mul] at e'
    rw [← gram_mat (m := 10) (n := 10) B]
    exact e'
  rw [trace_ad, trace_ad]
  simp only [act_apply, sum_mul, mul_sum]
  have swap (f : D → D → D → D → ℝ) :
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    simpa only [Fintype.sum_prod_type] using
      sum_comm (s := (univ : Finset Cell)) (t := (univ : Finset Cell))
        (f := fun u v => f u.1 u.2 v.1 v.2)
  rw [swap]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [mul_assoc, ← mul_sum, he]
  ring

theorem trace_phi (X : Mat ℝ) : trace (Phi X) = trace X := by
  rw [phi_apply, trace_smul, smul_eq_mul, trace_unscaled, ad_comp, right_inv,
    ad_apply, Matrix.one_mul, transpose_one, Matrix.mul_one, ← mul_assoc,
    inv_mul_cancel₀ constants.2.1.ne', one_mul]

def Fwd : Big ℝ := (bmat⁻¹)ᵀ ⊗ₖ bmat
def Back : Big ℝ := bmatᵀ ⊗ₖ bmat⁻¹

lemma fb : Fwd * Back = 1 := by
  rw [Fwd, Back, ← mul_kronecker_mul, ← transpose_mul, right_inv, transpose_one, one_kronecker_one]
lemma bf : Back * Fwd = 1 := by
  rw [Fwd, Back, ← mul_kronecker_mul, ← transpose_mul, left_inv, transpose_one, one_kronecker_one]

theorem phi_pd : (choi Phi).PosDef := by
  rw [choi_phi]
  have h : IsUnit Fwd := ⟨⟨Fwd, Back, fb, bf⟩, rfl⟩
  have e : (Fwd * big L * Fwdᵀ).PosDef := by
    simpa [star_eq_conjTranspose] using (Matrix.IsUnit.posDef_star_right_conjugate_iff h).mpr lpd
  exact e.smul (pow_pos gain_pos _)

theorem phi_ipt : IPT (choi Phi) := by
  rw [choi_phi]
  exact (lipt.localMap _ _).scale _

end
end QCh
