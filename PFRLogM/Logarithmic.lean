module

public import PFRLogM.ShearBounds
public import PFRLogM.Conclusions
public import PFRLogM.Lower

@[expose] public section

/-!
The two shear estimates, the grid projections and the digit masks imply
incompatible bounds at positive distance. The strict numerical inequality is
proved at the reciprocal of the stated coefficient for all L at least one.
-/

namespace PFRLogM
noncomputable section
open scoped Pointwise
universe u

variable {G : Type u} [AddCommGroup G] [Fintype G] {m : ℕ}

def logCoeff (m : ℕ) : ℝ := 188 * (Nat.clog 2 m : ℝ) - 73

theorem logCoeff_min (hm : 2 ≤ m) : 115 ≤ logCoeff m := by
  have hh : (1:ℝ) ≤ Nat.clog 2 m := by exact_mod_cast (show 1 ≤ Nat.clog 2 m from
    Nat.clog_pos (by decide) hm)
  unfold logCoeff
  linarith

theorem log_certificate (L : ℝ) (hL : 1 ≤ L) :
    let q := (188*L-73)⁻¹
    (106+9*q)*q*(7*L-3) < (4-18*q)*(1-q*(2*L+1)) := by
  intro q
  have hb : 0 < 188*L - 73 := by linarith
  unfold q
  field_simp
  nlinarith [sq_nonneg (L-1)]

theorem log_extremal_zero (hm : 2 ≤ m) (ht : HasTorsion m G)
    (τ : Dist G → ℝ) (X Y : Dist G) (a : Extremal τ (logCoeff m)⁻¹ X Y) : D X Y = 0 := by
  let : NeZero m := ⟨by omega⟩
  let L : ℝ := Nat.clog 2 m
  let q := (logCoeff m)⁻¹
  let k := D X Y
  let R := grid m X
  let T := grid m Y
  let M := meanH R.fst T.fst
  let t := M - meanH X Y
  let j := 2*M - meanH R T
  have hq : q ≤ 1 := inv_le_one_of_one_le₀ (by linarith [logCoeff_min hm] : 1 ≤ logCoeff m)
  have hqp : 0 < q := a.pos
  have hL : 1 ≤ L := by
    unfold L
    exact_mod_cast (show 1 ≤ Nat.clog 2 m from Nat.clog_pos (by decide) hm)
  have hk : 0 ≤ k := D_nonneg X Y
  by_contra hn
  have hkp : 0 < k := lt_of_le_of_ne hk (Ne.symm hn)
  have hden : 0 < 1 - q*(2*L+1) := by
    rw [sub_pos,inv_mul_lt_iff₀ (show 0 < logCoeff m by linarith [logCoeff_min hm])]
    change 2*L+1 < (188*L-73)*1
    linarith
  let K := k / (1 - q*(2*L+1))
  have hK : 0 < K := div_pos hkp hden
  have he : K * (1 - q*(2*L+1)) = k := div_mul_cancel₀ _ hden.ne'
  have hmask : t ≤ (7*L-3)*K := grid_mask hm a hK.le (by
    change k + q*((2*L+1)*K) ≤ K
    linarith only [he])
  obtain ⟨h₁,h₂⟩ := grid_projections hm a
  obtain ⟨htn,hj,hd,hc⟩ := grid_information hm ht a
  have hs := second_shear a hq hk R T (shear_symmetry ht X) htn hc hd h₂
  have hjn : 0 ≤ j := by
    have hu (Z : Dist G) : H (grid m Z) ≤ H (grid m Z).fst + H (grid m Z).fst := by
      have hh := H_le_fst_add_snd (grid m Z)
      rwa [← Dist.swap_fst, grid_swap] at hh
    unfold j M R T meanH
    linarith [hu X,hu Y]
  change k-q*t ≤ (3+q)*j at hj
  change D R T ≤ 2*k+q*(meanH R T-2*meanH X Y) at h₁
  have hb : H (R.conv T) - 2*M ≤ 2*k+2*q*t-(1+q)*j := by
    unfold t j
    unfold D at h₁
    unfold meanH at *
    linarith only [h₁]
  change (3-3*q)*k - 3*q*(t+k+q*t)-28*q*t ≤ H (R.conv T)-2*M+2*q*t at hs
  have hforce : (4-18*q)*k ≤ (106+9*q)*q*t := by
    linarith only [hb,hs,hj,mul_nonneg hqp.le hjn]
  have hcert : (106+9*q)*q*(7*L-3) < (4-18*q)*(1-q*(2*L+1)) := log_certificate L hL
  rw [← he] at hforce
  linarith only [mul_lt_mul_of_pos_right hcert hK,hforce,
    mul_le_mul_of_nonneg_left hmask (show 0 ≤ (106+9*q)*q by positivity)]

theorem log_binary (hm : 2 ≤ m) (ht : HasTorsion m G) : BinaryBound G (logCoeff m) :=
  binary_of_extremal (by linarith [logCoeff_min hm]) (log_extremal_zero hm ht)

theorem log_upper (hm : 2 ≤ m) :
    ValidDiagBound.{u} m (logCoeff m) ∧ ValidSumBound.{u} m (logCoeff m) :=
  BinaryBound.both (by linarith [logCoeff_min hm]) (fun _ _ _ ht => log_binary hm ht)

theorem log_distance (hm : 2 ≤ m) (ht : HasTorsion m G) (X Y : Dist G) :
    ∃ S : AddSubgroup G, ruzsaDist X (Dist.uniformSubgroup S) ≤
      (188 * (Nat.clog 2 m : ℝ) - 73) * ruzsaDist X Y :=
  (log_binary hm ht).distance (by linarith [logCoeff_min hm]) X Y

theorem optimal_logarithmic (hm : 2 ≤ m) :
    ValidDiagBound.{0} m (logCoeff m) ∧ ValidSumBound.{0} m (logCoeff m) ∧
    ∀ B : ℝ, ValidDiagBound.{0} m B ∨ ValidSumBound.{0} m B → Real.logb 2 (Nat.sqrt m) ≤ B :=
  ⟨(log_upper hm).1,(log_upper hm).2,universal_lower_bound m hm⟩

theorem log_cover {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hm : 2 ≤ m) (ht : HasTorsion m G) {A : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hd : ((A+A).card : ℝ) ≤ K * A.card ∨ ((A-A).card : ℝ) ≤ K * A.card) :
    ∃ (S : AddSubgroup G) (X : Finset G), (Dist.subgroupFinset S).card ≤ A.card ∧
      (X.card : ℝ) ≤ (maxPrimeFactor m : ℝ) * K ^ (188*(Nat.clog 2 m:ℝ)-72) ∧
      ∀ a ∈ A, ∃ x ∈ X, a-x ∈ S := by
  rw [show 188*(Nat.clog 2 m:ℝ)-72 = 1 + logCoeff m by unfold logCoeff; ring]
  exact cover_both hm ht (log_upper hm) hA hd

end
end PFRLogM
