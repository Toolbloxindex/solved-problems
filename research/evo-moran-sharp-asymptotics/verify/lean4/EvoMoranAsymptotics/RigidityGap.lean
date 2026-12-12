module

public import EvoMoranAsymptotics.RigidityOrder
public import EvoMoranAsymptotics.Gap

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real Filter Topology
namespace Rigidity
variable {R d η : ℝ}

structure Choice (r R d η : ℝ) extends Settings r R where
  dp : 0 < d
  ep' : 0 < η
  small : 73*d < 1
  eq : q = r-d
  strict_gap : strict r d D γ η

lemma choice (hr : 1 < r) (hR : r < R) : ∃ d η : ℝ, Nonempty (Choice r R d η) := by
  obtain ⟨a,b,P,ha,hb,hP,hPR,hg,hm⟩ := mix_choice hr hR
  let γ := profile (a+b) 0
  let D := γ - profile r 0
  have gp : 0 < γ := (log_pos (hr.trans hg)).trans_le
    (profile_min_log (hr.trans hg) (Set.left_mem_Icc.mpr zero_le_one))
  have dp : 0 < D := sub_pos.mpr (start_mono hr hg)
  obtain ⟨η,hη,v⟩ := strict_gap hr dp gp
  have h : ∀ᶠ d : ℝ in 𝓝[>] 0, a/(r-d/2)+b/P < 1 := by
    have e : r - 0/2 ≠ 0 := by linarith
    have c : ContinuousAt (fun d => a/(r-d/2)+b/P) (0:ℝ) := by fun_prop (disch := assumption)
    have m : a/(r-0/2)+b/P < 1 := by simpa using hm
    exact (c.eventually (gt_mem_nhds m)).filter_mono nhdsWithin_le_nhds
  have l : ∀ᶠ d in 𝓝[>] (0:ℝ), d < r-1 :=
    (gt_mem_nhds (show (0:ℝ) < r-1 by linarith)).filter_mono nhdsWithin_le_nhds
  obtain ⟨d,hd,m,u,gap,sm⟩ := (show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ a/(r-d/2)+b/P < 1 ∧
      d < r-1 ∧ strict r d D γ η ∧ 73*d < 1 from
    (show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and (h.and (l.and v))).exists
  have hq : 1 < r-d := by linarith
  have e : 0 < 1-(r-d)/(r-d/2) := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have f : 0 < 1-a/(r-d/2)-b/P := by linarith
  have z : profile (r-d) 0 + D ≤ γ := by
    unfold D
    linarith [start_mono hq (show r-d < r by linarith)]
  exact ⟨d,η,⟨⟨⟨a,b,r-d/2,P,r-d,_,γ,D,hr,hR,ha,hb.le,hq,by linarith,hP,by linarith,
    hPR,lt_min e f,min_le_left _ _,min_le_right _ _,dp,z,le_rfl⟩,hd,hη,sm,rfl,gap⟩⟩⟩

lemma impossible (c : Choice r R d η) {y J i : ℝ} (hy : 0 < y)
    (large : coeff r d ≤ d*y) (hi : 0 ≤ i) (lo : η*y ≤ J) (up : J ≤ 2*η*y)
    (h : y^2 - 36*(2*d*y^2) ≤ (i+1)*(coeff r d*y) - i^2*I c.q - J*(c.D*i-c.γ*J)) :
    False := by
  have ip := I_pos c.low
  have hp := c.ep'
  have gp : 0 < c.γ := by
    linarith [c.better,c.gap,(log_pos c.low).trans_le
      (profile_min_log c.low (Set.left_mem_Icc.mpr zero_le_one))]
  have z := mul_le_mul_of_nonneg_right lo (mul_nonneg c.gap.le hi)
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (le_trans (by positivity) lo) up 2) gp.le
  have a : (1-73*d-4*c.γ*η^2)*y^2 ≤
      i*((coeff r d - η*c.D)*y) - i^2*I c.q := by
    linarith only [h,z,w,mul_le_mul_of_nonneg_right large hy.le]
  have b := c.strict_gap
  rw [strict,← c.eq] at b
  linarith only [mul_le_mul_of_nonneg_left a ip.le,mul_lt_mul_of_pos_right b (sq_pos_of_pos hy),
    sq_nonneg (2*i*I c.q - (coeff r d - η*c.D)*y)]

end Rigidity

end EvoMoranAsymptotics
