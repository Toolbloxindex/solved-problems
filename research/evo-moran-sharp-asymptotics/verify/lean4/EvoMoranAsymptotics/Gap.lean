module

public import EvoMoranAsymptotics.Sensitivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real Filter Topology
namespace Rigidity

def coeff (r d : ℝ) := 2*√(I r) + 3*d

def strict (r d D γ η : ℝ) :=
  (coeff r d - η*D)^2 < 4*I (r-d)*(1-73*d-4*γ*η^2)

lemma start_mono {R : ℝ} (hr : 1 < r) (hR : r < R) : profile r 0 < profile R 0 := by
  rw [profile_start hr,profile_start (hr.trans hR),log_A_zero,log_A_zero]
  exact mul_lt_mul_of_pos_left ((arcosh_lt_arcosh (zero_lt_one.trans hr)
    (zero_lt_one.trans (hr.trans hR))).mpr hR) (by norm_num)

lemma strict_gap (hr : 1 < r) {D γ : ℝ} (hd : 0 < D) (hg : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, strict r d D γ η ∧ 73*d < 1 := by
  let p := (1+r)/2
  have hp : 1 < p := by unfold p; linarith
  have hpr : p < r := by unfold p; linarith
  have lp := log_pos hp
  have ip := I_pos hr
  let η := √(I r)*D / (D^2+16*I r*γ)
  have ep : 0 < η := by unfold η; positivity
  have e : η*(D^2+16*I r*γ) = √(I r)*D := div_mul_cancel₀ _ (by positivity)
  let f := fun d : ℝ =>
    4*(I r - 2*(d/log p))*(1-73*d-4*γ*η^2) - (coeff r d - η*D)^2
  have cf : Continuous f := by unfold f coeff; fun_prop
  have z : 0 < f 0 := by
    have m := congrArg (fun x => η*x) e
    unfold f coeff
    rw [zero_div]
    linarith only [m,sq_sqrt ip.le,mul_pos ep (mul_pos (sqrt_pos_of_pos ip) hd)]
  refine ⟨η,ep,?_⟩
  have b : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < f d :=
    (cf.continuousAt.eventually (lt_mem_nhds z)).filter_mono nhdsWithin_le_nhds
  have z' : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < I r - 2*(d/log p) := by
    have c : Continuous (fun d => I r - 2*(d/log p)) := by fun_prop
    have f : (0:ℝ) < I r - 2*(0/log p) := by simpa using ip
    exact (c.continuousAt.eventually (lt_mem_nhds f)).filter_mono nhdsWithin_le_nhds
  have l : ∀ᶠ d in 𝓝[>] (0:ℝ), d < r-p :=
    (gt_mem_nhds (show (0:ℝ) < r-p by linarith)).filter_mono nhdsWithin_le_nhds
  filter_upwards [b,z',self_mem_nhdsWithin,l] with d hf t pos le
  change 0 < d at pos
  change d < r-p at le
  have a : I r - 2*(d/log p) ≤ I (r-d) := by
    have w := I_lipschitz hp (show p ≤ r-d by linarith) (sub_le_self r pos.le)
    rw [show r-(r-d) = d by ring] at w
    linarith
  unfold f at hf
  have w : 0 < 1-73*d-4*γ*η^2 := by
    by_contra! h
    have v := sub_pos.mp hf
    have u := lt_of_le_of_lt (sq_nonneg _) v
    exact u.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
  exact ⟨(sub_pos.mp hf).trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a (by norm_num)) w.le),by nlinarith⟩

lemma mix_choice {R : ℝ} (hr : 1 < r) (hR : r < R) :
    ∃ a b P : ℝ, 1 < a ∧ 0 < b ∧ 1 < P ∧ P < R ∧ r < a+b ∧ a/r + b/P < 1 := by
  let P := (r+R)/2
  have g : r < P := by unfold P; linarith
  let a := (1+r)/2
  have ha : 1 < a := by unfold a; linarith
  have u : a < r := by unfold a; linarith
  let b := (1-a/r)*((P+r)/2)
  have rp := zero_lt_one.trans hr
  have pp := rp.trans g
  have z := sub_pos.mpr ((div_lt_one rp).mpr u)
  have h₁ := mul_lt_mul_of_pos_left (show r < (P+r)/2 by linarith) z
  have h₂ := mul_lt_mul_of_pos_left (show (P+r)/2 < P by linarith) z
  refine ⟨a,b,P,ha,by unfold b; positivity,hr.trans g,by unfold P; linarith,?_,?_⟩
  · rw [sub_mul,one_mul,div_mul_cancel₀ _ rp.ne'] at h₁
    unfold b
    linarith
  · rw [← lt_sub_iff_add_lt',div_lt_iff₀ pp]
    exact h₂

end Rigidity

end EvoMoranAsymptotics
