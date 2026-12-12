module

public import EvoMoranAsymptotics.Order
public import EvoMoranAsymptotics.Square

public import EvoMoranAsymptotics.Sequence

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real
namespace Suppression
variable {M C p : ℝ}

lemma optimized (h : Valid G) (hr : 1 < r) (hp : 1 < p) (hpr : p < r)
    (hc : 1 ≤ C) (hpc : 32 ≤ (p-1)^2 * C) (m : 16 ≤ M)
    (hl : 1 ≤ log M) (hb : 7*r/(r-p) ≤ log M) (cm : r*C ≤ M)
    (hcost : (1 + 48*r)*(n * rho G r) ≤ (1-1/r)/2*M) :
    √(log n) * exp (2 * √(I r * log n)) ≤
      sharpFactor (I r) (log p) (14*r/log p) (r*C) * M := by
  let δ := 1 / log M
  let q := r - 7*r*δ
  have mp : 0 < M := by linarith
  obtain ⟨pq,qr,dp,du,hm,hs⟩ := tuning hr hp hpr mp hl hb
  have qp : 1 < q := hp.trans_le pq
  have rp := zero_lt_one.trans hr
  have lp := log_pos hp
  have cp := zero_lt_one.trans_le hc
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := h.size; omega)
  have hc' := one_le_mul_of_one_le_of_one_le hr.le hc
  apply scalar_lower (J := I q) (I_pos hr) lp (by positivity) (log_nonneg n1) mp hc' hl
    (log_le_log (zero_lt_one.trans_le hc') cm)
    ((log_le_log (zero_lt_one.trans hp) pq).trans (I_ge_log qp))
  · apply (I_lipschitz hp pq qr).trans
    unfold q δ
    exact le_of_eq (by ring)
  by_cases hn : M^36 ≤ n
  · have qcm : q*C ≤ M := (mul_le_mul_of_nonneg_right qr cp.le).trans cm
    have hcq : 32 ≤ (q-1)^2 * C := hpc.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hp.le) (by linarith) 2) cp.le)
    let b := (1-1/r)/2
    have bp : 0 < b := half_pos (sub_pos.mpr ((div_lt_one rp).mpr hr))
    have z := (mul_pos h.npos (rho_pos h rp)).le
    have low : (1-1/r) * phi G univ ≤ n*rho G r := (lower_drift_test h hr).2
    have hw : phi G univ ≤ M := by
      apply le_of_mul_le_mul_left _ bp
      unfold b
      linarith [mul_nonneg rp.le z,mul_nonneg bp.le mp.le]
    have hz : n * rho G r ≤ b * M := by unfold b; linarith [mul_nonneg rp.le z]
    have co : labelCost G r q (b/2) ≤ M := by
      unfold labelCost
      rw [← le_sub_iff_add_le',div_le_iff₀ (half_pos bp)]
      unfold b
      linarith only [low,hcost,mul_le_mul_of_nonneg_right qr z,z]
    obtain ⟨k,d⟩ := order_bound h hr qp dp du hs m hm hc qcm hcq co hw hz hn
    apply length_bound (k := (k:ℝ)) (I_pos qp) (Nat.cast_nonneg _) mp hc' hl
      (log_le_log (zero_lt_one.trans_le hc') cm)
    apply d.trans
    have pp := zero_lt_one.trans qp
    apply sub_le_sub _ le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply log_le_log (by positivity)
    gcongr
  · have a := log_le_log h.npos (not_le.mp hn).le
    rw [log_pow] at a
    norm_num at a
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by have := I_pos qp; positivity)
      (by linarith)) (sq_nonneg _)

end Suppression

/-- The order bound holds uniformly, with a constant depending only on fitness. -/
theorem sharp_ancestry_lower (hr : 1 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ G : Graph n, G.Connected →
      c * sharpScale n r ≤ rho G r := by
  let p := (1+r)/2
  have hp : 1 < p := by unfold p; linarith
  have hpr : p < r := by unfold p; linarith
  have rp := zero_lt_one.trans hr
  let C := 1 + 32/(p-1)^2
  have pc := sq_pos_of_pos (sub_pos.mpr hp)
  have cp : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hpc : 32 ≤ (p-1)^2*C := by
    unfold C
    rw [mul_add,mul_one,mul_div_cancel₀ _ pc.ne']
    linarith
  let b := (1-1/r)/2
  have bp : 0 < b := half_pos (sub_pos.mpr ((div_lt_one rp).mpr hr))
  let E := 16 + exp 1 + exp (7*r/(r-p)) + r*C + (1+48*r)/b
  have cpos := zero_lt_one.trans_le cp
  have ep : 0 < E := by unfold E; positivity
  have pp := log_pos hp
  let F := sharpFactor (I r) (log p) (14*r/log p) (r*C)
  have fp : 0 < F := sharp_factor_pos (I_pos hr) pp (by positivity) (by positivity)
  refine ⟨1/(F*E),by positivity,fun n hn G hg => ?_⟩
  have h : Valid G := ⟨hn,hg⟩
  let M := E * (n * rho G r)
  have me : E ≤ M := le_mul_of_one_le_right ep.le (mass_ge_one h hr)
  have e1 := exp_pos 1
  have e2 := exp_pos (7*r/(r-p))
  have e3 := mul_pos rp cpos
  have e4 : 0 < (1+48*r)/b := by positivity
  have np := h.npos
  have z : 0 < n * rho G r := mul_pos np (rho_pos h rp)
  have m : 16 ≤ M := by unfold E at me; linarith
  have l : 1 ≤ log M := (le_log_iff_exp_le (ep.trans_le me)).mpr (by unfold E at me; linarith)
  have hb : 7*r/(r-p) ≤ log M := (le_log_iff_exp_le (ep.trans_le me)).mpr
    (by unfold E at me; linarith)
  have hc : r*C ≤ M := by unfold E at me; linarith
  have co : (1+48*r)*(n*rho G r) ≤ b*M := by
    have a : (1+48*r)/b ≤ E := by unfold E; linarith
    have d := (div_le_iff₀ bp).mp a
    unfold M
    linarith only [mul_le_mul_of_nonneg_right d z.le]
  have bd := Suppression.optimized h hr hp hpr cp hpc m l hb hc co
  change _ ≤ F * (E * (n*rho G r)) at bd
  unfold sharpScale
  field_simp
  linarith only [bd]

theorem sharp_min_lower (hr : 1 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → c * sharpScale n r ≤ p_min n r := by
  obtain ⟨c,hc,h⟩ := sharp_ancestry_lower hr
  refine ⟨c,hc,fun n hn => ?_⟩
  obtain ⟨G,hG,e⟩ := (minimum_attained hn r).1
  exact (h n hn G hG).trans_eq e

end EvoMoranAsymptotics
