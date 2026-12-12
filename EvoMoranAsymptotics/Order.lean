module

public import EvoMoranAsymptotics.Thresholds
public import EvoMoranAsymptotics.FeeIntegral

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real EvoMoranAsymptotics.Path
variable {M p q δ C : ℝ}

namespace Suppression
lemma travel_budget (m : 16 ≤ M) (hq : 1 < q) (hc : 1 ≤ C) (hcm : q*C ≤ M)
    (hcq : 32 ≤ (q-1)^2*C) {W T E d : ℝ}
    (w : W ≤ M) (t : T ≤ M) (he : E ≤ 1/M^3) (hd : 1/2 ≤ d) :
    W+T + E*q*(C*M) < (q-1)*d*((q-1)*(C*M)) := by
  have mp : 0 < M := by linarith
  have qp := zero_lt_one.trans hq
  have cp := zero_lt_one.trans_le hc
  have z : E*q*(C*M) ≤ M := by
    calc
      _ ≤ 1/M^3*q*(C*M) := by gcongr
      _ ≤ M := by
        field_simp
        have b : M ≤ M^3 := le_self_pow₀ (by linarith) (by decide)
        linarith only [b,hcm]
  have dp := (show (0:ℝ) < 1/2 by norm_num).trans_le hd
  have a := mul_le_mul_of_nonneg_right (mul_le_mul hcq hd
    (by norm_num) (by positivity)) mp.le
  linarith only [w,t,z,a,mp]

lemma order_bound (h : Valid G) (hr : 1 < r) (hq : 1 < q)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hs : (q+δ)*(1+δ)^2 ≤ r)
    (m : 16 ≤ M) (hm : 1 ≤ δ*M)
    (hc : 1 ≤ C) (hcm : q*C ≤ M) (hcq : 32 ≤ (q-1)^2*C)
    (hc' : labelCost G r q ((1-1/r)/2/2) ≤ M)
    (hw : phi G univ ≤ M) (hz : n * rho G r ≤ (1-1/r)/2*M)
    (hn : M^36 ≤ n) :
    ∃ k : ℕ, log n - 36*log M ≤
      ((k:ℝ)+1) * log (q*C*M/(k+1)) - k^2*I q := by
  have mp : 0 < M := by linarith
  have cp := zero_lt_one.trans_le hc
  have qm := (le_mul_of_one_le_right (zero_lt_one.trans hq).le hc).trans hcm
  obtain ⟨t,t₁,t₂,dr,exc⟩ := large_labels h hr hq hd hd' hs m qm hm hc' hw hz
  have nt : 0 ≤ t := fun v => show 0 ≤ t v from by rcases t₁ v with e|e <;> linarith
  have p : 0 < M^4 := by positivity
  have top : M^32 ≤ (n:ℝ)/M^4 := by
    rw [le_div_iff₀ p,← pow_add]
    exact hn
  have low := lost_bulk h nt p top
  have wn := phi_nonneg h univ
  have dens := density h ((mul_le_mul_of_nonneg_left low (add_nonneg zero_le_one wn)).trans
    (bulk_error m wn hw exc h.npos.le))
  have budget := travel_budget m hq hc hcm hcq hw t₂ exc dens
  obtain ⟨v,hv,x,path,hx⟩ := cheap_escape h hq nt
    (fun v hv => (mem_filter.mp hv).2.2) dr (mul_pos cp mp) budget
  rw [← mul_assoc] at hx
  obtain ⟨a,b⟩ := (mem_filter.mp hv).2
  obtain ⟨k,z⟩ := order_inequality h hq t₁ path b hx.le
  have l := log_le_log (div_pos h.npos p) a
  rw [log_div h.npos.ne' p.ne',log_pow] at l
  rw [log_pow] at z
  exact ⟨k,(by norm_num at l z; linarith)⟩

lemma tuning (hr : 1 < r) (hp : 1 < p) (hpr : p < r) (mp : 0 < M)
    (hl : 1 ≤ log M) (hb : 7*r/(r-p) ≤ log M) :
    let δ := 1 / log M
    let q := r - 7*r*δ
    p ≤ q ∧ q ≤ r ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ δ*M ∧ (q+δ)*(1+δ)^2 ≤ r := by
  intro δ q
  have lp := zero_lt_one.trans_le hl
  have rp := zero_lt_one.trans hr
  have dp : 0 < δ := by unfold δ; positivity
  have du : δ ≤ 1 := (div_le_one lp).mpr hl
  have a : p ≤ q := by
    have e := (div_le_iff₀ (sub_pos.mpr hpr)).mp hb
    unfold q δ
    field_simp
    linarith
  have b : q ≤ r := sub_le_self _ (by positivity)
  refine ⟨a,b,dp,du,?_,?_⟩
  · unfold δ
    rw [one_div, inv_mul_eq_div,one_le_div lp]
    linarith [log_le_sub_one_of_pos mp]
  · have c := mul_le_mul_of_nonneg_left (show (1+δ)^2 ≤ 1+3*δ by nlinarith)
      (by linarith : 0 ≤ q+δ)
    have d := mul_le_mul_of_nonneg_right b dp.le
    have e := mul_le_mul_of_nonneg_right du dp.le
    have f := mul_le_mul_of_nonneg_right hr.le dp.le
    unfold q at *
    linarith
end Suppression

end EvoMoranAsymptotics
