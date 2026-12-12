module

public import EvoMoranAsymptotics.Density

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real
namespace Suppression
variable {M q δ b : ℝ}

lemma powers (m : 16 ≤ M) :
    1 ≤ M^12 ∧ 0 < M^8 ∧ 0 < M^32 ∧ M ≤ M^8 ∧ 1 ≤ M^4 := by
  have a : 1 ≤ M := by linarith
  have p := zero_lt_one.trans_le a
  exact ⟨one_le_pow₀ a,by positivity,by positivity,le_self_pow₀ a (by decide),one_le_pow₀ a⟩

lemma cap_bounds (m : 16 ≤ M) (hqm : q ≤ M)
    (hd : 1 ≤ δ*M) :
    q * M^8 / δ * M^12 ≤ δ*M^32 ∧ M^8 * (q * M^8 / δ * M^12) ≤ M^32 := by
  have mp : 0 < M := by linarith
  have a : 1 ≤ M := by linarith
  have dp := pos_of_mul_pos_left (zero_lt_one.trans_le hd) mp.le
  have bp : q * M^8 / δ * M^12 ≤ M^22 := by
    have e : q/δ ≤ M^2 := by
      rw [div_le_iff₀ dp]
      linarith only [hqm,mul_le_mul_of_nonneg_right hd mp.le]
    apply le_trans (b := q/δ * M^20) (le_of_eq (by ring))
    exact (mul_le_mul_of_nonneg_right e (by positivity)).trans_eq (by ring)
  constructor
  · apply bp.trans
    have e := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ M^31)
    linarith only [e,pow_le_pow_right₀ a (by decide : 22 ≤ 31)]
  · apply (mul_le_mul_of_nonneg_left bp (by positivity : 0 ≤ M^8)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ a (by decide)

lemma errors (m : 16 ≤ M) (bp : 0 < b) {w B z : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ M) (hb : B ≤ M) (hz : z ≤ b*M) :
    z/M^8 < b ∧ w * (z/M^8/b + B/M^12) + w/M^8 ≤ 1/M^3 := by
  have mp : 0 < M := by linarith
  have mi : 1 < M := by linarith
  have a : z/M^8/b ≤ 1/M^7 := by
    field_simp
    linarith
  have d : B/M^12 ≤ 1/M^7 := by
    field_simp
    exact hb.trans (le_self_pow₀ mi.le (by decide))
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    exact hz.trans_lt (mul_lt_mul_of_pos_left (by
      simpa using pow_lt_pow_right₀ mi (by decide : 1 < 8)) bp)
  calc
    _ ≤ M * (1/M^7 + 1/M^7) + M/M^8 := add_le_add
      ((mul_le_mul_of_nonneg_left (add_le_add a d) hw).trans
        (mul_le_mul_of_nonneg_right hw' (by positivity)))
      (div_le_div_of_nonneg_right hw' (by positivity))
    _ ≤ _ := by
      field_simp
      nlinarith [le_self_pow₀ mi.le (n := 2) (by decide),
        pow_le_pow_right₀ mi.le (by decide : 2 ≤ 4),sq_nonneg (M-3)]

lemma bulk_error (m : 16 ≤ M) {W E n : ℝ} (wn : 0 ≤ W) (w : W ≤ M)
    (he : E ≤ 1 / M^3) (hn : 0 ≤ n) :
    (1+W) * (n * (W / M^4 + E)) ≤ n/2 := by
  have mp : 0 < M := by linarith
  have a : W / M^4 ≤ 1 / M^3 := by field_simp; exact w
  have b : (1+W) * (W/M^4+E) ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_left (add_le_add a he) (by positivity : 0 ≤ 1+W)).trans
    field_simp
    have z := mul_le_mul_of_nonneg_right m (sq_nonneg M)
    nlinarith
  linarith only [mul_le_mul_of_nonneg_left b hn]

lemma large_labels (h : Valid G) (hr : 1 < r) (hq : 1 < q)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hs : (q+δ)*(1+δ)^2 ≤ r)
    (m : 16 ≤ M) (hqm : q ≤ M) (hm : 1 ≤ δ*M)
    (hc : labelCost G r q ((1-1/r)/2/2) ≤ M)
    (hw : phi G univ ≤ M) (hz : n * rho G r ≤ (1-1/r)/2*M) :
    ∃ t : Fin n → ℝ, (∀ v, t v = 0 ∨ 1 ≤ t v) ∧ (∑ v, t v / deg G v) ≤ M ∧
      (∀ v, 0 < t v → q * incoming G t v ≤ theta G v * t v) ∧
      (∑ v ∈ Path.exceptional G t (M^32), theta G v / deg G v) ≤ 1/M^3 := by
  have bp := half_pos (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hr)).mpr hr))
  obtain ⟨a,b,c,_,_⟩ := powers m
  obtain ⟨d,e⟩ := cap_bounds m hqm hm
  obtain ⟨f,g⟩ := errors m bp (phi_nonneg h univ) hw hc hz
  obtain ⟨t,t₁,t₂,t₃,t₄⟩ := ancestral_labels h hr hq hd hd' hs a b c b d e f
  exact ⟨t,t₁,t₂.trans hc,t₃,t₄.trans g⟩

end Suppression

end EvoMoranAsymptotics
