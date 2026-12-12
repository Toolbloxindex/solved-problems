module

public import EvoMoranAsymptotics.Scaled

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Scaled
variable {L : Layers n} {B C M : ℕ} (p : Scaled L B C M)
include p

lemma mpos : 0 < M := lt_of_lt_of_le (Nat.mul_pos p.bpos (Nat.mul_pos p.bpos p.cpos)) p.mlarge

lemma good_labels (h : Valid L.graph) (hr : 1 < r) (hc : 24 * r^2 ≤ C)
    (v : Fin n) (hv : v ∉ L.row 0) : 0 ≤ balance L.graph r (L.labels B (2*r)) v := by
  have hp := zero_lt_one.trans hr
  have bp : (0:ℝ) < B := by exact_mod_cast p.bpos
  have cp : (0:ℝ) < C := by exact_mod_cast p.cpos
  have hl : 0 ≤ L.labels B (2*r) v := by unfold Layers.labels; positivity
  have hu : 0 ≤ L.pressure (L.up v) :=
    sum_nonneg fun w _ => (one_div_pos.mpr (h.deg_pos w)).le
  have hd : 0 ≤ L.pressure (L.down v) :=
    sum_nonneg fun w _ => (one_div_pos.mpr (h.deg_pos w)).le
  rw [L.layer_balance _ _ _ _ (by positivity),show r / (2 * r) = 1/2 by field_simp]
  apply mul_nonneg (mul_nonneg (one_div_pos.mpr (h.deg_pos _)).le hl)
  have he := L.level_le v
  by_cases e : L.level v = L.h+1
  · rw [(L.ends v).2 e]
    have z : L.pressure ∅ = 0 := sum_empty
    rw [z,mul_zero,zero_add]
    exact mul_nonneg (by norm_num) hd
  rw [Layers.mem_row] at hv
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hv
  have hi' : i < L.h := by omega
  have a := p.pressure_up h hi (by omega)
  have b := p.pressure_down h hi hi'
  have d : 2 * r^2 * (2 / ((B : ℝ) * C)) ≤ (1 / 2) * (1 / (3 * B)) := by
    field_simp
    linarith
  linarith only [hu, b, d,mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2*r^2)]

lemma row_ratio {i : ℕ} (hi : i ≤ L.h+1) : L.size i ≤ 2 * M * C^L.h * (B * (B*C)^i) := by
  have hp := p.bpos
  have cp := p.cpos
  have mp := p.mpos
  rcases hi.eq_or_lt with e|e
  · subst i
    apply le_trans p.hubs.2
    exact Nat.mul_le_mul (by
      exact le_trans (Nat.le_mul_of_pos_right _ mp) (Nat.le_mul_of_pos_right _ (by positivity)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _)))
  rw [p.rows _ (by omega)]
  apply Nat.mul_le_mul
  · exact Nat.mul_le_mul_right _ (by omega)
  · apply le_trans _ (Nat.le_mul_of_pos_left _ hp)
    exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ cp) _

lemma row_cost (hr : 1 < r) {i : ℕ} (hi : i ≤ L.h+1) :
    ∑ v ∈ L.row i, weight L.graph (L.labels B (2*r)) v ≤
      2 * M * (C:ℝ)^L.h * (B * (2*r)^(L.h+1)) := by
  have hp := zero_lt_one.trans hr
  have bp : (0:ℝ) < B := by exact_mod_cast p.bpos
  have cp : (0:ℝ) < C := by exact_mod_cast p.cpos
  let d := (B:ℝ) * (B*C)^i
  let t := (B:ℝ) * (2*r)^(L.h+1)
  have dp : 0 < d := by unfold d; positivity
  have tp : 0 ≤ t := by unfold t; positivity
  calc
    _ ≤ ∑ _v ∈ L.row i, t / d := by
      refine sum_le_sum fun v hv => ?_
      unfold weight
      refine div_le_div₀ tp ?_ dp ?_
      · unfold Layers.labels t
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith : 1 ≤ 2*r) (L.level_le v)) bp.le
      · unfold deg d
        exact_mod_cast p.degree_lower (L.mem_row.mp hv)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,L.row_card hi]
      have a : (L.size i : ℝ) ≤ 2 * M * (C:ℝ)^L.h * d := by
        unfold d
        exact_mod_cast p.row_ratio hi
      apply le_trans (mul_le_mul_of_nonneg_right a (div_nonneg tp dp.le))
      change _ ≤ _ * t
      exact le_of_eq (by field_simp)

/-- A finite layered suppressor estimate. Constants need only be uniform in B. -/
theorem finite_bound (hn : 2 ≤ n) (hh : 0 < L.h) (hr : 1 < r) (hc : 24 * r^2 ≤ C) :
    n * rho L.graph r ≤ (L.h+2 : ℝ) * (2 * M * (C:ℝ)^L.h * (B * (2*r)^(L.h+1))) := by
  have h : Valid L.graph := ⟨hn,L.connected⟩
  have hz : (L.row 0).Nonempty := card_pos.mp (by rw [L.row_card (by omega)]; exact L.pos _ (by omega))
  have hp := zero_lt_one.trans hr
  have bp : (0:ℝ) < B := by exact_mod_cast p.bpos
  have hw (v) (hv : v ∈ L.row 0) : 1 ≤ L.labels B (2*r) v / deg L.graph v := by
    have e := L.mem_row.mp hv
    rw [Layers.labels,e,pow_zero,mul_one,deg,p.bottom hh e,div_self bp.ne']
  have hb := (upper_drift_test h hr.le hz (by intro v; unfold Layers.labels; positivity)
    hw (p.good_labels h hr hc)).2.2
  apply hb.trans
  rw [L.sum_rows]
  refine le_trans (sum_le_sum (s := range (L.h+2)) (fun i hi => p.row_cost hr (Nat.le_of_lt_succ (mem_range.mp hi)))) ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  norm_cast

end Scaled

end EvoMoranAsymptotics
