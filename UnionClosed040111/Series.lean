module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import UnionClosed040111.Cert.Coverage

@[expose] public section

namespace UnionClosed040111.Cert
open Finset Real
set_option Elab.async false
set_option maxHeartbeats 180000

lemma scale_pos : 0 < (S : ℝ) := by norm_num [S]

lemma floor_bounds (a b : ℕ) (hb : 0 < b) :
    (↑(a / b) : ℝ) ≤ a / (b : ℝ) ∧ (a : ℝ) / b ≤ ↑(a / b) + 1 := by
  have hp : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self a b,
    by exact_mod_cast ((Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a/b))).le⟩

noncomputable def poly (x : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, x^(2*i+1) / (2*(i:ℝ)+1)

lemma series_error (u v n : ℕ) (hv : 0 < v) :
    (series u v n : ℝ) ≤ 2*S*poly (u/(v:ℝ)) n ∧
    2*S*poly (u/(v:ℝ)) n ≤ (series u v n : ℝ) + n := by
  induction n with
  | zero => simp [poly, series]
  | succ n ih =>
    have h := floor_bounds (2*S*u^(2*n+1)) ((2*n+1)*v^(2*n+1)) (by positivity)
    have he : (↑(2*S*u^(2*n+1)) : ℝ) / ↑((2*n+1)*v^(2*n+1)) =
        2*S*((u/(v:ℝ))^(2*n+1)/(2*(n:ℝ)+1)) := by
      push_cast
      rw [div_pow]
      field_simp
    rw [he] at h
    have pe : poly (u/(v:ℝ)) (n+1) =
        poly (u/(v:ℝ)) n + (u/(v:ℝ))^(2*n+1)/(2*(n:ℝ)+1) := sum_range_succ _ _
    rw [series, pe, Nat.cast_add, Nat.cast_succ, mul_add]
    constructor <;> linarith

lemma series_enclosure (u v n : ℕ) (hv : 0 < v) (hu : u < v)
    (tail : 2*(S:ℝ)*(u/(v:ℝ))^(2*n+1) / (1-(u/(v:ℝ))^2) ≤ 1) :
    (series u v n : ℝ) ≤ S*log ((1+u/(v:ℝ))/(1-u/(v:ℝ))) ∧
    S*log ((1+u/(v:ℝ))/(1-u/(v:ℝ))) ≤ (series u v n : ℝ) + n + 1 := by
  have hx : 0 ≤ (u:ℝ)/v := by positivity
  have hx' : (u:ℝ)/v < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hu)
  have hl := mul_le_mul_of_nonneg_left (sum_range_le_log_div hx hx' n) scale_pos.le
  have hh := mul_le_mul_of_nonneg_left (log_div_le_sum_range_add hx hx' n) scale_pos.le
  have he := series_error u v n hv
  unfold poly at he
  rw [mul_div_assoc] at tail
  constructor <;> linarith

theorem atanh_lo {u v n : ℕ} (h : atanhCheck u v n = true) :
    (series u v n : ℝ) ≤ S*log ((1+u/(v:ℝ))/(1-u/(v:ℝ))) ∧
    S*log ((1+u/(v:ℝ))/(1-u/(v:ℝ))) ≤ (series u v n : ℝ) + n + 1 := by
  change (Nat.ble (3*u) v && Nat.blt (2*S*u^(2*n+1)*v^2)
      (v^(2*n+1)*(v^2-u^2))) = true at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  have hv : 0 < v := by
    by_contra! h0
    have he : v = 0 := by omega
    simp [he] at h
  have hu : u < v := by omega
  apply series_enclosure u v n hv hu
  have hr : (u:ℝ) < v := by exact_mod_cast hu
  have hv' : (0:ℝ) < v := by positivity
  have hsq : (u:ℝ)^2 < (v:ℝ)^2 := by gcongr
  have h' := h.2.le
  have hc : 2*(S:ℝ)*(u:ℝ)^(2*n+1)*(v:ℝ)^2 ≤
      (v:ℝ)^(2*n+1)*((v:ℝ)^2-(u:ℝ)^2) := by
    have he := Nat.pow_le_pow_left hu.le 2
    exact_mod_cast h'
  rw [div_pow, div_pow, one_sub_div (by positivity)]
  have hp : 0 < (v:ℝ)^2-(u:ℝ)^2 := sub_pos.mpr hsq
  field_simp
  nlinarith only [hc]

lemma series_four (u v : ℕ) : short u v = series u v 4 := by
  change 2*S*u/v + 2*S*u^3/(3*v^3) + 2*S*u^5/(5*v^5) + 2*S*u^7/(7*v^7) = _
  norm_num [series]

theorem table_enclosure (j : ℕ) (hj : j ≤ 256) :
    (field table j 72 : ℝ) ≤ S * log ((256+(j:ℝ))/256) ∧
    S * log ((256+(j:ℝ))/256) ≤ (field table j 72 : ℝ) + 25 := by
  have hh := batch_spec tableCheck j (by omega)
  simp only [Bool.and_eq_true, Nat.beq_eq] at hh
  rw [hh.2]
  have h := atanh_lo hh.1
  have he : (1 + (j:ℝ)/↑(512+j))/(1 - (j:ℝ)/↑(512+j)) = (256+(j:ℝ))/256 := by
    push_cast
    have hn : (1:ℝ) - j/(512+(j:ℝ)) ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt ((div_lt_one (by positivity)).mpr (by linarith)))
    field_simp
    ring
  rw [he] at h
  norm_num at h
  constructor <;> linarith

end UnionClosed040111.Cert
