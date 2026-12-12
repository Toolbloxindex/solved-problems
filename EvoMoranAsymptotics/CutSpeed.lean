module

public import EvoMoranAsymptotics.LowerSpeed

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real

def capacity (G : Graph n) (S : State n) := ∑ v ∈ S, ∑ u ∈ Sᶜ, conduct G v u
def logScore (G : Graph n) (a : ℝ) (S : State n) :=
  log (a + phi G S) - log (a + phi G Sᶜ)
def derivative (G : Graph n) (a : ℝ) (S : State n) :=
  1 / (a + phi G S) + 1 / (a + phi G Sᶜ)
def speed (r a : ℝ) := r * (a / (a+1)) - (a+1) / a

lemma phi_nonneg (h : Valid G) (S : State n) : 0 ≤ phi G S :=
  score_nonneg h (fun _ => zero_le_one) S

lemma phi_compl (G : Graph n) (S : State n) : phi G S + phi G Sᶜ = phi G univ :=
  sum_add_sum_compl _ _

lemma log_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : (x-y) / x ≤ log x - log y := by
  rw [← log_div hx.ne' hy.ne',sub_div,div_self hx.ne']
  simpa only [inv_div] using one_sub_inv_le_log_of_pos (div_pos hx hy)

variable {a : ℝ}

lemma log_change (h : Valid G) (ha : 0 < a) (S T : State n) :
    (phi G T - phi G S) * (1 / (a + phi G T) + 1 / (a + phi G Sᶜ)) ≤
      logScore G a T - logScore G a S := by
  have hp (U) := add_pos_of_pos_of_nonneg ha (phi_nonneg h U)
  have f := log_ratio (hp T) (hp S)
  have b := log_ratio (hp Sᶜ) (hp Tᶜ)
  rw [show a + phi G T - (a + phi G S) = phi G T - phi G S by ring] at f
  rw [show a + phi G Sᶜ - (a + phi G Tᶜ) = phi G T - phi G S by
    linarith only [phi_compl G S,phi_compl G T]] at b
  rw [mul_add,← mul_div_assoc,← mul_div_assoc,mul_one]
  unfold logScore
  linarith only [f,b]

lemma recip_shift (ha : 0 < a) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (e : y ≤ x+1) :
    a / (a+1) * (1 / (a+x)) ≤ 1 / (a+y) ∧
    1 / (a+x) ≤ (a+1) / a * (1 / (a+y)) := by
  constructor <;> field_simp <;> linarith [mul_le_mul_of_nonneg_left e ha.le]

lemma log_gain (h : Valid G) (ha : 0 < a) {u : Fin n} (hu : u ∉ S) :
    1 / deg G u * (a / (a+1) * derivative G a S) ≤
      logScore G a (insert u S) - logScore G a S := by
  have e : phi G (insert u S) = 1 / deg G u + phi G S := score_insert hu _ _
  apply le_trans _ (log_change h ha S (insert u S))
  rw [e,add_sub_cancel_right,derivative,mul_add (a / _)]
  apply mul_le_mul_of_nonneg_left _ (one_div_pos.mpr (h.deg_pos u)).le
  have x := phi_nonneg h S
  have y := phi_nonneg h (insert u S)
  rw [e] at y
  exact add_le_add (recip_shift ha x y (by linarith [recip_unit h u])).1
    (recip_shift ha (phi_nonneg h Sᶜ) (phi_nonneg h Sᶜ) (by linarith)).1

lemma log_loss (h : Valid G) (ha : 0 < a) {v : Fin n} (hv : v ∈ S) :
    -(1 / deg G v) * ((a+1) / a * derivative G a S) ≤
      logScore G a (S.erase v) - logScore G a S := by
  have e : phi G (S.erase v) = phi G S - 1 / deg G v := score_erase hv _ _
  apply le_trans _ (log_change h ha S (S.erase v))
  rw [e,sub_right_comm,sub_self,zero_sub,derivative,mul_add ((a+1) / _)]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (one_div_pos.mpr (h.deg_pos v)).le)
  have x := phi_nonneg h (S.erase v)
  rw [e] at x
  exact add_le_add (recip_shift ha x (phi_nonneg h S) (by linarith [recip_unit h v])).2
    (recip_shift ha (phi_nonneg h Sᶜ) (phi_nonneg h Sᶜ) (by linarith)).2

theorem logScore_gen (h : Valid G) (ha : 0 < a) (hr : 0 < r) (S : State n) :
    speed r a * derivative G a S * capacity G S ≤ gen G r S (logScore G a) := by
  rw [gen_cut]
  simp only [capacity,mul_sum]
  refine sum_le_sum fun v hv => sum_le_sum fun u hu => ?_
  have e := add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (log_gain h ha (mem_compl.mp hu)) hr.le) (arrow_nonneg G v u))
    (mul_le_mul_of_nonneg_left (log_loss h ha hv) (arrow_nonneg G u v))
  apply le_trans _ e
  apply le_of_eq
  calc
    _ = r * (a / (a+1)) * derivative G a S * conduct G v u -
        (a+1) / a * derivative G a S * conduct G u v := by
      rw [conduct_symm G u v]
      unfold speed
      ring
    _ = _ := by unfold conduct; ring

end EvoMoranAsymptotics
