module

public import EvoMoranAsymptotics.Drops
public import EvoMoranAsymptotics.Design

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real
namespace Optimal
variable {h j : ℕ}

def K (r : ℝ) := exp 14 * (r*A r 0 - 1) * A r 0 ^ 2
def W (r : ℝ) (h j : ℕ) :=
  margin h ^ (14*j) * (r * dropAt r h j - 1) * (τ r h (j+1) * exp (shape r h j)) /
    (K r * M r h)

lemma K_pos (hr : 1 < r) : 0 < K r := by
  have a := (root_id hr (Set.left_mem_Icc.mpr zero_le_one)).1
  have b : 0 < r*A r 0 - 1 := by nlinarith
  unfold K
  positivity

lemma margin_one (h : ℕ) : 1 ≤ margin h := le_add_of_nonneg_right (by positivity)
lemma margin_pos (h : ℕ) : 0 < margin h := zero_lt_one.trans_le (margin_one h)

lemma drop_bound (hr : 1 < r) (hp : 0 < h) (j : ℕ) :
    0 < r^2 - 1 ∧ r^2 - 1 ≤ r * dropAt r h j - 1 := by
  have := drop_gt hr hp j
  constructor <;> nlinarith

lemma W_pos (hr : 1 < r) (hp : 0 < h) (j : ℕ) : 0 < W r h j := by
  have a := K_pos hr
  have b := τ_pos r h (j+1)
  have c := margin_pos h
  have d := (drop_bound hr hp j).1.trans_le (drop_bound hr hp j).2
  unfold W M
  positivity

lemma W_low (hr : 1 < r) (hp : 0 < h) (j : ℕ) :
    (r^2-1) * (τ r h (j+1) * exp (shape r h j)) ≤ K r * M r h * W r h j := by
  have kp := K_pos hr
  have mp : 0 < M r h := exp_pos _
  have tp := τ_pos r h (j+1)
  obtain ⟨a,b⟩ := drop_bound hr hp j
  rw [W,mul_div_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_right (b.trans
    (le_mul_of_one_le_left (a.le.trans b) (one_le_pow₀ (margin_one _)))) (by positivity)

lemma W_step (hr : 1 < r) (hj : j < h) :
    margin h ^ 14 * ((r * τ r h (j+2) - τ r h (j+1)) * W r h j) ≤
      (τ r h (j+1) - r * τ r h j) * W r h (j+1) := by
  have hp : 0 < h := by omega
  have kp := K_pos hr
  have mp : 0 < M r h := exp_pos _
  have tp := τ_pos r h j
  have ep := margin_pos h
  have ap := drop_pos hr hp j
  have bp := (drop_bound hr hp (j+1)).1.trans_le (drop_bound hr hp (j+1)).2
  have c := sub_pos.mpr (drop_gt hr hp j)
  have d := mul_le_mul_of_nonneg_left (shape_exp hr hj) ap.le
  have e := mul_le_mul_of_nonneg_right (drop_mono hr hp j)
    (mul_pos c (exp_pos (shape r h (j+1)))).le
  have b := mul_le_mul_of_nonneg_left (d.trans e)
    (show 0 ≤ margin h ^ 14 * margin h ^ (14*j) * τ r h j ^ 2 * dropAt r h j *
      (r * dropAt r h (j+1) - 1) by positivity)
  unfold W
  rw [Nat.mul_add, Nat.mul_one, pow_add,τ_step hr hp (j+1),τ_step hr hp j]
  simp only [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [b]

lemma W_mono (hr : 1 < r) (hj : j < h) : W r h j ≤ W r h (j+1) := by
  have hp : 0 < h := by omega
  have a := sub_pos.mpr (τ_grow hr hp j)
  have b := τ_pos r h j
  have d : τ r h (j+1) - r * τ r h j ≤ r * τ r h (j+2) - τ r h (j+1) := by
    have z := drop_mono hr hp j
    rw [τ_step hr hp (j+1),τ_step hr hp j]
    have ap := drop_pos hr hp j
    have u : 2*dropAt r h j ≤ r * (dropAt r h j * dropAt r h (j+1) + 1) := by
      have g := mul_le_mul_of_nonneg_left z ap.le
      nlinarith [sq_nonneg (dropAt r h j - 1),
        mul_le_mul_of_nonneg_right hr.le (by nlinarith : 0 ≤ dropAt r h j * dropAt r h (j+1)+1)]
    linarith only [mul_le_mul_of_nonneg_right u b.le]
  have w := W_pos hr hp j
  apply le_of_mul_le_mul_left _ a
  exact ((mul_le_mul_of_nonneg_right d w.le).trans (le_mul_of_one_le_left
    (mul_nonneg (a.le.trans d) w.le) (one_le_pow₀ (margin_one h)))).trans (W_step hr hj)

lemma W_top (hr : 1 < r) (hp : 0 < h) : W r h h ≤ 1 := by
  have kp := K_pos hr
  have mp : 0 < M r h := exp_pos _
  have p : (0:ℝ) < h := by exact_mod_cast hp
  have b : margin h ^ (14*h) ≤ exp 14 := by
    apply (pow_le_pow_left₀ (margin_pos h).le (show margin h ≤ exp (1/h) by
      unfold margin; linarith [add_one_le_exp (1/(h:ℝ))]) (14*h)).trans
    rw [← exp_natCast_mul]
    push_cast
    exact le_of_eq (by congr 1; field_simp)
  have z : dropAt r h h = A r 0 := by simp [dropAt,x,hp.ne']
  have ap := (drop_bound hr hp h).1.trans_le (drop_bound hr hp h).2
  have tp := τ_pos r h (h+1)
  rw [W,div_le_one (by positivity)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right b ap.le) (τ_top hr hp) (by positivity)
    (by positivity)).trans
  rw [z,K]
  exact le_of_eq (by ring)

lemma W_le (hr : 1 < r) (hp : 0 < h) (hj : j ≤ h) : W r h j ≤ 1 := by
  apply le_trans _ (W_top hr hp)
  induction hj using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j hj ih => exact (W_mono hr hj).trans ih

end Optimal

end EvoMoranAsymptotics
