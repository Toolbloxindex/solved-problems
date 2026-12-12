module

public import EvoMoranAsymptotics.Orientation

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Path
variable {q L : ℝ} {t : Fin n → ℝ}

lemma sum_conduct (G : Graph n) (u : Fin n) : ∑ v, conduct G v u = theta G u / deg G u := by
  unfold conduct theta
  rw [← sum_mul,← mul_div_assoc,mul_one]

lemma cost_nonneg (h : Valid G) (t : Fin n → ℝ) (v u : Fin n) : 0 ≤ cost G t v u :=
  mul_nonneg (div_nonneg (h.deg_pos v).le (h.deg_pos u).le)
    (zero_le_one.trans (le_max_left _ _))

lemma cost_sum (h : Valid G) (hq : 1 < q) (ht : 0 ≤ t) :
    ∑ v, ∑ u, out G q t v u * cost G t v u ≤
      phi G univ + ∑ v, t v / deg G v := by
  rw [sum_comm]
  unfold phi score weight
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  calc
    _ ≤ ∑ v, arrow G u v * (max 1 (t u) / deg G u) := by
      refine sum_le_sum fun v _ => le_trans
        (mul_le_mul_of_nonneg_right (edge_bounds G hq ht v u).2 (cost_nonneg h t v u)) ?_
      rw [conduct_symm, conduct,cost]
      apply le_of_eq
      calc
        _ = arrow G u v * (deg G v * (1 / deg G v)) * (max 1 (t u) / deg G u) := by ring
        _ = _ := by rw [mul_one_div_cancel (h.deg_pos v).ne',mul_one]
    _ ≤ _ := by
      rw [← sum_mul,h.arrow_sum,one_mul,← add_div]
      exact div_le_div_of_nonneg_right
        (max_le (le_add_of_nonneg_right (ht u)) (le_add_of_nonneg_left zero_le_one))
        (h.deg_pos u).le

lemma source (h : Valid G) (hq : 1 < q) (ht : 0 ≤ t) (hS : ∀ v ∈ S, 0 < t v)
    (dr : ∀ v, 0 < t v → q * incoming G t v ≤ theta G v * t v) :
    (q-1) * (∑ v ∈ S, ∑ u ∈ S, conduct G v u) ≤
      ∑ v ∈ S, ∑ u, out G q t v u := by
  let f := fun v u => conduct G v u * (q*t u/t v - 1)
  have bd (v) (hv : v ∈ S) : ∑ u ∈ S, f v u ≤ ∑ u, out G q t v u := by
    have e := drift_flow h (hS v hv) (dr v (hS v hv))
    have z : ∑ u, f v u ≤ 0 := by
      rw [← neg_nonneg,← sum_neg_distrib]
      simpa only [f,← mul_neg,neg_sub] using e
    rw [← sum_add_sum_compl S] at z ⊢
    have a : ∑ u ∈ Sᶜ, -f v u ≤ ∑ u ∈ Sᶜ, out G q t v u := by
      apply sum_le_sum
      intro u _
      unfold f out
      split
      · exact le_of_eq (by ring)
      next hn => exact neg_nonpos.mpr (mul_nonneg (conduct_nonneg _ _ _)
        (sub_nonneg.mpr ((one_le_div (hS v hv)).mpr (not_lt.mp hn))))
    rw [sum_neg_distrib] at a
    have nn := sum_nonneg (s := S) (fun u _ => (edge_bounds G hq ht v u).1)
    linarith only [a,z,nn]
  have sym (v u) (hv : v ∈ S) (hu : u ∈ S) :
      2 * (q-1) * conduct G v u ≤ f v u + f u v := by
    have b : 2 ≤ t u/t v + t v/t u := by
      field_simp [hS v hv,hS u hu]
      linarith [sq_nonneg (t u - t v)]
    have z := mul_le_mul_of_nonneg_left b
      (mul_nonneg (zero_lt_one.trans hq).le (conduct_nonneg G v u))
    unfold f
    rw [conduct_symm G u v]
    simp only [div_eq_mul_inv] at z ⊢
    linarith only [z]
  have z := sum_le_sum (s := S) fun v hv =>
    sum_le_sum (s := S) fun u hu => sym v u hv hu
  simp only [sum_add_distrib,← mul_sum] at z
  have eq : ∑ v ∈ S, ∑ u ∈ S, f u v = ∑ v ∈ S, ∑ u ∈ S, f v u := sum_comm
  linarith only [z,eq,sum_le_sum bd]

def exceptional (G : Graph n) (t : Fin n → ℝ) (L : ℝ) :=
  univ.filter (fun v => t v = 0 ∧ L ≤ deg G v)

theorem cheap_escape (h : Valid G) (hq : 1 < q) (ht : 0 ≤ t) (hS : ∀ v ∈ S, 0 < t v)
    (dr : ∀ v, 0 < t v → q * incoming G t v ≤ theta G v * t v)
    {A : ℝ} (ha : 0 < A)
    (budget : phi G univ + (∑ v, t v / deg G v) +
      (∑ u ∈ exceptional G t L, theta G u / deg G u) * q * A <
      (q-1) * (∑ v ∈ S, ∑ u ∈ S, conduct G v u) * ((q-1)*A)) :
    ∃ v ∈ S, ∃ x, Escape (fun u => t u = 0 ∧ deg G u < L)
      (out G q t) (cost G t) (stretch q t) v x ∧ x < q*A := by
  let bad := fun u => if u ∈ exceptional G t L then theta G u / deg G u * q else 0
  have qp := zero_lt_one.trans hq
  have nn (v u) := (edge_bounds G hq ht v u).1
  have bn (u) : 0 ≤ bad u := by
    unfold bad
    split
    · exact mul_nonneg (div_nonneg (theta_nonneg _ _) (h.deg_pos _).le) qp.le
    · exact le_rfl
  apply Escape.exists_path ha hq nn (cost_nonneg h t)
    (fun v u => qp.le.trans (stretch_ge hq t v u)) (fun v u _ => stretch_ge hq t v u) S bad bn
  · intro u hu
    rcases (show 0 ≤ t u from ht u).eq_or_lt with e|e
    · have a : u ∈ exceptional G t L :=
        mem_filter.mpr ⟨mem_univ _,e.symm,le_of_not_gt fun z => hu ⟨e.symm,z⟩⟩
      apply le_add_of_nonneg_of_le (sum_nonneg fun v _ => nn u v)
      rw [show bad u = theta G u / deg G u * q by simp [bad,a],← sum_conduct,sum_mul]
      apply sum_le_sum
      intro v _
      have b : stretch q t v u = q := by simp [stretch,← e]
      rw [b]
      exact mul_le_mul_of_nonneg_right (edge_bounds G hq ht v u).2 qp.le
    · exact (inflow_pos h hq e (dr u e)).trans (le_add_of_nonneg_right (bn _))
  · have eq : ∑ u, bad u = (∑ u ∈ exceptional G t L, theta G u / deg G u) * q := by
      simp only [bad,← sum_filter]
      rw [show univ.filter (fun u => u ∈ exceptional G t L) = exceptional G t L by ext; simp,
        ← sum_mul]
    rw [eq]
    exact lt_of_le_of_lt (add_le_add (cost_sum h hq ht) le_rfl) (budget.trans_le
      (mul_le_mul_of_nonneg_right (source h hq ht hS dr) (mul_nonneg (sub_nonneg.mpr hq.le) ha.le)))

end Path

end EvoMoranAsymptotics
