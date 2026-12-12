module

public import EvoMoranAsymptotics.SmallMarks

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace LabelSystem

variable {H : State n} {q δ K D L N : ℝ} (l : LabelSystem G H q δ K D)

lemma small_reward (hl : 0 < L) (hd : 0 < δ)
    (hs : N * (q * D / δ * K) ≤ L) (A : Marks n) :
    ∑ v, smallHit N A v * l.reward v ≤
      4 * (factorD δ L (marksWeight l.y A) * ∑ w ∈ A.val, l.reward w) := by
  have s := mw_nonneg l.yPos A
  have nn := sum_nonneg (s := A.val) (fun v _ => l.reward_pos v)
  by_cases e : (A.val.card : ℝ) ≤ N
  · have xy : marksWeight l.y A ≤ L := by
      have z := sum_le_sum (s := A.val) (fun v _ => l.yMax v)
      rw [sum_const,nsmul_eq_mul] at z
      obtain ⟨v,_⟩ := A.property
      exact z.trans ((mul_le_mul_of_nonneg_right e
        ((show 0 ≤ l.y v from l.yPos _).trans (l.yMax v))).trans hs)
    have d := damping_half hl s xy
    have d' : 1 ≤ 4 * factorD δ L (marksWeight l.y A) := by
      unfold factorD
      have p := mul_nonneg hd.le (sq_nonneg (damping L (marksWeight l.y A)))
      nlinarith
    simp only [smallHit,ite_eq_left e,hit_singleton,ite_mul,one_mul,zero_mul]
    rw [← sum_filter,show univ.filter (fun v => v ∈ A.val) = A.val by ext; simp, ← mul_assoc]
    exact le_mul_of_one_le_left nn d'
  · have f : 0 ≤ factorD δ L (marksWeight l.y A) := by unfold factorD; positivity
    simp only [smallHit,ite_eq_right e,zero_mul,sum_const_zero]
    positivity

lemma stationary_cost (h : Valid G) (hr : 1 ≤ r) {p : Marks n → ℝ}
    (hp : (ancestorRates h hr).IsStationary p)
    (hq : 1 < q) (hl : 0 < L) (hd : 0 < δ) (hd' : δ ≤ 1) (hs : (q+δ)*(1+δ)^2 ≤ r)
    (hh : ∀ v ∈ H, L ≤ deg G v) (hy : q * D / δ * K ≤ δ*L)
    (hn : N * (q * D / δ * K) ≤ L) :
    ∑ v, marginal p N v * l.reward v ≤ 24 * q * (n * rho G r) := by
  have hf := fixation_of_stationary h hr hp
  have eq : n * rho G r = ∑ A, p A * A.val.card := by
    rw [scale_rho h]
    simp_rw [hf]
    rw [sum_comm]
    simp_rw [← mul_sum,hit_sum]
  have z : ∑ A, p A * satDrift G r L l.y A = 0 :=
    hp.2.2 (fun A => sat L (marksWeight l.y A))
  have a (A : Marks n) : (∑ v, p A * smallHit N A v * l.reward v) ≤
      4 * (p A * satDrift G r L l.y A) + 24*q*(p A*A.val.card) := by
    have g := l.global_budget hq hl hd hd' hr hs hh hy A
    have b := l.small_reward hl hd hn A
    simp_rw [mul_assoc (p A),← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left g (hp.1 A),mul_le_mul_of_nonneg_left b (hp.1 A)]
  have sum := sum_le_sum (s := univ) (fun A _ => a A)
  rw [sum_comm,sum_add_distrib,← mul_sum,z,mul_zero,zero_add,← mul_sum] at sum
  simp only [marginal,sum_mul,eq]
  exact sum

lemma reward_off (h : Valid G) {v : Fin n} (hv : v ∉ H) : l.reward v = 0 := by
  have hz : (0:ℝ) < deg G v := h.deg_pos v
  unfold deg at hz
  obtain ⟨u,hu⟩ := (G.degree_pos_iff_exists_adj v).mp (by exact_mod_cast hz)
  have th : 0 < theta G v :=
    sum_pos' (fun _ _ => arrow_nonneg _ _ _) ⟨u,mem_univ _,h.arrow_pos hu.symm⟩
  have eq := l.recurrence v
  rw [l.toff v hv,zero_sub,mul_neg] at eq
  have nn := mul_nonneg (l.bpos v) (incoming_nonneg G l.tpos v)
  have a : l.w v = 0 := le_antisymm (le_of_mul_le_mul_left
    (by rw [mul_zero]; linarith) th) (l.wpos v)
  simp [reward,a]

theorem total_labels (h : Valid G) (hr : 1 ≤ r) {p : Marks n → ℝ}
    (hp : (ancestorRates h hr).IsStationary p) {c : ℝ} (hc : 0 < c)
    (hv : ∀ v ∈ H, c / deg G v ≤ marginal p N v)
    (hq : 1 < q) (hl : 0 < L) (hd : 0 < δ) (hd' : δ ≤ 1) (hs : (q+δ)*(1+δ)^2 ≤ r)
    (hh : ∀ v ∈ H, L ≤ deg G v) (hy : q * D / δ * K ≤ δ*L)
    (hn : N * (q * D / δ * K) ≤ L) :
    ∑ v, l.t v / deg G v ≤ phi G univ + 24 * q * (n * rho G r) / c := by
  have cost := l.stationary_cost h hr hp hq hl hd hd' hs hh hy hn
  rw [l.mass h]
  calc
    _ ≤ ∑ v, (1 / deg G v + marginal p N v * l.reward v / c) := by
      apply sum_le_sum
      intro v _
      rw [mul_add,mul_one,add_div]
      refine add_le_add (div_le_div_of_nonneg_right (l.wcap v) (h.deg_pos v).le) ?_
      change l.reward v / _ ≤ _
      by_cases a : v ∈ H
      · rw [le_div_iff₀ hc,div_mul_eq_mul_div,mul_comm (l.reward v),← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right (hv v a) (l.reward_pos v)
      · simp [l.reward_off h a]
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply add_le_add le_rfl
      simp only [div_eq_mul_inv,← sum_mul]
      exact mul_le_mul_of_nonneg_right cost (inv_nonneg.mpr hc.le)

end LabelSystem

end EvoMoranAsymptotics
