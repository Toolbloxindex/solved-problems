module

public import EvoMoranAsymptotics.LabelBudget
public import EvoMoranAsymptotics.CutSpeed

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

variable {D K L N q δ c : ℝ}

def labelCost (G : Graph n) (r q c : ℝ) :=
  phi G univ + 24 * q * (n * rho G r) / c

lemma theta_le_phi (G : Graph n) (v : Fin n) : theta G v ≤ phi G univ := by
  apply sum_le_sum
  intro u _
  unfold arrow weight
  split
  · exact le_rfl
  · unfold deg
    positivity

lemma bad_charge (h : Valid G) (hp : 0 < D) (hk : 0 < K) {S : State n}
    {t : Fin n → ℝ} (ht : 0 ≤ t) (v : Fin n)
    (e : v ∈ S ∨ D * theta G v < 1 ∨ K ≤ t v) :
    theta G v / deg G v ≤
      phi G univ * ((if v ∈ S then 1 / deg G v else 0) + (t v / deg G v) / K) +
        (1 / deg G v) / D := by
  have d := h.deg_pos v
  have nn := phi_nonneg h univ
  have a : 0 ≤ t v := ht v
  have p : 0 ≤ if v ∈ S then 1 / deg G v else 0 := by split <;> positivity
  rcases e with x|x|x
  · rw [ite_eq_left x]
    have b := div_le_div_of_nonneg_right (theta_le_phi G v) d.le
    rw [mul_add,← mul_div_assoc,mul_one]
    exact (b.trans (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  · apply le_add_of_nonneg_of_le (by positivity)
    field_simp
    linarith
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left p) nn)
    apply le_trans (div_le_div_of_nonneg_right (theta_le_phi G v) d.le)
    field_simp
    linarith only [mul_le_mul_of_nonneg_left x nn]

/-- Finite version of the label estimates, retaining all thresholds. Vertices
whose labels vanish are charged by their incoming rate divided by degree. -/
theorem ancestral_labels (h : Valid G) (hr : 1 < r) (hq : 1 < q)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hs : (q+δ)*(1+δ)^2 ≤ r)
    (hk : 1 ≤ K) (hp : 0 < D) (hl : 0 < L) (hn : 0 < N)
    (hy : q * D / δ * K ≤ δ*L) (hy' : N * (q * D / δ * K) ≤ L)
    (small : n * rho G r / N < (1 - 1/r)/2) :
    let b := (1 - 1/r)/2
    let W := phi G univ
    let B := labelCost G r q (b/2)
    ∃ t : Fin n → ℝ, (∀ v, t v = 0 ∨ 1 ≤ t v) ∧ (∑ v, t v / deg G v) ≤ B ∧
      (∀ v, 0 < t v → q * incoming G t v ≤ theta G v * t v) ∧
      (∑ v ∈ univ.filter (fun v => t v = 0 ∧ L ≤ deg G v), theta G v / deg G v) ≤
        W * (n * rho G r / N / b + B / K) + W / D := by
  intro b W B
  obtain ⟨p,hp',_,_⟩ := ancestry h hr.le
  have rp := zero_lt_one.trans hr
  have bp : 0 < b := half_pos (sub_pos.mpr ((div_lt_one rp).mpr hr))
  let J := univ.filter fun v => marginal p N v < b/2 / deg G v
  let H := univ.filter fun v => v ∉ J ∧ L ≤ deg G v ∧ 1 ≤ D * theta G v
  have j : phi G J ≤ n * rho G r / N / b := by
    rw [le_div_iff₀ bp,mul_comm]
    apply bad_marks_weight h hr hp' hn small
    intro v hv
    apply (mem_filter.mp hv).2.le.trans
    unfold b
    exact le_of_eq (by ring)
  have th (v) (hv : v ∈ H) := (mem_filter.mp hv).2.2.2
  obtain ⟨l⟩ := labels_exist hq hd hd' hk hp th
  have base (v) (hv : v ∈ H) : b/2 / deg G v ≤ marginal p N v :=
    le_of_not_gt fun e => (mem_filter.mp hv).2.1 (mem_filter.mpr ⟨mem_univ _,e⟩)
  have cost : ∑ v, l.t v / deg G v ≤ B :=
    l.total_labels h hr.le hp' (half_pos bp) base hq hl hd hd' hs
      (fun _ hv => (mem_filter.mp hv).2.2.1) hy hy'
  let t := fun v => if l.t v < K then l.t v else 0
  have le : t ≤ l.t := by
    intro v
    unfold t
    split
    · exact le_rfl
    · exact l.tpos _
  refine ⟨t,?_,(sum_le_sum (fun v _ => div_le_div_of_nonneg_right (le v)
    (h.deg_pos v).le)).trans cost,?_,?_⟩
  · intro v
    unfold t
    split
    · by_cases hv : v ∈ H
      · exact Or.inr (l.ton v hv)
      · exact Or.inl (l.toff _ hv)
    · exact Or.inl rfl
  · intro v hv
    have a : v ∈ H := by_contra fun e => hv.not_ge ((le v).trans (l.toff v e).le)
    have z : l.t v < K := by_contra fun e => by simp [t,e] at hv
    rw [show t v = l.t v by simp [t,z]]
    exact (mul_le_mul_of_nonneg_left (incoming_mono G le v) (zero_lt_one.trans hq).le).trans
      (l.drift v a z)
  · let f := fun v => W * ((if v ∈ J then 1 / deg G v else 0) + (l.t v / deg G v) / K) +
        (1 / deg G v) / D
    have wn : 0 ≤ W := phi_nonneg h _
    have kp := zero_lt_one.trans_le hk
    apply le_trans (b := ∑ v, f v)
    · apply (sum_le_sum (g := f) ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun v _ _ => by
          have d := h.deg_pos v
          have lt : 0 ≤ l.t v := l.tpos _
          unfold f
          split <;> positivity))
      intro v hv
      obtain ⟨z,a⟩ := (mem_filter.mp hv).2
      apply bad_charge h hp kp l.tpos
      by_cases hj : v ∈ J
      · exact Or.inl hj
      by_cases smallθ : D * theta G v < 1
      · exact Or.inr (Or.inl smallθ)
      have good := l.ton v (mem_filter.mpr ⟨mem_univ _,hj,a,not_lt.mp smallθ⟩)
      exact Or.inr (Or.inr (le_of_not_gt fun e => by
        rw [show t v = l.t v by simp [t,e]] at z
        linarith))
    · have sd (g : Fin n → ℝ) (x : ℝ) : ∑ v, g v / x = (∑ v, g v) / x := by
        simp [div_eq_mul_inv,← sum_mul]
      unfold f
      rw [sum_add_distrib,← mul_sum,sum_add_distrib,← sum_filter,
        show univ.filter (fun v => v ∈ J) = J by ext; simp,sd,sd]
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add j
        (div_le_div_of_nonneg_right cost kp.le)) wn) le_rfl

end EvoMoranAsymptotics
