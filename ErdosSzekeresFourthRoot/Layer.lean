module

public import ErdosSzekeresFourthRoot.NodeCost

/-! The moment estimate for one dyadic scale. -/

@[expose] public section
noncomputable section
namespace ES
open Real Finset
open scoped Classical

variable {m n h l k r D d dx dy i j K : ℕ} {p q : ℝ} {M : Mask} {s : Bits}

theorem exp_linear {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) : exp x - 1 ≤ 2*x := by
  have he := exp_bound' hx h1 (show 0 < 2 by decide)
  norm_num [sum_range_succ, Nat.factorial] at he
  nlinarith

theorem node_moment (hl : Mask.Legal m dx dy M) (hn : m = n + (dx + dy))
    (hh : 0 < h) (hq : 1 ≤ q) (hp : 0 ≤ p) (hp' : p ≤ 2)
    (hD : 40*q*D ≤ h) :
    mean n (fun s => exp (q * randomCost m h l k D p M j s)) ≤
      exp (q * (rare h l q + 40*p*D/h * tailProb h (width h (k+1)))) := by
  have hr := hh.trans_le (width_pos hh (k+1))
  have he := excursion_tail hl hn hr hh j
  have hq0 : 0 ≤ q := by linarith
  have hrate : 0 ≤ rate h l k D := by unfold rate; split <;> positivity
  have hf := mean_flag he (show 0 ≤ q * (p * rate h l k D) by positivity)
  simp only [randomCost,mul_ite,mul_zero]
  apply hf.trans
  apply exp_le_exp.mpr
  change tailProb h _ * _ ≤ _
  rcases eq_or_ne k 0 with rfl|hk
  · have ht : tailProb h (width h (0+1)) = 4 * exp (-(h:ℝ)/20) := by
      unfold tailProb width
      congr 2
      norm_num
      field_simp
      ring
    have hu : q * (p * (l:ℝ)) ≤ 2*q*l := by
      nlinarith [mul_le_mul_of_nonneg_right hp' (show 0 ≤ q*l by positivity)]
    rw [ht,rate,ite_eq_left rfl]
    refine le_trans (mul_le_mul_of_nonneg_left
      (show exp (q*(p*l))-1 ≤ exp (2*q*l) by linarith [exp_le_exp.mpr hu])
      (by positivity : 0 ≤ 4 * exp (-(h:ℝ)/20))) ?_
    have hpos : 0 ≤ 40*p*(D:ℝ)/h * (4 * exp (-(h:ℝ)/20)) := by positivity
    rw [mul_assoc (4:ℝ) (exp _),← exp_add]
    rw [show -(h:ℝ)/20 + 2*q*l = 2*q*l - h/20 by ring]
    unfold rare
    exact le_mul_of_one_le_left (by positivity) hq |>.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hpos) hq0)
  rw [rate,ite_eq_right hk]
  have hsmall : q * (p * (20 * (D:ℝ) / h)) ≤ 1 := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    linarith [mul_le_mul_of_nonneg_right hp' (show 0 ≤ q*(D:ℝ) by positivity)]
  have ht := exp_linear (by positivity) hsmall
  have hn' : 0 ≤ tailProb h (width h (k+1)) := by unfold tailProb; positivity
  refine (mul_le_mul_of_nonneg_left ht hn').trans ?_
  have hrare : 0 ≤ rare h l q := by unfold rare; positivity
  rw [mul_add]
  refine le_add_of_nonneg_of_le (mul_nonneg hq0 hrare) ?_
  exact le_of_eq (by ring)

theorem scale_moment (hl : Mask.Legal m dx dy M) (hn : m = n + (dx+dy))
    (hh : 0 < h) (hq : 1 ≤ q) (hp : 0 ≤ p) (hp' : p ≤ 2)
    (D : ℕ → ℕ) (hD : ∀ j, 40*q*D j ≤ h) (k l N : ℕ) :
    Moment n q 1 (∑ j ∈ range N, (rare h l q + 40*p*D j/h * tailProb h (width h (k+1))))
      (fun s => ∑ j ∈ range N, randomCost m h l k (D j) p M j s) := by
  let r := width h (k+1)
  let t := startAt m r M
  refine moment_independent _ _ (fun j => Ico (t j) (t (j+1)))
    (fun j s => randomCost m h l k (D j) p M j s) _ ?_ ?_
    (fun j _ => node_moment hl hn hh hq hp hp' (hD j))
  · intro j _ s v he
    have hh : excursion m r h M j s ↔ excursion m r h M j v := swing_local he
    change (if excursion m r h M j s then _ else _) = (if excursion m r h M j v then _ else _)
    rw [hh]
  intro i _ j _ hij
  have ht : Monotone t := start_mono hl r
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨hl,hu⟩ := mem_Ico.mp hz
  obtain ⟨hl',hu'⟩ := mem_Ico.mp hz'
  rcases lt_or_gt_of_ne hij with h|h
  · exact (hu.trans_le (ht (show i+1 ≤ j from h))).not_ge hl'
  exact (hu'.trans_le (ht (show j+1 ≤ i from h))).not_ge hl

theorem det_sum (hl : Mask.Legal m dx dy M) (hh : 0 < h)
    (hd : dx+dy ≤ 12*h) (hp : 0 ≤ p) (k l N : ℕ) :
    ∑ j ∈ range N, detCost m h l k p M j ≤ p*l*385 := by
  let r := width h (k+1)
  unfold detCost
  dsimp only
  rw [← mul_sum,sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : ∑ j ∈ range N, (if j=m/r then (1:ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']
    split <;> norm_num
  have hsum : ∑ j ∈ range N, 32 * ((inserted m r M (j+1) : ℝ) - inserted m r M j)/h =
      32 * ((inserted m r M N : ℝ) - inserted m r M 0)/h := by
    simp only [div_eq_mul_inv,← sum_mul,← mul_sum]
    rw [sum_range_sub (fun j => (inserted m r M j : ℝ))]
  rw [hsum]
  have ht : (inserted m r M N : ℝ) ≤ 12*h := by
    have h1 := hl.stair.mono (min_le_right (N*r) m)
    have h2 : inserted m r M N ≤ 12*h := h1.trans (by
      rw [Mask.total,hl.endP,hl.endN]; exact hd)
    exact_mod_cast h2
  have hu : 32 * ((inserted m r M N : ℝ) - inserted m r M 0)/h ≤ 384 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) (inserted m r M 0)]
  change _ + (∑ j ∈ range N, (if j=m/r then (1:ℝ) else 0)) ≤ _
  linarith

end ES
