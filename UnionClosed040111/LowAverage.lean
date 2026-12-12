module

public import UnionClosed040111.Bonus
public import UnionClosed040111.LossBound

@[expose] public section

namespace UnionClosed040111
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {α β : Type*} [Fintype α] [Fintype β]

theorem loss_expectation (X : Dist α) (f : α → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    {m e u : ℝ} (hmean : avg X f = m) (hent : avg X (fun i => binEntropy (f i)) = e)
    (hu : avg (X.prod X) (fun ij => binEntropy (f ij.1*f ij.2)) = u) :
    0 ≤ 2*m*e-u ∧ √(2*m*e-u) ≤ 21/25 * avg X (fun i => bonusShape (f i)) + e/12 := by
  let g := fun i => √(diagLoss (f i))
  have hg := avg_positive X (f := g) fun i => sqrt_nonneg _
  have hs := avg_mono X fun i => diag_estimate (hf i)
  simp only [div_eq_inv_mul (binEntropy _) 12,avg_add,avg_mul,hent] at hs
  have he : avg (X.prod X) (fun p => loss (f p.1) (f p.2)) = 2*m*e-u := by
    unfold loss
    rw [avg_sub,avg_add,avg_separate X X f (fun i => binEntropy (f i)),
      avg_separate_rev X X (fun i => binEntropy (f i)) f,hmean,hent,hu]
    ring
  constructor
  · rw [← he]
    exact avg_positive _ fun p => hasSum_le (fun n =>
      mul_nonneg (mul_nonneg (weight_nn n) (mode_range (hf p.1) n).1)
        (mode_range (hf p.2) n).1) hasSum_zero (loss_series (hf p.1) (hf p.2))
  have h : 2*m*e-u ≤ (avg X g)^2 := by
    rw [← he,sq,← avg_separate]
    exact avg_mono _ fun p => loss_cs (hf p.1) (hf p.2)
  exact ((sqrt_le_iff).mpr ⟨hg,h⟩).trans (by unfold g; linarith)

lemma rate_expectation (X : Dist α) (f : α → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    {m e : ℝ} (hmean : avg X f = m) (hent : avg X (fun i => binEntropy (f i)) = e) :
    2*(1-m-e)*avg X (fun i => bonusShape (f i)) ≤
      avg (X.prod X) (fun p => (1-f p.1*f p.2)*bonusShape (singleRate (f p.1) (f p.2))) := by
  have hh := avg_mono (X.prod X) fun p => rate_bonus (hf p.1) (hf p.2)
  let a := fun i => bonusShape (f i)
  let b := fun i => 1-f i-binEntropy (f i)
  rw [avg_add,avg_separate X X a b,avg_separate_rev X X b a] at hh
  have hb : avg X b = 1-m-e := by
    unfold b
    rw [avg_sub,avg_sub,avg_const,hmean,hent]
  rw [hb] at hh
  unfold a at hh
  linarith

lemma bonus_scalar {m e z g a b : ℝ} (hm : 59889/100000 ≤ m) (hm' : m ≤ 65/100)
    (he : 0 < e) (he' : e ≤ 3/10000) (hz : 0 ≤ z) (hg : 0 ≤ g)
    (hd : √(z*e) ≤ 21/25*g+e/12) (ha : 2*(1-m-e)*g ≤ a)
    (hb : 2/3*a^2 ≤ (1-m^2)*b) :
    coefficient m * (max (√z-√e/12) 0)^2 ≤ b/e := by
  let r := max (√z-√e/12) 0
  have hr : r*√e ≤ 21/25*g := by
    unfold r
    rw [max_mul_of_nonneg _ _ (sqrt_nonneg e),zero_mul,max_le_iff]
    rw [sqrt_mul hz] at hd
    exact ⟨by linarith [sq_sqrt he.le],by positivity⟩
  have hp : 0 < 1-m-3/10000 := by linarith
  have hp' : 0 < 1-m^2 := by nlinarith
  have hr' : 0 ≤ r := le_max_right _ _
  have hh : 2*(1-m-3/10000)*(r*√e) ≤ 21/25*a := by
    linarith [mul_le_mul_of_nonneg_left hr hp.le,mul_le_mul_of_nonneg_right he' hg]
  have hs := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,mul_pow (r : ℝ), sq_sqrt he.le] at hs
  unfold coefficient
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) he]
  change 8*(1-m-3/10000)^2*r^2*e ≤ _
  linarith

theorem low_average (X : Dist α) (f : α → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    {m e u : ℝ} (hm : 59889/100000 ≤ m) (he : 0 ≤ e) (he' : e ≤ 3/10000)
    (hmean : avg X f = m) (hent : avg X (fun i => binEntropy (f i)) = e)
    (hu : avg (X.prod X) (fun ij => binEntropy (f ij.1*f ij.2)) = u)
    (μ : Dist ((α × α) × β)) (w : β → ℝ) (hw : ∀ b, 0 ≤ w b)
    (hμ : ∀ v : α × α → ℝ, avg μ (fun p => w p.2*v p.1) =
      avg (X.prod X) (fun p => (1-f p.1*f p.2)*v p)) :
    7/4*(1+1/10000000)*e ≤
      3/2*u + lowBonus μ (fun p => singleRate (f p.1) (f p.2)) w := by
  let l := fun p : α × α => singleRate (f p.1) (f p.2)
  have hb := bonus_lower μ l w (fun p => single_mem (hf p.1) (hf p.2)) hw
  rcases he.eq_or_lt with he|he
  · have hn : 0 ≤ u := by
      rw [← hu]
      exact avg_positive _ fun p => binEntropy_nonneg (mul_nonneg (hf p.1).1 (hf p.2).1)
        ((mul_le_of_le_one_left (hf p.2).1 (hf p.1).2).trans (hf p.2).2)
    change _ ≤ _ + lowBonus μ l w
    linarith [hb.1]
  have hh := loss_expectation X f hf hmean hent hu
  let z := (2*m*e-u)/e
  have hz : 0 ≤ z := div_nonneg hh.1 he.le
  have hz' : z ≤ 13/100*m := (div_le_iff₀ he).mpr
    (by rw [← hu]; exact loss_bound X f hf hm he he' hmean hent)
  have ze : z*e = 2*m*e-u := div_mul_cancel₀ _ he.ne'
  have hs : ∀ _ : m ≤ 65/100, coefficient m * (max (√z-√e/12) 0)^2 ≤ lowBonus μ l w/e := by
    intro hm'
    let g := fun i => bonusShape (f i)
    have hg : 0 ≤ avg X g := avg_positive _ fun i =>
      mul_nonneg (hf i).1 (sqrt_nonneg _)
    have ha := rate_expectation X f hf hmean hent
    rw [← hμ (fun p => bonusShape (l p))] at ha
    have hc := hμ (fun _ => 1)
    simp only [mul_one,avg_sub,avg_const,avg_separate X X f f,hmean,← sq] at hc
    exact bonus_scalar hm hm' he he' hz hg (by rw [ze]; exact hh.2) ha (by rw [← hc]; exact hb.2)
  have H := mul_lt_mul_of_pos_right (low_finish hm he' hz hz' (div_nonneg hb.1 he.le) hs) he
  rw [add_mul,div_mul_cancel₀ _ he.ne'] at H
  change _ ≤ _ + lowBonus μ l w
  linarith

end
end UnionClosed040111
