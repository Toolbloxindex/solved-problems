module

public import UnionClosed040111.Decoupling
public import UnionClosed040111.Low

@[expose] public section

namespace UnionClosed040111
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {α β : Type*} [Fintype α] [Fintype β]

theorem square_lower (μ : Dist (α × β)) (f : α → ℝ) (w : β → ℝ)
    (hw : ∀ b, 0 ≤ w b) :
    (avg μ (fun p => w p.2*f p.1))^2 ≤
      avg μ (fun p => w p.2) *
      avg μ.condIndepCopy (fun p => w p.2*(f p.1.1*f p.1.2)) := by
  let g := fun p : α × β => w p.2*f p.1
  let a := avg μ (fun p => w p.2)
  let c := avg μ g
  let d := avg μ.condIndepCopy (fun p => w p.2*(f p.1.1*f p.1.2))
  have hl : avg μ.condIndepCopy (fun p => g (p.1.1,p.2)) = c := by
    rw [← avg_map μ.condIndepCopy (fun p => (p.1.1,p.2)) g,Dist.condIndepCopy_map_fst]
  have hr : avg μ.condIndepCopy (fun p => g (p.1.2,p.2)) = c := by
    rw [← avg_map μ.condIndepCopy (fun p => (p.1.2,p.2)) g,Dist.condIndepCopy_map_snd]
  have ha : avg μ.condIndepCopy (fun p => w p.2) = a := by
    rw [← avg_map μ.condIndepCopy (fun p => (p.1.1,p.2)) (fun p => w p.2),
      Dist.condIndepCopy_map_fst]
  have hh (s t : ℝ) : 0 ≤ s^2*a + t^2*d - 2*s*t*c := by
    have he := (square_decoupling μ (fun i _ => s-t*f i) w hw).2
    refine he.trans_eq ?_
    have heq : 2*s*t*c = s*t*c+s*t*c := by ring
    rw [heq,← hl,← ha]
    rw [hl,show s*t*c+s*t*c = s*t*avg μ.condIndepCopy (fun p => g (p.1.1,p.2)) +
      s*t*avg μ.condIndepCopy (fun p => g (p.1.2,p.2)) by rw [hl,hr]]
    unfold d
    rw [← avg_mul,← avg_mul,← avg_mul,← avg_mul,← avg_add,← avg_add,← avg_sub]
    apply avg_congr
    intro p _
    unfold g
    ring
  have hn : 0 ≤ a := avg_positive μ (fun p => hw p.2)
  change c^2 ≤ a*d
  rcases hn.eq_or_lt with he|hp
  · have h := hh (d+1) c
    rw [← he] at h ⊢
    have hd : 0 ≤ d := (square_decoupling μ (fun i _ => f i) w hw).2
    nlinarith [mul_nonneg hd (sq_nonneg c)]
  apply le_of_mul_le_mul_left _ hp
  linarith [hh c a]

lemma single_mem {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    singleRate x y ∈ Set.Icc (0:ℝ) 1 := by
  rcases ((mul_le_of_le_one_left hy.1 hx.2).trans hy.2).eq_or_lt with h|h
  · simp [singleRate,h]
  exact ⟨hx.1.trans (single_rate_bounds hx hy h).1,(single_rate_bounds hx hy h).2⟩

def lowBonus (μ : Dist (α × β)) (l : α → ℝ) (w : β → ℝ) :=
  avg μ.condIndepCopy (fun p => w p.2*B₀ (l p.1.1*l p.1.2))

theorem bonus_lower (μ : Dist (α × β)) (l : α → ℝ) (w : β → ℝ)
    (hl : ∀ a, l a ∈ Set.Icc (0:ℝ) 1) (hw : ∀ b, 0 ≤ w b) :
    0 ≤ lowBonus μ l w ∧
    2/3*(avg μ (fun p => w p.2*bonusShape (l p.1)))^2 ≤
      avg μ (fun p => w p.2)*lowBonus μ l w := by
  let f := fun i => bonusShape (l i)
  have he : 2/3*avg μ.condIndepCopy (fun p => w p.2*(f p.1.1*f p.1.2)) ≤ lowBonus μ l w := by
    rw [← avg_mul]
    apply avg_mono
    intro p
    have h := mul_le_mul_of_nonneg_left (bonus_pointwise (hl p.1.1) (hl p.1.2)) (hw p.2)
    unfold f
    linarith
  constructor
  · exact (mul_nonneg (by norm_num) (square_decoupling μ (fun i _ => f i) w hw).2).trans he
  · refine (mul_le_mul_of_nonneg_left (square_lower μ f w hw) (by norm_num : (0:ℝ) ≤ 2/3)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left he (avg_positive μ fun p => hw p.2)

end
end UnionClosed040111
