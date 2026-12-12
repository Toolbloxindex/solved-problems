module

public import UnionClosed040111.Family

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

def avg (X : Dist α) (f : α → ℝ) : ℝ := ∑ x, X.p x * f x

lemma avg_map (X : Dist α) (f : α → β) (g : β → ℝ) :
    avg (X.map f) g = avg X (fun x => g (f x)) := X.sum_map f g

lemma avg_add (X : Dist α) (f g : α → ℝ) :
    avg X (fun x => f x + g x) = avg X f + avg X g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_mul (X : Dist α) (a : ℝ) (f : α → ℝ) :
    avg X (fun x => a * f x) = a * avg X f := by
  simp [avg, mul_sum, mul_left_comm]

lemma avg_congr (X : Dist α) {f g : α → ℝ} (h : ∀ x, 0 < X.p x → f x = g x) :
    avg X f = avg X g := by
  refine sum_congr rfl fun x _ => ?_
  rcases (X.nonneg x).eq_or_lt with he|hp
  · rw [← he, zero_mul, zero_mul]
  · rw [h x hp]

lemma avg_mono (X : Dist α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    avg X f ≤ avg X g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (X.nonneg x)

def entropy (X : Dist α) := H X * log 2
def kl (X Y : Dist α) := avg X (fun x => log (X.p x / Y.p x))

lemma entropy_eq (X : Dist α) : entropy X = -avg X (fun x => log (X.p x)) := by
  have hp := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  simp only [entropy, H, Real.logb, avg, ← mul_div_assoc, ← sum_div, neg_mul,
    div_mul_cancel₀ _ hp]

lemma kl_nonneg {X Y : Dist α} (h : AbsCont X Y) : 0 ≤ kl X Y := by
  have h' := DKL_nonneg h
  simp only [DKL, Real.logb, ← mul_div_assoc, ← sum_div] at h'
  simpa only [zero_mul,kl,avg] using (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp h'

lemma kl_eq {X Y : Dist α} (h : AbsCont X Y) :
    kl X Y = -entropy X - avg X (fun x => log (Y.p x)) := by
  rw [entropy_eq, neg_neg]
  unfold kl
  calc
    _ = avg X (fun x => log (X.p x) - log (Y.p x)) :=
      avg_congr _ fun x hx => Real.log_div hx.ne' (h x hx).ne'
    _ = _ := by simp only [avg, mul_sub, sum_sub_distrib]

lemma AbsCont.push {X Y : Dist α} (h : AbsCont X Y) (f : α → β) :
    AbsCont (X.map f) (Y.map f) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := map_preimage_pos _ _ _ hy
  exact map_pos_at Y f x (h x hx)

/-- Replace the marginal on the fibres of f and retain the reference conditional laws. -/
def liftMarginal (Q : Dist α) (f : α → β) (R : Dist β) (h : AbsCont R (Q.map f)) :
    Dist α where
  p x := Q.p x * (R.p (f x) / (Q.map f).p (f x))
  nonneg x := mul_nonneg (Q.nonneg x) (div_nonneg (R.nonneg _) ((Q.map f).nonneg _))
  sum_eq_one := by
    rw [← Q.sum_map f (fun y => R.p y / (Q.map f).p y), ← R.sum_eq_one]
    refine sum_congr rfl fun y _ => ?_
    rcases (R.nonneg y).eq_or_lt with he|hp
    · simp [← he]
    · exact mul_div_cancel₀ _ (h y hp).ne'

lemma lift_map (Q : Dist α) (f : α → β) (R : Dist β) (h : AbsCont R (Q.map f)) :
    (liftMarginal Q f R h).map f = R := by
  classical
  ext y
  rw [Dist.map_p]
  calc
    _ = (Q.map f).p y * (R.p y / (Q.map f).p y) := by
      conv_rhs => lhs; rw [Dist.map_p]
      rw [sum_mul]
      refine sum_congr rfl fun x hx => ?_
      change Q.p x * (R.p (f x) / (Q.map f).p (f x)) = _
      rw [(mem_filter.mp hx).2]
    _ = R.p y := by
      rcases (R.nonneg y).eq_or_lt with he|hp
      · simp [← he]
      · exact mul_div_cancel₀ _ (h y hp).ne'

lemma lift_ac (Q : Dist α) (f : α → β) (R : Dist β) (h : AbsCont R (Q.map f)) :
    AbsCont (liftMarginal Q f R h) Q := by
  intro x hx
  rcases (Q.nonneg x).eq_or_lt with he|hp
  · simp [liftMarginal, ← he] at hx
  · exact hp

theorem lift_kl (Q : Dist α) (f : α → β) (R : Dist β) (h : AbsCont R (Q.map f)) :
    kl (liftMarginal Q f R h) Q = kl R (Q.map f) := by
  let L := liftMarginal Q f R h
  calc
    _ = avg L (fun x => log (R.p (f x) / (Q.map f).p (f x))) := by
      apply avg_congr
      intro x hx
      have hp := lift_ac Q f R h x hx
      rw [show (liftMarginal Q f R h).p x = Q.p x * (R.p (f x) / (Q.map f).p (f x)) from rfl,
        mul_div_cancel_left₀ _ hp.ne']
    _ = _ := by rw [← avg_map L f (fun y => log (R.p y / (Q.map f).p y)), lift_map,kl]

theorem kl_project {X Y : Dist α} (h : AbsCont X Y) (f : α → β) :
    kl (X.map f) (Y.map f) ≤ kl X Y := by
  let Z := liftMarginal Y f (X.map f) (h.push f)
  have hz : AbsCont X Z := fun x hx =>
    mul_pos (h x hx) (div_pos (map_pos_at X f x hx) (map_pos_at Y f x (h x hx)))
  have he : kl X Y = kl X Z + kl (X.map f) (Y.map f) := by
    unfold kl
    rw [avg_map, ← avg_add]
    apply avg_congr
    intro x hx
    rw [Real.log_div hx.ne' (h x hx).ne', Real.log_div hx.ne' (hz x hx).ne']
    change _ = log (X.p x) - log (Y.p x * ((X.map f).p (f x) / (Y.map f).p (f x))) + _
    rw [Real.log_mul (h x hx).ne' (div_pos (map_pos_at X f x hx)
      (map_pos_at Y f x (h x hx))).ne']
    ring
  linarith [kl_nonneg hz]

/-- Exact change of cross-entropy, including null atoms. -/
theorem kl_change {X Y Z : Dist α} (h : AbsCont X Y) (hz : AbsCont X Z) :
    kl X Z = kl X Y + avg X (fun x => log (Y.p x / Z.p x)) := by
  unfold kl
  rw [← avg_add]
  apply avg_congr
  intro x hx
  rw [Real.log_div hx.ne' (hz x hx).ne', Real.log_div hx.ne' (h x hx).ne',
    Real.log_div (h x hx).ne' (hz x hx).ne']
  ring

theorem square_decoupling (μ : Dist (α × β)) (f : α → β → ℝ) (w : β → ℝ)
    (hw : ∀ b, 0 ≤ w b) :
    avg μ.condIndepCopy (fun p => w p.2 * (f p.1.1 p.2 * f p.1.2 p.2)) =
      avg μ.snd (fun b => w b * (avg (μ.condFst b) (fun a => f a b))^2) ∧
    0 ≤ avg μ.condIndepCopy (fun p => w p.2 * (f p.1.1 p.2 * f p.1.2 p.2)) := by
  suffices he : avg μ.condIndepCopy (fun p => w p.2 * (f p.1.1 p.2 * f p.1.2 p.2)) =
      avg μ.snd (fun b => w b * (avg (μ.condFst b) (fun a => f a b))^2) by
    exact ⟨he, he.symm ▸ (show 0 ≤ avg μ.snd
      (fun b => w b * (avg (μ.condFst b) (fun a => f a b))^2) from
      sum_nonneg fun b _ => mul_nonneg (μ.snd.nonneg b) (mul_nonneg (hw b) (sq_nonneg _)))⟩
  unfold avg
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun b _ => ?_
  dsimp only
  rw [Fintype.sum_prod_type, sq, sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  simp only [Dist.condIndepCopy]
  ring

end
end UnionClosed040111
