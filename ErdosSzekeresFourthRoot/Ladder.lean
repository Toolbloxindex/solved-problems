module

public import ErdosSzekeresFourthRoot.RecordCost

/-! The stage induction with geometric remainders for the three sums. -/

@[expose] public section
noncomputable section
namespace ES
open Real

variable {χ l m e E e₀ d h H a B i A ε : ℕ} {v b u r : ℝ}

structure Budget (l e₀ e i : ℕ) (v b u r : ℝ) : Prop where
  regular : b + 180*v/scale e₀ e^3 ≤ i * (1200*(l:ℝ)^2) + 180*v
  allWords : u + (3*v^2/4)/scale e₀ e^4 ≤ i * (600*(l:ℝ)^2) + 3*v^2/4
  bits : r + (e₀:ℝ)/2/scale e₀ e ≤ i * (45000*(l:ℝ)^3) + e₀/2

theorem Budget.start (hp : 0 < e₀) (l : ℕ) (v : ℝ) : Budget l e₀ e₀ 0 v 0 0 0 := by
  have he : scale e₀ e₀ = 1 := by
    rw [scale,div_self (by positivity),sqrt_one]
  constructor <;> simp [he]

theorem Budget.step (hb : Budget l e₀ e i v b u r)
    (R : Round χ l e₀ e E d h H a B v) (hε : 1920*l^2*ε ≤ E) (hA : (A:ℝ) ≤ 339*scale e₀ E^3) :
    Budget l e₀ E (i+1) v (b + costR χ l E A ε h (cutoff v)) (u + costU χ l E ε h)
      (r + (45000*(l:ℝ)^3 + 8*(e₀:ℝ)/112 / scale e₀ E)) := by
  obtain ⟨h1,h2,h3⟩ := R.ratios
  have hz : 0 < scale e₀ e := zero_lt_one.trans_le (R.toBase.scaled R.lower).1
  have hz' : 0 < scale e₀ E := zero_lt_one.trans_le R.base_scale.1
  obtain ⟨hr,hu,hm⟩ := hb
  have h4 := R.regular_bound hε hA
  have h5 := R.uniform_bound hε
  constructor
  · rw [Nat.cast_add,Nat.cast_one]
    have h6 := mul_le_mul_of_nonneg_left h2 R.positive.le
    simp only [div_eq_mul_inv] at h4 hr h6 ⊢
    linarith only [h4,hr,h6]
  · rw [Nat.cast_add,Nat.cast_one]
    have h6 := mul_le_mul_of_nonneg_left h3 (sq_nonneg v)
    simp only [div_eq_mul_inv] at h5 hu h6 ⊢
    linarith only [h5,hu,h6]
  rw [Nat.cast_add,Nat.cast_one]
  have h6 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) e₀)
  simp only [div_eq_mul_inv] at hm h6 ⊢
  linarith only [hm,h6]

def Reached (χ l e₀ e : ℕ) (v : ℝ) :=
  ∃ (i A ε : ℕ) (b u r C : ℝ),
    2^i ≤ e^3 ∧ e ≤ 2^l ∧ e₀ ≤ e ∧
    (A:ℝ) ≤ 339*scale e₀ e^3 ∧ 1920*l^2*ε ≤ e ∧
    0 ≤ b ∧ C ≤ (2:ℝ)^r ∧ Budget l e₀ e i v b u r ∧
    Nonempty (Account χ (χ+e₀) l e A ε (cutoff v) (exceptional v l) (i*l) b u C)

theorem start_reached (G : Base χ l e₀ v) : Reached χ l e₀ e₀ v := by
  have hp := G.one
  have h1 := G.below
  have h2 := G.size
  refine ⟨0,0,0,0,0,0,1,?_,by omega,le_rfl,?_,by simp,le_rfl,by simp,
    Budget.start hp _ _,?_⟩
  · rw [pow_zero]
    exact Nat.one_le_pow _ _ hp
  · rw [Nat.cast_zero]
    unfold scale
    positivity
  simpa only [Nat.cast_zero,zero_mul] using
    (show Nonempty (Account χ (χ+e₀) l e₀ 0 0 (cutoff v) (exceptional v l) 0 0 0 1)
      from ⟨startAccount χ l e₀ _ _⟩)

theorem next_reached (R : Round χ l e₀ e E d h H a B v) (hr : Reached χ l e₀ e v) :
    Reached χ l e₀ E v := by
  obtain ⟨i,A,ε,b,u,r,C,hi,_,_,hA,hε,hb,hC,hbgt,⟨acc⟩⟩ := hr
  have h1 := R.cumul hA
  have h2 := R.error hε
  have hs := R.stage h2
  have he := R.diff
  have hu : 2^(i+1) ≤ E^3 := by
    have := Nat.pow_le_pow_left R.bounds.2.1 3
    rw [pow_succ]
    linarith only [hi,this,Nat.zero_le (e^3)]
  have hw : E ≤ 2^l := by
    have := R.bounds.2.2.2.2.2.2
    have := R.size
    omega
  have hc : C * stepMult (χ+E) d H B a ≤
      (2:ℝ)^(r + (45000*(l:ℝ)^3 + 8*(e₀:ℝ)/112 / scale e₀ E)) := by
    rw [Real.rpow_add (by norm_num)]
    exact mul_le_mul hC R.mult (step_nn _ _ _ _ _) (by positivity)
  refine ⟨i+1,A+a,ε+3*H,_,_,_,_,hu,hw,R.bounds.1,h1,h2,?_,hc,hbgt.step R h2 h1,?_⟩
  · apply add_nonneg hb
    unfold costR stageFee regularR
    split <;> positivity
  rw [← he] at hs ⊢
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact ⟨acc.next hs (Nat.le_add_right _ _) R.toBase.chi⟩

theorem reach_top (G : Base χ l e₀ v) :
    ∃ e ≥ χ-2, Reached χ l e₀ e v := by
  suffices ∀ N e : ℕ, χ-2 ≤ e+N → Reached χ l e₀ e v → ∃ E ≥ χ-2, Reached χ l e₀ E v from
    this χ e₀ (by omega) (start_reached G)
  intro N
  induction N with
  | zero => exact fun e h hr => ⟨e,by omega,hr⟩
  | succ N ih =>
    intro e hn hr
    by_cases h : χ-2 ≤ e
    · exact ⟨e,h,hr⟩
    have he : e₀ ≤ e := by
      obtain ⟨_,_,_,_,_,_,_,_,_,hc,_⟩ := hr
      exact hc
    let E := (4*e+2)/3
    let h' := (E+11)/12
    let H := h'/(2048*l^2)
    let a := min H ⌈112*(scale e₀ E)^3⌉₊
    let B := ⌈(χ:ℝ)*a/E⌉₊
    have : e < E := by have := G.one; unfold E; omega
    have R : Round χ l e₀ e E (E-e) h' H a B v :=
      ⟨G,he,lt_of_not_ge h,rfl,by omega,rfl,rfl,rfl,rfl⟩
    exact ih E (by omega) (next_reached R hr)

end ES
