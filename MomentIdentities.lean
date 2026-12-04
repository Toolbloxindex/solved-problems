module

public import FourRowSource
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace A181198Reduction

def moment (m s j : ℕ) : ℚ :=
  ∑ c ∈ Finset.range (s+1),
    (m.choose c : ℚ) * (m.choose (s-c) : ℚ) / ((m:ℚ)+c+1+j)

private abbrev Seq := ℕ → ℚ

private def bin (m : ℕ) (c : ℕ) : ℚ := m.choose c

private def lag (f : Seq) : Seq
  | 0 => 0
  | n+1 => f n

private def conv (f g : Seq) (s : ℕ) : ℚ :=
  ∑ c ∈ Finset.range (s+1), f c * g (s-c)

private def times (a : ℚ) (f : Seq) (c : ℕ) : ℚ := a * f c

private theorem conv_comm (f g : Seq) : conv f g = conv g f := by
  funext s
  unfold conv
  rw [← Finset.sum_range_reflect (fun c => f c*g (s-c))]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ s := by have := Finset.mem_range.mp hi; omega
  simp [Nat.sub_sub_self h,mul_comm]

private theorem conv_lag (f g : Seq) : conv (lag f) g = lag (conv f g) := by
  funext s
  cases s with
  | zero => simp [lag,conv]
  | succ s =>
    unfold conv
    rw [Finset.sum_range_succ']
    simp [lag]

private theorem conv_add (f g h : Seq) : conv (f+g) h = conv f h + conv g h := by
  funext s
  simp [conv,add_mul,Finset.sum_add_distrib]

private theorem conv_sub (f g h : Seq) : conv (f-g) h = conv f h - conv g h := by
  funext s
  simp [conv,sub_mul,Finset.sum_sub_distrib]

private theorem conv_times (a : ℚ) (f g : Seq) : conv (times a f) g = times a (conv f g) := by
  funext s
  simp only [conv,times,Finset.mul_sum,mul_assoc]

private theorem pascal (m : ℕ) : bin (m+1) = bin m + lag (bin m) := by
  funext s
  cases s with
  | zero => simp [bin,lag]
  | succ s => simp [bin,lag,Nat.choose_succ_succ,add_comm]

private theorem vandermonde (m n : ℕ) : conv (bin m) (bin n) = bin (m+n) := by
  induction m with
  | zero =>
    funext s
    rw [conv, Finset.sum_range_succ']
    simp [bin,Nat.choose_zero_succ]
  | succ m ih =>
    rw [pascal m, conv_add, conv_lag, ih, ← pascal (m+n)]
    rw [Nat.succ_add]

private def raw (m j c : ℕ) : ℚ := bin m c / ((m:ℚ)+c+1+j)

private theorem conv_raw (m j s : ℕ) : conv (raw m j) (bin m) s = moment m s j := by
  unfold conv moment
  apply Finset.sum_congr rfl
  intro i _
  unfold raw bin
  ring

private theorem adjacent (m s : ℕ) :
    ((m:ℚ)+1)*bin m s = bin (m+1) (s+1)*((s:ℚ)+1) := by
  unfold bin
  exact_mod_cast Nat.add_one_mul_choose_eq m s

/-- At the last index of the longer sum, both sides reduce to the same raw coefficient. -/
theorem moment_rank_step (m s : ℕ) :
    ((s:ℚ)+1+m+1)*moment m (s+1) 0 + (s+1)*moment m s 0 =
      ((2*m+1).choose (s+1):ℚ) := by
  have rhs : bin (2*m+1) (s+1) = conv (bin m) (bin (m+1)) (s+1) := by
    rw [vandermonde,show 2*m+1=m+(m+1) by omega]
  change _ = bin (2*m+1) (s+1)
  rw [rhs,← conv_raw,← conv_raw]
  unfold conv
  rw [Finset.sum_range_succ (f:=fun c => raw m 0 c * bin m (s+1-c)),
      Finset.sum_range_succ (f:=fun c => bin m c * bin (m+1) (s+1-c))]
  rw [mul_add, Finset.mul_sum,Finset.mul_sum]
  have interior : (∑ c ∈ Finset.range (s+1), ((s:ℚ)+1+m+1)*(raw m 0 c*bin m (s+1-c))) +
      (∑ c ∈ Finset.range (s+1), ((s:ℚ)+1)*(raw m 0 c*bin m (s-c))) =
      ∑ c ∈ Finset.range (s+1), bin m c * bin (m+1) (s+1-c) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    have le : c ≤ s := by have := Finset.mem_range.mp hc; omega
    rw [Nat.succ_sub le]
    have h := adjacent m (s-c)
    have pas := congrFun (pascal m) ((s-c)+1)
    change bin (m+1) ((s-c)+1) = bin m ((s-c)+1) + bin m (s-c) at pas
    rw [pas] at h ⊢
    rw [Nat.cast_sub le] at h
    unfold raw
    push_cast
    field_simp
    linarith only [congrArg (fun x : ℚ => bin m c*x) h]
  have edge : ((s:ℚ)+1+m+1)*(raw m 0 (s+1)*bin m 0) = bin m (s+1)*bin (m+1) 0 := by
    simp [raw,bin]
    field_simp
    ring
  simp only [Nat.sub_self] at *
  linarith only [interior,edge]

end A181198Reduction

namespace A181198Reduction

private theorem raw_second (m : ℕ) :
    times ((m:ℚ)+1) (raw m 0 + times 2 (lag (raw m 1))) = bin (m+1) := by
  funext s
  cases s with
  | zero =>
    simp [times,raw,lag,bin,show (m:ℚ)+1 ≠ 0 by positivity]
  | succ s =>
    simp only [times,raw,Pi.add_apply,lag,Nat.cast_succ,Nat.cast_zero,zero_add,add_zero]
    rw [show (m:ℚ)+(s+1)+1=m+s+1+1 by ring]
    field_simp
    have h := adjacent m s
    simp only [bin,Nat.choose_succ_succ,Nat.cast_add] at h ⊢
    linarith only [h]

private theorem raw_next (m : ℕ) :
    times (2*(2*(m:ℚ)+3)) (lag (raw (m+1) 0)) =
    bin (m+1) + times 2 (lag (bin (m+1))) - times ((m:ℚ)+1) (raw m 0) := by
  funext s
  cases s with
  | zero => simp [times,raw,lag,bin,show (m:ℚ)+1 ≠ 0 by positivity]
  | succ s =>
    simp only [times,raw,Pi.add_apply,Pi.sub_apply,lag,Nat.cast_succ,Nat.cast_zero,add_zero]
    rw [show (m:ℚ)+1+s+1=m+(s+1)+1 by ring]
    field_simp
    have h := adjacent m s
    have g := adjacent (m+1) s
    simp only [bin,Nat.cast_succ,Nat.choose_succ_succ,Nat.cast_add] at h g ⊢
    linarith only [h,g]

/-- Summing the raw identity against the binomial coefficients at the original width. -/
theorem moment_second (m s : ℕ) :
    ((m:ℚ)+1)*(moment m (s+1) 0 + 2*moment m s 1) = ((2*m+1).choose (s+1):ℚ) := by
  have e := congrArg (fun f => conv f (bin m)) (raw_second m)
  rw [conv_times,conv_add,conv_times,conv_lag,vandermonde] at e
  have h := congrFun e (s+1)
  simpa only [times,Pi.add_apply,lag,conv_raw,bin,show m+1+m=2*m+1 by omega] using h

/-- Summing at the next width uses Pascal's identity on the reflected factor. -/
theorem moment_width_step (m s : ℕ) :
    2*(2*(m:ℚ)+3)*moment (m+1) s 0 =
      ((2*m+2).choose (s+1):ℚ) + 2*((2*m+2).choose s:ℚ) -
      ((m:ℚ)+1)*(moment m (s+1) 0 + moment m s 0) := by
  have step : conv (raw m 0) (bin (m+1)) =
      conv (raw m 0) (bin m) + lag (conv (raw m 0) (bin m)) := by
    rw [conv_comm _ (bin (m+1)),pascal,conv_add,conv_lag,conv_comm (bin m)]
  have e := congrArg (fun f => conv f (bin (m+1))) (raw_next m)
  rw [conv_times,conv_lag,conv_sub,conv_add,conv_times,conv_lag,conv_times,vandermonde,step] at e
  have h := congrFun e (s+1)
  simpa only [times,Pi.add_apply,Pi.sub_apply,lag,conv_raw,bin,show m+1+(m+1)=2*m+2 by omega] using h

end A181198Reduction
