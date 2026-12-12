module

public import EvoMoranAsymptotics.Drops

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real
namespace Optimal
variable {h j : ℕ}

def base (r : ℝ) (h j : ℕ) :=
  if j < 2 then h * log r / 2 else shape r h j

def allowance (r : ℝ) := 16 * I r + 8 * profile r 0
def shift (r : ℝ) (n h : ℕ) :=
  (log n - 2*h*I r - ∑ j ∈ range (h-1), base r h j) / ((h:ℝ)-1)
def ratio (r : ℝ) (n h j : ℕ) := exp (base r h j + shift r n h)
def spread (r : ℝ) (h : ℕ) := exp (h * log r / 2)

lemma base_bounds (hr : 1 < r) (hp : 0 < h) (hj : j ≤ h) :
    h * log r / 2 ≤ base r h j ∧ base r h j ≤ shape r h j := by
  have a := (shape_bounds hr hp hj).1
  have b := mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (log_pos hr).le
  unfold base
  split <;> constructor <;> linarith

lemma total_shape (hr : 1 < r) (hp : 0 < h) :
    let S := ∑ j ∈ range h, shape r h j
    S ≤ h^2 * I r ∧ h^2 * I r ≤ S + h * profile r 0 := by
  obtain ⟨a,b⟩ := mesh_sum hp (profile_decreases hr)
  rw [profile_integral hr] at a b
  simp only [shape,← mul_sum]
  have z := (log_pos hr).le.trans (profile_min_log hr (Set.right_mem_Icc.mpr zero_le_one))
  have p := Nat.cast_nonneg (α := ℝ) h
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a p]
  · linarith only [mul_le_mul_of_nonneg_left b p,mul_nonneg p z]

lemma total_base (hr : 1 < r) (hh : 3 ≤ h) :
    let S := ∑ j ∈ range (h-1), base r h j
    S ≤ h^2 * I r ∧ h^2 * I r ≤ S + 4 * h * profile r 0 := by
  have hp : 0 < h := by omega
  have bp (j) (hj : j ≤ h) : 0 ≤ base r h j :=
    le_trans (by have := log_pos hr; positivity) (base_bounds hr hp hj).1
  have a := total_shape hr hp
  have e : ∑ j ∈ range h, base r h j =
      (∑ j ∈ range (h-1), base r h j) + base r h (h-1) := by
    simpa only [Nat.sub_add_cancel hp] using sum_range_succ (base r h) (h-1)
  have f : (∑ j ∈ range h, shape r h j) - ∑ j ∈ range h, base r h j ≤
      2 * (h * profile r 0) := by
    rw [← sum_sub_distrib]
    let g := fun j => shape r h j - base r h j
    have d : ∑ j ∈ range 2, g j = ∑ j ∈ range h, g j := by
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      unfold g base
      rw [ite_eq_right (mt mem_range.mpr hj),sub_self]
    rw [← d]
    apply (sum_le_sum (g := fun _ => h * profile r 0) ?_).trans
    · simp
    intro j hj
    have u : j ≤ h := by have := mem_range.mp hj; omega
    exact (sub_le_self _ (bp j u)).trans (shape_bounds hr hp u).2
  have u := (base_bounds hr hp (Nat.sub_le h 1)).2.trans (shape_bounds hr hp (Nat.sub_le h 1)).2
  have w : ∑ j ∈ range h, base r h j ≤ ∑ j ∈ range h, shape r h j :=
    sum_le_sum fun j hj => (base_bounds hr hp (mem_range.mp hj).le).2
  dsimp only
  constructor <;> linarith only [e,f,a.1,a.2,w,u,bp _ (Nat.sub_le h 1)]

structure Depth (n : ℕ) (r : ℝ) (h : ℕ) : Prop where
  fit : 1 < r
  height : 3 ≤ h
  below : I r * ((h:ℝ)+1)^2 ≤ log n
  above : log n ≤ I r * ((h:ℝ)+2)^2

namespace Depth
variable (d : Depth n r h)
include d
lemma hp : 0 < h := by have := d.height; omega
lemma real_h : (3:ℝ) ≤ h := by exact_mod_cast d.height

lemma adjust : 0 ≤ shift r n h ∧ shift r n h ≤ allowance r := by
  have a := d.real_h
  have b := I_pos d.fit
  have f := (log_pos d.fit).trans_le (profile_min_log d.fit (Set.left_mem_Icc.mpr zero_le_one))
  obtain ⟨l,u⟩ := total_base d.fit d.height
  have p : 0 < (h:ℝ)-1 := by linarith
  unfold shift allowance
  constructor
  · exact div_nonneg (by linarith only [l,b,d.below]) p.le
  · rw [div_le_iff₀ p]
    linarith only [u,d.above,mul_le_mul_of_nonneg_right a b.le,
      mul_le_mul_of_nonneg_right a f.le,b,f]

lemma ratio_bounds (hj : j < h) :
    spread r h ≤ ratio r n h j ∧ ratio r n h j ≤ exp (shape r h j) * exp (allowance r) := by
  have a := base_bounds d.fit d.hp hj.le
  rw [spread,ratio,← exp_add]
  exact ⟨exp_le_exp.mpr (a.1.trans (le_add_of_nonneg_right d.adjust.1)),
    exp_le_exp.mpr (add_le_add a.2 d.adjust.2)⟩

lemma first_ratios (hj : j < 2) : ratio r n h j ≤ spread r h * exp (allowance r) := by
  rw [ratio,base,ite_eq_left hj,spread,← exp_add]
  exact exp_le_exp.mpr (add_le_add le_rfl d.adjust.2)

end Depth
end Optimal

end EvoMoranAsymptotics
