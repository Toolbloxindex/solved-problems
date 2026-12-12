module

public import EvoMoranAsymptotics.Sensitivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real intervalIntegral
open MeasureTheory (volume)
namespace Optimal

variable {h i : ℕ}

def x (h i : ℕ) := 1 - (i:ℝ)/h

lemma mesh_mem (hp : 0 < h) (hi : i ≤ h) : x h i ∈ Set.Icc (0:ℝ) 1 := by
  have p : (0:ℝ) < h := by exact_mod_cast hp
  exact ⟨sub_nonneg.mpr ((div_le_one p).mpr (by exact_mod_cast hi)),
    sub_le_self _ (by positivity)⟩

lemma mesh_step (h : ℕ) (i : ℕ) : x h (i+1) + 1/h = x h i := by
  unfold x
  rw [Nat.cast_add,Nat.cast_one,add_div]
  ring

lemma mesh_lt (hp : 0 < h) (i : ℕ) : x h (i+1) < x h i := by
  have p : (0:ℝ) < h := by exact_mod_cast hp
  linarith [mesh_step h i,one_div_pos.mpr p]

lemma left_mem (hi : i < h) : x h (i+1) ∈ Set.Ico (0:ℝ) 1 :=
  ⟨(mesh_mem (by omega) hi).1,(mesh_lt (by omega) _).trans_le (mesh_mem (by omega) hi.le).2⟩

lemma mesh_sum (hp : 0 < h) {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Icc 0 1)) :
    let S := ∑ i ∈ range h, f (x h i)
    S ≤ h * (∫ y in (0:ℝ)..1, f y) ∧ h * (∫ y in (0:ℝ)..1, f y) ≤ S + f 0 - f 1 := by
  have p : (0:ℝ) < h := by exact_mod_cast hp
  have int (i : ℕ) (hi : i < h) : IntervalIntegrable f volume (x h (i+1)) (x h i) :=
    AntitoneOn.intervalIntegrable (by
      rw [Set.uIcc_of_le (mesh_lt hp i).le]
      exact hf.mono (Set.Icc_subset_Icc (mesh_mem hp hi).1 (mesh_mem hp hi.le).2))
  have endp : x h h = 0 := by simp [x,hp.ne']
  have start : x h 0 = 1 := by simp [x]
  have e : ∑ i ∈ range h, (∫ y in x h (i+1)..x h i, f y) = ∫ y in (0:ℝ)..1, f y := by
    have d := sum_integral_adjacent_intervals (a := x h) (n := h) (fun i hi => (int i hi).symm)
    rw [integral_symm 1 0,← neg_eq_iff_eq_neg,← sum_neg_distrib]
    rw [start,endp] at d
    refine Eq.trans (sum_congr rfl fun i _ => ?_) d
    rw [integral_symm (x h i) (x h (i+1)),neg_neg]
  have c (i : ℕ) (a : ℝ) :
      (h:ℝ) * (∫ _y in x h (i+1)..x h i, a) = a := by
    rw [integral_const,smul_eq_mul,← mul_assoc,show x h i - x h (i+1) = 1/h by
      linarith [mesh_step h i],mul_one_div_cancel p.ne',one_mul]
  have inc (i : ℕ) (hi : i < h) (z : ℝ) (hz : z ∈ Set.Icc (x h (i+1)) (x h i)) :
      z ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(mesh_mem hp hi).1.trans hz.1,hz.2.trans (mesh_mem hp hi.le).2⟩
  dsimp only
  rw [← e,mul_sum]
  constructor
  · refine sum_le_sum fun i hi => ?_
    have v := mem_range.mp hi
    apply (c i _).ge.trans
    exact mul_le_mul_of_nonneg_left (integral_mono_on (mesh_lt hp i).le
      intervalIntegrable_const (int i v) fun z hz => hf (inc i v z hz)
        (mesh_mem hp v.le) hz.2) p.le
  · apply le_trans (b := ∑ i ∈ range h, f (x h (i+1)))
    · refine sum_le_sum fun i hi => ?_
      have v := mem_range.mp hi
      apply le_trans _ (c i _).le
      exact mul_le_mul_of_nonneg_left (integral_mono_on (mesh_lt hp i).le
        (int i v) intervalIntegrable_const fun z hz => hf (mesh_mem hp v)
          (inc i v z hz) hz.1) p.le
    · have a := sum_range_succ' (fun i => f (x h i)) h
      rw [sum_range_succ,start,endp] at a
      linarith

lemma A_anti (hr : 1 < r) : AntitoneOn (A r) (Set.Icc 0 1) := by
  intro y hy z hz hyz
  apply (log_le_log_iff (A_pos hr hz) (A_pos hr hy)).mp
  rw [log_A,log_A]
  apply strictMonoOn_arcosh.monotoneOn (zero_lt_one.trans (u_range hr hz).1)
    (zero_lt_one.trans (u_range hr hy).1)
  have e := lt_trans ((div_lt_one (zero_lt_one.trans hr)).mpr hr) hr
  unfold u
  linarith [mul_le_mul_of_nonneg_left hyz (sub_nonneg.mpr e.le)]

lemma log_mesh (hr : 1 < r) (hp : 0 < h) :
    (∑ i ∈ range h, log (A r (x h (i+1)))) ≤
      h * (2 * I r - profile r 0) + log (A r 0) := by
  have a := sum_range_succ' (fun i => log (A r (x h i))) h
  rw [sum_range_succ,show x h h = 0 by simp [x,hp.ne'],show x h 0 = 1 by simp [x],
    root_end hr] at a
  have z := (mesh_sum hp (f := fun y => log (A r y))
    (fun _ hx _ hy h => log_le_log (A_pos hr hy) (A_anti hr hx hy h))).1
  rw [profile_start hr,I]
  linarith only [a,z,log_pos hr]
end Optimal

end EvoMoranAsymptotics
