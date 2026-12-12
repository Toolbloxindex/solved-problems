module

public import EvoMoranAsymptotics.Mesh

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real
namespace Optimal
variable {h j : ℕ}

def dropAt (r : ℝ) (h j : ℕ) := A r (x h (min (j+1) h))

def τ (r : ℝ) (h i : ℕ) :=
  exp (∑ j ∈ range i, log (dropAt r h j))

def shape (r : ℝ) (h j : ℕ) := (h:ℝ) * profile r (x h j)
def M (r : ℝ) (h : ℕ) := exp (2 * h * I r)

lemma drop_gt (hr : 1 < r) (hp : 0 < h) (j : ℕ) : r < dropAt r h j := by
  apply root_gt hr
  exact ⟨(mesh_mem hp (min_le_right _ _)).1,sub_lt_self _
    (div_pos (by exact_mod_cast (show 0 < min (j+1) h by omega)) (by exact_mod_cast hp))⟩

lemma drop_pos (hr : 1 < r) (hp : 0 < h) (j : ℕ) : 0 < dropAt r h j :=
  (zero_lt_one.trans hr).trans (drop_gt hr hp j)

lemma drop_mono (hr : 1 < r) (hp : 0 < h) (j : ℕ) :
    dropAt r h j ≤ dropAt r h (j+1) := by
  apply A_anti hr (mesh_mem hp (min_le_right _ _)) (mesh_mem hp (min_le_right _ _))
  unfold x
  gcongr
  omega

lemma τ_step (hr : 1 < r) (hp : 0 < h) (j : ℕ) :
    τ r h (j+1) = τ r h j * dropAt r h j := by
  rw [τ,sum_range_succ,exp_add,exp_log (drop_pos hr hp j)]
  rfl

lemma τ_pos (r : ℝ) (h i : ℕ) : 0 < τ r h i := exp_pos _

lemma τ_grow (hr : 1 < r) (hp : 0 < h) (j : ℕ) :
    r * τ r h j < τ r h (j+1) := by
  rw [τ_step hr hp,mul_comm r]
  exact mul_lt_mul_of_pos_left (drop_gt hr hp j) (τ_pos _ _ _)

lemma τ_large (hr : 1 < r) (hp : 0 < h) (j : ℕ) : 1 ≤ τ r h j := by
  induction j with
  | zero => simp [τ]
  | succ j ih => exact (one_le_mul_of_one_le_of_one_le hr.le ih).trans (τ_grow hr hp j).le

lemma shape_bounds (hr : 1 < r) (hp : 0 < h) (hj : j ≤ h) :
    h * log r ≤ shape r h j ∧ shape r h j ≤ h * profile r 0 := by
  have a := mesh_mem hp hj
  exact ⟨mul_le_mul_of_nonneg_left (profile_min_log hr a) (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left (profile_decreases hr (Set.left_mem_Icc.mpr zero_le_one)
      a a.1) (Nat.cast_nonneg _)⟩

lemma shape_step (hr : 1 < r) (hj : j < h) :
    premium r (dropAt r h j) + shape r h j ≤ shape r h (j+1) := by
  have hp : 0 < h := by omega
  have p : (0:ℝ) < h := by exact_mod_cast hp
  have u := root_gt hr (left_mem hj)
  have f : profile r (x h j) ≤ fee r (x h j) (A r (x h (j+1))) := by
    by_cases z : j = 0
    · subst j
      rw [show x h 0 = 1 by simp [x],profile,fee,fee,root_end hr,sub_self,zero_mul,
        add_zero,zero_mul,add_zero]
      exact log_le_log (zero_lt_one.trans hr) u.le
    exact profile_min hr ⟨(mesh_mem hp hj.le).1,
      sub_lt_self _ (div_pos (by exact_mod_cast Nat.pos_of_ne_zero z) p)⟩ u
  rw [dropAt,min_eq_left hj,shape,shape]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left f p.le))
  rw [← mesh_step h j,profile,fee,fee]
  field_simp
  exact le_of_eq (by ring)

lemma shape_exp (hr : 1 < r) (hj : j < h) :
    (r * dropAt r h j - 1) * exp (shape r h j) ≤
      (dropAt r h j - r) * exp (shape r h (j+1)) := by
  have d := drop_gt hr (by omega : 0 < h) j
  have a := exp_le_exp.mpr (shape_step hr hj)
  rw [exp_add,premium,exp_sub,exp_log (by nlinarith),exp_log (by linarith),
    div_mul_eq_mul_div,div_le_iff₀ (by linarith),mul_comm _ (dropAt r h j - r)] at a
  exact a

lemma τ_top (hr : 1 < r) (hp : 0 < h) :
    τ r h (h+1) * exp (shape r h h) ≤ M r h * A r 0 ^ 2 := by
  have z : x h h = 0 := by simp [x,hp.ne']
  have a : dropAt r h h = A r 0 := by simp [dropAt,z]
  have e : (∑ j ∈ range h, log (dropAt r h j)) =
      ∑ j ∈ range h, log (A r (x h (j+1))) := by
    refine sum_congr rfl fun j hj => ?_
    rw [dropAt,min_eq_left (show j+1 ≤ h from mem_range.mp hj)]
  have p := A_pos hr (Set.left_mem_Icc.mpr zero_le_one)
  rw [τ,sum_range_succ,e,a,shape,z,M,← exp_add]
  conv_rhs => rw [← exp_log p, ← exp_natCast_mul, ← exp_add]
  apply exp_le_exp.mpr
  push_cast
  linarith only [log_mesh hr hp]

end Optimal

end EvoMoranAsymptotics
