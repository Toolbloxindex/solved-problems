module
public import PPTkUnbounded.Stage

/-! The zeroth power is the identity on two coordinates. Each testing direction
can exclude at most one slope for a fixed label. Counting bad pairs leaves a
question that works simultaneously for the given family. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

namespace Seed
def e : Vec (Fin 2) := ![1,0]
def x (t : ℝ) : Fin 2 → Vec (Fin 2)
  | 0 => ![t+1,-(t+1)*t]
  | 1 => ![-t,t*(t+1)]
def y (t : ℝ) : Fin 2 → Vec (Fin 2)
  | 0 => ![2*t,2]
  | 1 => ![2*(t+1),2]

lemma sepx (t : ℝ) (i : Fin 2) : en (proj (y t i)) (x t i) = 0 := by
  rw [en_proj]
  fin_cases i <;> simp [x, y, dotProduct, Fin.sum_univ_two] <;> ring

lemma xr (t : ℕ) (i : Fin 2) : RV (x t i) := by
  intro j
  fin_cases i <;> fin_cases j <;> simp [x]
  · exact (Rq.nat t).add .one
  · exact ⟨-((t:ℚ)+1)*t, by push_cast; ring⟩
  · exact ⟨-(t:ℚ), by simp⟩
  · exact (Rq.nat t).mul ((Rq.nat t).add .one)

lemma cover (N : Type) [Fintype N] :
    Covers N e (fun q : Fin (Fintype.card (N × Fin 2)+1) => y q.val) := by
  classical
  intro v
  by_contra! h
  choose n i bad using h
  let f := fun q => (n q, i q)
  have ni : ¬ Function.Injective f := by
    intro inj
    have := Fintype.card_le_of_injective f inj
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨a,b,eq,ne⟩ := Function.not_injective_iff.mp ni
  wlog lt : a < b generalizing a b
  · exact this b a eq.symm ne.symm (lt_of_le_of_ne (le_of_not_gt lt) ne.symm)
  obtain ⟨en',ei⟩ := Prod.mk.inj eq
  have ba := bad a
  rw [en',ei] at ba
  have bb := bad b
  have bound : (1:ℝ) ≤ (b.val : ℝ) - a.val := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast (show a.val + 1 ≤ b.val from lt)
  have e1 : y b.val (i b) ⬝ᵥ v (n b) - y a.val (i b) ⬝ᵥ v (n b) =
      2 * ((b.val:ℝ)-a.val) * (e ⬝ᵥ v (n b)) := by
    generalize i b = j
    fin_cases j <;> simp [e, y, dotProduct, Fin.sum_univ_two] <;> ring
  have g := (abs_sub _ _).trans_lt (add_lt_add bb ba)
  rw [e1, abs_mul, abs_of_nonneg (show 0 ≤ 2*((b.val:ℝ)-a.val) by linarith)] at g
  linarith only [g, mul_le_mul_of_nonneg_right bound (abs_nonneg (e ⬝ᵥ v (n b)))]

lemma er : RV e := by
  intro i
  fin_cases i
  · exact .one
  · exact .zero

lemma yr (t : ℕ) (i : Fin 2) : RV (y t i) := by
  have two : Rq 2 := ⟨2,by norm_num⟩
  intro j
  fin_cases i <;> fin_cases j
  · exact two.mul (.nat t)
  · exact two
  · exact two.mul ((Rq.nat t).add .one)
  · exact two

end Seed

lemma reach_zero (N : Type) [Fintype N] : Reach 0 N := by
  refine ⟨Fin (Fintype.card (N × Fin 2)+1), Fin 2, inferInstance, inferInstance, fun δ hδ =>
    ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⟨{
      T := 0, good := .zero, nil := by simp
      e := Seed.e, d := Seed.e
      x := fun q => Seed.x q.val, y := fun q => Seed.y q.val
      er := Seed.er, yr := fun q => Seed.yr q.val
      dr := Seed.er, xr := fun q => Seed.xr q.val
      cover := Seed.cover N
      hit := fun q => Seed.sepx q.val
      pos := ?_, err := ?_
    }⟩⟩⟩
  · change 0 < en (proj Seed.e) Seed.e
    simp [en_proj, Seed.e, dotProduct, Fin.sum_univ_two]
  · intro q
    have e : Seed.e - ∑ i, Seed.x q.val i = 0 := by
      funext i
      fin_cases i <;> simp [Fin.sum_univ_two, Seed.e, Seed.x]; ring
    rw [e]
    have g : ∀ X : M (Fin 2), en X 0 = 0 := by simp [en_dot]
    rw [g]
    exact mul_nonneg hδ.le (en_nn (proj_psd Seed.e) _)
