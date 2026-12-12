module

public import PPT2Dim10.Separable

@[expose] public section

namespace QCh
open Matrix Finset
noncomputable section
set_option maxHeartbeats 2400000

def axis (i j : D) : ℝ := if i=j then 1 else 0
def spot (p q : Cell) : Big ℝ := Matrix.single p q 1

lemma spot_apply (i j a b r s c d : D) :
    spot (i,a) (j,b) (r,c) (s,d) =
      axis i r * axis a c * (axis j s * axis b d) := by
  simp [spot, Matrix.single_apply, axis, ite_and]
  split_ifs <;> rfl

lemma sep_spot (i a : D) : Sep (spot (i,a) (i,a)) := by
  convert Sep.pure (axis i) (axis a) using 1
  ext ⟨r,c⟩ ⟨s,d⟩
  rw [spot_apply, atom_eq]
  simp [proj, vecMulVec_apply, prodVec]

def charge (w : Cell → ℝ) (E : Big ℝ) (i j a b : D) :=
  w (i,a) • spot (i,a) (i,a) + E (i,a) (j,b) • spot (i,a) (j,b)

lemma rectangle (w : Cell → ℝ) (E : Big ℝ) (hw : ∀ p, 0 < w p)
    (ht : IPT E) (he : ∀ p q, (E p q)^2 ≤ w p * w q) (i j a b : D) :
    Sep (charge w E i j a b + charge w E j i a b +
      (charge w E i j b a + charge w E j i b a)) := by
  let g := Real.sqrt (w (i,a))
  let d := Real.sqrt (w (i,b))
  let t := E (i,a) (j,b) / (g*d)
  have hg : g^2 = w (i,a) := Real.sq_sqrt (hw _).le
  have hd : d^2 = w (i,b) := Real.sq_sqrt (hw _).le
  have hp : 0 < g := Real.sqrt_pos.2 (hw _)
  have hq : 0 < d := Real.sqrt_pos.2 (hw _)
  have h : E (i,a) (j,b) = t*g*d := by
    unfold t
    field_simp
  have h1 : 0 ≤ w (j,a) - (t*g)^2 := by
    apply nonneg_of_mul_nonneg_right _ (hw (i,b))
    have l := he (i,b) (j,a)
    rw [ht.snd, h, ← hd] at l
    rw [← hd]
    linarith
  have h2 : 0 ≤ w (j,b) - (t*d)^2 := by
    apply nonneg_of_mul_nonneg_right _ (hw (i,a))
    have l := he (i,a) (j,b)
    rw [h, ← hg] at l
    rw [← hg]
    linarith
  let u (r : ℝ) := fun k => axis i k + r*t*axis j k
  let v (r : ℝ) := fun k => g*axis a k + r*d*axis b k
  have sep := Sep.add
    (Sep.scale (show 0 ≤ (1/2 : ℝ) by norm_num)
      (Sep.add (Sep.pure (u 1) (v 1)) (Sep.pure (u (-1)) (v (-1)))))
    (Sep.add (Sep.scale h1 (sep_spot j a)) (Sep.scale h2 (sep_spot j b)))
  convert sep using 1
  ext ⟨r,c⟩ ⟨s,f⟩
  simp only [charge, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, spot_apply, ht.fst j i,
    ht.snd i j b a, h, ← hg, ← hd, atom_eq, proj, vecMulVec_apply, star_trivial, prodVec, u, v]
  ring

lemma four_sums (f : D → D → D → D → Big ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, (f i j a b + f j i a b + (f i j b a + f j i b a))) =
      (4:ℝ) • (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) := by
  simp only [sum_add_distrib]
  have e (i j : D) : ∑ a, ∑ b, f i j b a = ∑ a, ∑ b, f i j a b := sum_comm
  simp_rw [e]
  rw [sum_comm (f := fun i j => ∑ a, ∑ b, f j i a b)]
  ext
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma charge_sum (w : Cell → ℝ) (E : Big ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, charge w E i j a b) = (100 : ℝ) • diagonal w + E := by
  have e : (∑ p : Cell, ∑ q : Cell,
      (w p • spot p p + E p q • spot p q)) = (100 : ℝ) • diagonal w + E := by
    ext p q
    simp [spot, Matrix.sum_apply, Matrix.single_apply, ite_and, sum_add_distrib,
      Matrix.diagonal_apply, Fintype.card_prod, Cell, D, eq_comm]
  rw [← e, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [Fintype.sum_prod_type, charge]

theorem sep_remainder (w : Cell → ℝ) (E : Big ℝ) (hw : ∀ p, 0 < w p)
    (ht : IPT E) (he : ∀ p q, (E p q)^2 ≤ w p * w q) :
    Sep ((100:ℝ) • diagonal w + E) := by
  have h := Sep.sum univ _ (fun i _ => Sep.sum univ _ (fun j _ =>
    Sep.sum univ _ (fun a _ => Sep.sum univ _ (fun b _ => rectangle w E hw ht he i j a b))))
  rw [four_sums (charge w E), charge_sum] at h
  have g := h.scale (show (0:ℝ) ≤ 4⁻¹ by norm_num)
  simpa [smul_smul] using g

end
end QCh
