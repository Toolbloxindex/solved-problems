module

public import PPT2Dim10.PackedSemantics
public import PPT2Dim10.Rectangles
public import PPT2Dim10.Channel

@[expose] public section

namespace QCh
open Matrix Finset
noncomputable section
set_option maxHeartbeats 1500000

lemma scales_pos : (0 : ℝ) < cubeScale ∧ (0 : ℝ) < reserve := by
  exact_mod_cast of_decide_eq_true scales

def weight (p : Cell) : ℝ := ↑reserve * (budget p.1 p.2 : ℝ)^2 / 100

lemma weight_pos (p : Cell) : 0 < weight p := by
  have h := budgetPos
  simp only [every_iff, decide_eq_true_eq] at h
  have e : (0:ℝ) < budget p.1 p.2 := by exact_mod_cast h p.1 p.1.isLt p.2 p.2.isLt
  have := scales_pos.2
  exact div_pos (mul_pos this (pow_pos e _)) (by norm_num)

def remMat : Big ℝ := (cubeScale : ℝ) • big cube -
    (eta : ℝ)^3 • big approxFast - (100:ℝ) • diagonal weight

lemma num_bound {x c u v : ℤ} (h : 100 * (x.natAbs : ℤ) ≤ c * u * v) :
    (x:ℝ)^2 ≤ ((c:ℝ) * (u:ℝ)^2 / 100) * ((c:ℝ) * (v:ℝ)^2 / 100) := by
  rw [Int.natCast_natAbs] at h
  have t : 100 * |(x:ℝ)| ≤ (c:ℝ) * u * v := by exact_mod_cast h
  have h3 := pow_le_pow_left₀ (by positivity) t 2
  rw [mul_pow, sq_abs] at h3
  linarith only [h3]

-- Extract the checked inequality before specializing to matrix indices.
private lemma error_bound {i j a b : ℕ} (h : errFast i j a b = true) :
    let e := resFast i j a b -
      if i == j && a == b then reserve * budget i a * budget j b else 0
    100 * (e.natAbs : ℤ) ≤ reserve * budget i a * budget j b := by
  unfold errFast at h
  exact of_decide_eq_true h

lemma Checked.rem_bound (h : Checked) (p q : Cell) :
    (remMat p q)^2 ≤ weight p * weight q := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  have t := h.errors
  simp only [every_iff, errRow] at t
  specialize t i i.isLt j j.isLt a a.isLt b b.isLt
  let e := resFast i j a b -
    if i.val == j.val && a.val == b.val then reserve * budget i a * budget j b else 0
  have h2 : remMat (i,a) (j,b) = (e:ℝ) := by
    unfold remMat e resFast
    rw [h.cube i.isLt j.isLt a.isLt b.isLt]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, big_apply,
      Matrix.diagonal_apply, Int.cast_sub, Int.cast_mul, Int.cast_pow, apply_ite Int.cast,
      Int.cast_zero, Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq, Fin.val_inj]
    by_cases hh : i = j ∧ a = b
    · obtain ⟨rfl,rfl⟩ := hh
      simp [weight]
      ring
    · simp [hh]
  rw [h2]
  exact num_bound (x := e) (u := budget i a) (v := budget j b) (c := reserve) (error_bound t)

lemma cube_ipt : IPT (big cube) := by
  rw [cube, big_compose, square, big_compose]
  exact (lipt.contract lipt).contract lipt

lemma diag_ipt (w : Cell → ℝ) : IPT (diagonal w) := by
  constructor <;> intro i j a b <;> by_cases h : i = j <;> by_cases e : a = b <;>
    simp_all [eq_comm]

lemma Checked.rem_sep (h : Checked) : Sep ((100:ℝ) • diagonal weight + remMat) :=
  sep_remainder weight remMat weight_pos
    (((cube_ipt.scale _).sub (h.approx_sep.ipt.scale _)).sub ((diag_ipt weight).scale _))
    h.rem_bound

theorem Checked.cube_sep (h : Checked) : Sep (big QCh.cube) := by
  have e := h.rem_sep.add (h.approx_sep.scale (pow_pos constants.2.2.1 3).le)
  rw [remMat, add_sub_cancel, sub_add_cancel] at e
  have f := e.scale (inv_pos.mpr scales_pos.1).le
  rwa [inv_smul_smul₀ scales_pos.1.ne'] at f

theorem Checked.thrice_sep (h : Checked) : Sep (choi (thrice Phi)) := by
  rw [choi_three]
  exact (h.cube_sep.localMap _ _).scale (pow_pos gain_pos 3).le

end
end QCh
