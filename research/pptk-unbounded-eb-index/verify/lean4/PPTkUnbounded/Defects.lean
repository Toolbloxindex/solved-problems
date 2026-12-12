module
public import PPTkUnbounded.Ideal

/-! Choose an integer larger than the total Choi trace. Both marginal defects
are then positive definite, have equal trace, and give a product Choi matrix
that completes both marginals to that multiple of the identity. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]

lemma complement [Nonempty A] {P : MapR A A} (h : Good P) :
    ∃ (c : ℝ) (G : MapR A A), 0 < c ∧ Rq c ∧ Good G ∧ EB G ∧
      (P+G) 1 = c • (1 : M A) ∧ ∀ X, trace ((P+G) X) = c * trace X := by
  obtain ⟨n, hn⟩ := exists_nat_gt (trace (P 1))
  have p := cp_pos h.cp (PosSemidef.one (n := A))
  have hn' : 0 < (n : ℝ) := p.trace_nonneg.trans_lt hn
  let L : M A := (n : ℝ) • (1 : M A) - dual P 1
  let R : M A := (n : ℝ) • (1 : M A) - P 1
  have lp : L.PosDef := defect (cp_pos (dual_cp h.2.1) .one) ((trace_dual_one P) ▸ hn)
  have rp : R.PosDef := defect p hn
  have lt0 := lp.trace_pos
  have tr : trace R = trace L := by simp [L, R, trace_dual_one P]
  have dl : RM (dual P 1) := by
    intro i j
    rw [dual, act_apply]
    exact Rq.sum fun a => Rq.sum fun b => (RM.one a b).mul (h.1 _ _)
  have lq : RM L := (RM.one.smul (Rq.nat n)).sub dl
  have rq : RM R := (RM.one.smul (Rq.nat n)).sub (h.rat .one)
  let Y := L.trace⁻¹ • R
  let G := act (L ⊗ₖ Y)
  have yp : Y.PosSemidef := rp.posSemidef.smul (inv_nonneg.mpr lt0.le)
  have yg : trace Y = 1 := by unfold Y; rw [trace_smul, smul_eq_mul, tr, inv_mul_cancel₀ lt0.ne']
  have gs : EB G := by rw [EB, choi_act]; exact sep_kron lp.posSemidef yp
  have gg : Good G := by
    refine ⟨?_, ?_, Sep.ipt gs⟩
    · rw [choi_act]; exact lq.kron (rq.smul lq.tr.inv)
    · rw [choi_act]; exact lp.posSemidef.kronecker yp
  have ap (X : M A) : G X = (∑ i, ∑ j, X i j * L i j) • Y := by
    ext a b; simp [G, act_apply, sum_mul, mul_assoc]
  refine ⟨n, G, hn', Rq.nat n, gg, gs, ?_, ?_⟩
  · have one : G 1 = L.trace • Y := by simp [ap, Matrix.one_apply, trace]
    rw [LinearMap.add_apply, one, show Y = L.trace⁻¹ • R from rfl, smul_smul,
      mul_inv_cancel₀ lt0.ne', one_smul]
    exact add_sub_cancel _ _
  · intro X
    rw [LinearMap.add_apply, trace_add, ap, trace_smul, yg, smul_eq_mul, mul_one, trace_dual]
    simp [L, Matrix.one_apply, mul_sub, sum_sub_distrib, trace, mul_sum, mul_comm]
