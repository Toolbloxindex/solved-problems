import OMAStatements.S_mo_76525

private lemma mo76525_leftMulMatrix_eq {K G : Type*} [Field K] [Group G]
    [Fintype G] [DecidableEq G] (a : MonoidAlgebra K G) :
    Algebra.leftMulMatrix (MonoidAlgebra.basis G K) a =
      Matrix.of (fun g h : G => a.coeff (g * h⁻¹)) := by
  apply Matrix.ext
  intro g h
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply]
  change (a * MonoidAlgebra.single h 1).coeff g = a.coeff (g * h⁻¹)
  rw [MonoidAlgebra.coeff_mul_single_apply, mul_one]

private lemma mo76525_det_ne_zero_iff_left_inverse {K A I : Type*} [Field K]
    [Ring A] [Algebra K A] [Fintype I] [DecidableEq I]
    (b : Module.Basis I K A) (a : A) :
    (Algebra.leftMulMatrix b a).det ≠ 0 ↔ ∃ z, z * a = 1 := by
  constructor
  · intro hdet
    let _ : Module.Free K A := Module.Free.of_basis b
    let _ : Module.Finite K A := Module.Finite.of_basis b
    have hinj : Function.Injective ((Algebra.lmul K A) a) := by
      rwa [Algebra.leftMulMatrix_apply, LinearMap.det_toMatrix, ne_eq,
        LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff, LinearMap.ker_eq_bot] at hdet
    obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.mp hinj (1 : A)
    change a * z = 1 at hz
    refine ⟨z, hinj ?_⟩
    change a * (z * a) = a * 1
    rw [← mul_assoc, hz, one_mul, mul_one]
  · rintro ⟨z, hz⟩
    have h := congrArg (fun w : A => (Algebra.leftMulMatrix b w).det) hz
    rw [map_mul, map_one, Matrix.det_mul, Matrix.det_one] at h
    intro hdet
    rw [hdet, mul_zero] at h
    exact zero_ne_one h

theorem OMA.solution : type_of% @OMA.S_mo_76525.main := by
  intro p hp G hG hfin hdec x
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  apply forall_congr'
  intro y
  rw [← mo76525_leftMulMatrix_eq, mo76525_det_ne_zero_iff_left_inverse]
  simp only [Ideal.mem_bot, sub_eq_zero, mul_add, mul_one, mul_assoc]
