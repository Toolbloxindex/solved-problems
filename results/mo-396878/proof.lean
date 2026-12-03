import OMAStatements.S_mo_396878

open OMA.S_mo_396878

private lemma mo396878_coordinates (a b c d : ℝ) :
    examplePoly (cplx a b) (cplx c d) =
      ⟨-c - (c * a - d * b) - a, d - (c * b + d * a) - b, b, a⟩ := by
  apply QuaternionAlgebra.ext
  · rw [examplePoly, Quaternion.re_add, Quaternion.re_add, Quaternion.re_sub]
    simp [qmul, qj, qi, qk, cplx]
    ring
  · rw [examplePoly, Quaternion.imI_add, Quaternion.imI_add, Quaternion.imI_sub]
    simp [qmul, qj, qi, qk, cplx]
    ring
  · rw [examplePoly, Quaternion.imJ_add, Quaternion.imJ_add, Quaternion.imJ_sub]
    simp [qmul, qj, qi, qk, cplx]
  · rw [examplePoly, Quaternion.imK_add, Quaternion.imK_add, Quaternion.imK_sub]
    simp [qmul, qj, qi, qk, cplx]

theorem OMA.solution : type_of% @OMA.S_mo_396878.main := by
  constructor
  · intro x y
    rfl
  · intro a b c d
    rw [mo396878_coordinates]
    constructor
    · intro h
      have ha : a = 0 := congrArg (fun q : H => q.imK) h
      have hb : b = 0 := congrArg (fun q : H => q.imJ) h
      simp only [ha, hb, mul_zero, sub_zero, add_zero] at h
      have hc : -c = 0 := congrArg (fun q : H => q.re) h
      have hd : d = 0 := congrArg (fun q : H => q.imI) h
      exact ⟨ha, hb, neg_eq_zero.mp hc, hd⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      simp only [mul_zero, sub_zero, add_zero, neg_zero]
      rfl
