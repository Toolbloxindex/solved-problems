import OMAStatements.S_mo_237449

theorem OMA.solution : type_of% @OMA.S_mo_237449.main := by
  rintro ⟨e⟩
  have ht : IsUnit (e.symm (LaurentPolynomial.T 1)) :=
    (LaurentPolynomial.isUnit_T 1).map e.symm.toRingHom
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp ht
  have he : LaurentPolynomial.C c = LaurentPolynomial.T 1 := by
    simpa only [Polynomial.C_eq_algebraMap, LaurentPolynomial.C_eq_algebraMap,
      AlgEquiv.commutes, AlgEquiv.apply_symm_apply] using congrArg e hc
  have hcoeff := congrArg (fun p : LaurentPolynomial ℂ => p.coeff 1) he
  change Finsupp.single (0 : ℤ) c 1 = Finsupp.single (1 : ℤ) (1 : ℂ) 1 at hcoeff
  simpa using hcoeff
