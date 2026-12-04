import OMAStatements.S_mo_208017

open scoped DirectSum

namespace OMA.Mo208017

open OMA.S_mo_208017

private lemma of_pow_weight_two (f : Level11Form 2) (n : ℕ) :
    ∃ g : Level11Form (2 * (n : ℤ)),
      (DirectSum.of Level11Form 2 f) ^ n = DirectSum.of Level11Form _ g := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact ⟨_, DirectSum.one_def Level11Form⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    rw [Nat.cast_succ, mul_add, mul_one, pow_succ, hg, DirectSum.of_mul_of]
    exact ⟨_, rfl⟩

private lemma eval_weight_eight (φ : Fin 2 → Level11Form 2)
    (P : MvPolynomial (Fin 2) ℂ) (hP : P.totalDegree = 2) :
    (MvPolynomial.aeval (fun i => DirectSum.of Level11Form 2 (φ i)) P) 8 = 0 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, DFinsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro d hd
  have hdeg := MvPolynomial.le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (by intro i; rfl), Fin.sum_univ_two, hP] at hdeg
  obtain ⟨f₀, hf₀⟩ := of_pow_weight_two (φ 0) (d 0)
  obtain ⟨f₁, hf₁⟩ := of_pow_weight_two (φ 1) (d 1)
  change ((algebraMap ℂ (⨁ k, Level11Form k)) (MvPolynomial.coeff d P) *
    d.prod (fun i n => (DirectSum.of Level11Form 2 (φ i)) ^ n)) 8 = 0
  rw [Finsupp.prod_fintype _ _ (by intro i; exact pow_zero _), Fin.prod_univ_two,
    hf₀, hf₁, DirectSum.algebraMap_apply, DirectSum.of_mul_of, DirectSum.of_mul_of]
  apply DirectSum.of_eq_of_ne
  omega

end OMA.Mo208017

open OMA.S_mo_208017 OMA.Mo208017 in
theorem OMA.solution : type_of% @OMA.S_mo_208017.main := by
  intro φ C P hC hP h
  have hweight := congrArg (fun f : ⨁ k, Level11Form k => f 8) h
  change ((DirectSum.of Level11Form 4 C) ^ 2) 8 =
    (MvPolynomial.aeval (fun i => DirectSum.of Level11Form 2 (φ i)) P) 8 at hweight
  rw [pow_two, DirectSum.of_mul_of, eval_weight_eight φ P hP] at hweight
  change (DirectSum.of Level11Form 8 (C.mul C)) 8 = 0 at hweight
  rw [DirectSum.of_eq_same] at hweight
  apply hC
  apply ModularForm.ext
  intro z
  have hz := congrArg (fun f : Level11Form 8 => f z) hweight
  change C.mul C z = (0 : Level11Form 8) z at hz
  rw [ModularForm.coe_mul, Pi.mul_apply, ModularForm.zero_apply] at hz
  rw [ModularForm.zero_apply]
  exact (mul_eq_zero.mp hz).elim id id
