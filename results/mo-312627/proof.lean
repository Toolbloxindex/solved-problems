import OMAStatements.S_mo_312627

namespace OMA.S_mo_312627

def singleGenerator : FreeAlgebra ℚ (Fin 1) :=
  FreeAlgebra.ι ℚ 0

noncomputable def singleGeneratorPolynomial : FreeAlgebra ℚ (Fin 1) →ₐ[ℚ] Polynomial ℚ :=
  FreeAlgebra.lift ℚ (fun _ => Polynomial.X)

@[simp] theorem singleGeneratorPolynomial_apply :
    singleGeneratorPolynomial singleGenerator = Polynomial.X :=
  FreeAlgebra.lift_ι_apply _ _

theorem singleGenerator_hasDegree (d : ℕ) :
    HasDegree d (singleGenerator ^ d) := by
  constructor
  · intro h
    have hz := congrArg singleGeneratorPolynomial h
    rw [map_pow, singleGeneratorPolynomial_apply, map_zero] at hz
    exact (pow_ne_zero d Polynomial.X_ne_zero) hz
  · apply Submodule.subset_span
    refine ⟨fun _ => 0, ?_⟩
    change ((List.ofFn (fun _ : Fin d => (0 : Fin 1))).map (FreeAlgebra.ι ℚ)).prod =
      singleGenerator ^ d
    simp only [List.ofFn_const, List.map_replicate, List.prod_replicate, singleGenerator]

theorem singleGenerator_cube_span (f : Fin 1 → FreeAlgebra ℚ (Fin 1))
    (hf : ∀ i, f i = singleGenerator ^ 3) :
    singleGenerator ^ 2 ∉ jacobianIdeal f := by
  let J : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X ^ 3}
  let ψ : FreeAlgebra ℚ (Fin 1) →+* Polynomial ℚ ⧸ J :=
    (Ideal.Quotient.mk J).comp singleGeneratorPolynomial.toRingHom
  have hψ (d : ℕ) : ψ (singleGenerator ^ d) = Ideal.Quotient.mk J (Polynomial.X ^ d) := by
    change Ideal.Quotient.mk J (singleGeneratorPolynomial (singleGenerator ^ d)) = _
    rw [map_pow, singleGeneratorPolynomial_apply]
  have hle : jacobianIdeal f ≤ TwoSidedIdeal.ker ψ := by
    apply TwoSidedIdeal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply (TwoSidedIdeal.mem_ker ψ).mpr
    rw [hf, hψ, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  intro h
  have hz := (TwoSidedIdeal.mem_ker ψ).mp (hle h)
  rw [hψ, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hz
  have hc := (Polynomial.X_pow_dvd_iff.mp hz) 2 (by decide)
  simp [Polynomial.coeff_X_pow] at hc

end OMA.S_mo_312627

open OMA.S_mo_312627

theorem OMA.solution : type_of% @OMA.S_mo_312627.main := by
  let f : Fin 1 → FreeAlgebra ℚ (Fin 1) := fun _ => singleGenerator ^ 3
  refine ⟨ℚ, inferInstance, 1, 3, singleGenerator ^ 4, by decide,
    singleGenerator_hasDegree 4, f, fun _ => singleGenerator_hasDegree 3, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_one]
    exact pow_succ' singleGenerator 3
  · left
    rw [Fin.sum_univ_one]
    exact pow_succ singleGenerator 3
  · let I := jacobianIdeal f
    refine ⟨I.ringCon.mk' (singleGenerator ^ 2), ?_, ?_⟩
    · intro h
      rw [← map_zero I.ringCon.mk'] at h
      exact singleGenerator_cube_span f (fun _ => rfl)
        ((I.mem_iff _).mpr (I.ringCon.eq.mp h))
    · intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change I.ringCon.mk' singleGenerator * I.ringCon.mk' (singleGenerator ^ 2) = 0
      rw [← map_mul, ← map_zero I.ringCon.mk', ← pow_succ' singleGenerator 2]
      apply I.ringCon.eq.mpr
      apply (I.mem_iff _).mp
      exact TwoSidedIdeal.subset_span ⟨0, rfl⟩
