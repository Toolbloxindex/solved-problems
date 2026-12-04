import OMAStatements.S_mo_219592

open scoped NumberField
open Polynomial

private theorem mo219592_finrank_le {n : ℕ} [NeZero n] (K L : Type)
    [Field K] [Field L] [CharZero L] [Algebra K L] [IsCyclotomicExtension {n} K L] :
    Module.finrank K L ≤ n.totient := by
  let z := IsCyclotomicExtension.zeta n K L
  have hz : IsPrimitiveRoot z n := IsCyclotomicExtension.zeta_spec n K L
  have hi : IsIntegral K z :=
    ⟨cyclotomic n K, cyclotomic.monic n K, IsCyclotomicExtension.aeval_zeta n K L⟩
  have htop : IntermediateField.adjoin K ({z} : Set L) = ⊤ := by
    have hle : Algebra.adjoin K ({z} : Set L) ≤
        (IntermediateField.adjoin K ({z} : Set L)).toSubalgebra :=
      Algebra.adjoin_le (IntermediateField.subset_adjoin K _)
    rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hz] at hle
    apply IntermediateField.toSubalgebra_injective
    exact top_le_iff.mp hle
  have hdegree := IntermediateField.adjoin.finrank hi
  rw [htop, IntermediateField.finrank_top'] at hdegree
  rw [hdegree, ← natDegree_cyclotomic n K]
  exact natDegree_le_of_dvd
    (minpoly.dvd K z (IsCyclotomicExtension.aeval_zeta n K L)) (cyclotomic_ne_zero n K)

theorem OMA.solution : type_of% @OMA.S_mo_219592.main := by
  intro p hp K _ _ P hP hPp hPe
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let L := CyclotomicField (p ^ 2) K
  change IsGalois K L ∧ _ ∧ _
  refine ⟨IsCyclotomicExtension.isGalois {p ^ 2} K L, ?_, ?_⟩
  · intro a b
    exact (IsCyclotomicExtension.isMulCommutative {p ^ 2} K L).is_comm.comm a b
  · intro Q hQ hQP
    have : NumberField L := IsCyclotomicExtension.numberField {p ^ 2} K L
    have : P.IsPrime := hP
    have : Q.IsPrime := hQ
    have : Q.LiesOver P := ⟨hQP.symm⟩
    have hP0 : P ≠ ⊥ := by
      have hm : algebraMap ℤ (𝓞 K) (p : ℤ) ∈ P := by
        change (p : ℤ) ∈ P.comap (algebraMap ℤ (𝓞 K))
        rw [hPp]
        exact Ideal.subset_span (Set.mem_singleton _)
      intro heq
      have hz : (p : 𝓞 K) = 0 := by
        simpa only [heq, Ideal.mem_bot, map_natCast] using hm
      exact hp.ne_zero (by exact_mod_cast hz)
    have : P.IsMaximal := hP.isMaximal hP0
    have hupper : Q.ramificationIdx (𝓞 K) ≤ p * (p - 1) := by
      have : NoZeroSMulDivisors (𝓞 K) (𝓞 L) := by
        refine ⟨fun {a b} h => ?_⟩
        rw [Algebra.smul_def, mul_eq_zero] at h
        exact h.imp (fun ha => FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
          (ha.trans (map_zero _).symm)) id
      have h := Ideal.ramificationIdx_le_finrank (𝓞 L) K L (p := P) Q
      rw [Ideal.ramificationIdx'_eq_ramificationIdx P Q hP0] at h
      have hfin := mo219592_finrank_le (n := p ^ 2) K L
      rw [Nat.totient_prime_pow hp (by decide : 0 < (2 : ℕ)), show 2 - 1 = (1 : ℕ) by decide,
        pow_one] at hfin
      exact h.trans hfin
    have habs : Q.comap (algebraMap ℤ (𝓞 L)) = Ideal.span ({(p : ℤ)} : Set ℤ) := by
      rw [← hPp, ← hQP, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq ℤ (𝓞 K) (𝓞 L)]
    let E := CyclotomicField (p ^ 2) ℚ
    have : IsCyclotomicExtension {p ^ 2} ℚ E :=
      CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero (p ^ 2) ℚ
    have : IsSplittingField ℚ E (X ^ (p ^ 2) - 1) :=
      IsCyclotomicExtension.isSplittingField_X_pow_sub_one (p ^ 2) ℚ E
    have hs : (Polynomial.map (algebraMap ℚ L) (X ^ (p ^ 2) - 1)).Splits := by
      simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
        using IsCyclotomicExtension.splits_X_pow_sub_one K L
          (Set.mem_singleton (p ^ 2))
    let f : E →ₐ[ℚ] L := IsSplittingField.lift E _ hs
    let : Algebra E L := f.toRingHom.toAlgebra
    let R := Q.comap (algebraMap (𝓞 E) (𝓞 L))
    have : R.IsPrime := hQ.comap _
    have : Q.LiesOver R := ⟨rfl⟩
    have : R.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := by
      constructor
      change Ideal.span ({(p : ℤ)} : Set ℤ) = R.comap (algebraMap ℤ (𝓞 E))
      dsimp only [R]
      rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq ℤ (𝓞 E) (𝓞 L), habs]
    have hE : R.ramificationIdx ℤ = p * (p - 1) := by
      simpa only [pow_one] using IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime_pow p 1 E R
    have hlower := Ideal.ramificationIdx_below_le (R := ℤ) R Q
    rw [hE, Ideal.ramificationIdx_tower (R := ℤ) P Q, hPe, one_mul] at hlower
    exact le_antisymm hupper hlower
