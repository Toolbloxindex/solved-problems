import OMAStatements.S_mo_456436

open CategoryTheory CategoryTheory.Limits OMA.S_mo_456436

universe u

namespace OMA.Mo456436

lemma powerSeriesCI (k : Type u) [Field k] :
    IsCompleteIntersection (PowerSeries k) := by
  let R := PowerSeries k
  let I := IsLocalRing.maximalIdeal R
  let : IsAdicComplete I R := by
    change IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries k)) (PowerSeries k)
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  obtain ⟨hinj, hsurj⟩ := AdicCompletion.of_bijective I R
  refine ⟨R, inferInstance, inferInstance, algebraMap R (AdicCompletion I R), [], hsurj,
    RingTheory.Sequence.IsRegular.nil R R, ?_⟩
  rw [Ideal.ofList_nil, ← RingHom.injective_iff_ker_eq_bot]
  exact hinj

lemma powerSeriesChar (k : Type u) [Field k] (p : ℕ) [CharP k p] :
    CharP (PowerSeries k) p := by
  constructor
  intro n
  change ((n : PowerSeries k) = 0 ↔ p ∣ n)
  rw [← CharP.cast_eq_zero_iff k p n]
  constructor
  · intro hn
    simpa using congrArg (PowerSeries.constantCoeff : PowerSeries k →+* k) hn
  · intro hn
    simpa using congrArg (PowerSeries.C : k →+* PowerSeries k) hn

lemma residueSimple {R : Type u} [CommRing R] [IsLocalRing R] :
    IsSimpleModule R (IsLocalRing.ResidueField R) := by
  rw [isSimpleModule_iff, isSimpleOrder_iff]
  refine ⟨inferInstance, ?_⟩
  intro A
  by_cases hA : A = ⊥
  · exact Or.inl hA
  · right
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff A).mp hA
    apply top_unique
    intro y _
    obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (y * x⁻¹)
    have hax : a • x = y := by
      rw [Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq, ha, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
    rw [← hax]
    exact A.smul_mem a hx

noncomputable def torZeroFree {R : Type u} [CommRing R] (N : ModuleCat.{u} R) :
    tor 0 (ModuleCat.of R R) N ≅ N := by
  let F := (MonoidalCategory.tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  exact (F.leftDerivedZeroIsoSelf.app N).trans (MonoidalCategory.leftUnitor N)

noncomputable def extendScalarsFree {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    (ModuleCat.extendScalars f).obj (ModuleCat.of R R) ≅ ModuleCat.of S S := by
  letI : Algebra R S := f.toAlgebra
  exact (Algebra.TensorProduct.rid R S S).toLinearEquiv.toModuleIso

end OMA.Mo456436

open OMA.Mo456436

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456436.main) := by
  intro h
  let k := ULift (ZMod 2)
  let R := PowerSeries k
  let N := ModuleCat.of R (IsLocalRing.ResidueField R)
  let M := ModuleCat.of R R
  let : CharP R 2 := powerSeriesChar k 2
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsSimpleModule R (IsLocalRing.ResidueField R) := residueSimple
  have hd : ringKrullDim R = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one R
  have hp := h R 2 (powerSeriesCI k)
  have hNlen : Module.length R N = 1 :=
    Module.length_eq_one R (IsLocalRing.ResidueField R)
  have hfin : Module.length R (TensorProduct R M N) < ⊤ := by
    change Module.length R (TensorProduct R R ↑N) < ⊤
    rw [(TensorProduct.lid R N).length_eq, hNlen]
    exact WithTop.coe_lt_top 1
  have hM : moduleDim M = ringKrullDim R := by
    change ringKrullDim (R ⧸ Module.annihilator R R) = _
    rw [Module.annihilator_eq_bot.mpr (inferInstance : FaithfulSMul R R)]
    exact (RingEquiv.quotientBot R).ringKrullDim
  have hN : moduleDim N = 0 := by
    change ringKrullDim (R ⧸ Module.annihilator R (R ⧸ IsLocalRing.maximalIdeal R)) = 0
    rw [Ideal.annihilator_quotient]
    exact ringKrullDim_eq_zero_of_field (IsLocalRing.ResidueField R)
  have hdim : moduleDim M + moduleDim N = (1 : ℕ) := by
    rw [hM, hd, hN, add_zero]
    rfl
  have hTor : Module.length R (tor 0 M N) = 1 :=
    (torZeroFree N).toLinearEquiv.length_eq.trans hNlen
  have hFrob : Module.length R (tor 0 (frobeniusModule 2 M) N) = 1 := by
    let e := extendScalarsFree (frobenius R 2)
    let e' := (((Tor (ModuleCat R) 0).mapIso e).app N).trans (torZeroFree N)
    exact e'.toLinearEquiv.length_eq.trans hNlen
  have hh := hp 1 (by simpa using hd) M N hfin hdim 0
  rw [hTor, hFrob] at hh
  norm_num at hh
