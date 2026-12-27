module

public import CrampeVinetZaimi

/-!
# Three-Spin Centralizers: Askey-Wilson and Classical Racah Solution

Proves the five main theorems matching `Challenge.lean`, backed by the complete
`CrampeVinetZaimi` formalization of [the manuscript](https://doi.org/10.5281/zenodo.25004900).
-/

@[expose] public section

open CrampeVinetZaimi CrampeVinetZaimi.AlgebraCore

private lemma awBlock_hom_ext {K : Type*} [Field K] {q : Kˣ} {tj₁ tj₂ tj₃ tk : ℕ}
    {R : Type*} [Ring R] [Algebra K R] {φ₁ φ₂ : AWBlock K q tj₁ tj₂ tj₃ tk →ₐ[K] R}
    (hA : φ₁ (awbA K q tj₁ tj₂ tj₃ tk) = φ₂ (awbA K q tj₁ tj₂ tj₃ tk))
    (hB : φ₁ (awbB K q tj₁ tj₂ tj₃ tk) = φ₂ (awbB K q tj₁ tj₂ tj₃ tk))
    (hD : φ₁ (awbD K q tj₁ tj₂ tj₃ tk) = φ₂ (awbD K q tj₁ tj₂ tj₃ tk))
    (hDp : φ₁ (awbDp K q tj₁ tj₂ tj₃ tk) = φ₂ (awbDp K q tj₁ tj₂ tj₃ tk)) :
    φ₁ = φ₂ := by
  have hcomp : φ₁.comp (mkAWBlock K q tj₁ tj₂ tj₃ tk) = φ₂.comp (mkAWBlock K q tj₁ tj₂ tj₃ tk) := by
    apply FreeAlgebra.hom_ext
    funext i
    fin_cases i
    · exact hA
    · exact hB
    · exact hD
    · exact hDp
  ext u
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  exact congrArg (fun f : FreeAlgebra K (Fin 4) →ₐ[K] R => f p) hcomp

private lemma awBlockRepaired_hom_ext {K : Type*} [Field K] {q : Kˣ} {tj₁ tj₂ tj₃ tk : ℕ}
    {R : Type*} [Ring R] [Algebra K R] {φ₁ φ₂ : AWBlockRepaired K q tj₁ tj₂ tj₃ tk →ₐ[K] R}
    (hA : φ₁ (awrA K q tj₁ tj₂ tj₃ tk) = φ₂ (awrA K q tj₁ tj₂ tj₃ tk))
    (hB : φ₁ (awrB K q tj₁ tj₂ tj₃ tk) = φ₂ (awrB K q tj₁ tj₂ tj₃ tk))
    (hD : φ₁ (awrD K q tj₁ tj₂ tj₃ tk) = φ₂ (awrD K q tj₁ tj₂ tj₃ tk))
    (hDp : φ₁ (awrDp K q tj₁ tj₂ tj₃ tk) = φ₂ (awrDp K q tj₁ tj₂ tj₃ tk)) :
    φ₁ = φ₂ := by
  have hcomp :
      φ₁.comp (mkAWBlockRepaired K q tj₁ tj₂ tj₃ tk) =
        φ₂.comp (mkAWBlockRepaired K q tj₁ tj₂ tj₃ tk) := by
    apply FreeAlgebra.hom_ext
    funext i
    fin_cases i
    · exact hA
    · exact hB
    · exact hD
    · exact hDp
  ext u
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  exact congrArg (fun f : FreeAlgebra K (Fin 4) →ₐ[K] R => f p) hcomp

private lemma awFull_hom_ext {K : Type*} [Field K] {q : Kˣ} {tj₁ tj₂ tj₃ : ℕ}
    {R : Type*} [Ring R] [Algebra K R] {φ₁ φ₂ : AWFull K q tj₁ tj₂ tj₃ →ₐ[K] R}
    (hA : φ₁ (awfA K q tj₁ tj₂ tj₃) = φ₂ (awfA K q tj₁ tj₂ tj₃))
    (hB : φ₁ (awfB K q tj₁ tj₂ tj₃) = φ₂ (awfB K q tj₁ tj₂ tj₃))
    (hD : φ₁ (awfD K q tj₁ tj₂ tj₃) = φ₂ (awfD K q tj₁ tj₂ tj₃))
    (hDp : φ₁ (awfDp K q tj₁ tj₂ tj₃) = φ₂ (awfDp K q tj₁ tj₂ tj₃))
    (hK : φ₁ (awfK K q tj₁ tj₂ tj₃) = φ₂ (awfK K q tj₁ tj₂ tj₃)) :
    φ₁ = φ₂ := by
  have hcomp : φ₁.comp (mkAWFull K q tj₁ tj₂ tj₃) = φ₂.comp (mkAWFull K q tj₁ tj₂ tj₃) := by
    apply FreeAlgebra.hom_ext
    funext i
    fin_cases i
    · exact hA
    · exact hB
    · exact hD
    · exact hDp
    · exact hK
  ext u
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  exact congrArg (fun f : FreeAlgebra K (Fin 5) →ₐ[K] R => f p) hcomp

private lemma racahQuotient_hom_ext {tj₁ tj₂ tj₃ : ℕ}
    {R : Type*} [Ring R] [Algebra ℂ R] {φ₁ φ₂ : RacahQuotient tj₁ tj₂ tj₃ →ₐ[ℂ] R}
    (hA : φ₁ (rqA tj₁ tj₂ tj₃) = φ₂ (rqA tj₁ tj₂ tj₃))
    (hB : φ₁ (rqB tj₁ tj₂ tj₃) = φ₂ (rqB tj₁ tj₂ tj₃))
    (hC : φ₁ (rqC tj₁ tj₂ tj₃) = φ₂ (rqC tj₁ tj₂ tj₃)) :
    φ₁ = φ₂ := by
  have hcomp : φ₁.comp (mkRacah tj₁ tj₂ tj₃) = φ₂.comp (mkRacah tj₁ tj₂ tj₃) := by
    apply FreeAlgebra.hom_ext
    funext i
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
  ext u
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  exact congrArg (fun f : FreeAlgebra ℂ (Fin 3) →ₐ[ℂ] R => f p) hcomp

private lemma racahBlock_hom_ext {s : ℕ}
    {R : Type*} [Ring R] [Algebra ℂ R] {φ₁ φ₂ : RacahBlock s →ₐ[ℂ] R}
    (hA : φ₁ (rbA s) = φ₂ (rbA s))
    (hB : φ₁ (rbB s) = φ₂ (rbB s))
    (hC : φ₁ (rbC s) = φ₂ (rbC s)) :
    φ₁ = φ₂ := by
  have hcomp : φ₁.comp (mkRacahBlock s) = φ₂.comp (mkRacahBlock s) :=
    racahQuotient_hom_ext hA hB hC
  ext u
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  exact congrArg (fun f : RacahQuotient (2 * s) (2 * s) (2 * s) →ₐ[ℂ] R => f p) hcomp

private lemma φ_aw_block_awbD {K : Type*} [Field K] {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    φ_aw_block hq tj₁ tj₂ tj₃ tk hk (awbD K q tj₁ tj₂ tj₃ tk) = awDmat q tj₁ tj₂ tj₃ tk := by
  unfold φ_aw_block awbD mkAWBlock; rw [liftAlgHomSpan_mk]; simp [awGenD]

private lemma φ_aw_block_awbDp {K : Type*} [Field K] {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    φ_aw_block hq tj₁ tj₂ tj₃ tk hk (awbDp K q tj₁ tj₂ tj₃ tk) = awDpmat q tj₁ tj₂ tj₃ tk := by
  unfold φ_aw_block awbDp mkAWBlock; rw [liftAlgHomSpan_mk]; simp [awGenDp]

private lemma φ_aw_repaired_awrD {K : Type*} [Field K] {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    φ_aw_repaired hq tj₁ tj₂ tj₃ tk hk (awrD K q tj₁ tj₂ tj₃ tk) = awDmat q tj₁ tj₂ tj₃ tk := by
  unfold φ_aw_repaired awrD mkAWBlockRepaired; rw [liftAlgHomSpan_mk]; simp [awGenD]

private lemma φ_aw_repaired_awrDp {K : Type*} [Field K] {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    φ_aw_repaired hq tj₁ tj₂ tj₃ tk hk (awrDp K q tj₁ tj₂ tj₃ tk) = awDpmat q tj₁ tj₂ tj₃ tk := by
  unfold φ_aw_repaired awrDp mkAWBlockRepaired; rw [liftAlgHomSpan_mk]; simp [awGenDp]

private lemma φ_aw_sector_awfD {K : Type*} [Field K] {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    φ_aw_sector hq tj₁ tj₂ tj₃ tk hk (awfD K q tj₁ tj₂ tj₃) = awDmat q tj₁ tj₂ tj₃ tk := by
  unfold φ_aw_sector awfD mkAWFull; rw [liftAlgHomSpan_mk]; simp [awfGenD]

private lemma φ_aw_sector_awfDp {K : Type*} [Field K] {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    φ_aw_sector hq tj₁ tj₂ tj₃ tk hk (awfDp K q tj₁ tj₂ tj₃) = awDpmat q tj₁ tj₂ tj₃ tk := by
  unfold φ_aw_sector awfDp mkAWFull; rw [liftAlgHomSpan_mk]; simp [awfGenDp]

private lemma φ_aw_full_gens {K : Type*} [Field K] {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ : ℕ) :
    φ_aw_full hq tj₁ tj₂ tj₃ (awfA K q tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awAmat q tj₁ tj₂ tj₃ k.val) ∧
    φ_aw_full hq tj₁ tj₂ tj₃ (awfB K q tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awBmat q tj₁ tj₂ tj₃ k.val) ∧
    φ_aw_full hq tj₁ tj₂ tj₃ (awfD K q tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awDmat q tj₁ tj₂ tj₃ k.val) ∧
    φ_aw_full hq tj₁ tj₂ tj₃ (awfDp K q tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awDpmat q tj₁ tj₂ tj₃ k.val) ∧
    φ_aw_full hq tj₁ tj₂ tj₃ (awfK K q tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => chi q k.val • (1 : Matrix _ _ K)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext k; exact φ_aw_sector_awfA hq tj₁ tj₂ tj₃ k.val k.property
  · funext k; exact φ_aw_sector_awfB hq tj₁ tj₂ tj₃ k.val k.property
  · funext k; exact φ_aw_sector_awfD hq tj₁ tj₂ tj₃ k.val k.property
  · funext k; exact φ_aw_sector_awfDp hq tj₁ tj₂ tj₃ k.val k.property
  · funext k; exact φ_aw_sector_awfK hq tj₁ tj₂ tj₃ k.val k.property

/-- Theorem 1 (Generic presentations of Conjectures 4.1 and 4.2): over `RatFunc ℂ` at the
indeterminate `qRF`, and for every complex non-root of unity outside a finite exceptional set,
the unique canonical centralizer homomorphisms out of `AWFull` (Definition 4.1) and every
admissible block `AWBlock` (Definition 4.2) are bijective. -/
theorem theorem_1_generic_presentations (tj₁ tj₂ tj₃ : ℕ) :
    ((∃! φ : AWFull (RatFunc ℂ) qRF tj₁ tj₂ tj₃ →ₐ[RatFunc ℂ]
        ∀ k : totalSpins tj₁ tj₂ tj₃,
          Matrix (Fin (blockDim tj₁ tj₂ tj₃ k.val)) (Fin (blockDim tj₁ tj₂ tj₃ k.val)) (RatFunc ℂ),
        φ (awfA (RatFunc ℂ) qRF tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awAmat qRF tj₁ tj₂ tj₃ k.val) ∧
        φ (awfB (RatFunc ℂ) qRF tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awBmat qRF tj₁ tj₂ tj₃ k.val) ∧
        φ (awfD (RatFunc ℂ) qRF tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awDmat qRF tj₁ tj₂ tj₃ k.val) ∧
        φ (awfDp (RatFunc ℂ) qRF tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awDpmat qRF tj₁ tj₂ tj₃ k.val) ∧
        φ (awfK (RatFunc ℂ) qRF tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => chi qRF k.val • (1 : Matrix _ _ (RatFunc ℂ))) ∧
        Function.Bijective φ) ∧
      (∀ tk ∈ totalSpins tj₁ tj₂ tj₃,
        ∃! ψ : AWBlock (RatFunc ℂ) qRF tj₁ tj₂ tj₃ tk →ₐ[RatFunc ℂ]
          Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) (RatFunc ℂ),
          ψ (awbA (RatFunc ℂ) qRF tj₁ tj₂ tj₃ tk) = awAmat qRF tj₁ tj₂ tj₃ tk ∧
          ψ (awbB (RatFunc ℂ) qRF tj₁ tj₂ tj₃ tk) = awBmat qRF tj₁ tj₂ tj₃ tk ∧
          ψ (awbD (RatFunc ℂ) qRF tj₁ tj₂ tj₃ tk) = awDmat qRF tj₁ tj₂ tj₃ tk ∧
          ψ (awbDp (RatFunc ℂ) qRF tj₁ tj₂ tj₃ tk) = awDpmat qRF tj₁ tj₂ tj₃ tk ∧
          Function.Bijective ψ)) ∧
    (∃ bad : Finset ℂ, ∀ q : ℂˣ, NotRootOfUnity q → (q : ℂ) ∉ bad →
      (∃! φ : AWFull ℂ q tj₁ tj₂ tj₃ →ₐ[ℂ]
        ∀ k : totalSpins tj₁ tj₂ tj₃,
          Matrix (Fin (blockDim tj₁ tj₂ tj₃ k.val)) (Fin (blockDim tj₁ tj₂ tj₃ k.val)) ℂ,
        φ (awfA ℂ q tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awAmat q tj₁ tj₂ tj₃ k.val) ∧
        φ (awfB ℂ q tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awBmat q tj₁ tj₂ tj₃ k.val) ∧
        φ (awfD ℂ q tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awDmat q tj₁ tj₂ tj₃ k.val) ∧
        φ (awfDp ℂ q tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => awDpmat q tj₁ tj₂ tj₃ k.val) ∧
        φ (awfK ℂ q tj₁ tj₂ tj₃) = (fun k : totalSpins tj₁ tj₂ tj₃ => chi q k.val • (1 : Matrix _ _ ℂ)) ∧
        Function.Bijective φ) ∧
      (∀ tk ∈ totalSpins tj₁ tj₂ tj₃,
        ∃! ψ : AWBlock ℂ q tj₁ tj₂ tj₃ tk →ₐ[ℂ]
          Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) ℂ,
          ψ (awbA ℂ q tj₁ tj₂ tj₃ tk) = awAmat q tj₁ tj₂ tj₃ tk ∧
          ψ (awbB ℂ q tj₁ tj₂ tj₃ tk) = awBmat q tj₁ tj₂ tj₃ tk ∧
          ψ (awbD ℂ q tj₁ tj₂ tj₃ tk) = awDmat q tj₁ tj₂ tj₃ tk ∧
          ψ (awbDp ℂ q tj₁ tj₂ tj₃ tk) = awDpmat q tj₁ tj₂ tj₃ tk ∧
          Function.Bijective ψ)) := by
  constructor
  · obtain ⟨hfull, hblk⟩ := CrampeVinetZaimi.theorem_1_generic_ratFunc tj₁ tj₂ tj₃
    refine ⟨?_, ?_⟩
    · obtain ⟨hA, hB, hD, hDp, hK⟩ := φ_aw_full_gens notRootOfUnity_qRF tj₁ tj₂ tj₃
      refine ⟨φ_aw_full notRootOfUnity_qRF tj₁ tj₂ tj₃, ⟨hA, hB, hD, hDp, hK, hfull⟩, ?_⟩
      rintro φ ⟨hA', hB', hD', hDp', hK', _⟩
      exact awFull_hom_ext (hA'.trans hA.symm) (hB'.trans hB.symm) (hD'.trans hD.symm)
        (hDp'.trans hDp.symm) (hK'.trans hK.symm)
    · intro tk hk
      refine ⟨φ_aw_block notRootOfUnity_qRF tj₁ tj₂ tj₃ tk hk,
        ⟨φ_aw_block_awbA notRootOfUnity_qRF tj₁ tj₂ tj₃ tk hk,
         φ_aw_block_awbB notRootOfUnity_qRF tj₁ tj₂ tj₃ tk hk,
         φ_aw_block_awbD notRootOfUnity_qRF tj₁ tj₂ tj₃ tk hk,
         φ_aw_block_awbDp notRootOfUnity_qRF tj₁ tj₂ tj₃ tk hk,
         hblk tk hk⟩, ?_⟩
      rintro ψ ⟨hA', hB', hD', hDp', _⟩
      exact awBlock_hom_ext
        (hA'.trans (φ_aw_block_awbA notRootOfUnity_qRF tj₁ tj₂ tj₃ tk hk).symm)
        (hB'.trans (φ_aw_block_awbB notRootOfUnity_qRF tj₁ tj₂ tj₃ tk hk).symm)
        (hD'.trans (φ_aw_block_awbD notRootOfUnity_qRF tj₁ tj₂ tj₃ tk hk).symm)
        (hDp'.trans (φ_aw_block_awbDp notRootOfUnity_qRF tj₁ tj₂ tj₃ tk hk).symm)
  · refine ⟨badSet tj₁ tj₂ tj₃, fun q hq hgood => ?_⟩
    obtain ⟨hfull, hblk⟩ := CrampeVinetZaimi.theorem_1_generic_cofinite tj₁ tj₂ tj₃ hq hgood
    refine ⟨?_, ?_⟩
    · obtain ⟨hA, hB, hD, hDp, hK⟩ := φ_aw_full_gens hq tj₁ tj₂ tj₃
      refine ⟨φ_aw_full hq tj₁ tj₂ tj₃, ⟨hA, hB, hD, hDp, hK, hfull⟩, ?_⟩
      rintro φ ⟨hA', hB', hD', hDp', hK', _⟩
      exact awFull_hom_ext (hA'.trans hA.symm) (hB'.trans hB.symm) (hD'.trans hD.symm)
        (hDp'.trans hDp.symm) (hK'.trans hK.symm)
    · intro tk hk
      refine ⟨φ_aw_block hq tj₁ tj₂ tj₃ tk hk,
        ⟨φ_aw_block_awbA hq tj₁ tj₂ tj₃ tk hk,
         φ_aw_block_awbB hq tj₁ tj₂ tj₃ tk hk,
         φ_aw_block_awbD hq tj₁ tj₂ tj₃ tk hk,
         φ_aw_block_awbDp hq tj₁ tj₂ tj₃ tk hk,
         hblk tk hk⟩, ?_⟩
      rintro ψ ⟨hA', hB', hD', hDp', _⟩
      exact awBlock_hom_ext
        (hA'.trans (φ_aw_block_awbA hq tj₁ tj₂ tj₃ tk hk).symm)
        (hB'.trans (φ_aw_block_awbB hq tj₁ tj₂ tj₃ tk hk).symm)
        (hD'.trans (φ_aw_block_awbD hq tj₁ tj₂ tj₃ tk hk).symm)
        (hDp'.trans (φ_aw_block_awbDp hq tj₁ tj₂ tj₃ tk hk).symm)

/-- Theorem 2 (Infinite-family disproof of quantum Conjecture 4.2 at real `q > 1`): for every
`m >= 3`, there exists `q > 1` such that for `tj = 2m + 1`, the equal-spin Definition 4.2 block
has `blockDim = 2m + 2`, admits a 1D character sending `A` to `chi q (2m + 2)`, its unique
canonical centralizer map is surjective but NOT injective, and `(2m + 2)^2 < finrank`. -/
theorem theorem_2_quantum_conjecture_4_2_disproof (m : ℕ) (hm : 3 ≤ m) :
    ∃ (q : ℝ) (hq : 1 < q),
      let qU := realUnits hq
      let tj := 2 * m + 1
      blockDim tj tj tj tj = 2 * m + 2 ∧
      (∃ χ : AWBlock ℂ qU tj tj tj tj →ₐ[ℂ] ℂ, χ (awbA ℂ qU tj tj tj tj) = chi qU (2 * m + 2)) ∧
      (∃! φ : AWBlock ℂ qU tj tj tj tj →ₐ[ℂ]
        Matrix (Fin (blockDim tj tj tj tj)) (Fin (blockDim tj tj tj tj)) ℂ,
        φ (awbA ℂ qU tj tj tj tj) = awAmat qU tj tj tj tj ∧
        φ (awbB ℂ qU tj tj tj tj) = awBmat qU tj tj tj tj ∧
        φ (awbD ℂ qU tj tj tj tj) = awDmat qU tj tj tj tj ∧
        φ (awbDp ℂ qU tj tj tj tj) = awDpmat qU tj tj tj tj ∧
        Function.Surjective φ ∧
        ¬ Function.Injective φ) ∧
      (2 * m + 2) ^ 2 < Module.finrank ℂ (AWBlock ℂ qU tj tj tj tj) := by
  obtain ⟨q, hq, hdim, hchar, hninj, hgt⟩ :=
    CrampeVinetZaimi.theorem_2_quantum_conjecture_4_2_disproof m hm
  refine ⟨q, hq, hdim, hchar, ?_, hgt⟩
  let hnu := notRootOfUnity_realUnits hq
  let hk := equal_halfint_mem_totalSpins m
  let tj := 2 * m + 1
  refine ⟨φ_aw_block hnu tj tj tj tj hk,
    ⟨φ_aw_block_awbA hnu tj tj tj tj hk,
     φ_aw_block_awbB hnu tj tj tj tj hk,
     φ_aw_block_awbD hnu tj tj tj tj hk,
     φ_aw_block_awbDp hnu tj tj tj tj hk,
     φ_aw_block_surjective hnu tj tj tj tj hk,
     hninj⟩, ?_⟩
  rintro φ ⟨hA', hB', hD', hDp', _, _⟩
  exact awBlock_hom_ext
    (hA'.trans (φ_aw_block_awbA hnu tj tj tj tj hk).symm)
    (hB'.trans (φ_aw_block_awbB hnu tj tj tj tj hk).symm)
    (hD'.trans (φ_aw_block_awbD hnu tj tj tj tj hk).symm)
    (hDp'.trans (φ_aw_block_awbDp hnu tj tj tj tj hk).symm)

/-- Theorem 3 (Infinite Pell-family disproof of classical Racah Conjecture 2.1): for every odd
`n >= 3`, `(4s + 2) + (2x + 1) sqrt(3) = (2 + sqrt(3))^n` produces positive integers `(s, x)`
starting at `(6, 7)` for `n = 3`, at which both the canonical block map on `RacahBlock s` and
the canonical full map on `RacahQuotient (2s) (2s) (2s)` are surjective but NOT injective, and
`RacahBlock s` is finite-dimensional with `(2s + 1)^2 < finrank ℂ (RacahBlock s)`. -/
theorem theorem_3_classical_racah_conjecture_2_1_disproof (n : ℕ) (hn3 : 3 ≤ n) (hodd : n % 2 = 1) :
    let k := (n - 1) / 2
    let s := pellSpin k
    let x := pellInter k
    0 < s ∧ 0 < x ∧
    (4 * (s : ℝ) + 2) + (2 * (x : ℝ) + 1) * Real.sqrt 3 = (2 + Real.sqrt 3) ^ n ∧
    3 * x * (x + 1) = 4 * s * (s + 1) ∧
    blockDim (2 * s) (2 * s) (2 * s) (2 * s) = 2 * s + 1 ∧
    (∃! φb : RacahBlock s →ₐ[ℂ]
      Matrix (Fin (blockDim (2 * s) (2 * s) (2 * s) (2 * s)))
        (Fin (blockDim (2 * s) (2 * s) (2 * s) (2 * s))) ℂ,
      φb (rbA s) = clAmat (2 * s) (2 * s) (2 * s) (2 * s) ∧
      φb (rbB s) = clBmat (2 * s) (2 * s) (2 * s) (2 * s) ∧
      φb (rbC s) = clEig (2 * s) • 1 ∧
      Function.Surjective φb ∧
      ¬ Function.Injective φb) ∧
    (∃! φf : RacahQuotient (2 * s) (2 * s) (2 * s) →ₐ[ℂ]
      ∀ j : totalSpins (2 * s) (2 * s) (2 * s),
        Matrix (Fin (blockDim (2 * s) (2 * s) (2 * s) j.val))
          (Fin (blockDim (2 * s) (2 * s) (2 * s) j.val)) ℂ,
      φf (rqA (2 * s) (2 * s) (2 * s)) = (fun j : totalSpins (2 * s) (2 * s) (2 * s) => clAmat (2 * s) (2 * s) (2 * s) j.val) ∧
      φf (rqB (2 * s) (2 * s) (2 * s)) = (fun j : totalSpins (2 * s) (2 * s) (2 * s) => clBmat (2 * s) (2 * s) (2 * s) j.val) ∧
      φf (rqC (2 * s) (2 * s) (2 * s)) = (fun j : totalSpins (2 * s) (2 * s) (2 * s) => clEig j.val • (1 : Matrix _ _ ℂ)) ∧
      Function.Surjective φf ∧
      ¬ Function.Injective φf) ∧
    Module.Finite ℂ (RacahBlock s) ∧
    (2 * s + 1) ^ 2 < Module.finrank ℂ (RacahBlock s) := by
  obtain ⟨hs, hx, hpell, hquad, hsurj_b, hsurj_f, hninj_b, hninj_f, hfin, hgt⟩ :=
    CrampeVinetZaimi.theorem_3_classical_racah_conjecture_2_1_disproof n hn3 hodd
  intro k s x
  have hdim : blockDim (2 * s) (2 * s) (2 * s) (2 * s) = 2 * s + 1 := equal_spin_blockDim (2 * s)
  refine ⟨hs, hx, hpell, hquad, hdim, ?_, ?_, hfin, hgt⟩
  · let e : Fin (blockDim (2 * s) (2 * s) (2 * s) (2 * s)) ≃ Fin (2 * s + 1) := finCongr hdim
    let reindex :
        Matrix (Fin (blockDim (2 * s) (2 * s) (2 * s) (2 * s)))
          (Fin (blockDim (2 * s) (2 * s) (2 * s) (2 * s))) ℂ ≃ₐ[ℂ]
        Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) ℂ :=
      Matrix.reindexAlgEquiv ℂ _ e
    let φb : RacahBlock s →ₐ[ℂ]
        Matrix (Fin (blockDim (2 * s) (2 * s) (2 * s) (2 * s)))
          (Fin (blockDim (2 * s) (2 * s) (2 * s) (2 * s))) ℂ :=
      reindex.symm.toAlgHom.comp (φ_racah_block s)
    have hA : φb (rbA s) = clAmat (2 * s) (2 * s) (2 * s) (2 * s) := by
      change reindex.symm (φ_racah_block s (rbA s)) = _
      unfold φ_racah_block rbA mkRacahBlock
      rw [liftAlgHomSpan_mk]
      ext i j
      simp [reindex, e, φ_racah_sector_rqA]
    have hB : φb (rbB s) = clBmat (2 * s) (2 * s) (2 * s) (2 * s) := by
      change reindex.symm (φ_racah_block s (rbB s)) = _
      unfold φ_racah_block rbB mkRacahBlock
      rw [liftAlgHomSpan_mk]
      ext i j
      simp [reindex, e, φ_racah_sector_rqB]
    have hC : φb (rbC s) = clEig (2 * s) • 1 := by
      change reindex.symm (φ_racah_block s (rbC s)) = _
      unfold φ_racah_block rbC mkRacahBlock
      rw [liftAlgHomSpan_mk]
      ext i j
      simp [reindex, e, φ_racah_sector_rqC]
    have hsurj : Function.Surjective φb := reindex.symm.surjective.comp hsurj_b
    have hninj : ¬ Function.Injective φb := fun hinj =>
      hninj_b (fun a b hab => hinj (congrArg reindex.symm hab))
    refine ⟨φb, ⟨hA, hB, hC, hsurj, hninj⟩, ?_⟩
    rintro ψ ⟨hA', hB', hC', _, _⟩
    exact racahBlock_hom_ext (hA'.trans hA.symm) (hB'.trans hB.symm) (hC'.trans hC.symm)
  · have hA : φ_racah_full (2 * s) (2 * s) (2 * s) (rqA (2 * s) (2 * s) (2 * s)) =
        (fun j : totalSpins (2 * s) (2 * s) (2 * s) => clAmat (2 * s) (2 * s) (2 * s) j.val) := by
      funext j; exact φ_racah_sector_rqA (2 * s) (2 * s) (2 * s) j.val j.property
    have hB : φ_racah_full (2 * s) (2 * s) (2 * s) (rqB (2 * s) (2 * s) (2 * s)) =
        (fun j : totalSpins (2 * s) (2 * s) (2 * s) => clBmat (2 * s) (2 * s) (2 * s) j.val) := by
      funext j; exact φ_racah_sector_rqB (2 * s) (2 * s) (2 * s) j.val j.property
    have hC : φ_racah_full (2 * s) (2 * s) (2 * s) (rqC (2 * s) (2 * s) (2 * s)) =
        (fun j : totalSpins (2 * s) (2 * s) (2 * s) => clEig j.val • (1 : Matrix _ _ ℂ)) := by
      funext j; exact φ_racah_sector_rqC (2 * s) (2 * s) (2 * s) j.val j.property
    refine ⟨φ_racah_full (2 * s) (2 * s) (2 * s), ⟨hA, hB, hC, hsurj_f, hninj_f⟩, ?_⟩
    rintro ψ ⟨hA', hB', hC', _, _⟩
    exact racahQuotient_hom_ext (hA'.trans hA.symm) (hB'.trans hB.symm) (hC'.trans hC.symm)

/-- Theorem 4 Part 1 (Exact Casimir repair at all non-roots of unity): over any field `K`, for
every non-root of unity `q : Kˣ` and every admissible `(tj₁, tj₂, tj₃, tk)`, adjoining the
Casimir relation `(4.17)` to Definition 4.2 gives a unique canonical centralizer homomorphism
`AWBlockRepaired K q tj₁ tj₂ tj₃ tk →ₐ[K] Mat_{d_k}(K)` which is bijective. -/
theorem theorem_4_exact_casimir_repair {K : Type*} [Field K] {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    ∃! φ : AWBlockRepaired K q tj₁ tj₂ tj₃ tk →ₐ[K]
      Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) K,
      φ (awrA K q tj₁ tj₂ tj₃ tk) = awAmat q tj₁ tj₂ tj₃ tk ∧
      φ (awrB K q tj₁ tj₂ tj₃ tk) = awBmat q tj₁ tj₂ tj₃ tk ∧
      φ (awrD K q tj₁ tj₂ tj₃ tk) = awDmat q tj₁ tj₂ tj₃ tk ∧
      φ (awrDp K q tj₁ tj₂ tj₃ tk) = awDpmat q tj₁ tj₂ tj₃ tk ∧
      Function.Bijective φ := by
  refine ⟨φ_aw_repaired hq tj₁ tj₂ tj₃ tk hk,
    ⟨φ_aw_repaired_awrA hq tj₁ tj₂ tj₃ tk hk,
     φ_aw_repaired_awrB hq tj₁ tj₂ tj₃ tk hk,
     φ_aw_repaired_awrD hq tj₁ tj₂ tj₃ tk hk,
     φ_aw_repaired_awrDp hq tj₁ tj₂ tj₃ tk hk,
     CrampeVinetZaimi.theorem_4_exact_casimir_repair hq tj₁ tj₂ tj₃ tk hk⟩, ?_⟩
  rintro φ ⟨hA', hB', hD', hDp', _⟩
  exact awBlockRepaired_hom_ext
    (hA'.trans (φ_aw_repaired_awrA hq tj₁ tj₂ tj₃ tk hk).symm)
    (hB'.trans (φ_aw_repaired_awrB hq tj₁ tj₂ tj₃ tk hk).symm)
    (hD'.trans (φ_aw_repaired_awrD hq tj₁ tj₂ tj₃ tk hk).symm)
    (hDp'.trans (φ_aw_repaired_awrDp hq tj₁ tj₂ tj₃ tk hk).symm)

/-- Theorem 4 Part 2 (Explicit `j = 7/2` separation of Conjecture 4.1 vs Conjecture 4.2): there
exists `q ∈ (6531/5000, 130621/100000)` at which, for three spin-`7/2` factors (`tj = 7`),
Definition 4.1 (`AWFull`) is bijective, Definition 4.2 (`AWBlock`) fails injectivity with a 1D
character exhibiting explicit Casimir discrepancy `χ(Ω) ≠ Ω_val` and `64 < finrank`, and the
Casimir-repaired block (`AWBlockRepaired`) is bijective. -/
theorem theorem_4_separation_conjecture_4_1_vs_4_2 :
    ∃ (q : ℝ) (hq : 1 < q),
      let qU := realUnits hq
      (6531 / 5000 : ℝ) < q ∧ q < (130621 / 100000 : ℝ) ∧
      (∃ χ : AWBlock ℂ qU 7 7 7 7 →ₐ[ℂ] ℂ,
        χ (awbA ℂ qU 7 7 7 7) = chi qU 8 ∧
        χ (awOmega qU
            (awA0 qU 7 7 7 7) (awB0 qU 7 7 7 7) (awC0 qU 7 7 7 7)
            (awbA ℂ qU 7 7 7 7) (awbB ℂ qU 7 7 7 7) (awbD ℂ qU 7 7 7 7)) ≠
          awOmegaVal qU 7 7 7 7) ∧
      (∃! φf : AWFull ℂ qU 7 7 7 →ₐ[ℂ]
        ∀ k : totalSpins 7 7 7,
          Matrix (Fin (blockDim 7 7 7 k.val)) (Fin (blockDim 7 7 7 k.val)) ℂ,
        φf (awfA ℂ qU 7 7 7) = (fun k : totalSpins 7 7 7 => awAmat qU 7 7 7 k.val) ∧
        φf (awfB ℂ qU 7 7 7) = (fun k : totalSpins 7 7 7 => awBmat qU 7 7 7 k.val) ∧
        φf (awfD ℂ qU 7 7 7) = (fun k : totalSpins 7 7 7 => awDmat qU 7 7 7 k.val) ∧
        φf (awfDp ℂ qU 7 7 7) = (fun k : totalSpins 7 7 7 => awDpmat qU 7 7 7 k.val) ∧
        φf (awfK ℂ qU 7 7 7) = (fun k : totalSpins 7 7 7 => chi qU k.val • (1 : Matrix _ _ ℂ)) ∧
        Function.Bijective φf) ∧
      (∃! φb : AWBlock ℂ qU 7 7 7 7 →ₐ[ℂ]
        Matrix (Fin (blockDim 7 7 7 7)) (Fin (blockDim 7 7 7 7)) ℂ,
        φb (awbA ℂ qU 7 7 7 7) = awAmat qU 7 7 7 7 ∧
        φb (awbB ℂ qU 7 7 7 7) = awBmat qU 7 7 7 7 ∧
        φb (awbD ℂ qU 7 7 7 7) = awDmat qU 7 7 7 7 ∧
        φb (awbDp ℂ qU 7 7 7 7) = awDpmat qU 7 7 7 7 ∧
        ¬ Function.Injective φb) ∧
      64 < Module.finrank ℂ (AWBlock ℂ qU 7 7 7 7) ∧
      (∃! φr : AWBlockRepaired ℂ qU 7 7 7 7 →ₐ[ℂ]
        Matrix (Fin (blockDim 7 7 7 7)) (Fin (blockDim 7 7 7 7)) ℂ,
        φr (awrA ℂ qU 7 7 7 7) = awAmat qU 7 7 7 7 ∧
        φr (awrB ℂ qU 7 7 7 7) = awBmat qU 7 7 7 7 ∧
        φr (awrD ℂ qU 7 7 7 7) = awDmat qU 7 7 7 7 ∧
        φr (awrDp ℂ qU 7 7 7 7) = awDpmat qU 7 7 7 7 ∧
        Function.Bijective φr) := by
  obtain ⟨q, hl, hh, hroot⟩ := exists_j72_root
  have hq : 1 < q := by linarith
  have hnu := notRootOfUnity_realUnits hq
  let qU := realUnits hq
  have hrootC : chi qU (2 * 3 + 2) ^ 2 + T qU * chi qU (2 * 3 + 2) - 2 * chi qU (2 * 3 + 1) ^ 2 = 0 := by
    rw [chi_realUnits hq (2 * 3 + 2), T_realUnits hq, chi_realUnits hq (2 * 3 + 1)]
    exact_mod_cast hroot
  let χ := awBlock_character hnu 3 hrootC
  have hχA : χ (awbA ℂ qU 7 7 7 7) = chi qU 8 := by
    change FreeAlgebra.lift ℂ (fun _ : Fin 4 => chi qU 8) (awGenA ℂ) = chi qU 8
    simp [awGenA]
  have hχB : χ (awbB ℂ qU 7 7 7 7) = chi qU 8 := by
    change FreeAlgebra.lift ℂ (fun _ : Fin 4 => chi qU 8) (awGenB ℂ) = chi qU 8
    simp [awGenB]
  have hχD : χ (awbD ℂ qU 7 7 7 7) = chi qU 8 := by
    change FreeAlgebra.lift ℂ (fun _ : Fin 4 => chi qU 8) (awGenD ℂ) = chi qU 8
    simp [awGenD]
  have hdisc : χ (awOmega qU (awA0 qU 7 7 7 7) (awB0 qU 7 7 7 7) (awC0 qU 7 7 7 7)
      (awbA ℂ qU 7 7 7 7) (awbB ℂ qU 7 7 7 7) (awbD ℂ qU 7 7 7 7)) ≠ awOmegaVal qU 7 7 7 7 := by
    intro heq
    have hmap : χ (awOmega qU (awA0 qU 7 7 7 7) (awB0 qU 7 7 7 7) (awC0 qU 7 7 7 7)
        (awbA ℂ qU 7 7 7 7) (awbB ℂ qU 7 7 7 7) (awbD ℂ qU 7 7 7 7)) =
        awOmega qU (awA0 qU 7 7 7 7) (awB0 qU 7 7 7 7) (awC0 qU 7 7 7 7)
          (chi qU 8) (chi qU 8) (chi qU 8) := by
      simp only [awOmega, map_add, map_sub, map_mul, map_smul, hχA, hχB, hχD]
    rw [hmap] at heq
    have hd := awBlock_character_casimir_discrepancy 3 hrootC
    dsimp only at hd
    rw [heq, sub_self, mul_zero] at hd
    have hX_ne_T : chi qU 8 - T qU ≠ 0 := by
      intro h0
      have h0' : chi qU 8 = chi qU 0 := sub_eq_zero.mp h0
      exact (by omega : (8 : ℕ) ≠ 0) (chi_injective hnu h0')
    have hX_gt_2 : (2 : ℝ) < chiR q 8 := chiR_gt_two hq 8
    have hX2_ne : chi qU 8 ^ 2 - 4 ≠ 0 := by
      rw [chi_realUnits hq 8]
      intro h0
      have hR : chiR q 8 ^ 2 - 4 = 0 := by exact_mod_cast h0
      nlinarith
    have hrhs_ne : -((chi qU 8 - T qU) ^ 2) * (chi qU 8 ^ 2 - 4) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hX_ne_T)) hX2_ne
    exact hrhs_ne hd.symm
  have hfull : Function.Bijective (φ_aw_full hnu 7 7 7) :=
    awFull_bijective_of_diff_inj hnu 7 7 7
      (fun k₁ hk₁ k₂ hk₂ j₁ hj₁ j₂ hj₂ heq =>
        j72_diff_inj (le_of_lt hl) (le_of_lt hh) hk₁ hk₂ hj₁ hj₂ heq)
  obtain ⟨_, hninj, hgt⟩ := awBlock_counterexample_of_root (m := 3) hq hroot
  have hdim : 64 < Module.finrank ℂ (AWBlock ℂ qU 7 7 7 7) := by simpa using hgt
  refine ⟨q, hq, hl, hh, ⟨χ, hχA, hdisc⟩, ?_, ?_, hdim, ?_⟩
  · obtain ⟨hA, hB, hD, hDp, hK⟩ := φ_aw_full_gens hnu 7 7 7
    refine ⟨φ_aw_full hnu 7 7 7, ⟨hA, hB, hD, hDp, hK, hfull⟩, ?_⟩
    rintro φ ⟨hA', hB', hD', hDp', hK', _⟩
    exact awFull_hom_ext (hA'.trans hA.symm) (hB'.trans hB.symm) (hD'.trans hD.symm)
      (hDp'.trans hDp.symm) (hK'.trans hK.symm)
  · let hk := equal_halfint_mem_totalSpins 3
    refine ⟨φ_aw_block hnu 7 7 7 7 hk,
      ⟨φ_aw_block_awbA hnu 7 7 7 7 hk,
       φ_aw_block_awbB hnu 7 7 7 7 hk,
       φ_aw_block_awbD hnu 7 7 7 7 hk,
       φ_aw_block_awbDp hnu 7 7 7 7 hk,
       hninj⟩, ?_⟩
    rintro φ ⟨hA', hB', hD', hDp', _⟩
    exact awBlock_hom_ext
      (hA'.trans (φ_aw_block_awbA hnu 7 7 7 7 hk).symm)
      (hB'.trans (φ_aw_block_awbB hnu 7 7 7 7 hk).symm)
      (hD'.trans (φ_aw_block_awbD hnu 7 7 7 7 hk).symm)
      (hDp'.trans (φ_aw_block_awbDp hnu 7 7 7 7 hk).symm)
  · exact theorem_4_exact_casimir_repair hnu 7 7 7 7 (equal_halfint_mem_totalSpins 3)

#print axioms _root_.theorem_1_generic_presentations
#print axioms _root_.theorem_2_quantum_conjecture_4_2_disproof
#print axioms _root_.theorem_3_classical_racah_conjecture_2_1_disproof
#print axioms _root_.theorem_4_exact_casimir_repair
#print axioms _root_.theorem_4_separation_conjecture_4_1_vs_4_2
