module

public import Kanakubo

/-!
# Langlands-Dual Monomial Inequalities and Kashiwara Embedding Images

Complete proofs of the five exported results from
[Zenodo DOI 10.5281/zenodo.24981059](https://doi.org/10.5281/zenodo.24981059),
delegating to the `Kanakubo` library.
-/

@[expose] public section

open Kanakubo

/-- **Theorem 1 (Kanakubo Conjecture 4.1):**
For every finite index type `I`, every symmetrizable generalized Cartan matrix `A` over an
arbitrary linearly ordered field `K`, and every adapted sequence `ι`, the Kashiwara embedding
image equals the Langlands-dual monomial inequality cone as well as `Σ'_ι` and `Σ_ι`, and
the positive, signed, and tropicalized monomial orbits coincide at every seed `b`. -/
theorem kanakubo_conjecture_4_1
    {I : Type*} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : GCM I} (hSym : A.IsSymmetrizableOver K) {ι : ℕ → I} (hA : IsAdapted A ι) :
    ({a | ImKashiwara A ι hA.valid a} = MonomialCone A ι hA.valid) ∧
    ({a | ImKashiwara A ι hA.valid a} = SigmaPrime A ι hA.valid) ∧
    (SigmaPrime A ι hA.valid = SigmaNZ A ι hA.valid) ∧
    (∀ b : ℕ × I,
      {φ | PosOrbit A ι hA.valid b φ} = {φ | SignedOrbit A ι hA.valid b φ} ∧
      {φ | SignedOrbit A ι hA.valid b φ} =
        trop '' {X | MonomialComp A ι hA.valid b.1 b.2 X}) :=
  Kanakubo.kanakubo_conjecture_4_1 hSym hA

/-- **Abstract Kashiwara Embedding Version of Kanakubo Conjecture 4.1:**
For any symmetrizable generalized Cartan matrix `A`, any adapted sequence `ι`, and any
strict crystal embedding `Ψ : B → ℤ^∞_ι` from a lowering-generated highest-weight crystal
`(B, u₀, fB)`, `Set.range Ψ = MonomialCone A ι hA.valid`. -/
theorem kanakubo_conjecture_4_1_embedding
    {I : Type*} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : GCM I} (hSym : A.IsSymmetrizableOver K) {ι : ℕ → I} (hA : IsAdapted A ι)
    {B : Type*} (fB : I → B → B) (u₀ : B) (hgen : ∀ b : B, LoweringGen fB u₀ b)
    (Ψ : B → (ℕ →₀ ℤ)) (hΨ0 : Ψ u₀ = 0)
    (hΨf : ∀ i b, Ψ (fB i b) = fTildeZ A ι hA.valid i (Ψ b)) :
    Set.range Ψ = MonomialCone A ι hA.valid :=
  Kanakubo.kanakubo_conjecture_4_1_embedding hSym hA fB u₀ hgen Ψ hΨ0 hΨf

/-- **Kanakubo's Criterion (21) and `Ξ'`-Positivity:**
For every symmetrizable generalized Cartan matrix `A`, every adapted sequence `ι`, and every
seed `b : ℕ × I`, the signed orbit equals the positive orbit and the tropicalized fundamental
monomial component, and every form in the signed orbit has nonnegative layer-0 coefficients. -/
theorem kanakubo_criterion_21
    {I : Type*} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : GCM I} (hSym : A.IsSymmetrizableOver K) {ι : ℕ → I} (hA : IsAdapted A ι)
    (b : ℕ × I) :
    ({φ | SignedOrbit A ι hA.valid b φ} = {φ | PosOrbit A ι hA.valid b φ}) ∧
    ({φ | PosOrbit A ι hA.valid b φ} =
      trop '' {X | MonomialComp A ι hA.valid b.1 b.2 X}) ∧
    (∀ φ, SignedOrbit A ι hA.valid b φ → ∀ j : I, 0 ≤ φ (0, j)) :=
  Kanakubo.kanakubo_criterion_21 hSym hA b

/-- **Kanakubo Theorem 2.5 / Nakashima-Zelevinsky Theorem 3.1:**
For any adapted sequence `ι` satisfying `Ξ'`-positivity, `Im(Ψ_ι) = Σ'_ι = Σ_ι`. -/
theorem imKashiwara_eq_sigmaPrime
    {I : Type*} [Fintype I] [DecidableEq I]
    {A : GCM I} {ι : ℕ → I} (hA : IsAdapted A ι)
    (hpos : ∀ φ ∈ XiPrime A ι hA.valid, ∀ j : I, 0 ≤ φ (0, j)) :
    {a | ImKashiwara A ι hA.valid a} = SigmaPrime A ι hA.valid ∧
    SigmaPrime A ι hA.valid = SigmaNZ A ι hA.valid :=
  Kanakubo.imKashiwara_eq_sigmaPrime hA hpos

/-- **Positive Integral Symmetrizer Extraction:**
Any generalized Cartan matrix on a finite index set admitting a positive symmetrizer over
an arbitrary linearly ordered field `K` admits a positive integer symmetrizer. -/
theorem gcm_hasNatSymmetrizer_of_field
    {I : Type*} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : GCM I} (hSym : A.IsSymmetrizableOver K) :
    A.HasNatSymmetrizer :=
  A.hasNatSymmetrizer_of_field hSym

#print axioms _root_.kanakubo_conjecture_4_1
#print axioms _root_.kanakubo_conjecture_4_1_embedding
#print axioms _root_.kanakubo_criterion_21
#print axioms _root_.imKashiwara_eq_sigmaPrime
#print axioms _root_.gcm_hasNatSymmetrizer_of_field
