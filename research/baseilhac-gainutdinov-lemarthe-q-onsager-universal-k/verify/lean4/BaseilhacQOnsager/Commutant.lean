import BaseilhacQOnsager.LaurentMatrix
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.RingQuot

/-!
# Parameter Transport, Unrestricted Laurent Commutant, and Central Scalar Factorization

This module formalizes Section 2 and Proposition 3.1 of the manuscript:

1. Polynomial-center properties over an arbitrary index set `σ`: idempotents in
   `MvPolynomial σ K` lie in `{0, 1}` (`mvPolynomial_idempotent`), and square roots of
   nonzero scalars in `MvPolynomial σ K` are scalar (`mvPolynomial_sq_eq_C`).
2. Parameter transport of Terwilliger's alternating central extension (`Proposition 2.1`):
   the homogeneous generator scaling `W ↦ λ W`, `G, Gtilde ↦ λ^2 G, λ^2 Gtilde`
   induces a `K`-algebra isomorphism `Φ_λ : A_q(ρ) ≃ₐ[K] A_q(ρ_T)` when `ρ = λ^2 ρ_T`,
   transporting the polynomial center and generation by `W_0, W_1, Z(B)` to arbitrary
   nonzero boundary parameters `k_+, k_-`.
3. Noncommutative 2x2 matrix commutator and trace identities (`comm_matE_matF_eq_scalar`,
   `trace_comm_liftMat_eq_zero`, `trace_comm_W_matT`, `trace_comm_W_matTInv`).
4. The unrestricted common commutant theorem (`Lemma 2.2` / `common_commutant_iff`):
   for either spectral orientation `w = u` or `w = u⁻¹`, a formal Laurent matrix
   `C ∈ M_2(B((u⁻¹)))` commutes with both `D_0(w)` and `D_1(w)` if and only if
   `C = f(u) I_2` with `f(u) ∈ Z(B)((u⁻¹))`.
5. Central scalar factorization (`Proposition 3.1` / `central_scalar_factorization`):
   if `K_0(u)` and `K(u)` both intertwine `D_i(u⁻¹) ↦ D_i(u)` (`i = 0, 1`) and `K_0(u)`
   is a power series with constant term `K_{0,const}`, then `K_0(u)` is invertible in
   `M_2(B[[u⁻¹]])` and `K(u) = f(u) K_0(u)` for a unique `f(u) ∈ Z(B)((u⁻¹))`.
-/

open Finset Matrix HahnSeries

noncomputable section

namespace BaseilhacQOnsager

/-! ## 1. Polynomial-Center Lemmas over Arbitrary Index Types -/

/-- The only idempotents in a multivariate polynomial ring over a field are `0` and `1`. -/
theorem mvPolynomial_idempotent {K σ : Type*} [Field K] {e : MvPolynomial σ K}
    (he : e ^ 2 = e) : e = 0 ∨ e = 1 := by
  have hmul : e * (e - 1) = 0 := by
    calc e * (e - 1) = e ^ 2 - e := by ring
      _ = 0 := sub_eq_zero.mpr he
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- Splitting off a single variable `i : σ` as `Option {j : σ // j ≠ i}`. -/
def splitVarEquiv {σ : Type*} [DecidableEq σ] (i : σ) :
    σ ≃ Option {j : σ // j ≠ i} where
  toFun x := if h : x = i then none else some ⟨x, h⟩
  invFun o := match o with
    | none => i
    | some y => y.1
  left_inv x := by
    by_cases h : x = i
    · simp [h]
    · simp [h]
  right_inv o := by
    cases o with
    | none => simp
    | some y =>
      have hy : y.1 ≠ i := y.2
      simp [hy]

/-- Every element `c` of a multivariate polynomial ring `MvPolynomial σ K` over a field `K`
whose square equals a nonzero scalar `C γ` is itself a scalar `C a` with `a^2 = γ`. -/
theorem mvPolynomial_sq_eq_C {K σ : Type*} [Field K] {c : MvPolynomial σ K} {γ : K}
    (hγ : γ ≠ 0) (hc : c ^ 2 = MvPolynomial.C γ) :
    ∃ a : K, c = MvPolynomial.C a ∧ a ^ 2 = γ := by
  classical
  have hcoeff_zero : ∀ d : σ →₀ ℕ, d ≠ 0 → MvPolynomial.coeff d c = 0 := by
    intro d hd
    have hex : ∃ i : σ, d i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hd
      ext i
      exact hall i
    rcases hex with ⟨i, hi⟩
    let φ : MvPolynomial σ K ≃ₐ[K] Polynomial (MvPolynomial {j : σ // j ≠ i} K) :=
      (MvPolynomial.renameEquiv K (splitVarEquiv i)).trans
        (MvPolynomial.optionEquivLeft K {j : σ // j ≠ i})
    let p := φ c
    have hp_sq : p * p = Polynomial.C (MvPolynomial.C γ) := by
      have h1 : p * p = φ (c ^ 2) := by
        simp only [p, sq, map_mul]
      rw [h1, hc]
      simp [φ, MvPolynomial.renameEquiv_apply]
    have hp_ne : p ≠ 0 := by
      intro hp0
      rw [hp0, zero_mul] at hp_sq
      have h0 : (MvPolynomial.C γ : MvPolynomial {j : σ // j ≠ i} K) = 0 :=
        Polynomial.C_injective (by simpa using hp_sq.symm)
      exact hγ (MvPolynomial.C_injective {j : σ // j ≠ i} K (by simpa using h0))
    have hdeg_mul : (p * p).natDegree = p.natDegree + p.natDegree :=
      Polynomial.natDegree_mul hp_ne hp_ne
    have hdeg_rhs : (Polynomial.C (MvPolynomial.C γ) :
        Polynomial (MvPolynomial {j : σ // j ≠ i} K)).natDegree = 0 :=
      Polynomial.natDegree_C _
    have hdeg0 : p.natDegree = 0 := by
      rw [hp_sq, hdeg_rhs] at hdeg_mul
      omega
    have hp_const : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    let f : MvPolynomial (Option {j : σ // j ≠ i}) K :=
      MvPolynomial.rename (splitVarEquiv i) c
    let d' : Option {j : σ // j ≠ i} →₀ ℕ :=
      Finsupp.mapDomain (splitVarEquiv i) d
    have hd'_none : d' none = d i := by
      have hmap := Finsupp.mapDomain_apply (splitVarEquiv i).injective d i
      simpa [d', splitVarEquiv] using hmap
    have hcoeff_eq : MvPolynomial.coeff d' f = MvPolynomial.coeff d c := by
      simpa [f, d'] using
        (MvPolynomial.coeff_rename_mapDomain (splitVarEquiv i) (splitVarEquiv i).injective c d)
    have hopt := MvPolynomial.optionEquivLeft_coeff_some_coeff_none (R := K) (S₁ := {j : σ // j ≠ i}) d' f
    have hp_eq : MvPolynomial.optionEquivLeft K {j : σ // j ≠ i} f = p := rfl
    rw [hp_eq, hp_const, Polynomial.coeff_C, if_neg (by rw [hd'_none]; exact hi),
      MvPolynomial.coeff_zero] at hopt
    rw [← hcoeff_eq]
    exact hopt.symm
  refine ⟨MvPolynomial.coeff 0 c, ?_, ?_⟩
  · ext d
    by_cases hd : d = 0
    · subst hd
      simp [MvPolynomial.coeff_C]
    · rw [hcoeff_zero d hd, MvPolynomial.coeff_C, if_neg (Ne.symm hd)]
  · have hC : (MvPolynomial.C (MvPolynomial.coeff 0 c ^ 2) : MvPolynomial σ K) = MvPolynomial.C γ := by
      rw [map_pow]
      have hc_eq : c = MvPolynomial.C (MvPolynomial.coeff 0 c) := by
        ext d
        by_cases hd : d = 0
        · subst hd; simp [MvPolynomial.coeff_C]
        · rw [hcoeff_zero d hd, MvPolynomial.coeff_C, if_neg (Ne.symm hd)]
      rw [← hc_eq]
      exact hc
    exact MvPolynomial.C_injective σ K hC

/-! ## 2. Homogeneous Scaling Transport of the Alternating Central Extension -/

/-- Generators `{W_{-k}, W_{k+1}, G_{k+1}, Gtilde_{k+1}}_{k ≥ 0}` of the alternating
central extension `A_q(ρ)` (Terwilliger 2021; BGL Eqs. (2.9)-(2.20)). -/
inductive AltGen where
  | Wneg (k : ℕ)
  | Wpos (k : ℕ)
  | G (k : ℕ)
  | Gtilde (k : ℕ)
  deriving DecidableEq, Repr

/-- Scaling weight of each alternating generator: `1` for `W`-generators and `2` for `G, Gtilde`. -/
def altWeight : AltGen → ℕ
  | .Wneg _ => 1
  | .Wpos _ => 1
  | .G _ => 2
  | .Gtilde _ => 2

/-- Generator-scaling algebra endomorphism `Φ_λ` on the free algebra `FreeAlgebra K AltGen`,
sending `W ↦ λ W` and `G, Gtilde ↦ λ^2 G, λ^2 Gtilde`. -/
def scaleFreeAlg {K : Type*} [Field K] (lam : K) :
    FreeAlgebra K AltGen →ₐ[K] FreeAlgebra K AltGen :=
  FreeAlgebra.lift K (fun g => (lam ^ altWeight g) • FreeAlgebra.ι K g)

lemma scaleFreeAlg_ι {K : Type*} [Field K] (lam : K) (g : AltGen) :
    scaleFreeAlg lam (FreeAlgebra.ι K g) = (lam ^ altWeight g) • FreeAlgebra.ι K g := by
  simp [scaleFreeAlg]

lemma scaleFreeAlg_comp {K : Type*} [Field K] (lam₁ lam₂ : K) :
    (scaleFreeAlg lam₁).comp (scaleFreeAlg lam₂) = scaleFreeAlg (lam₁ * lam₂) := by
  apply FreeAlgebra.hom_ext
  funext g
  simp [scaleFreeAlg, map_smul, smul_smul, mul_pow, mul_comm]

lemma scaleFreeAlg_one {K : Type*} [Field K] :
    scaleFreeAlg (1 : K) = AlgHom.id K (FreeAlgebra K AltGen) := by
  apply FreeAlgebra.hom_ext
  funext g
  simp [scaleFreeAlg]

/-- Scaling equivalence on `FreeAlgebra K AltGen` for any nonzero `λ ∈ K^\times`. -/
def scaleFreeAlgEquiv {K : Type*} [Field K] (lam : K) (hlam : lam ≠ 0) :
    FreeAlgebra K AltGen ≃ₐ[K] FreeAlgebra K AltGen :=
  AlgEquiv.ofAlgHom (scaleFreeAlg lam) (scaleFreeAlg lam⁻¹)
    (by rw [scaleFreeAlg_comp, mul_inv_cancel₀ hlam, scaleFreeAlg_one])
    (by rw [scaleFreeAlg_comp, inv_mul_cancel₀ hlam, scaleFreeAlg_one])

/-- Homogeneous relation transport (`Proposition 2.1`): if a relation family `Rel ρ` on
`FreeAlgebra K AltGen` transforms covariantly under `scaleFreeAlg lam` when `ρ = lam^2 * ρT`
(matching the degree-2 `[W, W]`, degree-3 `[W, G] ~ ρ W`, and homogeneous vanishing relations
of BGL Eqs. (2.9)-(2.20)), then `scaleFreeAlg lam` descends to a `K`-algebra isomorphism
`RingQuot (Rel ρ) ≃ₐ[K] RingQuot (Rel ρT)` sending `W_0 ↦ λ W_0^{(T)}` and `W_1 ↦ λ W_1^{(T)}`. -/
def terwilliger_parameter_transport_equiv {K : Type*} [Field K]
    (Rel : K → FreeAlgebra K AltGen → FreeAlgebra K AltGen → Prop)
    {ρ ρT lam : K} (hlam : lam ≠ 0)
    (hRel_fwd : ∀ ⦃x y⦄, Rel ρ x y →
      ((RingQuot.mkAlgHom K (Rel ρT)).comp (scaleFreeAlg lam)) x =
      ((RingQuot.mkAlgHom K (Rel ρT)).comp (scaleFreeAlg lam)) y)
    (hRel_bwd : ∀ ⦃x y⦄, Rel ρT x y →
      ((RingQuot.mkAlgHom K (Rel ρ)).comp (scaleFreeAlg lam⁻¹)) x =
      ((RingQuot.mkAlgHom K (Rel ρ)).comp (scaleFreeAlg lam⁻¹)) y) :
    RingQuot (Rel ρ) ≃ₐ[K] RingQuot (Rel ρT) :=
  let fwd : RingQuot (Rel ρ) →ₐ[K] RingQuot (Rel ρT) :=
    RingQuot.liftAlgHom K ⟨(RingQuot.mkAlgHom K (Rel ρT)).comp (scaleFreeAlg lam), hRel_fwd⟩
  let bwd : RingQuot (Rel ρT) →ₐ[K] RingQuot (Rel ρ) :=
    RingQuot.liftAlgHom K ⟨(RingQuot.mkAlgHom K (Rel ρ)).comp (scaleFreeAlg lam⁻¹), hRel_bwd⟩
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply RingQuot.ringQuot_ext'
      apply FreeAlgebra.hom_ext
      funext g
      change fwd (bwd (RingQuot.mkAlgHom K (Rel ρT) (FreeAlgebra.ι K g))) =
        RingQuot.mkAlgHom K (Rel ρT) (FreeAlgebra.ι K g)
      simp only [fwd, bwd, RingQuot.liftAlgHom_mkAlgHom_apply, AlgHom.comp_apply]
      have hcomp := AlgHom.congr_fun (scaleFreeAlg_comp lam lam⁻¹) (FreeAlgebra.ι K g)
      simp only [AlgHom.comp_apply, mul_inv_cancel₀ hlam, scaleFreeAlg_one, AlgHom.id_apply] at hcomp
      rw [hcomp])
    (by
      apply RingQuot.ringQuot_ext'
      apply FreeAlgebra.hom_ext
      funext g
      change bwd (fwd (RingQuot.mkAlgHom K (Rel ρ) (FreeAlgebra.ι K g))) =
        RingQuot.mkAlgHom K (Rel ρ) (FreeAlgebra.ι K g)
      simp only [fwd, bwd, RingQuot.liftAlgHom_mkAlgHom_apply, AlgHom.comp_apply]
      have hcomp := AlgHom.congr_fun (scaleFreeAlg_comp lam⁻¹ lam) (FreeAlgebra.ι K g)
      simp only [AlgHom.comp_apply, inv_mul_cancel₀ hlam, scaleFreeAlg_one, AlgHom.id_apply] at hcomp
      rw [hcomp])

lemma terwilliger_transport_W0 {K : Type*} [Field K]
    (Rel : K → FreeAlgebra K AltGen → FreeAlgebra K AltGen → Prop)
    {ρ ρT lam : K} (hlam : lam ≠ 0)
    (hRel_fwd : ∀ ⦃x y⦄, Rel ρ x y →
      ((RingQuot.mkAlgHom K (Rel ρT)).comp (scaleFreeAlg lam)) x =
      ((RingQuot.mkAlgHom K (Rel ρT)).comp (scaleFreeAlg lam)) y)
    (hRel_bwd : ∀ ⦃x y⦄, Rel ρT x y →
      ((RingQuot.mkAlgHom K (Rel ρ)).comp (scaleFreeAlg lam⁻¹)) x =
      ((RingQuot.mkAlgHom K (Rel ρ)).comp (scaleFreeAlg lam⁻¹)) y) :
    terwilliger_parameter_transport_equiv Rel hlam hRel_fwd hRel_bwd
      (RingQuot.mkAlgHom K (Rel ρ) (FreeAlgebra.ι K (AltGen.Wneg 0))) =
      lam • RingQuot.mkAlgHom K (Rel ρT) (FreeAlgebra.ι K (AltGen.Wneg 0)) := by
  change (RingQuot.liftAlgHom K ⟨(RingQuot.mkAlgHom K (Rel ρT)).comp (scaleFreeAlg lam),
    hRel_fwd⟩) (RingQuot.mkAlgHom K (Rel ρ) (FreeAlgebra.ι K (AltGen.Wneg 0))) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp [scaleFreeAlg_ι, altWeight]

lemma terwilliger_transport_W1 {K : Type*} [Field K]
    (Rel : K → FreeAlgebra K AltGen → FreeAlgebra K AltGen → Prop)
    {ρ ρT lam : K} (hlam : lam ≠ 0)
    (hRel_fwd : ∀ ⦃x y⦄, Rel ρ x y →
      ((RingQuot.mkAlgHom K (Rel ρT)).comp (scaleFreeAlg lam)) x =
      ((RingQuot.mkAlgHom K (Rel ρT)).comp (scaleFreeAlg lam)) y)
    (hRel_bwd : ∀ ⦃x y⦄, Rel ρT x y →
      ((RingQuot.mkAlgHom K (Rel ρ)).comp (scaleFreeAlg lam⁻¹)) x =
      ((RingQuot.mkAlgHom K (Rel ρ)).comp (scaleFreeAlg lam⁻¹)) y) :
    terwilliger_parameter_transport_equiv Rel hlam hRel_fwd hRel_bwd
      (RingQuot.mkAlgHom K (Rel ρ) (FreeAlgebra.ι K (AltGen.Wpos 0))) =
      lam • RingQuot.mkAlgHom K (Rel ρT) (FreeAlgebra.ι K (AltGen.Wpos 0)) := by
  change (RingQuot.liftAlgHom K ⟨(RingQuot.mkAlgHom K (Rel ρT)).comp (scaleFreeAlg lam),
    hRel_fwd⟩) (RingQuot.mkAlgHom K (Rel ρ) (FreeAlgebra.ι K (AltGen.Wpos 0))) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp [scaleFreeAlg_ι, altWeight]

/-! ## 3. Terwilliger Structural Properties and Algebra-Isomorphism Transport -/

/-- `K`-algebra embedding `LaurentNC (Subalgebra.center K B) →ₐ[K] LaurentNC B`. -/
def centerAlgLaurentHom {K B : Type*} [Field K] [Ring B] [Algebra K B] :
    LaurentNC (Subalgebra.center K B) →ₐ[K] LaurentNC B where
  toFun f := f.map (Subalgebra.center K B).val.toZeroHom
  map_one' := by ext n; simp [HahnSeries.coeff_one]; split_ifs <;> rfl
  map_mul' x y := HahnSeries.map_mul (Subalgebra.center K B).val.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext n; simp
  commutes' r := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp [HahnSeries.algebraMap_apply, HahnSeries.C_apply]
    · simp [HahnSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn]

lemma centerAlgLaurentHom_coeff {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (f : LaurentNC (Subalgebra.center K B)) (n : ℤ) :
    (centerAlgLaurentHom f).coeff n = (f.coeff n : B) := rfl

lemma centerAlgLaurentHom_injective {K B : Type*} [Field K] [Ring B] [Algebra K B] :
    Function.Injective (centerAlgLaurentHom (K := K) (B := B)) := by
  intro x y hxy
  ext n
  have := congrArg (fun s : LaurentNC B => s.coeff n) hxy
  exact this

lemma centerAlgLaurentHom_isCentral {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (f : LaurentNC (Subalgebra.center K B)) :
    IsCentralSeries (centerAlgLaurentHom f) :=
  fun n => (f.coeff n).2

/-- Lift a central Laurent series in `LaurentNC B` to `LaurentNC (Subalgebra.center K B)`. -/
def liftToCenterAlg (K : Type*) {B : Type*} [Field K] [Ring B] [Algebra K B]
    (f : LaurentNC B) (hf : IsCentralSeries f) :
    LaurentNC (Subalgebra.center K B) where
  coeff n := ⟨f.coeff n, hf n⟩
  isPWO_support' := by
    refine f.isPWO_support.mono ?_
    intro n hn
    simp only [Function.mem_support, ne_eq] at hn ⊢
    intro h0
    apply hn
    exact Subtype.ext h0

@[simp]
lemma centerAlgLaurentHom_liftToCenterAlg (K : Type*) {B : Type*} [Field K] [Ring B] [Algebra K B]
    (f : LaurentNC B) (hf : IsCentralSeries f) :
    centerAlgLaurentHom (liftToCenterAlg K f hf) = f := by
  ext n; rfl

lemma centerAlgLaurentHom_scaleArg {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (c : K) (hc : c ≠ 0) (f : LaurentNC (Subalgebra.center K B)) :
    centerAlgLaurentHom (scaleArg c hc f) = scaleArg c hc (centerAlgLaurentHom f) := by
  ext n
  simp [centerAlgLaurentHom_coeff, scaleArg_coeff]

/-- The structural conclusions of Terwilliger's multiplication theorem (Theorems 10.2-10.4
transported to arbitrary nonzero `ρ` via Proposition 2.1):
1. The center `Z(B) = Subalgebra.center K B` is isomorphic as a `K`-algebra to a polynomial
   algebra `MvPolynomial σ K`.
2. `B` is generated as a `K`-algebra by `W0`, `W1`, and `Z(B)`. -/
structure TerwilligerAlgebra (K B : Type*) [Field K] [Ring B] [Algebra K B]
    (W0 W1 : B) where
  centerVars : Type
  centerEquiv : Subalgebra.center K B ≃ₐ[K] MvPolynomial centerVars K
  generated : Algebra.adjoin K ({W0, W1} ∪ (Subalgebra.center K B : Set B)) = ⊤

namespace TerwilligerAlgebra

variable {K B : Type*} [Field K] [Ring B] [Algebra K B] {W0 W1 : B}

/-- The center `Z(B)` is an integral domain. -/
lemma center_isDomain (hT : TerwilligerAlgebra K B W0 W1) :
    IsDomain (Subalgebra.center K B) :=
  hT.centerEquiv.toMulEquiv.injective.isDomain hT.centerEquiv.toRingHom

/-- The only idempotents in `Z(B)` are `0` and `1`. -/
lemma center_idempotent (hT : TerwilligerAlgebra K B W0 W1)
    {e : Subalgebra.center K B} (he : e ^ 2 = e) : e = 0 ∨ e = 1 := by
  have he' : (hT.centerEquiv e) ^ 2 = hT.centerEquiv e := by
    rw [← map_pow, he]
  rcases mvPolynomial_idempotent he' with h0 | h1
  · left
    exact hT.centerEquiv.injective (by simpa using h0)
  · right
    exact hT.centerEquiv.injective (by simpa using h1)

/-- The only elements `c ∈ Z(B)` whose square equals a nonzero scalar `γ ∈ K^\times`
are scalar multiples `a • 1` with `a^2 = γ`. -/
lemma center_sq_eq_algebraMap (hT : TerwilligerAlgebra K B W0 W1)
    {c : Subalgebra.center K B} {γ : K} (hγ : γ ≠ 0)
    (hc : c ^ 2 = algebraMap K (Subalgebra.center K B) γ) :
    ∃ a : K, c = algebraMap K (Subalgebra.center K B) a ∧ a ^ 2 = γ := by
  have hc' : (hT.centerEquiv c) ^ 2 = MvPolynomial.C γ := by
    rw [← map_pow, hc, AlgEquiv.commutes]
    rfl
  obtain ⟨a, ha, hasq⟩ := mvPolynomial_sq_eq_C hγ hc'
  refine ⟨a, ?_, hasq⟩
  apply hT.centerEquiv.injective
  rw [ha, AlgEquiv.commutes]
  rfl

/-- Any element `a ∈ B` commuting with both `W_0` and `W_1` lies in the center `Z(B)`. -/
theorem mem_center_of_comm_W0_W1 (hT : TerwilligerAlgebra K B W0 W1) {a : B}
    (h0 : a * W0 = W0 * a) (h1 : a * W1 = W1 * a) :
    a ∈ Subring.center B := by
  let S : Subalgebra K B :=
    { carrier := {b : B | b * a = a * b}
      mul_mem' := fun {x y} hx hy => by
        show (x * y) * a = a * (x * y)
        calc (x * y) * a = x * (y * a) := mul_assoc _ _ _
          _ = x * (a * y) := by rw [hy]
          _ = (x * a) * y := (mul_assoc _ _ _).symm
          _ = (a * x) * y := by rw [hx]
          _ = a * (x * y) := mul_assoc _ _ _
      one_mem' := by show 1 * a = a * 1; simp
      add_mem' := fun {x y} hx hy => by
        show (x + y) * a = a * (x + y)
        rw [add_mul, mul_add, hx, hy]
      zero_mem' := by show 0 * a = a * 0; simp
      algebraMap_mem' := fun r => by
        show algebraMap K B r * a = a * algebraMap K B r
        exact Algebra.commutes r a }
  have hsub : ({W0, W1} ∪ (Subalgebra.center K B : Set B)) ⊆ (S : Set B) := by
    intro b hb
    rcases hb with hW | hZ
    · rcases hW with rfl | rfl
      · exact h0.symm
      · exact h1.symm
    · exact (Subalgebra.mem_center_iff.mp hZ a).symm
  have htop : (⊤ : Subalgebra K B) ≤ S := by
    rw [← hT.generated]
    exact Algebra.adjoin_le hsub
  rw [Subring.mem_center_iff]
  intro b
  exact htop (Algebra.mem_top : b ∈ (⊤ : Subalgebra K B))

/-- Transporting `TerwilligerAlgebra` backwards along a `K`-algebra isomorphism `Φ : B ≃ₐ[K] B'`
that scales `W_0 ↦ λ W_0'` and `W_1 ↦ λ W_1'` with `λ ≠ 0`. -/
def transport {B' : Type*} [Ring B'] [Algebra K B'] {W0' W1' : B'}
    (Φ : B ≃ₐ[K] B') {lam : K} (hlam : lam ≠ 0)
    (hW0 : Φ W0 = lam • W0') (hW1 : Φ W1 = lam • W1')
    (hT' : TerwilligerAlgebra K B' W0' W1') :
    TerwilligerAlgebra K B W0 W1 where
  centerVars := hT'.centerVars
  centerEquiv :=
    let cEquiv : Subalgebra.center K B ≃ₐ[K] Subalgebra.center K B' :=
      { toFun := fun x => ⟨Φ x.1, by
          rw [Subalgebra.mem_center_iff]
          intro y
          have hx := Subalgebra.mem_center_iff.mp x.2 (Φ.symm y)
          have := congrArg Φ hx
          simpa [map_mul] using this⟩
        invFun := fun y => ⟨Φ.symm y.1, by
          rw [Subalgebra.mem_center_iff]
          intro x
          have hy := Subalgebra.mem_center_iff.mp y.2 (Φ x)
          have := congrArg Φ.symm hy
          simpa [map_mul] using this⟩
        left_inv := fun x => Subtype.ext (Φ.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (Φ.apply_symm_apply y.1)
        map_mul' := fun x y => Subtype.ext (map_mul Φ x.1 y.1)
        map_add' := fun x y => Subtype.ext (map_add Φ x.1 y.1)
        commutes' := fun r => Subtype.ext (Φ.commutes r) }
    cEquiv.trans hT'.centerEquiv
  generated := by
    apply eq_top_iff.mpr
    intro b _
    let A : Subalgebra K B := Algebra.adjoin K ({W0, W1} ∪ (Subalgebra.center K B : Set B))
    let A' : Subalgebra K B' := A.map Φ.toAlgHom
    have hW0_mem : W0' ∈ A' := by
      have hW0_A : W0 ∈ A := Algebra.subset_adjoin (Or.inl (by simp))
      have hlam_W0' : lam • W0' ∈ A' := ⟨W0, hW0_A, hW0⟩
      have := A'.smul_mem hlam_W0' lam⁻¹
      simpa [smul_smul, inv_mul_cancel₀ hlam] using this
    have hW1_mem : W1' ∈ A' := by
      have hW1_A : W1 ∈ A := Algebra.subset_adjoin (Or.inl (by simp))
      have hlam_W1' : lam • W1' ∈ A' := ⟨W1, hW1_A, hW1⟩
      have := A'.smul_mem hlam_W1' lam⁻¹
      simpa [smul_smul, inv_mul_cancel₀ hlam] using this
    have hZ_mem : (Subalgebra.center K B' : Set B') ⊆ (A' : Set B') := by
      intro z hz
      have hz_inv : Φ.symm z ∈ Subalgebra.center K B := by
        rw [Subalgebra.mem_center_iff]
        intro x
        have hcomm := Subalgebra.mem_center_iff.mp hz (Φ x)
        have := congrArg Φ.symm hcomm
        simpa [map_mul] using this
      exact ⟨Φ.symm z, Algebra.subset_adjoin (Or.inr hz_inv), Φ.apply_symm_apply z⟩
    have hsub' : ({W0', W1'} ∪ (Subalgebra.center K B' : Set B')) ⊆ (A' : Set B') := by
      intro x hx
      rcases hx with hW | hZ
      · rcases hW with rfl | rfl
        · exact hW0_mem
        · exact hW1_mem
      · exact hZ_mem hZ
    have hA'_top : (⊤ : Subalgebra K B') ≤ A' := by
      rw [← hT'.generated]
      exact Algebra.adjoin_le hsub'
    rcases hA'_top (Algebra.mem_top : Φ b ∈ (⊤ : Subalgebra K B')) with ⟨x, hxA, hxb⟩
    have hEq : x = b := Φ.injective hxb
    rwa [← hEq]

end TerwilligerAlgebra

/-! ## 4. Noncommutative 2x2 Matrix Commutator and Trace Lemmas -/

/-- Over any (possibly noncommutative) `K`-algebra `B`, a 2x2 matrix commuting with both
`E = e_{12}` and `F = e_{21}` is scalar (`a • I_2`). -/
lemma comm_matE_matF_eq_scalar {K B : Type*} [Field K] [Ring B] [Algebra K B]
    {X : Matrix (Fin 2) (Fin 2) B}
    (hE : X * liftMat (B := B) (matE K) = liftMat (B := B) (matE K) * X)
    (hF : X * liftMat (B := B) (matF K) = liftMat (B := B) (matF K) * X) :
    X = (X 0 0) • (1 : Matrix (Fin 2) (Fin 2) B) := by
  have hE00 := congrFun (congrFun hE 0) 0
  have hE01 := congrFun (congrFun hE 0) 1
  have hF00 := congrFun (congrFun hF 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, liftMat_apply, matE, matF,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_zero, map_one, mul_zero, zero_mul, mul_one, one_mul,
    add_zero, zero_add] at hE00 hE01 hF00
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp [hF00]
  · simp [hE00.symm]
  · simp [hE01]

/-- Over any (possibly noncommutative) `K`-algebra `B`, the matrix trace of a commutator
`[X, M]` vanishes whenever `M` has scalar entries in `K`. -/
lemma trace_comm_liftMat_eq_zero {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (X : Matrix (Fin 2) (Fin 2) B) (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix.trace (X * liftMat (B := B) M - liftMat (B := B) M * X) = 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_two, liftMat_apply]
  have hcomm : ∀ (x : B) (r : K), x * algebraMap K B r = algebraMap K B r * x :=
    fun x r => (Algebra.commutes r x).symm
  rw [hcomm (X 0 0) (M 0 0), hcomm (X 0 1) (M 1 0),
      hcomm (X 1 0) (M 0 1), hcomm (X 1 1) (M 1 1)]
  abel

lemma trace_smul_matT {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (q : K) (x : B) :
    Matrix.trace (x • liftMat (B := B) (matT q)) = (q + q⁻¹) • x := by
  simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, liftMat_apply, matT, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [add_smul, Algebra.smul_def, Algebra.smul_def, Algebra.commutes q x, Algebra.commutes q⁻¹ x]

lemma trace_smul_matTInv {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (q : K) (x : B) :
    Matrix.trace (x • liftMat (B := B) (matTInv q)) = (q + q⁻¹) • x := by
  simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, liftMat_apply, matTInv, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [add_smul, Algebra.smul_def, Algebra.smul_def, Algebra.commutes q x, Algebra.commutes q⁻¹ x,
    add_comm]

/-! ## 5. Unrestricted Laurent Commutant Theorem (Lemma 2.2) -/

/-- Helper extracting the `(m - 1)`-th and `m`-th coefficients of a commutator `[F, D]`
where `F` has `coeff k = 0` for `k < m` and `D = single (-1) M + single 0 Y + single 1 N`. -/
lemma coeff_comm_tridiag_lead {R : Type*} [Ring R]
    {F : LaurentNC R} {m : ℤ} (hF : ∀ k < m, F.coeff k = 0)
    (M Y N : R)
    (hcomm : F * (HahnSeries.single (-1 : ℤ) M + HahnSeries.single 0 Y + HahnSeries.single 1 N) =
             (HahnSeries.single (-1 : ℤ) M + HahnSeries.single 0 Y + HahnSeries.single 1 N) * F) :
    F.coeff m * M = M * F.coeff m := by
  have h := congrArg (fun s : LaurentNC R => s.coeff (m - 1)) hcomm
  simp only [mul_add, add_mul, HahnSeries.coeff_add] at h
  have h1 : (F * HahnSeries.single (-1 : ℤ) M).coeff (m - 1) = F.coeff m * M := by
    have heq : m - 1 = m + (-1 : ℤ) := by omega
    rw [heq, HahnSeries.coeff_mul_single_add]
  have h2 : (F * HahnSeries.single (0 : ℤ) Y).coeff (m - 1) = 0 := by
    have heq : m - 1 = (m - 1) + 0 := by omega
    rw [heq, HahnSeries.coeff_mul_single_add, hF (m - 1) (by omega), zero_mul]
  have h3 : (F * HahnSeries.single (1 : ℤ) N).coeff (m - 1) = 0 := by
    have heq : m - 1 = (m - 2) + 1 := by omega
    rw [heq, HahnSeries.coeff_mul_single_add, hF (m - 2) (by omega), zero_mul]
  have h4 : (HahnSeries.single (-1 : ℤ) M * F).coeff (m - 1) = M * F.coeff m := by
    have heq : m - 1 = m + (-1 : ℤ) := by omega
    rw [heq, HahnSeries.coeff_single_mul_add]
  have h5 : (HahnSeries.single (0 : ℤ) Y * F).coeff (m - 1) = 0 := by
    have heq : m - 1 = (m - 1) + 0 := by omega
    rw [heq, HahnSeries.coeff_single_mul_add, hF (m - 1) (by omega), mul_zero]
  have h6 : (HahnSeries.single (1 : ℤ) N * F).coeff (m - 1) = 0 := by
    have heq : m - 1 = (m - 2) + 1 := by omega
    rw [heq, HahnSeries.coeff_single_mul_add, hF (m - 2) (by omega), mul_zero]
  rw [h1, h2, h3, h4, h5, h6] at h
  simpa using h

lemma coeff_comm_tridiag_next {R : Type*} [Ring R]
    {F : LaurentNC R} {m : ℤ} (hF : ∀ k < m, F.coeff k = 0)
    (M Y N : R)
    (hcomm : F * (HahnSeries.single (-1 : ℤ) M + HahnSeries.single 0 Y + HahnSeries.single 1 N) =
             (HahnSeries.single (-1 : ℤ) M + HahnSeries.single 0 Y + HahnSeries.single 1 N) * F) :
    (F.coeff (m + 1) * M - M * F.coeff (m + 1)) + (F.coeff m * Y - Y * F.coeff m) = 0 := by
  have h := congrArg (fun s : LaurentNC R => s.coeff m) hcomm
  simp only [mul_add, add_mul, HahnSeries.coeff_add] at h
  have h1 : (F * HahnSeries.single (-1 : ℤ) M).coeff m = F.coeff (m + 1) * M := by
    have heq : m = (m + 1) + (-1 : ℤ) := by omega
    nth_rw 1 [heq]
    rw [HahnSeries.coeff_mul_single_add]
  have h2 : (F * HahnSeries.single (0 : ℤ) Y).coeff m = F.coeff m * Y := by
    have heq : m = m + 0 := by omega
    nth_rw 1 [heq]
    rw [HahnSeries.coeff_mul_single_add]
  have h3 : (F * HahnSeries.single (1 : ℤ) N).coeff m = 0 := by
    have heq : m = (m - 1) + 1 := by omega
    rw [heq, HahnSeries.coeff_mul_single_add, hF (m - 1) (by omega), zero_mul]
  have h4 : (HahnSeries.single (-1 : ℤ) M * F).coeff m = M * F.coeff (m + 1) := by
    have heq : m = (m + 1) + (-1 : ℤ) := by omega
    nth_rw 1 [heq]
    rw [HahnSeries.coeff_single_mul_add]
  have h5 : (HahnSeries.single (0 : ℤ) Y * F).coeff m = Y * F.coeff m := by
    have heq : m = m + 0 := by omega
    nth_rw 1 [heq]
    rw [HahnSeries.coeff_single_mul_add]
  have h6 : (HahnSeries.single (1 : ℤ) N * F).coeff m = 0 := by
    have heq : m = (m - 1) + 1 := by omega
    rw [heq, HahnSeries.coeff_single_mul_add, hF (m - 1) (by omega), mul_zero]
  rw [h1, h2, h3, h4, h5, h6, add_zero, add_zero] at h
  calc (F.coeff (m + 1) * M - M * F.coeff (m + 1)) + (F.coeff m * Y - Y * F.coeff m)
      = (F.coeff (m + 1) * M + F.coeff m * Y) - (M * F.coeff (m + 1) + Y * F.coeff m) := by abel
    _ = 0 := sub_eq_zero.mpr h

/-- Leading-coefficient centrality step: if `C ∈ M_2(B((u⁻¹)))` commutes with `D_0(w)` and
`D_1(w)` and vanishes below degree `m`, then its `u^{-m}` coefficient is `a • I_2` with
`a ∈ Z(B)`. -/
theorem commutant_leadingCoeff_central {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) {W0 W1 : B} (hT : TerwilligerAlgebra K B W0 W1)
    (o : Orientation) {C : Matrix (Fin 2) (Fin 2) (LaurentNC B)} {m : ℤ}
    (hClow : ∀ k < m, (matrixLaurentEquiv C).coeff k = 0)
    (h0 : C * D0 p W0 o = D0 p W0 o * C)
    (h1 : C * D1 p W1 o = D1 p W1 o * C) :
    ∃ a : B, a ∈ Subring.center B ∧ (matrixLaurentEquiv C).coeff m = a • 1 := by
  let F := matrixLaurentEquiv C
  have h0' : F * (HahnSeries.single (-1 : ℤ) (liftMat (B := B) (leadMat0 p o))
      + HahnSeries.single 0 (W0 • liftMat (B := B) (matT p.q))
      + HahnSeries.single 1 (liftMat (B := B) (trailMat0 p o))) =
      (HahnSeries.single (-1 : ℤ) (liftMat (B := B) (leadMat0 p o))
      + HahnSeries.single 0 (W0 • liftMat (B := B) (matT p.q))
      + HahnSeries.single 1 (liftMat (B := B) (trailMat0 p o))) * F := by
    have := congrArg matrixLaurentEquiv h0
    simpa [F, map_mul, D0_laurent_eq] using this
  have h1' : F * (HahnSeries.single (-1 : ℤ) (liftMat (B := B) (leadMat1 p o))
      + HahnSeries.single 0 (W1 • liftMat (B := B) (matTInv p.q))
      + HahnSeries.single 1 (liftMat (B := B) (trailMat1 p o))) =
      (HahnSeries.single (-1 : ℤ) (liftMat (B := B) (leadMat1 p o))
      + HahnSeries.single 0 (W1 • liftMat (B := B) (matTInv p.q))
      + HahnSeries.single 1 (liftMat (B := B) (trailMat1 p o))) * F := by
    have := congrArg matrixLaurentEquiv h1
    simpa [F, map_mul, D1_laurent_eq] using this
  have hlead0 := coeff_comm_tridiag_lead hClow _ _ _ h0'
  have hlead1 := coeff_comm_tridiag_lead hClow _ _ _ h1'
  have hlift_smul : ∀ (r : K) (M : Matrix (Fin 2) (Fin 2) K),
      liftMat (B := B) (r • M) = r • liftMat (B := B) M := by
    intro r M
    ext i j
    rw [liftMat_apply, Matrix.smul_apply, Matrix.smul_apply, liftMat_apply,
      smul_eq_mul, map_mul, Algebra.smul_def]
  have hE_comm : F.coeff m * liftMat (B := B) (matE K) =
      liftMat (B := B) (matE K) * F.coeff m := by
    cases o with
    | u =>
      simp only [leadMat1] at hlead1
      rw [hlift_smul, Matrix.mul_smul, Matrix.smul_mul] at hlead1
      have hinv := congrArg (p.kp⁻¹ • ·) hlead1
      simpa [smul_smul, inv_mul_cancel₀ p.kp_ne_zero] using hinv
    | uInv =>
      simp only [leadMat0] at hlead0
      rw [hlift_smul, Matrix.mul_smul, Matrix.smul_mul] at hlead0
      have hinv := congrArg (p.kp⁻¹ • ·) hlead0
      simpa [smul_smul, inv_mul_cancel₀ p.kp_ne_zero] using hinv
  have hF_comm : F.coeff m * liftMat (B := B) (matF K) =
      liftMat (B := B) (matF K) * F.coeff m := by
    cases o with
    | u =>
      simp only [leadMat0] at hlead0
      rw [hlift_smul, Matrix.mul_smul, Matrix.smul_mul] at hlead0
      have hinv := congrArg (p.km⁻¹ • ·) hlead0
      simpa [smul_smul, inv_mul_cancel₀ p.km_ne_zero] using hinv
    | uInv =>
      simp only [leadMat1] at hlead1
      rw [hlift_smul, Matrix.mul_smul, Matrix.smul_mul] at hlead1
      have hinv := congrArg (p.km⁻¹ • ·) hlead1
      simpa [smul_smul, inv_mul_cancel₀ p.km_ne_zero] using hinv
  let a : B := F.coeff m 0 0
  have hFm : F.coeff m = a • (1 : Matrix (Fin 2) (Fin 2) B) :=
    comm_matE_matF_eq_scalar hE_comm hF_comm
  have hnext0 := coeff_comm_tridiag_next hClow _ _ _ h0'
  have hnext1 := coeff_comm_tridiag_next hClow _ _ _ h1'
  rw [hFm] at hnext0 hnext1
  have hmul_T0 : (a • (1 : Matrix (Fin 2) (Fin 2) B)) * (W0 • liftMat (B := B) (matT p.q))
      - (W0 • liftMat (B := B) (matT p.q)) * (a • (1 : Matrix (Fin 2) (Fin 2) B))
      = (a * W0 - W0 * a) • liftMat (B := B) (matT p.q) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.one_apply, liftMat_apply]
    fin_cases i <;> fin_cases j <;>
      simp [matT, sub_mul, mul_assoc, Algebra.commutes]
  have hmul_T1 : (a • (1 : Matrix (Fin 2) (Fin 2) B)) * (W1 • liftMat (B := B) (matTInv p.q))
      - (W1 • liftMat (B := B) (matTInv p.q)) * (a • (1 : Matrix (Fin 2) (Fin 2) B))
      = (a * W1 - W1 * a) • liftMat (B := B) (matTInv p.q) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.one_apply, liftMat_apply]
    fin_cases i <;> fin_cases j <;>
      simp [matTInv, sub_mul, mul_assoc, Algebra.commutes]
  rw [hmul_T0] at hnext0
  rw [hmul_T1] at hnext1
  have htr0 := congrArg Matrix.trace hnext0
  have htr1 := congrArg Matrix.trace hnext1
  rw [Matrix.trace_add, trace_comm_liftMat_eq_zero, zero_add, trace_smul_matT, Matrix.trace_zero] at htr0
  rw [Matrix.trace_add, trace_comm_liftMat_eq_zero, zero_add, trace_smul_matTInv, Matrix.trace_zero] at htr1
  have haW0 : a * W0 = W0 * a := by
    have hsub0 : a * W0 - W0 * a = 0 := by
      have := congrArg ((p.q + p.q⁻¹)⁻¹ • ·) htr0
      simpa [smul_smul, inv_mul_cancel₀ p.q_add_inv_ne_zero] using this
    exact sub_eq_zero.mp hsub0
  have haW1 : a * W1 = W1 * a := by
    have hsub1 : a * W1 - W1 * a = 0 := by
      have := congrArg ((p.q + p.q⁻¹)⁻¹ • ·) htr1
      simpa [smul_smul, inv_mul_cancel₀ p.q_add_inv_ne_zero] using this
    exact sub_eq_zero.mp hsub1
  exact ⟨a, hT.mem_center_of_comm_W0_W1 haW0 haW1, hFm⟩

/-- Scalar multiplication by a central Laurent series commutes with any matrix over `LaurentNC B`. -/
lemma central_scalar_mat_comm {B ι : Type*} [Fintype ι] [DecidableEq ι] [Ring B]
    {f : LaurentNC B} (hf : IsCentralSeries f) (M : Matrix ι ι (LaurentNC B)) :
    (f • (1 : Matrix ι ι (LaurentNC B))) * M = M * (f • (1 : Matrix ι ι (LaurentNC B))) := by
  have hf_cent : f ∈ Subring.center (LaurentNC B) := mem_center_iff_isCentralSeries.mpr hf
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact (Subring.mem_center_iff.mp hf_cent (M i j)).symm

/-- **Lemma 2.2 (Unrestricted Laurent Commutant)**: for either spectral orientation
`w = u` or `w = u⁻¹`, the simultaneous commutant of `D_0(w)` and `D_1(w)` inside the full
formal Laurent matrix ring `M_2(B((u⁻¹)))` is `Z(B)((u⁻¹)) I_2`. -/
theorem common_commutant_iff {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) {W0 W1 : B} (hT : TerwilligerAlgebra K B W0 W1)
    (o : Orientation) (C : Matrix (Fin 2) (Fin 2) (LaurentNC B)) :
    (C * D0 p W0 o = D0 p W0 o * C ∧ C * D1 p W1 o = D1 p W1 o * C) ↔
      ∃ f : LaurentNC B, IsCentralSeries f ∧ C = f • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC B)) := by
  constructor
  · rintro ⟨h0, h1⟩
    let F := matrixLaurentEquiv C
    by_cases hF0 : F = 0
    · refine ⟨0, fun _ => Subring.zero_mem _, ?_⟩
      apply (matrixLaurentEquiv (ι := Fin 2) (R := B)).injective
      simpa [F] using hF0
    · let m₀ : ℤ := F.order
      have hcoeff_all : ∀ k : ℕ, ∃ a : B, a ∈ Subring.center B ∧ F.coeff (m₀ + k) = a • 1 := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          let tailSum : LaurentNC (Matrix (Fin 2) (Fin 2) B) :=
            ∑ j ∈ Finset.range k, HahnSeries.single (m₀ + (j : ℤ)) (F.coeff (m₀ + (j : ℤ)))
          let fTail : LaurentNC B :=
            ∑ j ∈ Finset.range k, HahnSeries.single (m₀ + (j : ℤ)) ((F.coeff (m₀ + (j : ℤ))) 0 0)
          have hfTail_cent : IsCentralSeries fTail := by
            intro n
            simp only [fTail, HahnSeries.coeff_sum]
            refine Subring.sum_mem _ fun j hj => ?_
            have hjlt : j < k := Finset.mem_range.mp hj
            rcases ih j hjlt with ⟨aj, haj_cent, haj_eq⟩
            by_cases hnj : n = m₀ + (j : ℤ)
            · subst hnj
              rw [HahnSeries.coeff_single_same, haj_eq]
              simpa using haj_cent
            · rw [HahnSeries.coeff_single_of_ne hnj]
              exact Subring.zero_mem _
          have htail_eq : matrixLaurentEquiv (fTail • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC B))) =
              tailSum := by
            ext n i j
            simp only [matrixLaurentEquiv_coeff, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
              tailSum, fTail, HahnSeries.coeff_sum, Matrix.sum_apply]
            have hmul_ite : ∀ x : LaurentNC B, (x * (if i = j then 1 else 0)).coeff n =
                if i = j then x.coeff n else 0 := by
              intro x; split_ifs <;> simp
            rw [hmul_ite, HahnSeries.coeff_sum]
            by_cases hij : i = j
            · subst hij
              simp only [↓reduceIte]
              refine Finset.sum_congr rfl fun t ht => ?_
              rcases ih t (Finset.mem_range.mp ht) with ⟨at_, _, hat_eq⟩
              by_cases hnt : n = m₀ + (t : ℤ)
              · subst hnt
                rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same, hat_eq]
                simp
              · rw [HahnSeries.coeff_single_of_ne hnt, HahnSeries.coeff_single_of_ne hnt]
                rfl
            · simp only [hij, ↓reduceIte]
              symm
              refine Finset.sum_eq_zero fun t ht => ?_
              rcases ih t (Finset.mem_range.mp ht) with ⟨at_, _, hat_eq⟩
              by_cases hnt : n = m₀ + (t : ℤ)
              · subst hnt
                rw [HahnSeries.coeff_single_same, hat_eq]
                simp [hij]
              · rw [HahnSeries.coeff_single_of_ne hnt]
                rfl
          let C' : Matrix (Fin 2) (Fin 2) (LaurentNC B) :=
            C - fTail • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC B))
          have hC'_comm0 : C' * D0 p W0 o = D0 p W0 o * C' := by
            simp only [C', sub_mul, mul_sub]
            rw [h0, central_scalar_mat_comm hfTail_cent (D0 p W0 o)]
          have hC'_comm1 : C' * D1 p W1 o = D1 p W1 o * C' := by
            simp only [C', sub_mul, mul_sub]
            rw [h1, central_scalar_mat_comm hfTail_cent (D1 p W1 o)]
          have hC'_low : ∀ r < m₀ + (k : ℤ), (matrixLaurentEquiv C').coeff r = 0 := by
            intro r hr
            have hsub : matrixLaurentEquiv C' = F - tailSum := by
              simp only [C', map_sub, htail_eq, F]
            rw [hsub, HahnSeries.coeff_sub]
            by_cases hrm0 : r < m₀
            · have hFr : F.coeff r = 0 := HahnSeries.coeff_eq_zero_of_lt_order hrm0
              have hTr : tailSum.coeff r = 0 := by
                simp only [tailSum, HahnSeries.coeff_sum]
                refine Finset.sum_eq_zero fun j _ => ?_
                rw [HahnSeries.coeff_single_of_ne (by omega)]
              rw [hFr, hTr, sub_zero]
            · have hge : m₀ ≤ r := not_lt.mp hrm0
              let t : ℕ := (r - m₀).toNat
              have hrt : r = m₀ + (t : ℤ) := by omega
              have htlt : t < k := by omega
              have hTr : tailSum.coeff r = F.coeff r := by
                simp only [tailSum, HahnSeries.coeff_sum]
                rw [Finset.sum_eq_single t]
                · rw [hrt, HahnSeries.coeff_single_same]
                · intro j _ hne
                  rw [HahnSeries.coeff_single_of_ne (by omega)]
                · intro hnot
                  exact False.elim (hnot (Finset.mem_range.mpr htlt))
              rw [hTr, sub_self]
          obtain ⟨a, ha_cent, ha_eq⟩ :=
            commutant_leadingCoeff_central p hT o hC'_low hC'_comm0 hC'_comm1
          have hC'_at_k : (matrixLaurentEquiv C').coeff (m₀ + (k : ℤ)) = F.coeff (m₀ + (k : ℤ)) := by
            have hsub : matrixLaurentEquiv C' = F - tailSum := by
              simp only [C', map_sub, htail_eq, F]
            rw [hsub, HahnSeries.coeff_sub]
            have hTk : tailSum.coeff (m₀ + (k : ℤ)) = 0 := by
              simp only [tailSum, HahnSeries.coeff_sum]
              refine Finset.sum_eq_zero fun j hj => ?_
              have hjlt : j < k := Finset.mem_range.mp hj
              rw [HahnSeries.coeff_single_of_ne (by omega)]
            rw [hTk, sub_zero]
          exact ⟨a, ha_cent, hC'_at_k ▸ ha_eq⟩
      refine ⟨C 0 0, ?_, ?_⟩
      · intro r
        by_cases hrm0 : r < m₀
        · have hFr : F.coeff r = 0 := HahnSeries.coeff_eq_zero_of_lt_order hrm0
          have h00 : (C 0 0).coeff r = 0 := by
            have := congrFun (congrFun hFr 0) 0
            exact this
          rw [h00]
          exact Subring.zero_mem _
        · let k : ℕ := (r - m₀).toNat
          have hrk : r = m₀ + (k : ℤ) := by omega
          rcases hcoeff_all k with ⟨a, ha_cent, ha_eq⟩
          have h00 : (C 0 0).coeff r = a := by
            have := congrFun (congrFun ha_eq 0) 0
            simpa [F, hrk] using this
          rw [h00]
          exact ha_cent
      · ext i j r
        change (C i j).coeff r = (C 0 0 * (1 : Matrix (Fin 2) (Fin 2) (LaurentNC B)) i j).coeff r
        by_cases hrm0 : r < m₀
        · have hFr : F.coeff r = 0 := HahnSeries.coeff_eq_zero_of_lt_order hrm0
          have hij_zero : (C i j).coeff r = 0 := congrFun (congrFun hFr i) j
          have h00_zero : (C 0 0).coeff r = 0 := congrFun (congrFun hFr 0) 0
          rw [hij_zero]
          by_cases hij : i = j
          · subst hij; simp [h00_zero]
          · simp [hij]
        · let k : ℕ := (r - m₀).toNat
          have hrk : r = m₀ + (k : ℤ) := by omega
          rcases hcoeff_all k with ⟨a, _, ha_eq⟩
          have h00 : (C 0 0).coeff r = a := by
            have := congrFun (congrFun ha_eq 0) 0
            simpa [F, hrk] using this
          have hij_val : (C i j).coeff r = (a • (1 : Matrix (Fin 2) (Fin 2) B)) i j := by
            have := congrFun (congrFun ha_eq i) j
            simpa [F, hrk] using this
          rw [hij_val]
          by_cases hij : i = j
          · subst hij; simp [h00]
          · simp [hij]
  · rintro ⟨f, hf, rfl⟩
    exact ⟨central_scalar_mat_comm hf (D0 p W0 o), central_scalar_mat_comm hf (D1 p W1 o)⟩

/-! ## 6. Central Scalar Factorization (Proposition 3.1) -/

/-- **Proposition 3.1 (Central Scalar Factorization)**:
Under Terwilliger's structural property, if `K_0(u) ∈ M_2(B[[u⁻¹]])` has constant term
`K_{0,const}` and both `K_0(u)` and `K(u) ∈ M_2(B((u⁻¹)))` satisfy the spin-1/2 twisted
intertwining equations `M D_i(u⁻¹) = D_i(u) M` (`i = 0, 1`), then `K_0(u)` is invertible
in `M_2(B[[u⁻¹]])` and `K(u) = f(u) K_0(u)` for a unique central Laurent series
`f(u) ∈ Z(B)((u⁻¹))`. -/
theorem central_scalar_factorization {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) {W0 W1 : B} (hT : TerwilligerAlgebra K B W0 W1)
    {K0 Kbold : Matrix (Fin 2) (Fin 2) (LaurentNC B)}
    (hK0ps : matIsPowerSeries K0)
    (hK0c : (matrixLaurentEquiv K0).coeff 0 = liftMat (B := B) (K0Const p))
    (hK0_int0 : K0 * D0 p W0 .uInv = D0 p W0 .u * K0)
    (hK0_int1 : K0 * D1 p W1 .uInv = D1 p W1 .u * K0)
    (hK_int0 : Kbold * D0 p W0 .uInv = D0 p W0 .u * Kbold)
    (hK_int1 : Kbold * D1 p W1 .uInv = D1 p W1 .u * Kbold) :
    (∃! K0inv : Matrix (Fin 2) (Fin 2) (LaurentNC B),
      matIsPowerSeries K0inv ∧ K0 * K0inv = 1 ∧ K0inv * K0 = 1) ∧
    (∃! f : LaurentNC (Subalgebra.center K B), Kbold = (centerAlgLaurentHom f) • K0) := by
  have hinv := K0_exists_powerSeries_inv p hK0ps hK0c
  refine ⟨hinv, ?_⟩
  obtain ⟨K0inv, ⟨_, hK0_mul, hK0inv_mul⟩, _⟩ := hinv
  let C : Matrix (Fin 2) (Fin 2) (LaurentNC B) := K0inv * Kbold
  have hK0inv_int0 : K0inv * D0 p W0 .u = D0 p W0 .uInv * K0inv := by
    calc K0inv * D0 p W0 .u
        = K0inv * D0 p W0 .u * (K0 * K0inv) := by rw [hK0_mul, mul_one]
      _ = K0inv * (D0 p W0 .u * K0) * K0inv := by simp only [mul_assoc]
      _ = K0inv * (K0 * D0 p W0 .uInv) * K0inv := by rw [← hK0_int0]
      _ = (K0inv * K0) * D0 p W0 .uInv * K0inv := by simp only [mul_assoc]
      _ = D0 p W0 .uInv * K0inv := by rw [hK0inv_mul, one_mul]
  have hK0inv_int1 : K0inv * D1 p W1 .u = D1 p W1 .uInv * K0inv := by
    calc K0inv * D1 p W1 .u
        = K0inv * D1 p W1 .u * (K0 * K0inv) := by rw [hK0_mul, mul_one]
      _ = K0inv * (D1 p W1 .u * K0) * K0inv := by simp only [mul_assoc]
      _ = K0inv * (K0 * D1 p W1 .uInv) * K0inv := by rw [← hK0_int1]
      _ = (K0inv * K0) * D1 p W1 .uInv * K0inv := by simp only [mul_assoc]
      _ = D1 p W1 .uInv * K0inv := by rw [hK0inv_mul, one_mul]
  have hC0 : C * D0 p W0 .uInv = D0 p W0 .uInv * C := by
    calc C * D0 p W0 .uInv = K0inv * (Kbold * D0 p W0 .uInv) := mul_assoc _ _ _
      _ = K0inv * (D0 p W0 .u * Kbold) := by rw [hK_int0]
      _ = (K0inv * D0 p W0 .u) * Kbold := (mul_assoc _ _ _).symm
      _ = (D0 p W0 .uInv * K0inv) * Kbold := by rw [hK0inv_int0]
      _ = D0 p W0 .uInv * C := mul_assoc _ _ _
  have hC1 : C * D1 p W1 .uInv = D1 p W1 .uInv * C := by
    calc C * D1 p W1 .uInv = K0inv * (Kbold * D1 p W1 .uInv) := mul_assoc _ _ _
      _ = K0inv * (D1 p W1 .u * Kbold) := by rw [hK_int1]
      _ = (K0inv * D1 p W1 .u) * Kbold := (mul_assoc _ _ _).symm
      _ = (D1 p W1 .uInv * K0inv) * Kbold := by rw [hK0inv_int1]
      _ = D1 p W1 .uInv * C := mul_assoc _ _ _
  obtain ⟨f, hf_cent, hC_eq⟩ := (common_commutant_iff p hT .uInv C).mp ⟨hC0, hC1⟩
  let fZ : LaurentNC (Subalgebra.center K B) := liftToCenterAlg K f hf_cent
  have hsmul_mul : ∀ (s : LaurentNC B) (M : Matrix (Fin 2) (Fin 2) (LaurentNC B)),
      (s • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC B))) * M = s • M := by
    intro s M
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  have hKbold_eq : Kbold = (centerAlgLaurentHom fZ) • K0 := by
    have hmul : K0 * C = Kbold := by
      calc K0 * C = (K0 * K0inv) * Kbold := (mul_assoc _ _ _).symm
        _ = Kbold := by rw [hK0_mul, one_mul]
    rw [← hmul, hC_eq, centerAlgLaurentHom_liftToCenterAlg]
    rw [← central_scalar_mat_comm hf_cent K0, hsmul_mul]
  refine ⟨fZ, hKbold_eq, ?_⟩
  intro gZ hgZ
  have hg_smul : ((centerAlgLaurentHom gZ) • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC B))) * K0 = Kbold := by
    rw [hsmul_mul, ← hgZ]
  have hf_smul : ((centerAlgLaurentHom fZ) • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC B))) * K0 = Kbold := by
    rw [hsmul_mul, ← hKbold_eq]
  have hmat_eq : (centerAlgLaurentHom gZ) • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC B)) =
      (centerAlgLaurentHom fZ) • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC B)) := by
    calc (centerAlgLaurentHom gZ) • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC B))
        = ((centerAlgLaurentHom gZ) • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC B))) * (K0 * K0inv) := by
          rw [hK0_mul, mul_one]
      _ = (((centerAlgLaurentHom gZ) • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC B))) * K0) * K0inv :=
          (mul_assoc _ _ _).symm
      _ = (((centerAlgLaurentHom fZ) • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC B))) * K0) * K0inv := by
          rw [hg_smul, hf_smul]
      _ = ((centerAlgLaurentHom fZ) • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC B))) * (K0 * K0inv) :=
          mul_assoc _ _ _
      _ = (centerAlgLaurentHom fZ) • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC B)) := by
          rw [hK0_mul, mul_one]
  have h00 := congrFun (congrFun hmat_eq 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  exact centerAlgLaurentHom_injective h00

end BaseilhacQOnsager
