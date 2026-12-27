module

public import LetellierNam.Specht
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Unconditional Positivity Criterion (`RESULT-1.md`, Part 1, lines 17–55)

This module completes the unconditional proof of the root-multiplicity positivity criterion
for ALL partitions `μ, τ ⊢ n` with `μ₁ ≤ ⌈n/2⌉`:

1. `perm_isConj_inv` and `W_isConj_inv`: every element of `W = S_r × S_s` is conjugate to
   its inverse, so every complex `W`-character is real-valued.
2. `tensor_square_inv_nontrivial`: for any finite group `G` with `∀ g, IsConj g g⁻¹` and any
   nontrivial finite-dimensional complex representation `V`, `(V ⊗[ℂ] V)^G` is nontrivial
   (proved unconditionally via the `G`-averaged Hermitian Gram matrix and Reynolds operator).
3. `M_tau_inv_nontrivial`: for EVERY `τ ⊢ n`, taking `r = τ.evenPairCount` and
   `s = τ.oddColCount` (`2r + s = n`), the `W`-invariant multiplicity space
   `M_τ(r, s)^W ≅ Hom_{B ⋊ W}(ε̃, S^τ)` is nontrivial (proved unconditionally via an
   explicit `(B ⋊ W)`-equivariant map into the integral domain
   `MvPolynomial (Fin n) (MvPolynomial (PairIdx n) ℂ)` and `vEven_ne_zero`).
4. `root_criterion_holds`: combining `M_mu_nontrivial`, `tensor_square_inv_nontrivial`,
   and `M_tau_inv_nontrivial`, `(M_μ(r, s) ⊗ M_μ(r, s) ⊗ M_τ(r, s))^W` is nontrivial for
   ALL `μ, τ ⊢ n` with `μ₁ ≤ ⌈n/2⌉`.
-/

@[expose] public section

namespace LetellierNam

open scoped BigOperators Classical TensorProduct Matrix

/-! ### Part 1B (Unconditional): Real-Valued Characters & `(V ⊗ V)^W ≠ 0` -/

/-- Every permutation in `S_n` is conjugate to its inverse. -/
theorem perm_isConj_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsConj σ σ⁻¹ :=
  Equiv.Perm.isConj_iff_cycleType_eq.mpr σ.cycleType_inv.symm

/-- Every element of `W = S_r × S_s` is conjugate to its inverse (`RESULT-1.md`, line 38). -/
theorem W_isConj_inv {r s : ℕ} (w : GroupW r s) : IsConj w w⁻¹ := by
  obtain ⟨u₁, hu₁⟩ := isConj_iff.mp (perm_isConj_inv w.1)
  obtain ⟨u₂, hu₂⟩ := isConj_iff.mp (perm_isConj_inv w.2)
  exact isConj_iff.mpr ⟨(u₁, u₂), Prod.ext hu₁ hu₂⟩

/-- Tensor product of two complex representations of a group `G`. -/
noncomputable def tensorRep {G V₁ V₂ : Type*} [Group G]
    [AddCommMonoid V₁] [Module ℂ V₁] [AddCommMonoid V₂] [Module ℂ V₂]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) :
    Representation ℂ G (V₁ ⊗[ℂ] V₂) where
  toFun g := TensorProduct.map (ρ₁ g) (ρ₂ g)
  map_one' := by simp [TensorProduct.map_one]
  map_mul' g₁ g₂ := by
    ext v₁ v₂
    simp [map_mul]

/-- `G`-invariant subspace `U^G` of a complex representation `ρ : G → End(U)`. -/
noncomputable def RepInvariants {G U : Type*} [Group G] [AddCommMonoid U] [Module ℂ U]
    (ρ : Representation ℂ G U) : Submodule ℂ U where
  carrier := {u | ∀ g : G, ρ g u = u}
  add_mem' {u v} hu hv g := by rw [map_add, hu g, hv g]
  zero_mem' g := by simp
  smul_mem' c {u} hu g := by rw [map_smul, hu g]

/-- Tensor product of two nonzero complex vectors is nonzero. -/
theorem tmul_ne_zero_of_ne_zero {U V : Type*}
    [AddCommMonoid U] [Module ℂ U] [AddCommMonoid V] [Module ℂ V]
    {u : U} {v : V} (hu : u ≠ 0) (hv : v ≠ 0) : u ⊗ₜ[ℂ] v ≠ 0 := by
  let : AddCommGroup U := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  let bU := Module.Basis.ofVectorSpace ℂ U
  let bV := Module.Basis.ofVectorSpace ℂ V
  have hru : bU.repr u ≠ 0 := fun h => hu (bU.repr.injective (by simp [h]))
  have hrv : bV.repr v ≠ 0 := fun h => hv (bV.repr.injective (by simp [h]))
  have hexU : ∃ i, bU.repr u i ≠ 0 := by
    by_contra hall; push Not at hall; exact hru (Finsupp.ext hall)
  have hexV : ∃ j, bV.repr v j ≠ 0 := by
    by_contra hall; push Not at hall; exact hrv (Finsupp.ext hall)
  rcases hexU with ⟨i, hi⟩
  rcases hexV with ⟨j, hj⟩
  intro h0
  have hrep := congrArg (fun z => (bU.tensorProduct bV).repr z (i, j)) h0
  rw [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at hrep
  exact mul_ne_zero hj hi hrep

private lemma dotProduct_star_conjTranspose_mul {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    dotProduct (star v) ((Mᴴ * M).mulVec v) =
      dotProduct (star (M.mulVec v)) (M.mulVec v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  congr 1
  ext j
  simp only [Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Matrix.mulVec,
    Pi.star_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

private lemma re_dotProduct_star_self_nonneg {d : ℕ} (w : Fin d → ℂ) :
    0 ≤ (dotProduct (star w) w).re := by
  simp only [dotProduct, Pi.star_apply]
  rw [show (∑ i : Fin d, star (w i) * w i).re = ∑ i : Fin d, (star (w i) * w i).re from
    map_sum Complex.reAddGroupHom _ _]
  refine Finset.sum_nonneg fun i _ => ?_
  change 0 ≤ ((starRingEnd ℂ (w i)) * w i).re
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  nlinarith

private lemma eq_zero_of_re_dotProduct_star_self_eq_zero {d : ℕ} {w : Fin d → ℂ}
    (hw : (dotProduct (star w) w).re = 0) : w = 0 := by
  simp only [dotProduct, Pi.star_apply] at hw
  rw [show (∑ i : Fin d, star (w i) * w i).re = ∑ i : Fin d, (star (w i) * w i).re from
    map_sum Complex.reAddGroupHom _ _] at hw
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ (star (w i) * w i).re := by
    intro i _
    change 0 ≤ ((starRingEnd ℂ (w i)) * w i).re
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
    nlinarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hw
  ext i
  have hi := hall i (Finset.mem_univ i)
  change ((starRingEnd ℂ (w i)) * w i).re = 0 at hi
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add] at hi
  have hre : (w i).re = 0 := by nlinarith
  have him : (w i).im = 0 := by nlinarith
  exact Complex.ext hre him

/-- Unconditional real-character tensor-square criterion (`RESULT-1.md`, lines 37–39):
for any finite group `G` in which every element is conjugate to its inverse and any
nontrivial finite-dimensional complex `G`-representation `V`, the `G`-invariant subspace
`(V ⊗[ℂ] V)^G` is nontrivial. -/
theorem tensor_square_inv_nontrivial {G V : Type*} [Group G] [Fintype G]
    [AddCommMonoid V] [Module ℂ V] [Module.Finite ℂ V] [Nontrivial V]
    (hconj : ∀ g : G, IsConj g g⁻¹)
    (ρ : Representation ℂ G V) :
    Nontrivial (RepInvariants (tensorRep ρ ρ)) := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  let d := Module.finrank ℂ V
  have hd_pos : 0 < d := Module.finrank_pos
  let e : Module.Basis (Fin d) ℂ V := Module.finBasis ℂ V
  let M : G →* Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun g => LinearMap.toMatrix e e (ρ g)
      map_one' := by simp [map_one]
      map_mul' := fun g₁ g₂ => by simp [map_mul, LinearMap.toMatrix_mul] }
  let A : Matrix (Fin d) (Fin d) ℂ := ∑ g : G, (M g)ᴴ * M g
  have hA_inv : ∀ h : G, (M h)ᴴ * A * M h = A := by
    intro h
    dsimp only [A]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
    change (M h)ᴴ * ((M g)ᴴ * M g) * M h = (M (g * h))ᴴ * M (g * h)
    rw [map_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hA_inj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv0 : A.mulVec v = 0 := hv
    have hdot0 : dotProduct (star v) (A.mulVec v) = 0 := by rw [hv0, dotProduct_zero]
    have hexpand : dotProduct (star v) (A.mulVec v) =
        ∑ g : G, dotProduct (star ((M g).mulVec v)) ((M g).mulVec v) := by
      dsimp only [A]
      rw [Matrix.sum_mulVec, dotProduct_sum]
      exact Finset.sum_congr rfl fun g _ => dotProduct_star_conjTranspose_mul (M g) v
    have hre0 : ∑ g : G, (dotProduct (star ((M g).mulVec v)) ((M g).mulVec v)).re = 0 := by
      rw [show (∑ g : G, (dotProduct (star ((M g).mulVec v)) ((M g).mulVec v)).re) =
          (∑ g : G, dotProduct (star ((M g).mulVec v)) ((M g).mulVec v)).re from
        (map_sum Complex.reAddGroupHom _ _).symm, ← hexpand, hdot0, Complex.zero_re]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun g _ =>
      re_dotProduct_star_self_nonneg ((M g).mulVec v))).mp hre0
    have h1 := hall 1 (Finset.mem_univ 1)
    have hM1 : (M 1).mulVec v = 0 := eq_zero_of_re_dotProduct_star_self_eq_zero h1
    rw [map_one, Matrix.one_mulVec] at hM1
    exact hM1
  have hA_surj : Function.Surjective A.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hA_inj
  let eA : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) := LinearEquiv.ofBijective A.mulVecLin ⟨hA_inj, hA_surj⟩
  let B : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix' eA.symm.toLinearMap
  have hAB : A * B = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v; funext i
    change (A * B).mulVec v i = (1 : Matrix (Fin d) (Fin d) ℂ).mulVec v i
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have hB : B.mulVec v = eA.symm v := by
      change (Matrix.toLin' (LinearMap.toMatrix' eA.symm.toLinearMap)) v = eA.symm v
      rw [Matrix.toLin'_toMatrix']
      rfl
    rw [hB]
    exact congrFun (eA.apply_symm_apply v) i
  have hBA : B * A = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v; funext i
    change (B * A).mulVec v i = (1 : Matrix (Fin d) (Fin d) ℂ).mulVec v i
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have hB : B.mulVec (A.mulVec v) = eA.symm (eA v) := by
      change (Matrix.toLin' (LinearMap.toMatrix' eA.symm.toLinearMap)) (A.mulVec v) = eA.symm (eA v)
      rw [Matrix.toLin'_toMatrix']
      rfl
    rw [hB, eA.symm_apply_apply]
  have htr_real : ∀ h : G, (Matrix.trace (M h)).im = 0 := by
    intro h
    have h1 : (M h)ᴴ * A = A * M h⁻¹ := by
      calc (M h)ᴴ * A
          = ((M h)ᴴ * A * M h) * M h⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one,
                Matrix.mul_one]
        _ = A * M h⁻¹ := by rw [hA_inv h]
    have h2 : M h⁻¹ = B * (M h)ᴴ * A := by
      calc M h⁻¹
          = (B * A) * M h⁻¹ := by rw [hBA, Matrix.one_mul]
        _ = B * (A * M h⁻¹) := by rw [Matrix.mul_assoc]
        _ = B * ((M h)ᴴ * A) := by rw [← h1]
        _ = B * (M h)ᴴ * A := by rw [Matrix.mul_assoc]
    have htr_star : Matrix.trace (M h⁻¹) = star (Matrix.trace (M h)) := by
      rw [h2, Matrix.trace_mul_comm (B * (M h)ᴴ) A, ← Matrix.mul_assoc, hAB, Matrix.one_mul]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.conjTranspose_apply, star_sum]
    obtain ⟨u, hu⟩ := isConj_iff.mp (hconj h)
    have htr_conj : Matrix.trace (M h⁻¹) = Matrix.trace (M h) := by
      rw [← hu, map_mul, map_mul, Matrix.trace_mul_comm (M u * M h) (M u⁻¹),
        ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
    have hstar : star (Matrix.trace (M h)) = Matrix.trace (M h) :=
      htr_star.symm.trans htr_conj
    have him := congrArg Complex.im hstar
    change - (Matrix.trace (M h)).im = (Matrix.trace (M h)).im at him
    linarith
  -- Reynolds projection `P = ∑ g, ρ(g) ⊗ ρ(g)` onto `(V ⊗ V)^G`
  let P : (V ⊗[ℂ] V) →ₗ[ℂ] (V ⊗[ℂ] V) := ∑ g : G, tensorRep ρ ρ g
  have hP_inv : ∀ v : V ⊗[ℂ] V, P v ∈ RepInvariants (tensorRep ρ ρ) := by
    intro v h
    change tensorRep ρ ρ h ((∑ g : G, tensorRep ρ ρ g) v) = (∑ g : G, tensorRep ρ ρ g) v
    rw [LinearMap.sum_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    change (tensorRep ρ ρ h * tensorRep ρ ρ g) v = tensorRep ρ ρ (h * g) v
    rw [← map_mul]
  -- Compute trace of `P` in the tensor basis `e ⊗ e`
  let e2 : Module.Basis (Fin d × Fin d) ℂ (V ⊗[ℂ] V) := e.tensorProduct e
  have htrace_P : ∑ p : Fin d × Fin d, e2.repr (P (e2 p)) p =
      ∑ g : G, (Matrix.trace (M g)) ^ 2 := by
    have hterm : ∀ p : Fin d × Fin d,
        e2.repr (P (e2 p)) p = ∑ g : G, M g p.1 p.1 * M g p.2 p.2 := by
      rintro ⟨i, j⟩
      change e2.repr ((∑ g : G, tensorRep ρ ρ g) (e2 (i, j))) (i, j) = _
      rw [LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp only [e2, tensorRep, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
        Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
      simp [M, LinearMap.toMatrix_apply]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [sq]
    rfl
  have htrace_re_pos : 0 < (∑ g : G, (Matrix.trace (M g)) ^ 2).re := by
    rw [show (∑ g : G, (Matrix.trace (M g)) ^ 2).re =
        ∑ g : G, ((Matrix.trace (M g)) ^ 2).re from map_sum Complex.reAddGroupHom _ _]
    have hterm_nonneg : ∀ g : G, 0 ≤ ((Matrix.trace (M g)) ^ 2).re := by
      intro g
      rw [sq, Complex.mul_re, htr_real g]
      nlinarith
    have h1 : ((Matrix.trace (M 1)) ^ 2).re = (d : ℝ) ^ 2 := by
      rw [map_one, Matrix.trace_one, Fintype.card_fin]
      simp [sq]
    have hd_real : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    calc (0 : ℝ) < (d : ℝ) ^ 2 := hd_real
      _ = ((Matrix.trace (M 1)) ^ 2).re := h1.symm
      _ ≤ ∑ g : G, ((Matrix.trace (M g)) ^ 2).re :=
          Finset.single_le_sum (fun g _ => hterm_nonneg g) (Finset.mem_univ 1)
  have hex : ∃ p : Fin d × Fin d, P (e2 p) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ p : Fin d × Fin d, e2.repr (P (e2 p)) p = 0 := by
      simp [hall]
    rw [htrace_P] at h0
    rw [h0, Complex.zero_re] at htrace_re_pos
    exact lt_irrefl 0 htrace_re_pos
  rcases hex with ⟨p, hp⟩
  exact ⟨⟨⟨P (e2 p), hP_inv (e2 p)⟩, 0, fun h => hp (congrArg Subtype.val h)⟩⟩

/-- Every multiplicity space `M_η(r, s)` is finite-dimensional over `ℂ`. -/
noncomputable instance instFiniteDimensionalAlgSn (n : ℕ) : FiniteDimensional ℂ (AlgSn n) := by
  let e1 : AlgSn n ≃ₗ[ℂ] (Equiv.Perm (Fin n) →₀ ℂ) := MonoidAlgebra.coeffLinearEquiv ℂ
  let e2 : (Equiv.Perm (Fin n) →₀ ℂ) ≃ₗ[ℂ] (Equiv.Perm (Fin n) → ℂ) :=
    Finsupp.linearEquivFunOnFinite ℂ ℂ (Equiv.Perm (Fin n))
  exact (e1.trans e2).symm.finiteDimensional

noncomputable instance instFiniteDimensionalSpecht {n : ℕ} (η : Part n) :
    FiniteDimensional ℂ (SpechtModule η) :=
  Submodule.finiteDimensional_of_le (le_top : SpechtModule η ≤ ⊤)

noncomputable instance instFiniteDimensionalMSpace {n : ℕ} (η : Part n) (r s : ℕ)
    (hrs : 2 * r + s = n) : FiniteDimensional ℂ (M_space η r s hrs) :=
  Submodule.finiteDimensional_of_le (le_top : M_space η r s hrs ≤ ⊤)

/-! ### Part 1C (Unconditional): `M_τ(r, s)^W ≠ 0` via Column Parity & `vEven_ne_zero` -/

/-- Complex version of the antisymmetric generator `e_a ∧ e_b` in `Sym(⋀^2 E_ℂ)`. -/
noncomputable abbrev SymWedge2C (d : ℕ) := MvPolynomial (PairIdx d) ℂ

/-- Commutative integral-domain target `ℂ[X_{a,b} : a < b][Y_0, …, Y_{n-1}]` used to witness
nonvanishing of `M_τ(r, s)^W`. -/
noncomputable abbrev PolyTarget (n : ℕ) := MvPolynomial (Fin n) (SymWedge2C n)

noncomputable def ratToComplex : ℚ →+* ℂ := Rat.castHom ℂ

noncomputable def wedgeVarC {d : ℕ} (a b : Fin d) : SymWedge2C d :=
  MvPolynomial.map ratToComplex (wedgeVar a b)

lemma wedgeVarC_swap {d : ℕ} (a b : Fin d) : wedgeVarC b a = - wedgeVarC a b := by
  unfold wedgeVarC
  rw [wedgeVar_swap, map_neg]

private lemma smul_C_poly {n : ℕ} (c : ℂ) (a : SymWedge2C n) :
    c • (MvPolynomial.C a : PolyTarget n) = MvPolynomial.C (c • a) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  change MvPolynomial.C (MvPolynomial.C c) * MvPolynomial.C a =
    MvPolynomial.C (MvPolynomial.C c * a)
  rw [MvPolynomial.C_mul]

private lemma prod_smul_alg {ι R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (s : Finset ι) (c : ι → R) (f : ι → A) :
    ∏ i ∈ s, (c i • f i) = (∏ i ∈ s, c i) • ∏ i ∈ s, f i := by
  simp_rw [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]

private lemma prod_units_int_cast {ι : Type*} (s : Finset ι) (f : ι → ℤˣ) :
    (∏ i ∈ s, ((f i : ℤ) : ℂ)) = (((∏ i ∈ s, f i : ℤˣ) : ℤ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, Int.cast_mul, ih]

private lemma oddColPoly_ne_zero {n k : ℕ} (hk : 2 * k + 1 ≤ n) :
    (∑ π : Equiv.Perm (Fin (2 * k + 1)),
      ((Equiv.Perm.sign π : ℤ) : ℂ) •
        ((∏ t : Fin k,
            MvPolynomial.C (wedgeVarC (d := n)
              ⟨(π ⟨2 * t.1, by omega⟩).1, by omega⟩
              ⟨(π ⟨2 * t.1 + 1, by omega⟩).1, by omega⟩)) *
         MvPolynomial.X ⟨(π ⟨2 * k, by omega⟩).1, by omega⟩) : PolyTarget n) ≠ 0 := by
  let lastFin : Fin (2 * k + 1) := ⟨2 * k, by omega⟩
  let lastN : Fin n := ⟨2 * k, by omega⟩
  let mon : Fin n →₀ ℕ := Finsupp.single lastN 1
  have hcoeff :
      (∑ π : Equiv.Perm (Fin (2 * k + 1)),
          ((Equiv.Perm.sign π : ℤ) : ℂ) •
            ((∏ t : Fin k,
                MvPolynomial.C (wedgeVarC (d := n)
                  ⟨(π ⟨2 * t.1, by omega⟩).1, by omega⟩
                  ⟨(π ⟨2 * t.1 + 1, by omega⟩).1, by omega⟩)) *
             MvPolynomial.X ⟨(π lastFin).1, by omega⟩) : PolyTarget n).coeff mon =
      MvPolynomial.map ratToComplex (vEven n k (by omega)) := by
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ π : Equiv.Perm (Fin (2 * k + 1)),
        (((Equiv.Perm.sign π : ℤ) : ℂ) •
            ((∏ t : Fin k,
                MvPolynomial.C (wedgeVarC (d := n)
                  ⟨(π ⟨2 * t.1, by omega⟩).1, by omega⟩
                  ⟨(π ⟨2 * t.1 + 1, by omega⟩).1, by omega⟩)) *
             MvPolynomial.X ⟨(π lastFin).1, by omega⟩) : PolyTarget n).coeff mon =
        if π lastFin = lastFin then
          ((Equiv.Perm.sign π : ℤ) : ℂ) •
            ∏ t : Fin k, wedgeVarC (d := n)
              ⟨(π ⟨2 * t.1, by omega⟩).1, by omega⟩
              ⟨(π ⟨2 * t.1 + 1, by omega⟩).1, by omega⟩
        else 0 := by
      intro π
      have hCprod : (∏ t : Fin k,
          MvPolynomial.C (wedgeVarC (d := n)
            ⟨(π ⟨2 * t.1, by omega⟩).1, by omega⟩
            ⟨(π ⟨2 * t.1 + 1, by omega⟩).1, by omega⟩) : PolyTarget n) =
          MvPolynomial.C (∏ t : Fin k, wedgeVarC (d := n)
            ⟨(π ⟨2 * t.1, by omega⟩).1, by omega⟩
            ⟨(π ⟨2 * t.1 + 1, by omega⟩).1, by omega⟩) :=
        (map_prod MvPolynomial.C _ _).symm
      rw [hCprod, ← smul_mul_assoc, smul_C_poly, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      have hiff : Finsupp.single (⟨(π lastFin).1, by omega⟩ : Fin n) 1 = mon ↔
          π lastFin = lastFin := by
        constructor
        · intro h
          have h1 := (Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp h
          exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h1)
        · intro h
          dsimp only [mon, lastN]
          congr 1; exact Fin.ext (congrArg (Fin.val : Fin (2 * k + 1) → ℕ) h)
      by_cases hfix : π lastFin = lastFin
      · rw [ite_eq_left (hiff.mpr hfix), ite_eq_left hfix, mul_one]
      · rw [ite_eq_right (fun h => hfix (hiff.mp h)), ite_eq_right hfix, mul_zero]
    simp_rw [hterm, ← Finset.sum_filter]
    let subEquiv : Fin (2 * k) ≃ {i : Fin (2 * k + 1) // i ≠ lastFin} :=
      { toFun := fun i => ⟨⟨i.1, by omega⟩, fun h => by
          have := congrArg Fin.val h; dsimp [lastFin] at this; omega⟩
        invFun := fun i => ⟨i.1.1, by
          have hlt := i.1.2
          have hne : i.1.1 ≠ 2 * k := fun h => i.2 (Fin.ext h)
          omega⟩
        left_inv := fun _ => by ext; rfl
        right_inv := fun _ => by ext; rfl }
    let liftPerm : Equiv.Perm (Fin (2 * k)) → Equiv.Perm (Fin (2 * k + 1)) :=
      fun σ => Equiv.Perm.ofSubtype (subEquiv.permCongr σ)
    have hlift_fix : ∀ σ : Equiv.Perm (Fin (2 * k)), liftPerm σ lastFin = lastFin := fun σ =>
      Equiv.Perm.ofSubtype_apply_of_not_mem (subEquiv.permCongr σ) (by simp)
    have hlift_cast : ∀ (σ : Equiv.Perm (Fin (2 * k))) (i : Fin (2 * k)),
        (liftPerm σ ⟨i.1, by omega⟩).1 = (σ i).1 := by
      intro σ i
      have hmem : (⟨i.1, by omega⟩ : Fin (2 * k + 1)) ≠ lastFin := fun h => by
        have := congrArg Fin.val h; dsimp [lastFin] at this; omega
      change (Equiv.Perm.ofSubtype (subEquiv.permCongr σ) ⟨i.1, by omega⟩).1 = (σ i).1
      rw [Equiv.Perm.ofSubtype_apply_of_mem (subEquiv.permCongr σ) hmem]
      rfl
    have hlift_sign : ∀ σ : Equiv.Perm (Fin (2 * k)),
        Equiv.Perm.sign (liftPerm σ) = Equiv.Perm.sign σ := fun σ => by
      dsimp only [liftPerm]
      rw [Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]
    have hbij : Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) => π lastFin = lastFin) =
        Finset.univ.image liftPerm := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hfix
        let τ : Equiv.Perm {i : Fin (2 * k + 1) // i ≠ lastFin} :=
          { toFun := fun i => ⟨π i.1, fun h => i.2 (π.injective (h.trans hfix.symm))⟩
            invFun := fun i => ⟨π⁻¹ i.1, fun h => i.2 (by
              have := congrArg π h; simpa [hfix] using this)⟩
            left_inv := fun i => by ext; simp
            right_inv := fun i => by ext; simp }
        refine ⟨subEquiv.symm.permCongr τ, ?_⟩
        ext x
        by_cases hx : x = lastFin
        · subst hx; rw [hlift_fix, hfix]
        · dsimp only [liftPerm]
          rw [Equiv.Perm.ofSubtype_apply_of_mem (subEquiv.permCongr (subEquiv.symm.permCongr τ)) hx]
          simp [Equiv.permCongr_apply, τ]
      · rintro ⟨σ, rfl⟩; exact hlift_fix σ
    have hlift_inj : Function.Injective liftPerm := by
      intro σ₁ σ₂ heq
      ext i
      have h1 := hlift_cast σ₁ i
      have h2 := hlift_cast σ₂ i
      rw [heq] at h1
      exact h1.symm.trans h2
    rw [hbij, Finset.sum_image (fun _ _ _ _ h => hlift_inj h)]
    unfold vEven
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hlift_sign σ]
    have hsmul : MvPolynomial.map ratToComplex
        (((Equiv.Perm.sign σ : ℤ) : ℚ) •
          ∏ m : Fin k, wedgeVar (d := n)
            ⟨(σ ⟨2 * m.1, by omega⟩).1, by omega⟩
            ⟨(σ ⟨2 * m.1 + 1, by omega⟩).1, by omega⟩) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) •
          ∏ m : Fin k, wedgeVarC (d := n)
            ⟨(σ ⟨2 * m.1, by omega⟩).1, by omega⟩
            ⟨(σ ⟨2 * m.1 + 1, by omega⟩).1, by omega⟩ := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_prod]
      congr 1
      simp only [MvPolynomial.algebraMap_eq, ratToComplex, map_intCast]
    rw [hsmul]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    congr 1
    · exact Fin.ext (hlift_cast σ ⟨2 * t.1, by omega⟩)
    · exact Fin.ext (hlift_cast σ ⟨2 * t.1 + 1, by omega⟩)
  intro hzero
  have hc0 := congrArg (fun p : PolyTarget n => p.coeff mon) hzero
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
  rw [hcoeff] at hc0
  have hinj : Function.Injective (MvPolynomial.map ratToComplex : SymWedge2 n → SymWedge2C n) :=
    MvPolynomial.map_injective ratToComplex ratToComplex.injective
  have hv0 : vEven n k (by omega) = 0 := hinj (by rw [hc0, map_zero])
  exact vEven_ne_zero n k (by omega) hv0

private lemma evenColPoly_ne_zero {n k : ℕ} (hk : 2 * k ≤ n) :
    (∑ π : Equiv.Perm (Fin (2 * k)),
      ((Equiv.Perm.sign π : ℤ) : ℂ) •
        (∏ t : Fin k,
          MvPolynomial.C (wedgeVarC (d := n)
            ⟨(π ⟨2 * t.1, by omega⟩).1, by omega⟩
            ⟨(π ⟨2 * t.1 + 1, by omega⟩).1, by omega⟩)) : PolyTarget n) ≠ 0 := by
  have heq :
      (∑ π : Equiv.Perm (Fin (2 * k)),
        ((Equiv.Perm.sign π : ℤ) : ℂ) •
          (∏ t : Fin k,
            MvPolynomial.C (wedgeVarC (d := n)
              ⟨(π ⟨2 * t.1, by omega⟩).1, by omega⟩
              ⟨(π ⟨2 * t.1 + 1, by omega⟩).1, by omega⟩)) : PolyTarget n) =
      MvPolynomial.C (MvPolynomial.map ratToComplex (vEven n k hk)) := by
    unfold vEven
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← map_prod MvPolynomial.C, smul_C_poly]
    congr 1
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_prod]
    congr 1
    simp only [MvPolynomial.algebraMap_eq, ratToComplex, map_intCast]
  rw [heq]
  intro h0
  have h1 : MvPolynomial.map ratToComplex (vEven n k hk) = 0 :=
    MvPolynomial.C_injective _ _ (by rw [h0, map_zero])
  have hinj : Function.Injective (MvPolynomial.map ratToComplex : SymWedge2 n → SymWedge2C n) :=
    MvPolynomial.map_injective ratToComplex ratToComplex.injective
  exact vEven_ne_zero n k hk (hinj (by rw [h1, map_zero]))

/-- Column-by-column parameterization of the column stabilizer `C_τ ≃* ∏_{j < n} S_{τ'_j}`. -/
private abbrev ColPerm {n : ℕ} (τ : Part n) := ∀ j : Fin n, Equiv.Perm (Fin (τ.colLen j.1))

private def colStabEquiv {n : ℕ} (τ : Part n) : ColPerm τ ≃* colStab τ where
  toFun f :=
    ⟨{ toFun := fun c =>
        let hj : c.1.2 < n := by
          have := (Part.mem_cells_lt_card c.2).2; rw [τ.card_eq] at this; exact this
        let hi : c.1.1 < τ.colLen c.1.2 := τ.mem_iff_lt_colLen.mp c.2
        ⟨((f ⟨c.1.2, hj⟩ ⟨c.1.1, hi⟩).1, c.1.2), τ.mem_iff_lt_colLen.mpr (f ⟨c.1.2, hj⟩ ⟨c.1.1, hi⟩).2⟩
       invFun := fun c =>
        let hj : c.1.2 < n := by
          have := (Part.mem_cells_lt_card c.2).2; rw [τ.card_eq] at this; exact this
        let hi : c.1.1 < τ.colLen c.1.2 := τ.mem_iff_lt_colLen.mp c.2
        ⟨(((f ⟨c.1.2, hj⟩)⁻¹ ⟨c.1.1, hi⟩).1, c.1.2),
          τ.mem_iff_lt_colLen.mpr ((f ⟨c.1.2, hj⟩)⁻¹ ⟨c.1.1, hi⟩).2⟩
       left_inv := fun c => by apply Subtype.ext; ext <;> simp
       right_inv := fun c => by apply Subtype.ext; ext <;> simp },
     fun _ => rfl⟩
  invFun q j :=
    { toFun := fun i =>
        ⟨(q.1 ⟨(i.1, j.1), τ.mem_iff_lt_colLen.mpr i.2⟩).1.1, by
          have hcol := q.2 ⟨(i.1, j.1), τ.mem_iff_lt_colLen.mpr i.2⟩
          have hmem := (q.1 ⟨(i.1, j.1), τ.mem_iff_lt_colLen.mpr i.2⟩).2
          rw [τ.mem_iff_lt_colLen, hcol] at hmem; exact hmem⟩
      invFun := fun i =>
        ⟨(q.1⁻¹ ⟨(i.1, j.1), τ.mem_iff_lt_colLen.mpr i.2⟩).1.1, by
          have hcol := ((colStab τ).inv_mem q.2) ⟨(i.1, j.1), τ.mem_iff_lt_colLen.mpr i.2⟩
          have hmem := (q.1⁻¹ ⟨(i.1, j.1), τ.mem_iff_lt_colLen.mpr i.2⟩).2
          rw [τ.mem_iff_lt_colLen, hcol] at hmem; exact hmem⟩
      left_inv := fun i => by
        ext
        have hcol := q.2 ⟨(i.1, j.1), τ.mem_iff_lt_colLen.mpr i.2⟩
        have heq : (⟨((q.1 ⟨(i.1, j.1), τ.mem_iff_lt_colLen.mpr i.2⟩).1.1, j.1),
            τ.mem_iff_lt_colLen.mpr (by
              have hmem := (q.1 ⟨(i.1, j.1), τ.mem_iff_lt_colLen.mpr i.2⟩).2
              rw [τ.mem_iff_lt_colLen, hcol] at hmem; exact hmem)⟩ : Cells τ) =
            q.1 ⟨(i.1, j.1), τ.mem_iff_lt_colLen.mpr i.2⟩ :=
          Subtype.ext (Prod.ext rfl hcol.symm)
        dsimp only
        rw [heq]
        exact congrArg (fun c : Cells τ => c.1.1) (Equiv.symm_apply_apply q.1 _)
      right_inv := fun i => by
        ext
        have hcol := ((colStab τ).inv_mem q.2) ⟨(i.1, j.1), τ.mem_iff_lt_colLen.mpr i.2⟩
        have heq : (⟨((q.1⁻¹ ⟨(i.1, j.1), τ.mem_iff_lt_colLen.mpr i.2⟩).1.1, j.1),
            τ.mem_iff_lt_colLen.mpr (by
              have hmem := (q.1⁻¹ ⟨(i.1, j.1), τ.mem_iff_lt_colLen.mpr i.2⟩).2
              rw [τ.mem_iff_lt_colLen, hcol] at hmem; exact hmem)⟩ : Cells τ) =
            q.1⁻¹ ⟨(i.1, j.1), τ.mem_iff_lt_colLen.mpr i.2⟩ :=
          Subtype.ext (Prod.ext rfl hcol.symm)
        dsimp only
        rw [heq]
        exact congrArg (fun c : Cells τ => c.1.1) (Equiv.apply_symm_apply q.1 _) }
  left_inv f := by funext j; ext i; rfl
  right_inv q := by
    apply Subtype.ext; apply Equiv.ext; intro c
    apply Subtype.ext; exact Prod.ext rfl (q.2 c).symm
  map_mul' f₁ f₂ := by
    apply Subtype.ext; apply Equiv.ext; intro c
    apply Subtype.ext; ext <;> rfl

private lemma sign_colStabEquiv {n : ℕ} (τ : Part n) (f : ColPerm τ) :
    Equiv.Perm.sign (colStabEquiv τ f).1 = ∏ j : Fin n, Equiv.Perm.sign (f j) := by
  let colSingle : ∀ j : Fin n, Equiv.Perm (Fin (τ.colLen j.1)) → Equiv.Perm (Cells τ) :=
    fun j π => (colStabEquiv τ (Function.update (1 : ColPerm τ) j π)).1
  have hsingle_sign : ∀ (j : Fin n) (π : Equiv.Perm (Fin (τ.colLen j.1))),
      Equiv.Perm.sign (colSingle j π) = Equiv.Perm.sign π := by
    intro j π
    let eCol : Fin (τ.colLen j.1) ≃ {c : Cells τ // c.1.2 = j.1} :=
      { toFun := fun i => ⟨⟨(i.1, j.1), τ.mem_iff_lt_colLen.mpr i.2⟩, rfl⟩
        invFun := fun c => ⟨c.1.1.1, by
          have h1 := τ.mem_iff_lt_colLen.mp c.1.2
          rw [c.2] at h1; exact h1⟩
        left_inv := fun _ => by ext; rfl
        right_inv := fun c => by apply Subtype.ext; apply Subtype.ext; exact Prod.ext rfl c.2.symm }
    have heq : colSingle j π = Equiv.Perm.ofSubtype (eCol.permCongr π) := by
      apply Equiv.ext; intro c
      by_cases hc : c.1.2 = j.1
      · rw [Equiv.Perm.ofSubtype_apply_of_mem (eCol.permCongr π) hc]
        apply Subtype.ext
        have hfin : (⟨c.1.2, by
            have := (Part.mem_cells_lt_card c.2).2; rw [τ.card_eq] at this; exact this⟩ : Fin n) = j :=
          Fin.ext hc
        dsimp only [colSingle, colStabEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk, Equiv.permCongr_apply,
          eCol]
        refine Prod.ext ?_ hc
        change (Function.update (1 : ColPerm τ) j π ⟨c.1.2, _⟩ ⟨c.1.1, _⟩).1 = _
        have : ∀ (j' : Fin n) (hj' : j' = j) (i' : Fin (τ.colLen j'.1)) (hi' : i'.1 = c.1.1),
            (Function.update (1 : ColPerm τ) j π j' i').1 =
              (π ⟨c.1.1, by
                have h1 := τ.mem_iff_lt_colLen.mp c.2; rw [hc] at h1; exact h1⟩).1 := by
          rintro _ rfl i' hi'
          simp only [Function.update_self]
          congr 2; exact Fin.ext hi'
        exact this _ hfin _ rfl
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (eCol.permCongr π) hc]
        apply Subtype.ext
        have hfin : (⟨c.1.2, by
            have := (Part.mem_cells_lt_card c.2).2; rw [τ.card_eq] at this; exact this⟩ : Fin n) ≠ j :=
          fun h => hc (congrArg Fin.val h)
        change ((Function.update (1 : ColPerm τ) j π ⟨c.1.2, _⟩ ⟨c.1.1, _⟩).1, c.1.2) = c.1
        rw [Function.update_of_ne hfin]
        rfl
    rw [heq, Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]
  have hS : ∀ S : Finset (Fin n),
      Equiv.Perm.sign (colStabEquiv τ (fun j => if j ∈ S then f j else 1)).1 =
        ∏ j ∈ S, Equiv.Perm.sign (f j) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h1 : (colStabEquiv τ (fun _ : Fin n => (1 : Equiv.Perm (Fin (τ.colLen _))))).1 = 1 := by
        apply Equiv.ext; intro c; apply Subtype.ext; ext <;> simp [colStabEquiv]
      simpa using congrArg Equiv.Perm.sign h1
    | insert a S ha ih =>
      have hmul : (colStabEquiv τ (fun j => if j ∈ insert a S then f j else 1)).1 =
          colSingle a (f a) * (colStabEquiv τ (fun j => if j ∈ S then f j else 1)).1 := by
        have hf : (fun j => if j ∈ insert a S then f j else 1 : ColPerm τ) =
            Function.update (1 : ColPerm τ) a (f a) * (fun j => if j ∈ S then f j else 1) := by
          funext j
          by_cases hj : j = a
          · subst hj; simp [ha]
          · simp [hj]
        rw [hf, map_mul]
        rfl
      rw [hmul, map_mul, hsingle_sign a (f a), ih, Finset.prod_insert ha]
  simpa using hS Finset.univ

/-- Polynomial contribution of a single column `j` of `τ` under column permutation `π`. -/
private noncomputable def colFactor {n : ℕ} (τ : Part n) (j : Fin n)
    (π : Equiv.Perm (Fin (τ.colLen j.1))) : PolyTarget n :=
  (∏ t : Fin (τ.colLen j.1 / 2),
    MvPolynomial.C (wedgeVarC (d := n)
      ⟨(π ⟨2 * t.1, by omega⟩).1,
        (π ⟨2 * t.1, by omega⟩).2.trans_le (by
          have := Part.colLen_le_card τ.diag j.1; rw [τ.card_eq] at this; exact this)⟩
      ⟨(π ⟨2 * t.1 + 1, by omega⟩).1,
        (π ⟨2 * t.1 + 1, by omega⟩).2.trans_le (by
          have := Part.colLen_le_card τ.diag j.1; rw [τ.card_eq] at this; exact this)⟩)) *
  (if h : τ.colLen j.1 % 2 = 1 then
    MvPolynomial.X ⟨(π ⟨2 * (τ.colLen j.1 / 2), by omega⟩).1,
      (π ⟨2 * (τ.colLen j.1 / 2), by omega⟩).2.trans_le (by
        have := Part.colLen_le_card τ.diag j.1; rw [τ.card_eq] at this; exact this)⟩
   else 1)

private lemma colFactor_sum_ne_zero {n : ℕ} (τ : Part n) (j : Fin n) :
    (∑ π : Equiv.Perm (Fin (τ.colLen j.1)),
      ((Equiv.Perm.sign π : ℤ) : ℂ) • colFactor τ j π) ≠ 0 := by
  have hle : τ.colLen j.1 ≤ n := by
    have := Part.colLen_le_card τ.diag j.1; rw [τ.card_eq] at this; exact this
  set k := τ.colLen j.1 / 2
  by_cases hodd : τ.colLen j.1 % 2 = 1
  · have hlen : τ.colLen j.1 = 2 * k + 1 := by omega
    have hcast :
        (∑ π : Equiv.Perm (Fin (τ.colLen j.1)),
          ((Equiv.Perm.sign π : ℤ) : ℂ) • colFactor τ j π) =
        ∑ π : Equiv.Perm (Fin (2 * k + 1)),
          ((Equiv.Perm.sign π : ℤ) : ℂ) •
            ((∏ t : Fin k,
                MvPolynomial.C (wedgeVarC (d := n)
                  ⟨(π ⟨2 * t.1, by omega⟩).1, by omega⟩
                  ⟨(π ⟨2 * t.1 + 1, by omega⟩).1, by omega⟩)) *
             MvPolynomial.X ⟨(π ⟨2 * k, by omega⟩).1, by omega⟩) := by
      let eFin : Fin (τ.colLen j.1) ≃ Fin (2 * k + 1) := finCongr hlen
      refine Fintype.sum_equiv eFin.permCongr _ _ fun π => ?_
      rw [Equiv.Perm.sign_permCongr]
      congr 1
      dsimp only [colFactor]
      rw [dite_eq_left hodd]
      rfl
    rw [hcast]
    exact oddColPoly_ne_zero (by omega)
  · have hlen : τ.colLen j.1 = 2 * k := by omega
    have hcast :
        (∑ π : Equiv.Perm (Fin (τ.colLen j.1)),
          ((Equiv.Perm.sign π : ℤ) : ℂ) • colFactor τ j π) =
        ∑ π : Equiv.Perm (Fin (2 * k)),
          ((Equiv.Perm.sign π : ℤ) : ℂ) •
            (∏ t : Fin k,
              MvPolynomial.C (wedgeVarC (d := n)
                ⟨(π ⟨2 * t.1, by omega⟩).1, by omega⟩
                ⟨(π ⟨2 * t.1 + 1, by omega⟩).1, by omega⟩)) := by
      let eFin : Fin (τ.colLen j.1) ≃ Fin (2 * k) := finCongr hlen
      refine Fintype.sum_equiv eFin.permCongr _ _ fun π => ?_
      rw [Equiv.Perm.sign_permCongr]
      congr 1
      dsimp only [colFactor]
      rw [dite_eq_right hodd, mul_one]
      rfl
    rw [hcast]
    exact evenColPoly_ne_zero (by omega)

/-- Unconditional positivity (`RESULT-1.md`, lines 40–55): for EVERY partition `τ ⊢ n`,
taking `r = τ.evenPairCount` and `s = τ.oddColCount` (`2r + s = n`), the `W`-invariant
multiplicity space `M_τ(r, s)^W ≅ Hom_{B ⋊ W}(ε̃, S^τ)` is nontrivial. -/
theorem M_tau_inv_nontrivial {n : ℕ} (τ : Part n) :
    Nontrivial (M_space_W_inv τ τ.evenPairCount τ.oddColCount
      (Part.two_mul_evenPairCount_add_oddColCount τ)) := by
  set r := τ.evenPairCount
  set s := τ.oddColCount
  have hrs : 2 * r + s = n := Part.two_mul_evenPairCount_add_oddColCount τ
  let ePair : Fin r ≃ (Σ j : Fin n, Fin (τ.colLen j.1 / 2)) :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [Fin.sum_univ_eq_sum_range (fun j => τ.colLen j / 2) n]
      rfl)).symm
  let eOdd : Fin s ≃ {j : Fin n // τ.colLen j.1 % 2 = 1} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype]
      have hcard : (Finset.univ.filter (fun j : Fin n => τ.colLen j.1 % 2 = 1)).card =
          ((Finset.range n).filter (fun j => τ.colLen j % 2 = 1)).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
          exact ⟨j.2, hj⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          exact ⟨⟨j, hj.1⟩, by simp [hj.2], rfl⟩
      rw [hcard]; rfl)).symm
  let x : Fin r → Cells τ := fun m =>
    ⟨(2 * (ePair m).2.1, (ePair m).1.1),
      τ.mem_iff_lt_colLen.mpr (by have := (ePair m).2.2; omega)⟩
  let y : Fin r → Cells τ := fun m =>
    ⟨(2 * (ePair m).2.1 + 1, (ePair m).1.1),
      τ.mem_iff_lt_colLen.mpr (by have := (ePair m).2.2; omega)⟩
  let z : Fin s → Cells τ := fun k =>
    ⟨(2 * (τ.colLen (eOdd k).1.1 / 2), (eOdd k).1.1),
      τ.mem_iff_lt_colLen.mpr (by have := (eOdd k).2; omega)⟩
  let toCell : (Fin r × Fin 2) ⊕ Fin s → Cells τ := fun u =>
    match u with
    | Sum.inl (m, ⟨0, _⟩) => x m
    | Sum.inl (m, ⟨1, _⟩) => y m
    | Sum.inr k => z k
  have hsigma : ∀ p q : (Σ j : Fin n, Fin (τ.colLen j.1 / 2)),
      p.1.1 = q.1.1 → p.2.1 = q.2.1 → p = q := by
    rintro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ h1 h2
    have hj : j₁ = j₂ := Fin.ext h1
    subst hj
    congr 1; exact Fin.ext h2
  have htoCell_inj : Function.Injective toCell := by
    intro u₁ u₂ heq
    have h1 := congrArg (fun c : Cells τ => c.1.1) heq
    have h2 := congrArg (fun c : Cells τ => c.1.2) heq
    rcases u₁ with ⟨m₁, ⟨a₁, ha₁⟩⟩ | k₁ <;> rcases u₂ with ⟨m₂, ⟨a₂, ha₂⟩⟩ | k₂
    · interval_cases a₁ <;> interval_cases a₂
      · simp only [toCell, x] at h1 h2
        rw [ePair.injective (hsigma (ePair m₁) (ePair m₂) h2 (by omega))]
      · simp only [toCell, x, y] at h1; omega
      · simp only [toCell, x, y] at h1; omega
      · simp only [toCell, y] at h1 h2
        rw [ePair.injective (hsigma (ePair m₁) (ePair m₂) h2 (by omega))]
    · interval_cases a₁
      · simp only [toCell, x, z] at h1 h2
        have hlt := (ePair m₁).2.2
        have hlen : τ.colLen (ePair m₁).1.1 = τ.colLen (eOdd k₂).1.1 := congrArg τ.colLen h2
        omega
      · simp only [toCell, y, z] at h1; omega
    · interval_cases a₂
      · simp only [toCell, z, x] at h1 h2
        have hlt := (ePair m₂).2.2
        have hlen : τ.colLen (eOdd k₁).1.1 = τ.colLen (ePair m₂).1.1 := congrArg τ.colLen h2
        omega
      · simp only [toCell, z, y] at h1; omega
    · simp only [toCell, z] at h2
      have ho : eOdd k₁ = eOdd k₂ := Subtype.ext (Fin.ext h2)
      rw [eOdd.injective ho]
  have htoCell_bij : Function.Bijective toCell := by
    refine (Fintype.bijective_iff_injective_and_card toCell).mpr ⟨htoCell_inj, ?_⟩
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    change r * 2 + s = Fintype.card {c : ℕ × ℕ // c ∈ τ.diag.cells}
    rw [Fintype.card_coe, ← YoungDiagram.card, τ.card_eq]
    omega
  let tabEquiv : (Fin r × Fin 2) ⊕ Fin s ≃ Cells τ := Equiv.ofBijective toCell htoCell_bij
  have htab_x : ∀ m : Fin r, tabEquiv (Sum.inl (m, 0)) = x m := fun _ => rfl
  have htab_y : ∀ m : Fin r, tabEquiv (Sum.inl (m, 1)) = y m := fun _ => rfl
  have htab_z : ∀ k : Fin s, tabEquiv (Sum.inr k) = z k := fun _ => rfl
  let g₀ : Equiv.Perm (Fin n) := (splitEquiv r s hrs).symm.trans (tabEquiv.trans (cellEquiv τ))
  let eBW : AlgSn n :=
    ∑ g : GroupBW r s, ((epsTilde r s g : ℤ) : ℂ) •
      MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) (embedBW r s hrs g)
  let v₀_alg : AlgSn n := eBW * MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) g₀⁻¹ * cElem τ
  have hv₀_BW : ∀ g : GroupBW r s,
      MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) (embedBW r s hrs g) * v₀_alg =
        ((epsTilde r s g : ℤ) : ℂ) • v₀_alg := by
    intro g
    have heBW : MonoidAlgebra.of ℂ _ (embedBW r s hrs g) * eBW =
        ((epsTilde r s g : ℤ) : ℂ) • eBW := by
      dsimp only [eBW]
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun g' => ?_
      rw [mul_smul_comm, ← map_mul, ← map_mul, smul_smul]
      congr 1
      change ((epsTilde r s g' : ℤ) : ℂ) = ((epsTilde r s g : ℤ) : ℂ) * ((epsTilde r s (g * g') : ℤ) : ℂ)
      rw [map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc]
      have hsq : ((epsTilde r s g : ℤ) : ℂ) * ((epsTilde r s g : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (epsTilde r s g) with h | h <;> simp [h]
      rw [hsq, one_mul]
    calc MonoidAlgebra.of ℂ _ (embedBW r s hrs g) * v₀_alg
        = (MonoidAlgebra.of ℂ _ (embedBW r s hrs g) * eBW) *
            MonoidAlgebra.of ℂ _ g₀⁻¹ * cElem τ := by simp only [v₀_alg, mul_assoc]
      _ = (((epsTilde r s g : ℤ) : ℂ) • eBW) * MonoidAlgebra.of ℂ _ g₀⁻¹ * cElem τ := by rw [heBW]
      _ = ((epsTilde r s g : ℤ) : ℂ) • v₀_alg := by simp only [v₀_alg, smul_mul_assoc]
  -- Define the `(B ⋊ W)`-equivariant, right `R_τ`-invariant linear map `Ψ : ℂ[S_n] → PolyTarget n`
  let rowFin : Cells τ → Fin n := fun c =>
    ⟨c.1.1, by have := (Part.mem_cells_lt_card c.2).1; rw [τ.card_eq] at this; exact this⟩
  let ψ_cell : Equiv.Perm (Cells τ) → PolyTarget n := fun σ =>
    (∏ m : Fin r, MvPolynomial.C (wedgeVarC (rowFin (σ⁻¹ (x m))) (rowFin (σ⁻¹ (y m))))) *
      (∏ k : Fin s, MvPolynomial.X (rowFin (σ⁻¹ (z k))))
  let Ψ : AlgSn n →ₗ[ℂ] PolyTarget n :=
    (Finsupp.linearCombination ℂ (fun σ : Equiv.Perm (Fin n) =>
        ψ_cell ((permCellEquiv τ).symm (g₀ * σ)))) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
  have hΨ_single : ∀ σ : Equiv.Perm (Fin n),
      Ψ (MonoidAlgebra.of ℂ _ σ) = ψ_cell ((permCellEquiv τ).symm (g₀ * σ)) := fun σ => by
    simp [Ψ, MonoidAlgebra.of_apply, Finsupp.linearCombination_single]
  have hψ_row : ∀ (σ : Equiv.Perm (Cells τ)) {p : Equiv.Perm (Cells τ)}, p ∈ rowStab τ →
      ψ_cell (σ * p) = ψ_cell σ := by
    intro σ p hp
    have hrow : ∀ c : Cells τ, rowFin ((σ * p)⁻¹ c) = rowFin (σ⁻¹ c) := fun c => by
      apply Fin.ext
      change (p⁻¹ (σ⁻¹ c)).1.1 = (σ⁻¹ c).1.1
      exact ((rowStab τ).inv_mem hp) (σ⁻¹ c)
    simp only [ψ_cell, hrow]
  have hψ_B : ∀ (b : GroupB r) (σ : Equiv.Perm (Cells τ)),
      ψ_cell (tabEquiv.permCongr (actSumB b) * σ) = ((epsChar r b : ℤ) : ℂ) • ψ_cell σ := by
    intro b σ
    have hinv_x : ∀ m : Fin r, (tabEquiv.permCongr (actSumB b))⁻¹ (x m) =
        tabEquiv (Sum.inl (m, (b m)⁻¹ 0)) := fun m => by
      change tabEquiv ((actSumB b)⁻¹ (tabEquiv.symm (x m))) = _
      rw [← htab_x m, Equiv.symm_apply_apply]; rfl
    have hinv_y : ∀ m : Fin r, (tabEquiv.permCongr (actSumB b))⁻¹ (y m) =
        tabEquiv (Sum.inl (m, (b m)⁻¹ 1)) := fun m => by
      change tabEquiv ((actSumB b)⁻¹ (tabEquiv.symm (y m))) = _
      rw [← htab_y m, Equiv.symm_apply_apply]; rfl
    have hinv_z : ∀ k : Fin s, (tabEquiv.permCongr (actSumB b))⁻¹ (z k) = z k := fun k => by
      change tabEquiv ((actSumB b)⁻¹ (tabEquiv.symm (z k))) = z k
      rw [← htab_z k, Equiv.symm_apply_apply]; rfl
    have hpair_f : ∀ m : Fin r,
        MvPolynomial.C (wedgeVarC (rowFin ((tabEquiv.permCongr (actSumB b) * σ)⁻¹ (x m)))
                                  (rowFin ((tabEquiv.permCongr (actSumB b) * σ)⁻¹ (y m)))) =
          ((Equiv.Perm.sign (b m) : ℤ) : ℂ) •
            (MvPolynomial.C (wedgeVarC (rowFin (σ⁻¹ (x m))) (rowFin (σ⁻¹ (y m)))) : PolyTarget n) := by
      intro m
      rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv_x m, hinv_y m]
      by_cases h0 : (b m)⁻¹ 0 = 0
      · have hbm1 : b m = 1 := by
          have hb0 : b m 0 = 0 := by
            have := congrArg (b m) h0; simpa using this.symm
          ext a; fin_cases a
          · exact congrArg Fin.val hb0
          · have hne : b m 1 ≠ 0 := by
              rw [← hb0]; exact (b m).injective.ne (show (1 : Fin 2) ≠ 0 by decide)
            have hlt := (b m 1).2; have hne0 : (b m 1).1 ≠ 0 := fun h => hne (Fin.ext h)
            change (b m 1).1 = 1; omega
        rw [hbm1]
        simp [htab_x, htab_y]
      · have h01 : (b m)⁻¹ 0 = 1 := by
          have hlt := ((b m)⁻¹ 0).2; have hne0 : ((b m)⁻¹ 0).1 ≠ 0 := fun h => h0 (Fin.ext h)
          exact Fin.ext (by omega)
        have h10 : (b m)⁻¹ 1 = 0 := by
          have hne : (b m)⁻¹ 1 ≠ (b m)⁻¹ 0 := (b m)⁻¹.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
          rw [h01] at hne
          have hlt := ((b m)⁻¹ 1).2; have hne1 : ((b m)⁻¹ 1).1 ≠ 1 := fun h => hne (Fin.ext h)
          exact Fin.ext (by omega)
        have hbm_sw : b m = Equiv.swap 0 1 := by
          ext a; fin_cases a
          · have := congrArg (b m) h10
            have h : b m 0 = 1 := by simpa using this.symm
            exact congrArg Fin.val h
          · have := congrArg (b m) h01
            have h : b m 1 = 0 := by simpa using this.symm
            exact congrArg Fin.val h
        rw [h01, h10, htab_x, htab_y, wedgeVarC_swap, map_neg, hbm_sw,
          Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)]
        simp
    have hsingle_f : ∀ k : Fin s,
        (tabEquiv.permCongr (actSumB b) * σ)⁻¹ (z k) = σ⁻¹ (z k) := fun k => by
      rw [mul_inv_rev, Equiv.Perm.mul_apply, hinv_z k]
    dsimp only [ψ_cell]
    simp_rw [hpair_f, hsingle_f]
    rw [prod_smul_alg, smul_mul_assoc]
    congr 1
    exact prod_units_int_cast Finset.univ (fun m => Equiv.Perm.sign (b m))
  have hψ_W : ∀ (w : GroupW r s) (σ : Equiv.Perm (Cells τ)),
      ψ_cell (tabEquiv.permCongr (actSumW w) * σ) = ψ_cell σ := by
    intro w σ
    have hinv_x : ∀ m : Fin r, (tabEquiv.permCongr (actSumW w))⁻¹ (x m) = x (w.1⁻¹ m) := fun m => by
      change tabEquiv ((actSumW w)⁻¹ (tabEquiv.symm (x m))) = x (w.1⁻¹ m)
      rw [← htab_x m, Equiv.symm_apply_apply]; rfl
    have hinv_y : ∀ m : Fin r, (tabEquiv.permCongr (actSumW w))⁻¹ (y m) = y (w.1⁻¹ m) := fun m => by
      change tabEquiv ((actSumW w)⁻¹ (tabEquiv.symm (y m))) = y (w.1⁻¹ m)
      rw [← htab_y m, Equiv.symm_apply_apply]; rfl
    have hinv_z : ∀ k : Fin s, (tabEquiv.permCongr (actSumW w))⁻¹ (z k) = z (w.2⁻¹ k) := fun k => by
      change tabEquiv ((actSumW w)⁻¹ (tabEquiv.symm (z k))) = z (w.2⁻¹ k)
      rw [← htab_z k, Equiv.symm_apply_apply]; rfl
    dsimp only [ψ_cell]
    simp_rw [mul_inv_rev, Equiv.Perm.mul_apply, hinv_x, hinv_y, hinv_z]
    congr 1
    · exact Equiv.prod_comp w.1⁻¹ (fun m =>
        MvPolynomial.C (wedgeVarC (rowFin (σ⁻¹ (x m))) (rowFin (σ⁻¹ (y m)))))
    · exact Equiv.prod_comp w.2⁻¹ (fun k => MvPolynomial.X (rowFin (σ⁻¹ (z k))))
  have hconj_BW : ∀ g : GroupBW r s,
      (permCellEquiv τ).symm (g₀ * embedBW r s hrs g * g₀⁻¹) =
        tabEquiv.permCongr (actSumB g.b) * tabEquiv.permCongr (actSumW g.w) := by
    intro g
    have hg₀_inv : ∀ c : Cells τ, g₀⁻¹ (cellEquiv τ c) = splitEquiv r s hrs (tabEquiv.symm c) := by
      intro c
      change g₀.symm (cellEquiv τ c) = splitEquiv r s hrs (tabEquiv.symm c)
      rw [Equiv.symm_apply_eq]; simp [g₀]
    apply Equiv.ext; intro c
    rw [permCellEquiv_symm_apply, Equiv.permCongr_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    change (cellEquiv τ).symm (g₀ (embedB r s hrs g.b (embedW r s hrs g.w (g₀⁻¹ (cellEquiv τ c))))) =
      tabEquiv (actSumB g.b (tabEquiv.symm (tabEquiv (actSumW g.w (tabEquiv.symm c)))))
    rw [hg₀_inv c, Equiv.symm_apply_apply]
    simp [g₀, embedB, embedW, Equiv.permCongr_apply]
  have hΨ_eval : Ψ v₀_alg =
      ((Fintype.card (GroupBW r s) : ℂ) * (Fintype.card (rowStabFin τ) : ℂ)) •
        ∑ q : colStab τ, ((Equiv.Perm.sign q.1 : ℤ) : ℂ) • ψ_cell q.1 := by
    have hexpand : v₀_alg =
        ∑ g : GroupBW r s, ∑ q : colStabFin τ, ∑ p : rowStabFin τ,
          (((epsTilde r s g : ℤ) : ℂ) * ((Equiv.Perm.sign q.1 : ℤ) : ℂ)) •
            MonoidAlgebra.of ℂ _ (embedBW r s hrs g * g₀⁻¹ * q.1 * p.1) := by
      dsimp only [v₀_alg, eBW, cElem, bElem, aElem]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [smul_mul_assoc, smul_mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, Finset.mul_sum, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [← map_mul, mul_assoc]
    rw [hexpand, map_sum]
    simp_rw [map_sum, map_smul, hΨ_single]
    have hterm : ∀ (g : GroupBW r s) (q : colStabFin τ) (p : rowStabFin τ),
        (((epsTilde r s g : ℤ) : ℂ) * ((Equiv.Perm.sign q.1 : ℤ) : ℂ)) •
          ψ_cell ((permCellEquiv τ).symm (g₀ * (embedBW r s hrs g * g₀⁻¹ * q.1 * p.1))) =
          ((Equiv.Perm.sign ((permCellEquiv τ).symm q.1) : ℤ) : ℂ) •
            ψ_cell ((permCellEquiv τ).symm q.1) := by
      intro g q p
      have hsplit : g₀ * (embedBW r s hrs g * g₀⁻¹ * q.1 * p.1) =
          (g₀ * embedBW r s hrs g * g₀⁻¹) * q.1 * p.1 := by group
      rw [hsplit, map_mul, map_mul, hconj_BW g]
      have hp_mem : (permCellEquiv τ).symm p.1 ∈ rowStab τ := by
        rcases p.2 with ⟨p', hp', hpeq⟩
        have : (permCellEquiv τ).symm p.1 = p' := by
          rw [← hpeq]; exact (permCellEquiv τ).symm_apply_apply p'
        rwa [this]
      rw [hψ_row _ hp_mem, mul_assoc, hψ_B g.b, hψ_W g.w]
      have hsign_eq : Equiv.Perm.sign q.1 = Equiv.Perm.sign ((permCellEquiv τ).symm q.1) := by
        rw [permCellEquiv_symm_apply, Equiv.Perm.sign_permCongr]
      rw [hsign_eq, smul_smul]
      congr 1
      change (((epsChar r g.b : ℤ) : ℂ) * ((Equiv.Perm.sign ((permCellEquiv τ).symm q.1) : ℤ) : ℂ)) *
          ((epsChar r g.b : ℤ) : ℂ) = _
      have hsq : ((epsChar r g.b : ℤ) : ℂ) * ((epsChar r g.b : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (epsChar r g.b) with h | h <;> simp [h]
      calc (((epsChar r g.b : ℤ) : ℂ) * ((Equiv.Perm.sign ((permCellEquiv τ).symm q.1) : ℤ) : ℂ)) *
            ((epsChar r g.b : ℤ) : ℂ)
          = (((epsChar r g.b : ℤ) : ℂ) * ((epsChar r g.b : ℤ) : ℂ)) *
              ((Equiv.Perm.sign ((permCellEquiv τ).symm q.1) : ℤ) : ℂ) := by ring
        _ = ((Equiv.Perm.sign ((permCellEquiv τ).symm q.1) : ℤ) : ℂ) := by rw [hsq, one_mul]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [← Finset.smul_sum, smul_smul]
    congr 1
    let eCol : colStab τ ≃ colStabFin τ :=
      (Subgroup.equivMapOfInjective (colStab τ) (permCellEquiv τ).toMonoidHom
        (permCellEquiv τ).injective).toEquiv
    symm
    refine Fintype.sum_equiv eCol _ _ fun q => ?_
    have he : (permCellEquiv τ).symm (eCol q).1 = q.1 :=
      (permCellEquiv τ).symm_apply_apply q.1
    rw [he]
  have hcol_sum_eq :
      (∑ q : colStab τ, ((Equiv.Perm.sign q.1 : ℤ) : ℂ) • ψ_cell q.1) =
        ∏ j : Fin n, ∑ π : Equiv.Perm (Fin (τ.colLen j.1)),
          ((Equiv.Perm.sign π : ℤ) : ℂ) • colFactor τ j π := by
    have hstep1 :
        (∑ q : colStab τ, ((Equiv.Perm.sign q.1 : ℤ) : ℂ) • ψ_cell q.1) =
          ∑ f : ColPerm τ,
            ∏ j : Fin n, ((Equiv.Perm.sign (f j) : ℤ) : ℂ) • colFactor τ j (f j) := by
      let eInv : ColPerm τ ≃ colStab τ :=
        (colStabEquiv τ).toEquiv.trans (Equiv.inv (colStab τ))
      symm
      refine Fintype.sum_equiv eInv _ _ fun f => ?_
      have hsign : Equiv.Perm.sign (eInv f).1 = ∏ j : Fin n, Equiv.Perm.sign (f j) := by
        change Equiv.Perm.sign ((colStabEquiv τ f).1)⁻¹ = _
        rw [Equiv.Perm.sign_inv, sign_colStabEquiv]
      have hinv_eq : (eInv f).1⁻¹ = (colStabEquiv τ f).1 := by
        change ((colStabEquiv τ f).1)⁻¹⁻¹ = _; exact inv_inv _
      have hψ_prod : ψ_cell (eInv f).1 = ∏ j : Fin n, colFactor τ j (f j) := by
        dsimp only [ψ_cell]
        rw [hinv_eq]
        have hp1 : (∏ m : Fin r,
            (MvPolynomial.C (wedgeVarC (rowFin ((colStabEquiv τ f).1 (x m)))
                                       (rowFin ((colStabEquiv τ f).1 (y m)))) : PolyTarget n)) =
            ∏ j : Fin n, ∏ t : Fin (τ.colLen j.1 / 2),
              (MvPolynomial.C (wedgeVarC (d := n)
                ⟨(f j ⟨2 * t.1, by omega⟩).1,
                  (f j ⟨2 * t.1, by omega⟩).2.trans_le (by
                    have := Part.colLen_le_card τ.diag j.1; rw [τ.card_eq] at this; exact this)⟩
                ⟨(f j ⟨2 * t.1 + 1, by omega⟩).1,
                  (f j ⟨2 * t.1 + 1, by omega⟩).2.trans_le (by
                    have := Part.colLen_le_card τ.diag j.1; rw [τ.card_eq] at this; exact this)⟩) : PolyTarget n) := by
          let gPair : (Σ j : Fin n, Fin (τ.colLen j.1 / 2)) → PolyTarget n := fun p =>
            MvPolynomial.C (wedgeVarC (d := n)
              ⟨(f p.1 ⟨2 * p.2.1, by omega⟩).1,
                (f p.1 ⟨2 * p.2.1, by omega⟩).2.trans_le (by
                  have := Part.colLen_le_card τ.diag p.1.1; rw [τ.card_eq] at this; exact this)⟩
              ⟨(f p.1 ⟨2 * p.2.1 + 1, by omega⟩).1,
                (f p.1 ⟨2 * p.2.1 + 1, by omega⟩).2.trans_le (by
                  have := Part.colLen_le_card τ.diag p.1.1; rw [τ.card_eq] at this; exact this)⟩)
          calc (∏ m : Fin r,
                  (MvPolynomial.C (wedgeVarC (rowFin ((colStabEquiv τ f).1 (x m)))
                                             (rowFin ((colStabEquiv τ f).1 (y m)))) : PolyTarget n))
              = ∏ p : (Σ j : Fin n, Fin (τ.colLen j.1 / 2)), gPair p :=
                  Fintype.prod_equiv ePair _ _ fun _ => rfl
            _ = ∏ j : Fin n, ∏ t : Fin (τ.colLen j.1 / 2), gPair ⟨j, t⟩ :=
                  Fintype.prod_sigma gPair
        have hp2 : (∏ k : Fin s, (MvPolynomial.X (rowFin ((colStabEquiv τ f).1 (z k))) : PolyTarget n)) =
            ∏ j : Fin n,
              (if h : τ.colLen j.1 % 2 = 1 then
                (MvPolynomial.X ⟨(f j ⟨2 * (τ.colLen j.1 / 2), by omega⟩).1,
                  (f j ⟨2 * (τ.colLen j.1 / 2), by omega⟩).2.trans_le (by
                    have := Part.colLen_le_card τ.diag j.1; rw [τ.card_eq] at this; exact this)⟩ : PolyTarget n)
               else 1) := by
          have hsub : (∏ k : Fin s, (MvPolynomial.X (rowFin ((colStabEquiv τ f).1 (z k))) : PolyTarget n)) =
              ∏ j : {j : Fin n // τ.colLen j.1 % 2 = 1},
                (MvPolynomial.X ⟨(f j.1 ⟨2 * (τ.colLen j.1.1 / 2), by have := j.2; omega⟩).1,
                  (f j.1 ⟨2 * (τ.colLen j.1.1 / 2), by have := j.2; omega⟩).2.trans_le (by
                    have := Part.colLen_le_card τ.diag j.1.1; rw [τ.card_eq] at this; exact this)⟩ : PolyTarget n) :=
            Fintype.prod_equiv eOdd _ _ fun k => rfl
          rw [hsub]
          rw [Finset.prod_dite]
          simp only [Finset.prod_const_one, mul_one]
          refine Finset.prod_bij
              (fun j _ => (⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩ :
                {x // x ∈ Finset.univ.filter (fun j : Fin n => τ.colLen j.1 % 2 = 1)}))
              ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_attach _ _
          · intro j₁ _ j₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
          · intro j _
            exact ⟨⟨j.1, (Finset.mem_filter.mp j.2).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩
          · intro j _; rfl
        rw [hp1, hp2, ← Finset.prod_mul_distrib]
        rfl
      rw [hsign, hψ_prod, prod_smul_alg]
      congr 1
      exact prod_units_int_cast Finset.univ (fun j => Equiv.Perm.sign (f j))
    rw [hstep1]
    exact (Fintype.prod_sum (fun j π => ((Equiv.Perm.sign π : ℤ) : ℂ) • colFactor τ j π)).symm
  have hv₀_ne : v₀_alg ≠ 0 := by
    intro h0
    have hΨ0 := congrArg Ψ h0
    rw [map_zero, hΨ_eval, hcol_sum_eq] at hΨ0
    have hprod_ne : (∏ j : Fin n, ∑ π : Equiv.Perm (Fin (τ.colLen j.1)),
        ((Equiv.Perm.sign π : ℤ) : ℂ) • colFactor τ j π) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => colFactor_sum_ne_zero τ j
    have hsc_ne : ((Fintype.card (GroupBW r s) : ℂ) * (Fintype.card (rowStabFin τ) : ℂ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact hprod_ne ((smul_eq_zero.mp hΨ0).resolve_left hsc_ne)
  have hv₀_mem_specht : v₀_alg ∈ SpechtModule τ :=
    ⟨eBW * MonoidAlgebra.of ℂ _ g₀⁻¹, rfl⟩
  let v₀_specht : SpechtModule τ := ⟨v₀_alg, hv₀_mem_specht⟩
  have hv₀_mem_M : v₀_specht ∈ M_space τ r s hrs := by
    intro b
    apply Subtype.ext
    have h1 := hv₀_BW ⟨b, 1⟩
    have hemb : embedBW r s hrs ⟨b, 1⟩ = embedB r s hrs b := by simp [embedBW]
    have heps : epsTilde r s ⟨b, 1⟩ = epsChar r b := rfl
    rw [hemb, heps] at h1
    exact h1
  let v₀_M : M_space τ r s hrs := ⟨v₀_specht, hv₀_mem_M⟩
  have hv₀_mem_W : v₀_M ∈ M_space_W_inv τ r s hrs := by
    rw [mem_M_space_W_inv_iff]
    intro g
    apply Subtype.ext
    exact hv₀_BW g
  exact ⟨⟨⟨v₀_M, hv₀_mem_W⟩, 0, fun h => hv₀_ne (congrArg (fun u => u.1.1.1) h)⟩⟩

/-! ### Part 1 Combined: The Full Unconditional Root-Multiplicity Criterion (`RESULT-1.md`, Part 1) -/

/-- The `W = S_r × S_s` representation on the triple tensor product
`M_μ(r, s) ⊗ M_μ(r, s) ⊗ M_τ(r, s)`. -/
noncomputable def TripleRep {n : ℕ} (μ τ : Part n) (r s : ℕ) (hrs : 2 * r + s = n) :
    Representation ℂ (GroupW r s)
      ((M_space μ r s hrs ⊗[ℂ] M_space μ r s hrs) ⊗[ℂ] M_space τ r s hrs) :=
  tensorRep (tensorRep (wAction μ r s hrs) (wAction μ r s hrs)) (wAction τ r s hrs)

/-- The `W`-invariant subspace `(M_μ(r, s) ⊗ M_μ(r, s) ⊗ M_τ(r, s))^W`. -/
noncomputable def TripleWInv {n : ℕ} (μ τ : Part n) (r s : ℕ) (hrs : 2 * r + s = n) :
    Submodule ℂ ((M_space μ r s hrs ⊗[ℂ] M_space μ r s hrs) ⊗[ℂ] M_space τ r s hrs) :=
  RepInvariants (TripleRep μ τ r s hrs)

/-- **Unconditional Root-Multiplicity Positivity Criterion (`RESULT-1.md`, lines 17–55):**
For EVERY `μ, τ ⊢ n` with `μ₁ ≤ ⌈n/2⌉`, setting `r = τ.evenPairCount` and `s = τ.oddColCount`
(`2r + s = n`), the `W`-invariant space `(M_μ(r, s) ⊗ M_μ(r, s) ⊗ M_τ(r, s))^W` is nontrivial. -/
theorem root_criterion_holds {n : ℕ} (μ τ : Part n) (hμ : μ.firstRow ≤ ceilHalf n) :
    Nontrivial (TripleWInv μ τ τ.evenPairCount τ.oddColCount
      (Part.two_mul_evenPairCount_add_oddColCount τ)) := by
  set r := τ.evenPairCount
  set s := τ.oddColCount
  have hrs : 2 * r + s = n := Part.two_mul_evenPairCount_add_oddColCount τ
  have : Nontrivial (M_space μ r s hrs) := M_mu_nontrivial μ hμ hrs
  have hsq : Nontrivial (RepInvariants (tensorRep (wAction μ r s hrs) (wAction μ r s hrs))) :=
    tensor_square_inv_nontrivial W_isConj_inv (wAction μ r s hrs)
  have htau : Nontrivial (M_space_W_inv τ r s hrs) := M_tau_inv_nontrivial τ
  obtain ⟨u, hu0⟩ := exists_ne (0 : RepInvariants (tensorRep (wAction μ r s hrs) (wAction μ r s hrs)))
  obtain ⟨v, hv0⟩ := exists_ne (0 : M_space_W_inv τ r s hrs)
  have hu_ne : u.1 ≠ 0 := fun h => hu0 (Subtype.ext h)
  have hv_ne : v.1 ≠ 0 := fun h => hv0 (Subtype.ext h)
  have huv_ne : u.1 ⊗ₜ[ℂ] v.1 ≠ 0 := tmul_ne_zero_of_ne_zero hu_ne hv_ne
  have huv_inv : u.1 ⊗ₜ[ℂ] v.1 ∈ TripleWInv μ τ r s hrs := by
    intro w
    change TensorProduct.map (tensorRep (wAction μ r s hrs) (wAction μ r s hrs) w)
        (wAction τ r s hrs w) (u.1 ⊗ₜ[ℂ] v.1) = u.1 ⊗ₜ[ℂ] v.1
    rw [TensorProduct.map_tmul, u.2 w, v.2 w]
  exact ⟨⟨⟨u.1 ⊗ₜ[ℂ] v.1, huv_inv⟩, 0, fun h => huv_ne (congrArg Subtype.val h)⟩⟩

end LetellierNam
