import OMAStatements.S_mo_477425

namespace OMA.Mo477425
open Polynomial
open OMA.S_mo_477425 (gradedJacobsonRadical)

def zeroGrading (k A : Type*) [Field k] [Ring A] [Algebra k A] (i : ℤ) :
    Submodule k A := if i = 0 then ⊤ else ⊥

def zeroGradingDecompose {k A : Type*} [Field k] [Ring A] [Algebra k A] :
    A →+ DirectSum ℤ (fun i => zeroGrading k A i) where
  toFun x := DirectSum.of (fun i => zeroGrading k A i) 0 ⟨x, by simp [zeroGrading]⟩
  map_zero' := by
    change DirectSum.of _ 0 0 = 0
    exact map_zero _
  map_add' x y := by
    let x₀ : zeroGrading k A 0 := ⟨x, by simp [zeroGrading]⟩
    let y₀ : zeroGrading k A 0 := ⟨y, by simp [zeroGrading]⟩
    exact map_add (DirectSum.of (fun i => zeroGrading k A i) 0) x₀ y₀

instance (k A : Type*) [Field k] [Ring A] [Algebra k A] :
    GradedAlgebra (zeroGrading k A) where
  one_mem := by simp [zeroGrading]
  mul_mem := by
    intro i j x y hx hy
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · simp [zeroGrading, hi, hj]
      · have : y = 0 := by simpa [zeroGrading, hj] using hy
        simp [this]
    · have : x = 0 := by simpa [zeroGrading, hi] using hx
      simp [this]
  decompose' := zeroGradingDecompose
  left_inv x := DirectSum.coeAddMonoidHom_of _ _ _
  right_inv x := by
    change zeroGradingDecompose ((DirectSum.coeAddMonoidHom (zeroGrading k A)) x) = x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases hi : i = 0
      · subst i
        rfl
      · have hx : x = 0 := by
          apply Subtype.ext
          simpa [zeroGrading, hi] using x.property
        simp [hx]
    | add x y hx hy => simp only [map_add, hx, hy]

theorem zeroGrading_homogeneous {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (I : Ideal A) : Ideal.IsHomogeneous (zeroGrading k A) I := by
  intro i x hx
  have hx₀ : x ∈ zeroGrading k A 0 := by simp [zeroGrading]
  by_cases hi : i = 0
  · subst i
    rwa [DirectSum.decompose_of_mem_same _ hx₀]
  · rw [DirectSum.decompose_of_mem_ne _ hx₀ (Ne.symm hi)]
    exact I.zero_mem

abbrev K := RatFunc (ZMod 2)
noncomputable abbrev t : K := RatFunc.X
noncomputable def f : K[X] := X ^ 2 - C t

theorem f_degree : f.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C

-- The degree of a nonzero square in the rational function field is even.
theorem f_irreducible : Irreducible f := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [f_degree]
    decide
  · intro x hx
    have hsq : x ^ 2 = t := by
      apply sub_eq_zero.mp
      simpa [Polynomial.IsRoot, f] using hx
    have ht : t ≠ 0 := RatFunc.X_ne_zero
    have hx₀ : x ≠ 0 := by
      rintro rfl
      exact ht (hsq.symm.trans (zero_pow (by decide : (2 : ℕ) ≠ 0)))
    rw [pow_two] at hsq
    have hd := RatFunc.intDegree_mul hx₀ hx₀
    rw [hsq, RatFunc.intDegree_X] at hd
    omega

-- The quotient by the square of f maps onto the field defined by f.
abbrev A := AdjoinRoot (f ^ 2)
abbrev E := AdjoinRoot f

theorem f_ne_zero : f ≠ 0 := f_irreducible.ne_zero

instance : FiniteDimensional K A := (AdjoinRoot.powerBasis (pow_ne_zero 2 f_ne_zero)).finite

noncomputable def projection : A →+* E :=
  AdjoinRoot.lift (AdjoinRoot.of f) (AdjoinRoot.root f) (by
    rw [Polynomial.eval₂_pow, AdjoinRoot.eval₂_root, zero_pow (by decide : (2 : ℕ) ≠ 0)])

theorem projection_mk (g : K[X]) :
    projection (AdjoinRoot.mk (f ^ 2) g) = AdjoinRoot.mk f g := by
  rw [projection, AdjoinRoot.lift_mk, ← AdjoinRoot.aeval_eq]
  rfl

theorem projection_surjective : Function.Surjective projection := by
  intro x
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  exact ⟨AdjoinRoot.mk (f ^ 2) g, projection_mk g⟩

theorem radical_le_ker {k B D : Type*} [Field k] [CommRing B] [Algebra k B] [Field D]
    (π : B →+* D) (hπ : Function.Surjective π) :
    gradedJacobsonRadical (zeroGrading k B) ≤ RingHom.ker π := by
  have hm := RingHom.ker_isMaximal_of_surjective π hπ
  apply sInf_le
  refine ⟨zeroGrading_homogeneous _, hm.ne_top, ?_⟩
  intro L _ hL
  exact hm.out.2 L hL

theorem ker_square_zero (x : A) (hx : projection x = 0) :
    x ^ 2 = 0 := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [projection_mk] at hx
  have hdvd := AdjoinRoot.mk_eq_zero.mp hx
  rw [← map_pow]
  exact AdjoinRoot.mk_eq_zero.mpr (pow_dvd_pow_of_dvd hdvd 2)

theorem square_zero_mem_radical {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    (x : B) (hx : x ^ 2 = 0) : x ∈ gradedJacobsonRadical (zeroGrading k B) := by
  apply Ideal.mem_sInf.mpr
  intro I hI
  obtain ⟨_, hproper, hmax⟩ := hI
  have hm : I.IsMaximal :=
    ⟨⟨hproper, fun L hL => hmax L (zeroGrading_homogeneous L) hL⟩⟩
  apply hm.isPrime.mem_of_pow_mem 2
  rw [hx]
  exact I.zero_mem

theorem obstruction_nonzero : AdjoinRoot.mk (f ^ 2) f ≠ 0 := by
  intro h
  have hd := Polynomial.natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp h) f_ne_zero
  rw [Polynomial.natDegree_pow, f_degree] at hd
  omega

theorem obstruction_sq_zero : (AdjoinRoot.mk (f ^ 2) f) ^ 2 = 0 := by
  rw [← map_pow]
  exact AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)

theorem obstruction_eq :
    AdjoinRoot.mk (f ^ 2) f = (AdjoinRoot.root (f ^ 2)) ^ 2 - algebraMap K A t := by
  change AdjoinRoot.mk (f ^ 2) (X ^ 2 - C t) = _
  rw [map_sub, map_pow]
  rfl

universe u v

theorem finite_lift :
    letI : Algebra (ULift.{u} K) (ULift.{v} A) := ULift.algebra' K _
    FiniteDimensional (ULift.{u} K) (ULift.{v} A) := by
  let : Algebra (ULift.{u} K) (ULift.{v} A) := ULift.algebra' K _
  have : Module.Finite K (ULift.{v} A) := Module.Finite.equiv ULift.algEquiv.symm.toLinearEquiv
  let : IsScalarTower K (ULift.{u} K) (ULift.{v} A) :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := ULift.{u} K) (A := ULift.{v} A)
      fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite K _ _

end OMA.Mo477425

open OMA.Mo477425 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477425.main) := by
  intro h
  -- Lift the field and the algebra independently to the universes of the claim.
  let k := ULift K
  let B := ULift A
  let : Algebra k B := ULift.algebra' K B
  have : FiniteDimensional k B := finite_lift
  obtain ⟨S, hS⟩ := h k B (zeroGrading k B) (fun _ => inferInstance)
  let r : B := ⟨AdjoinRoot.root (f ^ 2)⟩
  let J := OMA.S_mo_477425.gradedJacobsonRadical (zeroGrading k B)
  have hr : r ∈ S.toSubmodule ⊔ (J : Submodule B B).restrictScalars k := by
    rw [hS.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨s, hs, z, hz, hsz⟩ := Submodule.mem_sup.mp hr
  have hz₂ : z ^ 2 = 0 := by
    let : Fact (Irreducible f) := ⟨f_irreducible⟩
    let π : B →+* E := projection.comp ULift.ringEquiv.toRingHom
    have hπ : Function.Surjective π :=
      projection_surjective.comp ULift.ringEquiv.surjective
    have hz' : π z = 0 := RingHom.mem_ker.mp (radical_le_ker π hπ (show z ∈ J from hz))
    exact ULift.down_injective (ker_square_zero z.down hz')
  have h₂ : (2 : B) = 0 := by
    rw [← map_ofNat (algebraMap k B)]
    rw [show (2 : k) = 0 from CharP.cast_eq_zero k 2]
    exact map_zero _
  -- Replacing the root by its component in S preserves its square.
  have hrsq : r ^ 2 = s ^ 2 := by rw [← hsz, add_sq, h₂, zero_mul, zero_mul, add_zero, hz₂, add_zero]
  let q : B := ⟨AdjoinRoot.mk (f ^ 2) f⟩
  have hq : q = r ^ 2 - algebraMap k B (ULift.up t) := ULift.down_injective obstruction_eq
  have hq₂ : q ^ 2 = 0 := ULift.down_injective obstruction_sq_zero
  have hqS : q ∈ S.toSubmodule := by
    change q ∈ S
    rw [hq, hrsq]
    exact S.sub_mem (S.pow_mem hs 2) (S.algebraMap_mem _)
  have hqJ : q ∈ (J : Submodule B B).restrictScalars k := square_zero_mem_radical q hq₂
  exact obstruction_nonzero (congrArg ULift.down (Submodule.disjoint_def.mp hS.disjoint q hqS hqJ))
