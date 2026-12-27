module

public import HagendorfFendley

/-!
# Reflection-Odd Spectra Lie in Reflection-Even Spectra in Odd Periodic XYZ Chains

Complete proofs of the five exported results from Zenodo DOI 10.5281/zenodo.24991490,
delegating to the `HagendorfFendley` library.
-/

@[expose] public section

open HagendorfFendley

/-- Theorem 1 (universal polynomial form): over `ℚ[J_x, J_y, J_z]` for every odd `N ≥ 1` and
both spin-parity sectors `s`, the sectors `V_{N,s}^+` and `V_{N,s}^-` are free finite-rank
`H_N`-invariant submodules with dimension gap `2^((N - 1) / 2)`, and the reflection-odd
characteristic polynomial divides the reflection-even characteristic polynomial with monic
quotient of degree `2^((N - 1) / 2)`. -/
theorem hagendorf_fendley_theorem_1_charpoly_dvd (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool)
    (E0 : MvPolynomial (Fin 3) ℚ := 0) :
    let R3 := MvPolynomial (Fin 3) ℚ
    let Jx : R3 := MvPolynomial.X 0
    let Jy : R3 := MvPolynomial.X 1
    let Jz : R3 := MvPolynomial.X 2
    ∃ (_ : Module.Free R3 (VPlus R3 N s)) (_ : Module.Finite R3 (VPlus R3 N s))
      (_ : Module.Free R3 (VMinus R3 N s)) (_ : Module.Finite R3 (VMinus R3 N s))
      (hPlus : ∀ v ∈ VPlus R3 N s, (xyzHamiltonian N Jx Jy Jz E0).mulVecLin v ∈ VPlus R3 N s)
      (hMinus : ∀ v ∈ VMinus R3 N s, (xyzHamiltonian N Jx Jy Jz E0).mulVecLin v ∈ VMinus R3 N s),
      Module.finrank R3 (VPlus R3 N s) = Module.finrank R3 (VMinus R3 N s) + 2 ^ ((N - 1) / 2) ∧
      (LinearMap.charpoly ((xyzHamiltonian N Jx Jy Jz E0).mulVecLin.restrict hMinus)) ∣
        (LinearMap.charpoly ((xyzHamiltonian N Jx Jy Jz E0).mulVecLin.restrict hPlus)) ∧
      ∃ Q : Polynomial R3,
        Q.Monic ∧ Q.natDegree = 2 ^ ((N - 1) / 2) ∧
        LinearMap.charpoly ((xyzHamiltonian N Jx Jy Jz E0).mulVecLin.restrict hPlus) =
          LinearMap.charpoly ((xyzHamiltonian N Jx Jy Jz E0).mulVecLin.restrict hMinus) * Q :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    mapsTo_VPlus_of_comm _
      (xyzHamiltonian_comm_translation N _ _ _ E0)
      (xyzHamiltonian_comm_spinParity N _ _ _ E0)
      (xyzHamiltonian_comm_reflection N _ _ _ E0),
    mapsTo_VMinus_of_comm _
      (xyzHamiltonian_comm_translation N _ _ _ E0)
      (xyzHamiltonian_comm_spinParity N _ _ _ E0)
      (xyzHamiltonian_comm_reflection N _ _ _ E0),
    theorem_1_conjecture_2_charpoly_dvd N hN s E0⟩

/-- Universal 4-indeterminate polynomial divisibility over `ℚ[J_x, J_y, J_z, E_0]`. -/
theorem hagendorf_fendley_theorem_1_universal_E0 (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool) :
    let R4 := MvPolynomial (Fin 4) ℚ
    let H := xyzHamiltonian N (MvPolynomial.X 0 : R4) (MvPolynomial.X 1)
      (MvPolynomial.X 2) (MvPolynomial.X 3)
    ∃ (_ : Module.Free R4 (VPlus R4 N s)) (_ : Module.Finite R4 (VPlus R4 N s))
      (_ : Module.Free R4 (VMinus R4 N s)) (_ : Module.Finite R4 (VMinus R4 N s))
      (hPlus : ∀ v ∈ VPlus R4 N s, H.mulVecLin v ∈ VPlus R4 N s)
      (hMinus : ∀ v ∈ VMinus R4 N s, H.mulVecLin v ∈ VMinus R4 N s),
      (LinearMap.charpoly (H.mulVecLin.restrict hMinus)) ∣
        (LinearMap.charpoly (H.mulVecLin.restrict hPlus)) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    mapsTo_VPlus_of_comm _
      (xyzHamiltonian_comm_translation N _ _ _ _)
      (xyzHamiltonian_comm_spinParity N _ _ _ _)
      (xyzHamiltonian_comm_reflection N _ _ _ _),
    mapsTo_VMinus_of_comm _
      (xyzHamiltonian_comm_translation N _ _ _ _)
      (xyzHamiltonian_comm_spinParity N _ _ _ _)
      (xyzHamiltonian_comm_reflection N _ _ _ _),
    theorem_1_conjecture_2_universal_E0 N hN s⟩

section
attribute [-instance] HagendorfFendley.instModuleFreeVPlus
  HagendorfFendley.instModuleFiniteVPlus HagendorfFendley.instModuleFreeVMinus
  HagendorfFendley.instModuleFiniteVMinus Module.free_of_finite_type_torsion_free'

/-- Complex coupling corollary: for every odd `N ≥ 1`, both spin parities `s`, and arbitrary
complex couplings `(J_x, J_y, J_z, E_0) ∈ ℂ^4`, the dimension gap, characteristic polynomial
divisibility, and algebraic eigenvalue multiplicity inclusion hold. -/
theorem hagendorf_fendley_corollary_complex_all_couplings (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool)
    (Jx Jy Jz E0 : ℂ) :
    let H := xyzHamiltonian N Jx Jy Jz E0
    ∃ (hPlus : ∀ v ∈ VPlus ℂ N s, H.mulVecLin v ∈ VPlus ℂ N s)
      (hMinus : ∀ v ∈ VMinus ℂ N s, H.mulVecLin v ∈ VMinus ℂ N s),
      Module.finrank ℂ (VPlus ℂ N s) = Module.finrank ℂ (VMinus ℂ N s) + 2 ^ ((N - 1) / 2) ∧
      (LinearMap.charpoly (H.mulVecLin.restrict hMinus)) ∣
        (LinearMap.charpoly (H.mulVecLin.restrict hPlus)) ∧
      ∀ E : ℂ,
        Polynomial.rootMultiplicity E (LinearMap.charpoly (H.mulVecLin.restrict hMinus)) ≤
        Polynomial.rootMultiplicity E (LinearMap.charpoly (H.mulVecLin.restrict hPlus)) :=
  ⟨mapsTo_VPlus_of_comm _
      (xyzHamiltonian_comm_translation N Jx Jy Jz E0)
      (xyzHamiltonian_comm_spinParity N Jx Jy Jz E0)
      (xyzHamiltonian_comm_reflection N Jx Jy Jz E0),
    mapsTo_VMinus_of_comm _
      (xyzHamiltonian_comm_translation N Jx Jy Jz E0)
      (xyzHamiltonian_comm_spinParity N Jx Jy Jz E0)
      (xyzHamiltonian_comm_reflection N Jx Jy Jz E0),
    corollary_complex_all_couplings N hN s Jx Jy Jz E0⟩

/-- Supersymmetric locus specialization (Hagendorf-Fendley Conjecture 2, J. Stat. Phys. 2012):
along `J_x = 1 + ζ`, `J_y = 1 - ζ`, `J_z = (ζ^2 - 1)/2`, `E_0 = N(3 + ζ^2)/4`, the couplings
satisfy `J_x J_y + J_x J_z + J_y J_z = 0` and reflection-odd eigenvalues lie in the
reflection-even spectrum with at least equal algebraic multiplicity. -/
theorem hagendorf_fendley_corollary_supersymmetric_locus (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool)
    (ζ : ℂ) :
    let Jx : ℂ := 1 + ζ
    let Jy : ℂ := 1 - ζ
    let Jz : ℂ := (ζ ^ 2 - 1) / 2
    let E0 : ℂ := (N : ℂ) * (3 + ζ ^ 2) / 4
    let H := xyzHamiltonian N Jx Jy Jz E0
    ∃ (hPlus : ∀ v ∈ VPlus ℂ N s, H.mulVecLin v ∈ VPlus ℂ N s)
      (hMinus : ∀ v ∈ VMinus ℂ N s, H.mulVecLin v ∈ VMinus ℂ N s),
      Jx * Jy + Jx * Jz + Jy * Jz = 0 ∧
      (LinearMap.charpoly (H.mulVecLin.restrict hMinus)) ∣
        (LinearMap.charpoly (H.mulVecLin.restrict hPlus)) ∧
      ∀ E : ℂ,
        Polynomial.rootMultiplicity E (LinearMap.charpoly (H.mulVecLin.restrict hMinus)) ≤
        Polynomial.rootMultiplicity E (LinearMap.charpoly (H.mulVecLin.restrict hPlus)) :=
  ⟨mapsTo_VPlus_of_comm _
      (xyzHamiltonian_comm_translation N _ _ _ _)
      (xyzHamiltonian_comm_spinParity N _ _ _ _)
      (xyzHamiltonian_comm_reflection N _ _ _ _),
    mapsTo_VMinus_of_comm _
      (xyzHamiltonian_comm_translation N _ _ _ _)
      (xyzHamiltonian_comm_spinParity N _ _ _ _)
      (xyzHamiltonian_comm_reflection N _ _ _ _),
    corollary_supersymmetric_locus N hN s ζ⟩

end

/-- Concrete non-vacuous control at `N = 7`: `dim V_{7,s}^+ = 9`, `dim V_{7,s}^- = 1`, and
universal characteristic polynomial divisibility over `ℚ[J_x, J_y, J_z][λ]`. -/
theorem hagendorf_fendley_control_N7 (s : Bool) :
    let R3 := MvPolynomial (Fin 3) ℚ
    let H := xyzHamiltonian 7 (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0
    ∃ (_ : Module.Free R3 (VPlus R3 7 s)) (_ : Module.Finite R3 (VPlus R3 7 s))
      (_ : Module.Free R3 (VMinus R3 7 s)) (_ : Module.Finite R3 (VMinus R3 7 s))
      (hPlus : ∀ v ∈ VPlus R3 7 s, H.mulVecLin v ∈ VPlus R3 7 s)
      (hMinus : ∀ v ∈ VMinus R3 7 s, H.mulVecLin v ∈ VMinus R3 7 s),
      Module.finrank R3 (VPlus R3 7 s) = 9 ∧
      Module.finrank R3 (VMinus R3 7 s) = 1 ∧
      (LinearMap.charpoly (H.mulVecLin.restrict hMinus)) ∣
        (LinearMap.charpoly (H.mulVecLin.restrict hPlus)) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    mapsTo_VPlus_of_comm _
      (xyzHamiltonian_comm_translation 7 _ _ _ 0)
      (xyzHamiltonian_comm_spinParity 7 _ _ _ 0)
      (xyzHamiltonian_comm_reflection 7 _ _ _ 0),
    mapsTo_VMinus_of_comm _
      (xyzHamiltonian_comm_translation 7 _ _ _ 0)
      (xyzHamiltonian_comm_spinParity 7 _ _ _ 0)
      (xyzHamiltonian_comm_reflection 7 _ _ _ 0),
    control_N7 s⟩

#print axioms hagendorf_fendley_theorem_1_charpoly_dvd
#print axioms hagendorf_fendley_theorem_1_universal_E0
#print axioms hagendorf_fendley_corollary_complex_all_couplings
#print axioms hagendorf_fendley_corollary_supersymmetric_locus
#print axioms hagendorf_fendley_control_N7
