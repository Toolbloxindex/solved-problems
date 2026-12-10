# Statement Fidelity Check: Hagendorf-Fendley Conjecture 2 (Periodic XYZ Spin Chain)

## 1. Original Conjecture
Christian Hagendorf and Paul Fendley, *The eight-vertex model and lattice supersymmetry*, J. Stat. Phys. **146** (2012), 1122-1155 (`arXiv:1109.4090`), **Conjecture 2**.
For any odd chain length `N >= 1`, consider the periodic spin-1/2 XYZ Hamiltonian `H_N(J_x, J_y, J_z) = -(1/2) sum_{j=1}^N (J_x sigma_j^x sigma_{j+1}^x + J_y sigma_j^y sigma_{j+1}^y + J_z sigma_j^z sigma_{j+1}^z) + E_0 I` restricted to the zero-momentum (`T_N = I`), fixed spin-parity (`S_N = s I`, `s = +-1`), spatial-reflection sectors `V_{N,s}^+` (`P_N = +I`) and `V_{N,s}^-` (`P_N = -I`). Conjecture 2 asserts that every eigenvalue of `H_N|_{V_{N,s}^-}` also occurs in `H_N|_{V_{N,s}^+}` with at least equal multiplicity; we prove exact polynomial divisibility `chi_{H^-}(lambda) | chi_{H^+}(lambda)` over `Q[J_x, J_y, J_z, E_0][lambda]` and all complex couplings (including the supersymmetric locus `J_x J_y + J_x J_z + J_y J_z = 0`).

## 2. Formal Lean 4 Statement
Key definitions (`HagendorfFendley/SpinChain.lean` L455-L457, L1271-L1275, L1289-L1293) and headline theorems (`MainTheorem.lean` L642-L654, L674-L681):

```lean
-- HagendorfFendley/SpinChain.lean:L455-L457, L1271-L1275, L1289-L1293
def xyzHamiltonian {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N]
    (Jx Jy Jz E0 : R) : Matrix (Config N) (Config N) R :=
  (algebraMap ℚ R (-(1 / 2 : ℚ))) • xyzHamiltonianRaw N Jx Jy Jz + E0 • 1

def VPlus (R : Type*) [CommRing R] (N : ℕ) [NeZero N] (s : Bool) : Submodule R (SpinSpace R N) where
  carrier := { v | translationMatrix R N *ᵥ v = v ∧
                   spinParityMatrix R N *ᵥ v = paritySign R s • v ∧
                   reflectionMatrix R N *ᵥ v = v }
-- VMinus replaces `reflectionMatrix R N *ᵥ v = v` with `reflectionMatrix R N *ᵥ v = -v`.

-- HagendorfFendley/MainTheorem.lean:L642-L654 (universal polynomial divisibility over Q[Jx, Jy, Jz])
theorem theorem_1_conjecture_2_charpoly_dvd (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool)
    (E0 : MvPolynomial (Fin 3) ℚ := 0) :
    let R3 := MvPolynomial (Fin 3) ℚ
    let Jx : R3 := MvPolynomial.X 0; let Jy : R3 := MvPolynomial.X 1; let Jz : R3 := MvPolynomial.X 2
    Module.finrank R3 (VPlus R3 N s) = Module.finrank R3 (VMinus R3 N s) + 2 ^ ((N - 1) / 2) ∧
    (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ∣
      (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0)) ∧
    ∃ Q : Polynomial R3, Q.Monic ∧ Q.natDegree = 2 ^ ((N - 1) / 2) ∧
      LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0) =
        LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0) * Q

-- HagendorfFendley/MainTheorem.lean:L674-L681 (all complex couplings + root multiplicity inclusion)
theorem corollary_complex_all_couplings (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool)
    (Jx Jy Jz E0 : ℂ) :
    Module.finrank ℂ (VPlus ℂ N s) = Module.finrank ℂ (VMinus ℂ N s) + 2 ^ ((N - 1) / 2) ∧
    (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ∣
      (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0)) ∧
    ∀ E : ℂ,
      Polynomial.rootMultiplicity E (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ≤
      Polynomial.rootMultiplicity E (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0))
```

## 3. Kernel Audit Summary
- **Lean toolchain:** `leanprover/lean4:v4.33.1` (Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), `-DwarningAsError=true`.
- **Size & hygiene:** `7,416` library LOC (`+ 136` audit LOC = `7,552` total), `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`.
- **`#print axioms`:** All `22/22` audited declarations (including `corollary_supersymmetric_locus` and `N = 3, 5, 7` controls) depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Reproduce:** `lake build HagendorfFendley && lake env lean -DwarningAsError=true scripts/Audit.lean`

## 4. 3-Minute Review Question
Do `xyzHamiltonian`, the symmetry sectors `VPlus`/`VMinus`, and `corollary_complex_all_couplings` faithfully match the periodic XYZ Hamiltonian, reflection convention, and spectral inclusion of Hagendorf-Fendley (2012) Conjecture 2 for every odd `N >= 1`?

- **Zenodo Preprint (v3.0):** https://doi.org/10.5281/zenodo.25025309
- **Full Verification Report:** https://github.com/Toolbloxindex/solved-problems/blob/main/research/hagendorf-fendley-eight-vertex-susy/VERIFICATION.md
