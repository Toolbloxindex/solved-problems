# Lean 4 Verification Report: Settling Hagendorf-Fendley Conjecture 2 for the Periodic Spin-1/2 XYZ Chain

## 1. Executive Summary

This Lean 4 formalization gives a complete, machine-checked, unconditional proof of **Conjecture 2** of Christian Hagendorf and Paul Fendley, *The Eight-Vertex Model and Lattice Supersymmetry*, *J. Stat. Phys.* **146**(6) (2012), 1122-1155 (`arXiv:1109.4090v1`, p. 1133):

For **every** odd chain length $N \ge 1$ and **both** spin-flip parity sectors $s = \pm 1$, the characteristic polynomial of the periodic spin-1/2 XYZ Hamiltonian restricted to the zero-momentum reflection-odd subspace $V_{N,s}^-$ divides the characteristic polynomial restricted to the zero-momentum reflection-even subspace $V_{N,s}^+$ universally in $\mathbb{Q}[J_x, J_y, J_z][\lambda]$ (and over every commutative $\mathbb{Q}$-algebra $R$, including all $(J_x, J_y, J_z, E_0) \in \mathbb{C}^4$ and the entire supersymmetric locus $J_x J_y + J_x J_z + J_y J_z = 0$), with monic quotient of exact degree $2^{(N-1)/2} = \dim V_{N,s}^+ - \dim V_{N,s}^-$.

Reference manuscript: Zenodo DOI `10.5281/zenodo.25006045`.

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/Audit.lean` |
| Total Library LOC (5 `.lean` files) | `7,416` LOC (`7,552` LOC including `scripts/Audit.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `58.15s` (`3,410` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/Audit.lean`) | `4.22s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `62.36s` |
| Kernel Axioms (`#print axioms`, 22 declarations) | Strictly `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `set_option`) | `0` hits across all library files |
| Unicode Em Dash (`U+2014`) Scan | `0` hits across all `.lean` and `.md` files |

Every step of the argument is proved from first principles over the exact $2^N$-dimensional spin space `(Fin N -> Bool) -> R`, with no axiomatized Baxter/Yang-Baxter relations, Jordan-Wigner identities, or representation theory.

---

## 2. Reproducing the Verification

From the project root directory (with `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 lake build HagendorfFendley --offline
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/Audit.lean
```

Note: `lakefile.toml` sets `moreLeanArgs = ["-DwarningAsError=true"]` on the `HagendorfFendley` library target. When reproducing against a freshly fetched Mathlib cache instead of a local mirror, remove the `packagesDir` override in `lakefile.toml` and drop `--offline`.

---

## 3. Module Inventory & LOC

| File | LOC | Mathematical Role |
|---|---:|---|
| `HagendorfFendley/SpinChain.lean` | 1,973 | $2^N$-dimensional spin-1/2 configuration space `Config N = Fin N -> Bool`, exact Pauli operators (`sigmaX`, `sigmaYComplex`, `sigmaZ`), periodic XYZ Hamiltonian `xyzHamiltonian` (verified equal to $-\frac{1}{2}\sum_j (J_x \sigma_j^x \sigma_{j+1}^x + J_y \sigma_j^y \sigma_{j+1}^y + J_z \sigma_j^z \sigma_{j+1}^z) + E_0 I$ over $\mathbb{C}$), cyclic translation $T_N$, spatial reflection $P_N$, spin-flip parity $S_N$, all symmetry commutation relations, canonical necklace/bracelet indexing (`IdxPlus`, `IdxMinus`, `Palindrome`), exact dimension gap theorem (`finrank_VPlus_eq_finrank_VMinus_add`), invariant subspaces `VPlus`/`VMinus`, explicit basis projections (`restrictPlusMat`, `restrictMinusMat`, `restrictMinusToPlusMat`), and `charpoly_xyzRestrictPlus`/`Minus`. |
| `HagendorfFendley/TransferMatrix.lean` | 1,216 | Eight-vertex local weights `rEntry`, monodromy matrix `monodromyMatrix`, auxiliary-trace transfer matrix `transferMatrix`, cyclic path-sum formula (`transferMatrix_apply_cyclic`), eight-vertex coupling map `phiCoupling`, kernel-checked 64-case $8 \times 8$ polynomial divergence identity (`local_divergence_identity`), cyclic telescoping proof of `[H_N, \tau_N] = 0` (`xyzHamiltonian_comm_transferMatrix`), parity-odd intertwiner `parityOddTransfer` ($X_N = \tau_N - P_N \tau_N P_N$), and exact sector intertwining (`restrict_xyz_intertwine_parityOddTransfer`). |
| `HagendorfFendley/FreeFermion.lean` | 3,436 | Explicit Jordan-Wigner fermion operators (`jwC`, `jwCdag`, CAR relations), gauged free-fermion monodromy `wFull` matching `transferMatrix` on the free-fermion locus $a = 1, b = t, c = \gamma, d = 0$ ($\gamma^2 = 1 + t^2$), exact diagonalization on twisted momentum Slater states (`transferMatrix_slater`), Slater determinant expansion (`slater_apply_det`, `expand_in_slaterFinset`), translation and reflection action (`translation_slater`, `reflection_slater`, `reflection_slaterFinset_symmetric`), non-cancellation of opposite-momentum eigenvalue differences for reflection-asymmetric states (`twistRoot_sq_injective`, `asymmetric_root_poly_ne_zero`), and existence of a real point $t_* \in (0, 1)$ where $X_N$ is injective on $V_{N,s}^-$ for every odd $N \ge 1$ and both $s$ (`exists_freeFermion_point_injective`, `exists_freeFermion_restrict_injective`). |
| `HagendorfFendley/MainTheorem.lean` | 787 | Linear-algebraic generic injection to monic characteristic polynomial divisibility descent (`exists_nonzero_minor_of_injective`, `charpoly_dvd_of_intertwine_injective`, `charpoly_dvd_descent`), surjectivity of $\Phi : \mathbb{C}^4 \to \mathbb{C}^3$ (`phiCoupling_surjective_complex`) and injectivity of $\Phi^* : \mathbb{Q}[J_x, J_y, J_z] \hookrightarrow \mathbb{Q}[a, b, c, d]$ (`phiPullback_injective`), scalar-shift invariance (`charpoly_add_smul_one`, `charpoly_dvd_shift_E0`), **Headline Theorem 1** (`theorem_1_conjecture_2_charpoly_dvd`, `theorem_1_conjecture_2_universal_E0`, `theorem_1_conjecture_2_all_rings`, `theorem_1_conjecture_2_domain`), **Complex & Supersymmetric Corollaries** (`corollary_complex_all_couplings`, `corollary_supersymmetric_locus`), and concrete verified controls for $N = 3, 5, 7$ (`control_N3`, `control_N5`, `control_N7`, `chiralWitness7_mem`). |
| `HagendorfFendley.lean` | 4 | Root library aggregator importing all four modules. |
| `scripts/Audit.lean` | 136 | Independent `#print axioms` audit on 22 declarations plus 8 explicit statement and non-vacuity type-pinning checks. |
| **Total** | **7,552** | (`7,416` library LOC + `136` audit script LOC) |

---

## 4. Exact Core Definitions

### 4.1 Periodic Spin-1/2 XYZ Hamiltonian & Invariant Subspaces (`HagendorfFendley/SpinChain.lean`)

```lean
def xyzHamiltonian {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N]
    (Jx Jy Jz E0 : R) : Matrix (Config N) (Config N) R :=
  (algebraMap ℚ R (-(1 / 2 : ℚ))) • xyzHamiltonianRaw N Jx Jy Jz + E0 • 1

lemma xyzHamiltonian_complex_eq_pauli (N : ℕ) [NeZero N] (Jx Jy Jz E0 : ℂ) :
    xyzHamiltonian N Jx Jy Jz E0 =
      (-(1 / 2 : ℂ)) • (∑ j : Fin N,
        (Jx • (sigmaX ℂ j * sigmaX ℂ (j + 1)) +
         Jy • (sigmaYComplex j * sigmaYComplex (j + 1)) +
         Jz • (sigmaZ ℂ j * sigmaZ ℂ (j + 1)))) + E0 • 1

def VPlus (R : Type*) [CommRing R] (N : ℕ) [NeZero N] (s : Bool) :
    Submodule R (SpinSpace R N) where
  carrier := { v | translationMatrix R N *ᵥ v = v ∧
                   spinParityMatrix R N *ᵥ v = paritySign R s • v ∧
                   reflectionMatrix R N *ᵥ v = v }

def VMinus (R : Type*) [CommRing R] (N : ℕ) [NeZero N] (s : Bool) :
    Submodule R (SpinSpace R N) where
  carrier := { v | translationMatrix R N *ᵥ v = v ∧
                   spinParityMatrix R N *ᵥ v = paritySign R s • v ∧
                   reflectionMatrix R N *ᵥ v = -v }
```

### 4.2 Eight-Vertex Transfer Matrix, Coupling Map & Parity-Odd Intertwiner (`HagendorfFendley/TransferMatrix.lean`)

```lean
def transferMatrix {R : Type*} [Ring R] (N : ℕ) (a b c d : R) :
    Matrix (Config N) (Config N) R :=
  Matrix.of fun σ τ => ∑ a0 : Bool, monodromyMatrix N a b c d (a0, σ) (a0, τ)

def phiCoupling {R : Type*} [CommRing R] [Algebra ℚ R] (a b c d : R) : R × R × R :=
  (a * b + c * d, a * b - c * d,
    algebraMap ℚ R (1 / 2 : ℚ) * (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2))

def parityOddTransfer {R : Type*} [Ring R] (N : ℕ) (a b c d : R) :
    Matrix (Config N) (Config N) R :=
  transferMatrix N a b c d -
    reflectionMatrix R N * transferMatrix N a b c d * reflectionMatrix R N
```

---

## 5. Exact Headline Theorem Signatures (`HagendorfFendley/MainTheorem.lean`)

### Theorem 1 (Universal Polynomial Characteristic Polynomial Divisibility)

```lean
theorem theorem_1_conjecture_2_charpoly_dvd (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool)
    (E0 : MvPolynomial (Fin 3) ℚ := 0) :
    let R3 := MvPolynomial (Fin 3) ℚ
    let Jx : R3 := MvPolynomial.X 0
    let Jy : R3 := MvPolynomial.X 1
    let Jz : R3 := MvPolynomial.X 2
    Module.finrank R3 (VPlus R3 N s) = Module.finrank R3 (VMinus R3 N s) + 2 ^ ((N - 1) / 2) ∧
    (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ∣
      (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0)) ∧
    ∃ Q : Polynomial R3,
      Q.Monic ∧ Q.natDegree = 2 ^ ((N - 1) / 2) ∧
      LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0) =
        LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0) * Q

theorem theorem_1_conjecture_2_universal_E0 (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool) :
    let R4 := MvPolynomial (Fin 4) ℚ
    (LinearMap.charpoly (xyzRestrictMinus N s (MvPolynomial.X 0 : R4) (MvPolynomial.X 1)
      (MvPolynomial.X 2) (MvPolynomial.X 3))) ∣
    (LinearMap.charpoly (xyzRestrictPlus N s (MvPolynomial.X 0 : R4) (MvPolynomial.X 1)
      (MvPolynomial.X 2) (MvPolynomial.X 3)))

theorem theorem_1_conjecture_2_all_rings {R : Type*} [CommRing R] [Algebra ℚ R]
    (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool) (Jx Jy Jz E0 : R) :
    (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ∣
    (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0))
```

### Corollaries (All Complex Couplings & Supersymmetric Locus)

```lean
theorem corollary_complex_all_couplings (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool)
    (Jx Jy Jz E0 : ℂ) :
    Module.finrank ℂ (VPlus ℂ N s) = Module.finrank ℂ (VMinus ℂ N s) + 2 ^ ((N - 1) / 2) ∧
    (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ∣
      (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0)) ∧
    ∀ E : ℂ,
      Polynomial.rootMultiplicity E (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ≤
      Polynomial.rootMultiplicity E (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0))

theorem corollary_supersymmetric_locus (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool) (ζ : ℂ) :
    let Jx : ℂ := 1 + ζ
    let Jy : ℂ := 1 - ζ
    let Jz : ℂ := (ζ ^ 2 - 1) / 2
    let E0 : ℂ := (N : ℂ) * (3 + ζ ^ 2) / 4
    Jx * Jy + Jx * Jz + Jy * Jz = 0 ∧
    (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ∣
      (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0)) ∧
    ∀ E : ℂ,
      Polynomial.rootMultiplicity E (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ≤
      Polynomial.rootMultiplicity E (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0))
```

### Concrete Verified Controls ($N = 3, 5, 7$)

```lean
theorem control_N3 (s : Bool) :
    let R3 := MvPolynomial (Fin 3) ℚ
    Module.finrank R3 (VPlus R3 3 s) = 2 ∧
    Module.finrank R3 (VMinus R3 3 s) = 0 ∧
    (LinearMap.charpoly (xyzRestrictMinus 3 s (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0)) ∣
    (LinearMap.charpoly (xyzRestrictPlus 3 s (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0))

theorem control_N5 (s : Bool) :
    let R3 := MvPolynomial (Fin 3) ℚ
    Module.finrank R3 (VPlus R3 5 s) = 4 ∧
    Module.finrank R3 (VMinus R3 5 s) = 0 ∧
    (LinearMap.charpoly (xyzRestrictMinus 5 s (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0)) ∣
    (LinearMap.charpoly (xyzRestrictPlus 5 s (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0))

theorem control_N7 (s : Bool) :
    let R3 := MvPolynomial (Fin 3) ℚ
    Module.finrank R3 (VPlus R3 7 s) = 9 ∧
    Module.finrank R3 (VMinus R3 7 s) = 1 ∧
    (LinearMap.charpoly (xyzRestrictMinus 7 s (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0)) ∣
    (LinearMap.charpoly (xyzRestrictPlus 7 s (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0))
```

---

## 6. Verbatim `#print axioms` Output & Clean Rebuild Log

After `rm -rf .lake/build`, running `LEAN_NUM_THREADS=2 lake build HagendorfFendley --offline` (`58.15s`, `3,410` jobs) followed by `LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/Audit.lean` (`4.22s`) exited with code `0`, `0` errors, and `0` warnings:

```text
Build completed successfully (3410 jobs).
'HagendorfFendley.theorem_1_conjecture_2_charpoly_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.theorem_1_conjecture_2_universal_E0' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.theorem_1_conjecture_2_all_rings' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.theorem_1_conjecture_2_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.corollary_complex_all_couplings' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.corollary_supersymmetric_locus' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.control_N3' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.control_N5' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.control_N7' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.card_idxPlus_eq_card_idxMinus_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.finrank_VPlus_eq_finrank_VMinus_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.local_divergence_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.xyzHamiltonian_comm_transferMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.restrict_xyz_intertwine_parityOddTransfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.transferMatrix_slater' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.slater_apply_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.reflection_slaterFinset_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.exists_freeFermion_point_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.exists_freeFermion_restrict_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.charpoly_dvd_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.phiCoupling_surjective_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
'HagendorfFendley.phiPullback_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Concrete non-vacuity checks compiled inside `scripts/Audit.lean`:
- **$N = 3$ (both spin parities `s = false, true`):** `finrank VPlus = 2`, `finrank VMinus = 0`, universal polynomial divisibility over $\mathbb{Q}[J_x, J_y, J_z][\lambda]$.
- **$N = 5$ (both spin parities `s = false, true`):** `finrank VPlus = 4`, `finrank VMinus = 0`, universal polynomial divisibility over $\mathbb{Q}[J_x, J_y, J_z][\lambda]$.
- **$N = 7$ (first non-trivial reflection-odd chain, both spin parities `s = false, true`):** `finrank VPlus = 9`, `finrank VMinus = 1`, explicit chiral canonical representatives `chiralWitness7 true = 1101000` (code `11 < 13`) and `chiralWitness7 false = 1110100` (code `23 < 29`) verified by kernel reduction (`decide`), confirming strictly non-vacuous divisibility of a degree-1 polynomial into a degree-9 polynomial with monic degree-8 quotient over $\mathbb{Q}[J_x, J_y, J_z][\lambda]$.
