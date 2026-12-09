# Verification Report: `shravan_morelli_sector_lengths` (Shravan-Morelli-Gühne-Imai Conjecture 3)

- **Target Manuscript:** `/srv/lts-research/campaigns/shravan-morelli-guhne-three-qubit-sector-lengths/RESULT-1.md` (Theorem 1, settling Conjecture 3 of Shravan Shravan, Simon Morelli, Otfried Gühne, and Satoya Imai, `arXiv:2309.09549v1`; Conjecture 1 in *Phys. Rev. A* **110**, 062419, 2024; Zenodo DOI `10.5281/zenodo.25009613`).
- **Project Root:** `/root/.gemini/antigravity-cli/brain/102c1cc0-7986-4f3a-9ab9-a33d79aefd87/scratch/lean-proto-shravan-morelli/`
- **Date:** 2026-12-09
- **Status:** **PASS** (100% machine-checked, 100% unconditional, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, 0 `unsafe`, 0 warnings under `-DwarningAsError=true`).

## 1. Build Environment and Reproducibility

- **Lean Toolchain (`lean-toolchain`):** `leanprover/lean4:v4.33.1`
- **Mathlib Revision (`lakefile.toml` / `lake-manifest.json`):** `0df444a360eaa60ab8c11dca51a86af692955474`
- **Offline Package Cache:** `packagesDir = "/srv/lts-research/lean/.lake/packages"` (built strictly with `--offline`, zero network access)
- **Strict Compiler Flags:** `moreLeanArgs = ["-DwarningAsError=true"]`
- **Resource Discipline:** `LEAN_NUM_THREADS=2 nice -n 10`

### Exact Verification Commands

1. **Clean Full Library Build:**
   ```bash
   export PATH="$HOME/.elan/bin:$PATH"
   cd /root/.gemini/antigravity-cli/brain/102c1cc0-7986-4f3a-9ab9-a33d79aefd87/scratch/lean-proto-shravan-morelli
   rm -rf .lake/build
   LEAN_NUM_THREADS=2 nice -n 10 lake build ShravanMorelli --offline
   ```
   - **Result:** Exit code `0`, `Build completed successfully (3202 jobs).`, **105s wall time** (`1m 45s`), 0 errors, 0 warnings.

2. **Non-Vacuity and Axiom Audit (`scripts/Audit.lean`):**
   ```bash
   export PATH="$HOME/.elan/bin:$PATH"
   cd /root/.gemini/antigravity-cli/brain/102c1cc0-7986-4f3a-9ab9-a33d79aefd87/scratch/lean-proto-shravan-morelli
   LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/Audit.lean
   ```
   - **Result:** Exit code `0`, **24s wall time**, 0 errors, 0 warnings; all 17 audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.

3. **Zero-Cheat Grep Check:**
   ```bash
   grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|set_option)\b' \
     ShravanMorelli.lean ShravanMorelli/ scripts/
   ```
   - **Result:** `0` matches.

## 2. File-by-File Module and LOC Summary

| File | Total LOC | Non-blank LOC | Defs/Structs | Lemmas/Theorems | Role |
|---|---:|---:|---:|---:|---|
| `ShravanMorelli.lean` | 5 | 5 | 0 | 0 | Root library importer |
| `ShravanMorelli/BlochCore.lean` | 1,251 | 1,077 | 37 | 120 | Reusable 1-, 2-, and 3-qubit Pauli matrices, Kronecker products (`kron2`, `kron3`), Pauli completeness and Parseval identities, density matrices, partial traces (`partialTraceBC`, `partialTraceA`), cyclic qubit permutations, real-valuedness of Hermitian traces (`trace_mul_im_eq_zero`), antiunitary spin reversal `J = (iY)^{\otimes 3} K`, and Frobenius inner-product Cauchy-Schwarz |
| `ShravanMorelli/PureStates.lean` | 867 | 817 | 8 | 38 | Section 2: pure-state purity identities (`s_A = 1 + 2 r_A^2 - r_B^2 - r_C^2`, `s_A + s_B + s_C = 3`), single-qubit spectral diagonalization, local-unitary marginal conjugation, Higuchi-Sudbery-Szulc polygon inequality (`r_A + r_B - r_C <= 1`), and pure-state signed sector-length bounds via an exact quartic sum-of-squares factorization |
| `ShravanMorelli/MixedStates.lean` | 1,057 | 994 | 10 | 44 | Section 3: Kramers pair states `Q(u)`, projection-peeling Kramers spectral decomposition (`exists_kramers_decomposition`), regular-tetrahedron Gram matrix (`v_i . v_j = 4 delta_{ij} - 1`), prefix means, Abel summation, total squared-norm bound `a^2 + b^2 + c^2 <= 3`, and directional Cauchy-Schwarz necessity for all mixed states |
| `ShravanMorelli/Attainment.lean` | 587 | 558 | 4 | 17 | Section 4: spherical boundary via 4-term Higuchi-Sudbery-Szulc pure state, planar facets via one-excitation endpoint mixtures with collinear diagonal correlation matrices, and interior/origin via radial scaling + mixing with `I / 8` |
| `ShravanMorelli/MainTheorem.lean` | 58 | 51 | 0 | 3 | Verbatim headline theorems: `three_qubit_sector_length_necessity`, `three_qubit_sector_length_sufficiency`, and `three_qubit_sector_length_region_iff` |
| **Library Subtotal** | **3,825** | **3,502** | **59** | **222** | **1,251 LOC reusable `BlochCore.lean` (32.7%) + 2,569 LOC problem-specific + 5 LOC root** |
| `scripts/Audit.lean` | 235 | 204 | 4 | 19 | 7 concrete state non-vacuity checks (GHZ, W, product `|000>`, Bell-product corner, `I/8`, mixed planar facet, Conjecture 3 exclusion of `(1, 1, 0)`) + 17 `#print axioms` checks |
| **Project Total** | **4,060** | **3,706** | **63** | **241** | **0 `sorry`, 0 warnings, 100% unconditional** |

## 3. Exact Exported Headline Signatures

```lean
abbrev ShravanMorelli.Qubit3 := Fin 2 × Fin 2 × Fin 2
abbrev ShravanMorelli.Mat8 := Matrix Qubit3 Qubit3 ℂ

def ShravanMorelli.IsDensityMatrix (ρ : Mat8) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

lemma ShravanMorelli.trace_mul_im_eq_zero {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace).im = 0

def ShravanMorelli.corrAB (ρ : Mat8) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ((ρ * pauli3 i.succ j.succ 0).trace).re

def ShravanMorelli.corrBC (ρ : Mat8) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ((ρ * pauli3 0 i.succ j.succ).trace).re

def ShravanMorelli.corrCA (ρ : Mat8) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ((ρ * pauli3 j.succ 0 i.succ).trace).re

noncomputable def ShravanMorelli.sectorLengths (ρ : Mat8) : ℝ × ℝ × ℝ :=
  (frobNorm (corrAB ρ), frobNorm (corrBC ρ), frobNorm (corrCA ρ))

theorem ShravanMorelli.three_qubit_sector_length_necessity (ρ : Mat8) (hρ : IsDensityMatrix ρ) :
    let (a, b, c) := sectorLengths ρ
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      a ^ 2 + b ^ 2 + c ^ 2 ≤ 3 ∧
      a + b - c ≤ Real.sqrt 3 ∧
      a + c - b ≤ Real.sqrt 3 ∧
      b + c - a ≤ Real.sqrt 3

theorem ShravanMorelli.three_qubit_sector_length_sufficiency (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hball : a ^ 2 + b ^ 2 + c ^ 2 ≤ 3)
    (h1 : a + b - c ≤ Real.sqrt 3)
    (h2 : a + c - b ≤ Real.sqrt 3)
    (h3 : b + c - a ≤ Real.sqrt 3) :
    ∃ ρ : Mat8, IsDensityMatrix ρ ∧ sectorLengths ρ = (a, b, c)

theorem ShravanMorelli.three_qubit_sector_length_region_iff (a b c : ℝ) :
    (∃ ρ : Mat8, IsDensityMatrix ρ ∧ sectorLengths ρ = (a, b, c)) ↔
      (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
        a ^ 2 + b ^ 2 + c ^ 2 ≤ 3 ∧
        a + b - c ≤ Real.sqrt 3 ∧
        a + c - b ≤ Real.sqrt 3 ∧
        b + c - a ≤ Real.sqrt 3)
```

## 4. Verbatim `#print axioms` Output

```text
'ShravanMorelli.three_qubit_sector_length_region_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShravanMorelli.three_qubit_sector_length_necessity' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShravanMorelli.three_qubit_sector_length_sufficiency' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShravanMorelli.mixedState_necessity' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShravanMorelli.exists_kramers_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShravanMorelli.kramersPair_gram_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShravanMorelli.pureState_marginal_polygon' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShravanMorelli.pureState_frobNormSq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShravanMorelli.attain_sector_region' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShravanMorelli.trace_mul_im_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShravanMorelliAudit.nonvacuity_ghz' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShravanMorelliAudit.nonvacuity_w' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShravanMorelliAudit.nonvacuity_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShravanMorelliAudit.nonvacuity_bell_product_corner' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShravanMorelliAudit.nonvacuity_maxMixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShravanMorelliAudit.nonvacuity_planar_facet_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShravanMorelliAudit.nonvacuity_excludes_conjecture3_violation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
