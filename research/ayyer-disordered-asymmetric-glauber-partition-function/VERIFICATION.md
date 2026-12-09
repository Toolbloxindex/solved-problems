# Lean 4 Verification Report: Exact Partition Function of the 1D Disordered Asymmetric Glauber Model

## 1. Executive Summary

This Lean 4 formalization provides a complete, machine-checked, unconditional proof of **Conjecture 1 (Section 6, Equation 26)** of Arvind Ayyer, *A simple symmetric exclusion process driven by an asymmetric Glauber dynamics*, *J. Stat. Mech.: Theory Exp.* (2011) P02034 (`arXiv:1012.0875v1`), proving that the exact stationary normalization factor (unique primitive polynomial partition function and least common denominator up to sign) of the 1D disordered asymmetric Glauber chain on `L` sites with site-dependent alignment rates `α_i` and anti-alignment rates `β_i` is:

$$Z_L(\vec{\alpha}, \vec{\beta}) = \prod_{i=1}^{L} (\alpha_i + \beta_i) \prod_{1 \le i < j \le L} (\alpha_i + \beta_i + \alpha_j + \beta_j).$$

Reference manuscript: Zenodo DOI `10.5281/zenodo.25023319`.

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/Audit.lean` |
| Total Library LOC (6 `.lean` files) | `7,500` LOC (`7,629` LOC including `scripts/Audit.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `79.32s` (`3,043` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/Audit.lean`) | `3.02s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `82.34s` |
| Kernel Axioms (`#print axioms`, 44 declarations) | Strictly `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `set_option`) | `0` hits in library sources (`0` non-`#print axioms` hits in `scripts/Audit.lean`) |
| Em-Dash Scan (`U+2014`) | `0` hits across all `.lean` and `.md` files |

Every step is formally proved from the literal continuous-time Markov generator matrix `M_L` on `Fin L → Bool` over `RatePoly L = MvPolynomial (Fin (2 * L)) ℤ` and `RateField L = FractionRing (RatePoly L)`, with zero external axioms and zero unproven analytical or algebraic assumptions.

---

## 2. Reproducing the Verification

From the project root directory (with `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 lake build AyyerGlauber --offline
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/Audit.lean
```

Note: `lakefile.toml` specifies `moreLeanArgs = ["-DwarningAsError=true"]` on the `AyyerGlauber` library target. If reproducing against a freshly fetched Mathlib cache instead of a local package directory, remove any local `packagesDir` line in `lakefile.toml` and drop `--offline`.

---

## 3. Module Inventory & LOC

| File | LOC | Mathematical Role |
|---|---:|---|
| `AyyerGlauber/MarkovModel.lean` | 810 | Literal 1D disordered asymmetric Glauber chain on `Config L = Fin L → Bool` (virtual boundary `η_0 = false`, alignment rate `α_i`, anti-alignment rate `β_i`), exact generator matrix `generatorMatrixPoly L` / `generatorMatrix L`, adjoint observable identity, spin characters `spinProd`, Hadamard orthogonality and inverse transform Eq. (2) (`hadamard_inversion`, `hadamard_forward`), exact spin-moment stationarity recurrence Eq. (1) (`mulVec_eq_zero_iff_spinRecurrence`), triangular uniqueness (`spinRecurrence_unique`), and existence and uniqueness of `stationaryDist L` over `RateField L` (`stationaryDist_exists_unique`). |
| `AyyerGlauber/Pfaffian.lean` | 2,441 | Skew-symmetric kernel `omega L` via the exact triangular recurrence Eq. (3) (`omega_recurrence`), canonical matching Pfaffian `pfaffian`, exact **Pfaffian Collision Involution** (unpaired adjacent-collision swap reverses sign: `unpaired_collision_sum_zero`; paired edge deletion preserves sign: `paired_collision_sum`), exact identification `W(S) = Pf(Ω_{T_S})` for every `S ⊆ Fin L` (`stationarySpinMoment_eq_pfaffian`), singleton/pair reductions, and exterior-algebra bivector-power identity `topCoeff ((bivector A)^m) = m! * pfaffian m A` (`topCoeff_bivector_pow`). |
| `AyyerGlauber/Residues.lean` | 2,723 | Exterior-algebra rank-2 simple-pole theorem (`exterior_pole_affine`), general linear-substitution prime criterion (`prime_X_sub_of_substVar`), invertible `(s, d)` coordinate isomorphism over `ℚ`, local rings `regSubring` along every hyperplane `t_{p,q} = s_p + s_q`, exact rank-2 wedge residues on every pair hyperplane (`resMat_eq_pair_wedge`) and singleton hyperplane (`resMat_eq_singleton_wedge`), nonzero witnesses (`resMat_pair_ne_zero` via `d_p = 0`, `resMat_singleton_ne_zero`), simple-pole bound `t * Pf(Ω_T) ∈ V_t` (`t_mul_pfaffian_omegaQ_mem_regSubring`), global rational polynomial bounds `Z_L * W(S) ∈ ℚ[α, β]` and `Z_L * v_L(η) ∈ ℚ[α, β]`, and non-cancellation witnesses (`not_dvd_partitionPoly_mul_omega_singleton`, `not_dvd_partitionPoly_mul_omega_pair`). |
| `AyyerGlauber/Localization.lean` | 663 | Occupation indicators `occBit` and moments `occMoment`, exact occupation-moment stationarity recurrence (`occMoment_stationaryDist_recurrence`) inverting only primitive subset sums `s(S)`, Gauss's Lemma via reduction mod `p` (`IsPrimitive`, `dvd_of_primitive_mul_eq_C_nat_mul`), localization subring `D0Subring L = D_0⁻¹ R`, inclusion-exclusion (`eval_eq_sum_occMoment`, `stationaryDist_mem_D0Subring`), Gauss intersection theorem `D_0⁻¹ R ∩ ℚ[α, β] = ℤ[α, β]` (`mem_range_algebraMap_of_mem_D0_of_mem_QPoly`), exact integer stationary weights `stationaryWeightsInt L η ∈ ℤ[α, β]`, and exact `2^L`-divisibility of Hadamard sums (`two_pow_dvd_hadamard_scaledSpinMomentInt`). |
| `AyyerGlauber/MainTheorem.lean` | 858 | Integer stationary equations (`stationaryWeightsInt_mulVec`), exact sum (`sum_stationaryWeightsInt`), primality over `ℤ` of every factor `s_i` and `s_p + s_q` (`prime_sPoly`, `prime_sPoly_add`), content-1 primitivity (`isPrimitive_partitionPoly`), non-cancellation across all `L + L*(L-1)/2` factors, joint primitivity `gcd_η(w_L(η)) = 1` (`stationaryWeightsInt_primitive`), exact LCD minimality `Z_L ∣ D` (`partitionPoly_dvd_of_clears`), uniqueness of the primitive positive-sum stationary vector (`stationaryWeightsInt_unique_of_primitive`), closed-form real evaluation and positivity (`evalReal_partitionPoly`, `evalReal_partitionPoly_pos`), headline theorem **`theorem_1_ayyer_conjecture_1`**, and concrete verified controls for `L = 1, 2, 3`. |
| `AyyerGlauber.lean` | 5 | Root library aggregator importing all 5 modules. |
| `scripts/Audit.lean` | 129 | Independent `#print axioms` audit on 44 declarations plus 4 explicit statement and concrete control `example` checks (`L = 1, 2, 3`). |
| **Total** | **7,629** | (`7,500` library LOC + `129` audit script LOC) |

---

## 4. Literal Model Definition (`AyyerGlauber/MarkovModel.lean`)

The continuous-time Markov chain is defined directly on `Config L := Fin L → Bool` over `RatePoly L := MvPolynomial (Fin (2 * L)) ℤ`:

```lean
abbrev RatePoly (L : ℕ) := MvPolynomial (Fin (2 * L)) ℤ
abbrev RateField (L : ℕ) := FractionRing (RatePoly L)

def sPoly (L : ℕ) (i : Fin L) : RatePoly L := αPoly L i + βPoly L i

def pairFinset (L : ℕ) : Finset (Fin L × Fin L) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin L × Fin L => p.1 < p.2)

def partitionPoly (L : ℕ) : RatePoly L :=
  (∏ i : Fin L, sPoly L i) * ∏ p ∈ pairFinset L, (sPoly L p.1 + sPoly L p.2)

abbrev Config (L : ℕ) := Fin L → Bool

def leftSpin {L : ℕ} (η : Config L) (i : Fin L) : Bool :=
  if h : i.val = 0 then false else η ⟨i.val - 1, by omega⟩

def flipRatePoly (L : ℕ) (η : Config L) (i : Fin L) : RatePoly L :=
  if η i ≠ leftSpin η i then αPoly L i else βPoly L i

def generatorMatrixR {R : Type*} [CommRing R] {L : ℕ}
    (rate : Config L → Fin L → R) : Matrix (Config L) (Config L) R :=
  fun η τ =>
    if η = τ then -(∑ i : Fin L, rate τ i)
    else ∑ i : Fin L, if flipSite τ i = η then rate τ i else 0
```

---

## 5. Exact Headline Theorem Signature & Concrete Controls (`AyyerGlauber/MainTheorem.lean`)

### Headline Theorem (Ayyer's Conjecture 1, Eq. 26, for all `L ≥ 1`)

```lean
theorem theorem_1_ayyer_conjecture_1 (L : ℕ) (_hL : 1 ≤ L) :
    (generatorMatrixPoly L).mulVec (stationaryWeightsInt L) = 0 ∧
    (∑ η : Config L, stationaryWeightsInt L η = partitionPoly L) ∧
    (∀ η : Config L,
      algebraMap (RatePoly L) (RateField L) (stationaryWeightsInt L η) =
        algebraMap (RatePoly L) (RateField L) (partitionPoly L) * stationaryDist L η) ∧
    (∀ d : RatePoly L, (∀ η : Config L, d ∣ stationaryWeightsInt L η) → IsUnit d) ∧
    (∀ D : RatePoly L,
      (∀ η : Config L, ∃ N : RatePoly L,
        algebraMap (RatePoly L) (RateField L) D * stationaryDist L η =
          algebraMap (RatePoly L) (RateField L) N) →
      partitionPoly L ∣ D) ∧
    (∀ w : Config L → RatePoly L,
      (generatorMatrixPoly L).mulVec w = 0 →
      (∀ d : RatePoly L, (∀ η : Config L, d ∣ w η) → IsUnit d) →
      (0 < evalReal L (fun _ => 1) (fun _ => 1) (∑ η : Config L, w η)) →
      w = stationaryWeightsInt L ∧ ∑ η : Config L, w η = partitionPoly L) ∧
    (∀ α β : Fin L → ℝ, (∀ i, 0 < α i) → (∀ i, 0 < β i) →
      evalReal L α β (partitionPoly L) =
        (∏ i : Fin L, (α i + β i)) *
          ∏ p ∈ pairFinset L, (α p.1 + β p.1 + α p.2 + β p.2) ∧
      0 < evalReal L α β (partitionPoly L))
```

### Concrete Verified Low-Length Controls (`L = 1, 2, 3`)

```lean
theorem partitionPoly_one :
    partitionPoly 1 = αPoly 1 0 + βPoly 1 0

theorem stationaryWeightsInt_one :
    stationaryWeightsInt 1 = weightsOne

theorem partitionPoly_two :
    partitionPoly 2 = sPoly 2 0 * sPoly 2 1 * (sPoly 2 0 + sPoly 2 1)

theorem stationaryWeightsInt_two :
    stationaryWeightsInt 2 = weightsTwo

theorem partitionPoly_three :
    partitionPoly 3 =
      sPoly 3 0 * sPoly 3 1 * sPoly 3 2 *
        (sPoly 3 0 + sPoly 3 1) * (sPoly 3 0 + sPoly 3 2) * (sPoly 3 1 + sPoly 3 2)

theorem scaledSpinMomentInt_three :
    scaledSpinMomentInt 3 = scaledSpinThree

theorem evalReal_partitionPoly_three_ones :
    evalReal 3 (fun _ => 1) (fun _ => 1) (partitionPoly 3) = 512

theorem evalReal_partitionPoly_three_disordered :
    evalReal 3 ![1, 2, 3] ![4, 5, 6] (partitionPoly 3) = 846720
```

---

## 6. Exact Kernel Axiom Audit (`scripts/Audit.lean`)

Running `LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/Audit.lean` exited with code `0`, `0` warnings, in `3.02s`, printing:

```text
'AyyerGlauber.theorem_1_ayyer_conjecture_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.partitionPoly_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.stationaryWeightsInt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.partitionPoly_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.stationaryWeightsInt_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.partitionPoly_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.scaledSpinMomentInt_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.evalReal_partitionPoly_three_ones' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.evalReal_partitionPoly_three_disordered' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.hadamard_inversion' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.mulVec_eq_zero_iff_spinRecurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.spinRecurrence_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.stationaryDist_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.omega_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.unpaired_collision_sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.paired_collision_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.stationarySpinMoment_eq_pfaffian' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.topCoeff_bivector_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.exterior_pole_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.resMat_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.resMat_eq_pair_wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.resMat_pair_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.resMat_eq_singleton_wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.resMat_singleton_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.t_mul_pfaffian_omegaQ_mem_regSubring' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.partitionPoly_mul_stationarySpinMoment_mem_QPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.partitionPoly_mul_stationaryDist_mem_QPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.not_dvd_partitionPoly_mul_omega_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.not_dvd_partitionPoly_mul_omega_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.occMoment_stationaryDist_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.occMoment_stationaryDist_mem_D0Subring' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.eval_eq_sum_occMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.stationaryDist_mem_D0Subring' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.mem_range_algebraMap_of_mem_D0_of_mem_QPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.partitionPoly_mul_stationaryDist_mem_RatePoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.two_pow_dvd_hadamard_scaledSpinMomentInt' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.stationaryWeightsInt_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.sum_stationaryWeightsInt' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.isPrimitive_partitionPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.stationaryWeightsInt_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.partitionPoly_dvd_of_clears' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.stationaryWeightsInt_unique_of_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.evalReal_partitionPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'AyyerGlauber.evalReal_partitionPoly_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```
