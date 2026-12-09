# Lean 4 Verification Report: Spin-1/2 Evaluation of the Universal K-Matrix for the Alternating Central Extension of the q-Onsager Algebra

## 1. Executive Summary

This Lean 4 formalization gives a complete, machine-checked, end-to-end algebraic proof of **Theorem 1** (settling **Conjecture 3.1** of Pascal Baseilhac, Azat M. Gainutdinov, and Gilles Lemarthe, `arXiv:2511.15876v3`) and **Corollary 2** (settling the all-spin fusion factorization and evaluated coaction consequences of **Conjecture 6.1** of Gilles Lemarthe, Pascal Baseilhac, and Azat M. Gainutdinov, *SIGMA* **22** (2026), 026) under the authors' explicit universal-existence hypothesis:

For any field $K$ of characteristic not $2$ with generic $q \in K^\times$ (not a root of unity), square root $q^{1/2} \in K^\times$, nonzero boundary parameters $k_+, k_- \in K^\times$, and any noncommutative associative $K$-algebra $B$ satisfying Terwilliger's structural property ($Z(B) \cong K[\{x_i\}_{i \in I}]$ and $B = \langle W_0, W_1, Z(B) \rangle$):
1. Any nonzero universal $K$-matrix possessing the counit evaluation $e \in Z(B)$ satisfies $e = 1$.
2. The fundamental current $K$-operator $K_0(u) \in M_2(B[[u^{-1}]])$ with leading $u^0$ matrix $K_{0,\mathrm{const}} = \frac{q + q^{-1}}{q - q^{-1}}\begin{pmatrix}0 & k_+ \\ k_- & 0\end{pmatrix}$ has a unique two-sided power-series inverse $K_0(u)^{-1} \in M_2(B[[u^{-1}]])$.
3. Every $2 \times 2$ formal Laurent series matrix $C(u) \in M_2(B((u^{-1})))$ commuting with the evaluated spin-1/2 coactions $D_0(w), D_1(w)$ (in either orientation $w \in \{u, u^{-1}\}$) is a central scalar Laurent series $f(u) I_2$ with $f(u) \in Z(B)((u^{-1}))$; consequently any evaluated universal $K$-matrix $\mathbf{K}(u)$ obeying the twisted intertwining relations factorizes uniquely as $\mathbf{K}(u) = \nu(u) K_0(u)$ with $\nu(u) \in Z(B)((u^{-1}))$.
4. Restricting the opposite-coproduct relation to the 1D trivial $\Delta^{\mathrm{op}}$-singlet line $\mathrm{span}(e_1 \otimes e_2 - e_2 \otimes e_1)$ and applying the noncommutative reflection-flip identity yields $\mu_{1/2}(q u^2)\,\nu(u)\,\nu(u q)\,\Gamma(u) = 1$, where $F(u) = \mu_{1/2}(q u^2)\Gamma(u) \in Z(B)[[u^{-2}]]$ has nonzero scalar constant term $F_0 = -\rho q^{1/2}/(q - q^{-1})^2$.
5. Whenever $K$ contains a square root $r_0$ of $F_0^{-1}$ (in particular automatically over $\mathbb{C}$ by algebraic closure), the normalization equation $\mu_{1/2}(q u^2) f(u) f(u q) \Gamma(u) = 1$ has **exact two solutions** in the entire Laurent ring $Z(B)((u^{-1}))$: $\pm \nu(u)$, both lying in $Z(B)[[u^{-2}]]^\times$ and differing solely by sign.
6. All-spin fusion propagates $\mathbf{K}^{(j)}(u) = \nu^{(j)}(u) K^{(j)}(u)$ with $\nu^{(j)}(u) \in Z(B)[[u^{-2}]]^\times$ to every spin $j \in \frac{1}{2}\mathbb{Z}_{\ge 1}$, and right-cancelling the invertible Laurent Lax-current product $L_0(u/w) K_0(u) L_0(u w)$ proves the evaluated coaction identity $\delta_w(\nu(u)) = (u^2 q + u^{-2} q^{-1})\,\mathrm{rhs}$ without assuming centrality of $\delta_w(\nu(u))$.

Reference manuscript: Zenodo DOI `10.5281/zenodo.25022394`.

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/Audit.lean` |
| Total Library LOC (5 `.lean` files) | `4,749` LOC (`4,920` LOC including `scripts/Audit.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `89.26s` (`3,400` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/Audit.lean`) | `4.40s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `93.66s` |
| Kernel Axioms (`#print axioms`, 29 declarations) | Strictly `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `set_option`) | `0` hits across all library files (code and comments) |
| Unicode Em Dash (`U+2014`) Scan | `0` hits across all `.lean` and `.md` files |

Every algebraic lemma is proved directly over an arbitrary noncommutative associative $K$-algebra $B$ using `HahnSeries ℤ B` (`LaurentNC B`), with no commutative shortcuts, no axiomatized matrix or $R$-matrix identities, and a complete concrete non-vacuous model of `UniversalKSetup` verified over $\mathbb{Q}$.

---

## 2. Reproducing the Verification

From the project root directory (with `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 lake build BaseilhacQOnsager --offline
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/Audit.lean
```

Note: `lakefile.toml` sets `moreLeanArgs = ["-DwarningAsError=true"]` on the `BaseilhacQOnsager` library target. When reproducing against a freshly fetched Mathlib cache instead of a local mirror, remove the `packagesDir` override in `lakefile.toml` and drop `--offline`.

---

## 3. Module Inventory & LOC

| File | LOC | Mathematical Role |
|---|---:|---|
| `BaseilhacQOnsager/LaurentMatrix.lean` | 1,144 | Parameter package `QOnsagerParams K` (`q, q^{1/2}, k_+, k_-`, non-root-of-unity nonvanishing lemmas, `rho`, `rhoT`, `alpha`, `F0`, `cVal`), noncommutative formal Laurent series `LaurentNC R := HahnSeries ℤ R`, power/even/central predicates, spectral scaling automorphism `scaleArg` (`u ↦ c u`) with parity characterization `scaleArg_neg_one_eq_self_iff`, constructive noncommutative recursive inversion (`powerSeries_exists_inv`, `evenPowerSeries_exists_inv`, `laurent_isUnit_of_leadingCoeff_isUnit`), ring isomorphism `matrixLaurentEquiv : Matrix ι ι (LaurentNC R) ≃+* LaurentNC (Matrix ι ι R)`, matrix inversion (`mat_powerSeries_exists_inv`, `mat_laurent_isUnit_of_leadingCoeff_isUnit`), evaluated coaction matrices `D0`/`D1` (both orientations `u`, `uInv`), leading constant matrix `K0Const` with explicit inverse `K0ConstInv` and determinant `K0Const_det`, and `K0_exists_powerSeries_inv`. |
| `BaseilhacQOnsager/Commutant.lean` | 948 | Polynomial-ring rigidity (`mvPolynomial_idempotent`, `mvPolynomial_sq_eq_C`), Proposition 2.1 scaling transport on `FreeAlgebra K AltGen` / `RingQuot` (`terwilliger_parameter_transport_equiv`, `terwilliger_transport_W0`, `terwilliger_transport_W1`), center embedding `centerAlgLaurentHom` / `liftToCenterAlg`, `TerwilligerAlgebra K B W0 W1` with isomorphism transport and center rigidity (`center_isDomain`, `center_idempotent`, `center_sq_eq_algebraMap`, `mem_center_of_comm_W0_W1`), noncommutative $2 \times 2$ commutator and trace identities (`comm_matE_matF_eq_scalar`, `trace_comm_liftMat_eq_zero`, `trace_smul_matT`, `trace_smul_matTInv`), leading-coefficient centrality (`commutant_leadingCoeff_central`), **Common Commutant Theorem** (`common_commutant_iff`, Lemma 2.2), and **Central Scalar Factorization** (`central_scalar_factorization`, Proposition 3.1). |
| `BaseilhacQOnsager/QuantumDet.lean` | 1,301 | Counit normalization `counit_eq_one` (Lemma 3.2), 4D tensor space `Fin 2 × Fin 2` operators (`leg1`, `leg2`, `flipP`, `projMinus`, `singletVec`, `singletDual`, `singletContract`), trace-projector and central-pullout identities (`trace_projMinus_mul_eq_singletContract`, `singletContract_mul_central`), direct spin-1/2 opposite-coproduct singlet invariance at ratio $w_1/w_2 = q^{-1}$ (`deltaOp_singlet_trivial`) and failure at reversed ratio $q$ (`deltaOp_singlet_reversed_fails`), six-vertex $R$-matrix `RmatScalar` (`RmatScalar_q_inv`), Laurent `RmatQU2` and `liftRmatQU2`, flip symmetry `flipP_conj_liftRmatQU2`, current quantum determinant `quantumDet`, noncommutative order-preserving reflection-flip identity `quantumDet_eq_opposite_singlet` (Lemma 3.3(a)), leading $u^2$ coefficient `quantumDet_coeff_lt_and_neg2`, explicit formal exponential construction of $\mu_{1/2}(q u^2)$ matching Eq. (1.4) (`muHalfQU2`, `muHalfQU2_coeff_lt`, `muHalfQU2_coeff_two`, `muHalfQU2_isEven`), `F_isEvenPowerSeries_and_coeff_zero` (Lemma 3.3(b)), explicit quadratic convolution recursion `normSolSeq` / `normSolSeq_solves`, and exact two-solution classification `norm_eq_exact_two_solutions` (Lemma 3.4). |
| `BaseilhacQOnsager/MainTheorem.lean` | 1,352 | Evaluation structure `UniversalKSetup`, **Headline Theorem 1** over general fields (`theorem_1_bgl_conjecture_3_1`) and over $\mathbb{C}$ (`theorem_1_bgl_conjecture_3_1_complex`), all-spin fusion hierarchy `FusionHierarchy` / `fusedNu` / `all_spin_fusion_induction`, evaluated coaction setup `CoactionSetup` / `evaluated_coaction_nu` (right-cancelling invertible $L_0(u/w) K_0(u) L_0(u w)$ without assuming centrality of $\delta_w(\nu(u))$), **Headline Corollary 2** (`corollary_2_fusion_factorization`), and five verified concrete controls (`control_rat_params_F0`, `control_noncomm_W0_W1_witness`, `control_singlet_ratio_rat`, `control_low_order_coefficients` at $u^0, u^{-2}, u^{-4}, u^{-6}$, and `control_nonvacuous_universal_model`). |
| `BaseilhacQOnsager.lean` | 4 | Root library aggregator importing all four modules. |
| `scripts/Audit.lean` | 171 | Independent `#print axioms` audit on 29 declarations plus 7 explicit statement and non-vacuity type-pinning checks. |
| **Total** | **4,920** | (`4,749` library LOC + `171` audit script LOC) |

---

## 4. Exact Core Definitions

### 4.1 Noncommutative Laurent Series, Evaluated Coactions & Fundamental Constant Term (`BaseilhacQOnsager/LaurentMatrix.lean`)

```lean
abbrev LaurentNC (R : Type*) [Zero R] := HahnSeries ℤ R

def D0 {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) (W0 : B) (o : Orientation) :
    Matrix (Fin 2) (Fin 2) (LaurentNC B) :=
  matrixLaurentEquiv.symm
    (HahnSeries.single (-1 : ℤ) (liftMat (B := B) (leadMat0 p o))
     + HahnSeries.single (0 : ℤ) (W0 • liftMat (B := B) (matT p.q))
     + HahnSeries.single (1 : ℤ) (liftMat (B := B) (trailMat0 p o)))

def D1 {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) (W1 : B) (o : Orientation) :
    Matrix (Fin 2) (Fin 2) (LaurentNC B) :=
  matrixLaurentEquiv.symm
    (HahnSeries.single (-1 : ℤ) (liftMat (B := B) (leadMat1 p o))
     + HahnSeries.single (0 : ℤ) (W1 • liftMat (B := B) (matTInv p.q))
     + HahnSeries.single (1 : ℤ) (liftMat (B := B) (trailMat1 p o)))

def K0Const {K : Type*} [Field K] (p : QOnsagerParams K) : Matrix (Fin 2) (Fin 2) K :=
  p.alpha • !![0, p.kp; p.km, 0]
```

### 4.2 Quantum Determinant & Scalar Universal R-Matrix Prefactor (`BaseilhacQOnsager/QuantumDet.lean`)

```lean
def quantumDet {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) (K0 : Matrix (Fin 2) (Fin 2) (LaurentNC B)) :
    LaurentNC B :=
  Matrix.trace
    (liftLaurentMat (B := B) (projMinus K) * leg1 K0 * liftRmatQU2 (B := B) p *
      leg2 (matScaleArg p.q p.q_ne_zero K0))

def muHalfQU2 {K : Type*} [Field K] (p : QOnsagerParams K) : LaurentNC K :=
  HahnSeries.single (2 : ℤ) (p.qhalf ^ (-3 : ℤ)) *
    ofNatSeq (fun n => if n % 4 = 0 then expSeriesSeq (muHalfLogSeq p) (n / 4) else 0)
```

---

## 5. Exact Headline Theorem Signatures (`BaseilhacQOnsager/MainTheorem.lean`)

### Theorem 1 (`BGL Conjecture 3.1`: General Field & Complex Closure)

```lean
theorem theorem_1_bgl_conjecture_3_1 {K : Type*} [Field K]
    (p : QOnsagerParams K) (S : UniversalKSetup p)
    {r0 : K} (hr0_sq : r0 ^ 2 = p.F0⁻¹) :
    S.counitEval = 1 ∧
    (∃! K0inv : Matrix (Fin 2) (Fin 2) (LaurentNC S.B),
      matIsPowerSeries K0inv ∧ S.K0 * K0inv = 1 ∧ K0inv * S.K0 = 1) ∧
    ∃ ν : LaurentNC (Subalgebra.center K S.B),
      IsEvenPowerSeries ν ∧
      (∃ νinv : LaurentNC (Subalgebra.center K S.B),
        IsEvenPowerSeries νinv ∧ ν * νinv = 1 ∧ νinv * ν = 1) ∧
      S.Kbold = (centerAlgLaurentHom ν) • S.K0 ∧
      (let μZ := liftScalarLaurent (B := Subalgebra.center K S.B) (muHalfQU2 p)
       let ΓZ := liftToCenterAlg K (quantumDet p S.K0) S.gamma_central
       μZ * ν * scaleArg p.q p.q_ne_zero ν * ΓZ = 1) ∧
      ν ≠ -ν ∧
      (∀ f : LaurentNC (Subalgebra.center K S.B),
        let μZ := liftScalarLaurent (B := Subalgebra.center K S.B) (muHalfQU2 p)
        let ΓZ := liftToCenterAlg K (quantumDet p S.K0) S.gamma_central
        μZ * f * scaleArg p.q p.q_ne_zero f * ΓZ = 1 ↔ f = ν ∨ f = -ν)

theorem theorem_1_bgl_conjecture_3_1_complex
    (p : QOnsagerParams ℂ) (S : UniversalKSetup p) :
    S.counitEval = 1 ∧
    (∃! K0inv : Matrix (Fin 2) (Fin 2) (LaurentNC S.B),
      matIsPowerSeries K0inv ∧ S.K0 * K0inv = 1 ∧ K0inv * S.K0 = 1) ∧
    ∃ ν : LaurentNC (Subalgebra.center ℂ S.B),
      IsEvenPowerSeries ν ∧
      (∃ νinv : LaurentNC (Subalgebra.center ℂ S.B),
        IsEvenPowerSeries νinv ∧ ν * νinv = 1 ∧ νinv * ν = 1) ∧
      S.Kbold = (centerAlgLaurentHom ν) • S.K0 ∧
      (let μZ := liftScalarLaurent (B := Subalgebra.center ℂ S.B) (muHalfQU2 p)
       let ΓZ := liftToCenterAlg ℂ (quantumDet p S.K0) S.gamma_central
       μZ * ν * scaleArg p.q p.q_ne_zero ν * ΓZ = 1) ∧
      ν ≠ -ν ∧
      (∀ f : LaurentNC (Subalgebra.center ℂ S.B),
        let μZ := liftScalarLaurent (B := Subalgebra.center ℂ S.B) (muHalfQU2 p)
        let ΓZ := liftToCenterAlg ℂ (quantumDet p S.K0) S.gamma_central
        μZ * f * scaleArg p.q p.q_ne_zero f * ΓZ = 1 ↔ f = ν ∨ f = -ν)
```

### Corollary 2 (`LBG Conjecture 6.1`: All-Spin Fusion Factorization & Evaluated Coaction)

```lean
theorem corollary_2_fusion_factorization {K : Type*} [Field K]
    (p : QOnsagerParams K) (S : UniversalKSetup p)
    {r0 : K} (hr0_sq : r0 ^ 2 = p.F0⁻¹)
    (H : FusionHierarchy S) (C : CoactionSetup S) :
    ∃ ν : LaurentNC (Subalgebra.center K S.B),
      IsEvenPowerSeries ν ∧
      (∃ νinv, IsEvenPowerSeries νinv ∧ ν * νinv = 1 ∧ νinv * ν = 1) ∧
      S.Kbold = (centerAlgLaurentHom ν) • S.K0 ∧
      (∀ n : ℕ,
        IsEvenPowerSeries (fusedNu H ν n) ∧
        (∃ inv, IsEvenPowerSeries inv ∧ fusedNu H ν n * inv = 1 ∧ inv * fusedNu H ν n = 1) ∧
        H.KboldSpin n = (fusedNu H ν n) • H.K0Spin n) ∧
      (IsUnit (C.L_minus * mapLaurentMat C.ι₁.toRingHom S.K0 * C.L_plus) ∧
        mapLaurent C.δw.toRingHom (centerAlgLaurentHom ν) =
          liftScalarLaurent (B := C.A) (coactionScaleFactor p) * C.rhsScalar)
```

---

## 6. Verbatim `#print axioms` Output & Clean Rebuild Log

After `rm -rf .lake/build`, running `LEAN_NUM_THREADS=2 lake build BaseilhacQOnsager --offline` (`89.26s`, `3,400` jobs) followed by `LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/Audit.lean` (`4.40s`) exited with code `0`, `0` errors, and `0` warnings:

```text
Build completed successfully (3400 jobs).
'BaseilhacQOnsager.theorem_1_bgl_conjecture_3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.theorem_1_bgl_conjecture_3_1_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.corollary_2_fusion_factorization' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.all_spin_fusion_induction' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.evaluated_coaction_nu' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.control_rat_params_F0' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.control_noncomm_W0_W1_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.control_singlet_ratio_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.control_low_order_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.control_nonvacuous_universal_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.powerSeries_exists_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.evenPowerSeries_exists_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.laurent_isUnit_of_leadingCoeff_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.mat_powerSeries_exists_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.mat_laurent_isUnit_of_leadingCoeff_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.K0_exists_powerSeries_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.mvPolynomial_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.mvPolynomial_sq_eq_C' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.terwilliger_parameter_transport_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.commutant_leadingCoeff_central' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.common_commutant_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.central_scalar_factorization' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.counit_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.deltaOp_singlet_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.deltaOp_singlet_reversed_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.quantumDet_eq_opposite_singlet' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.quantumDet_coeff_lt_and_neg2' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.F_isEvenPowerSeries_and_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'BaseilhacQOnsager.norm_eq_exact_two_solutions' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Concrete controls and non-vacuity witnesses verified inside `BaseilhacQOnsager/MainTheorem.lean` and type-pinned in `scripts/Audit.lean`:
- **Control 1 (`control_rat_params_F0`):** Exact rational values $\rho = -867/560$ and $F_0 = \pm 578/2625$ for both signs of $q^{1/2} = \pm 2$ at $(q, k_+, k_-) = (4, -1/7, 3/5)$, plus $(q + q^{-1})^2 = 289/16$.
- **Control 2 (`control_noncomm_W0_W1_witness`):** Concrete noncommuting $M_2(\mathbb{Q})$ one-site generators $W_0 W_1 \ne W_1 W_0$ at $q = 4, w = 5/3$ together with the noncommutative block trace identity $\mathrm{tr}([X, E]) = 0$.
- **Control 3 (`control_singlet_ratio_rat`):** Direct spin-1/2 $\Delta^{\mathrm{op}}$-singlet invariance at $w_1/w_2 = q^{-1}$ for both signs $q^{1/2} = \pm 2$ at $q = 4$, and explicit failure of annihilation at the reversed ratio $w_1/w_2 = q$.
- **Control 4 (`control_low_order_coefficients`):** Exact low-order coefficients of `normSolSeq` at the manuscript's canonical-character point $q = 2$, $(\varepsilon_+, \varepsilon_-, k_+, k_-) = (1, 1/3, 1/2, 1/5)$ matching Eq. (5.1) at orders $u^0, u^{-1}, \dots, u^{-6}$ (`1, 0, 133/100, 0, 5838499/1445000, 0, 121843780233/12210250000`), plus explicit coefficients of `muHalfQU2` at $q = 4$ (`1/8, 0, 257/34816`).
- **Control 5 (`control_nonvacuous_universal_model`):** A complete, concrete, non-vacuous instance of `UniversalKSetup` over $\mathbb{Q}$ at $(q, q^{1/2}, k_+, k_-) = (4, 2, -15/17, 15/34)$ ($F_0 = 1$) with explicit boundary current operator `scalarCurrentK0`, proving every single hypothesis of Theorem 1 (twisted $W_0, W_1$ intertwining, full $4 \times 4$ reflection equation at $(u, u q)$, even central quantum determinant, counit idempotency, and opposite-coproduct singlet normalization) with zero vacuity.
