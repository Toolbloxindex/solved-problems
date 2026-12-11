# Lean 4.33.1 Formalization Blueprint: Complex `d = 4` `PPT^2` Clifford-`sp(2)` Open-Neighborhood Theorems

**Target Toolchain:** Lean `4.33.1` + Mathlib4 (`Matrix`, `Analysis.InnerProductSpace`, `Analysis.Convex.Cone`, `Analysis.LocallyConvex.Separation`).
**Scope:** Complete modular formalization plan for the Clifford-`sp(2)` composition algebra, Singular-Marginal Clifford Matrix-Ball Inequality (Lemma 1), Master Operator-Ball Separability Criterion (Lemma 2), Theorems A and B (including the `GL_{15}(R)` refinement and the Rank-1-Output Blind-Spot Proposition), and the exact integer `2+2` Schur-complement falsification witness. Theorem C is formalized conditionally on two cleanly isolated Mathlib-typed axioms (the HLVC/Chen-Djokovic rank-`<= 4` classification and the `d = 3` `PPT^2` theorem).

---

## 1. Core Mathlib Types and Conventions

All definitions live over `Matrix (Fin d) (Fin d) ℂ` with the standard conjugate transpose `Matrix.conjTranspose` (`ᴴ`) and transpose `Matrix.transpose` (`ᵀ`).

```lean
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev BiMat (d₁ d₂ : ℕ) := Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ

-- Loewner order
def LoewnerLE {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℂ) : Prop := (Y - X).PosSemidef

-- Kronecker product, partial traces, and partial transposes
def kron {d₁ d₂ : ℕ} (A : Mat d₁) (B : Mat d₂) : BiMat d₁ d₂ :=
  Matrix.kroneckerMap (· * ·) A B

def partialTransposeB {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) : BiMat d₁ d₂ :=
  fun (i, a) (j, b) => X (i, b) (j, a)

def partialTraceB {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) : Mat d₁ :=
  fun i j => ∑ a : Fin d₂, X (i, a) (j, a)

def partialTraceA {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) : Mat d₂ :=
  fun a b => ∑ i : Fin d₁, X (i, a) (i, b)

-- Choi operator, PPT predicate, and separable cone
def choi {d₁ d₂ : ℕ} (Φ : Mat d₁ →ₗ[ℂ] Mat d₂) : BiMat d₁ d₂ :=
  fun (i, a) (j, b) => Φ (Matrix.single i j 1) a b

def IsPPT {d₁ d₂ : ℕ} (Φ : Mat d₁ →ₗ[ℂ] Mat d₂) : Prop :=
  (choi Φ).PosSemidef ∧ (partialTransposeB (choi Φ)).PosSemidef

def SepCone (d₁ d₂ : ℕ) : ConvexCone ℝ { W : BiMat d₁ d₂ // W.IsHermitian } :=
  ConvexCone.hull ℝ
    { ⟨kron P Q, hP.isHermitian.kronecker hQ.isHermitian⟩ |
      (P : Mat d₁) (Q : Mat d₂) (hP : P.PosSemidef) (hQ : Q.PosSemidef) }

def IsSeparable {d₁ d₂ : ℕ} (W : BiMat d₁ d₂) : Prop :=
  ∃ h : W.IsHermitian, ⟨W, h⟩ ∈ SepCone d₁ d₂

def IsEntanglementBreaking {d₁ d₂ : ℕ} (Φ : Mat d₁ →ₗ[ℂ] Mat d₂) : Prop :=
  IsSeparable (choi Φ)
```

For any positive semidefinite matrix `M : Mat d` (`hM : M.PosSemidef`), define its Moore-Penrose pseudoinverse `psdPinv M hM : Mat d` and inverse square root `psdInvSqrt M hM : Mat d` directly from `hM.isHermitian.eigenvectorUnitary` by applying `fun λ : ℝ => if 0 < λ then λ⁻¹ else 0` (respectively `λ^(-1/2)`) to the real eigenvalues. This avoids any general SVD dependency and makes range-projection identities (`M * psdPinv M hM = projRan M`) one-line corollaries of the spectral theorem.

---

## 2. Module Dependency Graph

```
PPT2D4/
├── Basic.lean                 -- Choi, partialTrace/Transpose, LoewnerLE, psdPinv, SepCone
├── CliffordSp2.lean           -- gamma_1..5, V, L_1..10, tau, Gram = 4 I_16, Eq. (1)
├── Lemma1_CliffordBall.lean   -- Singular-marginal Clifford matrix-ball inequality (Stinespring)
├── KadisonSchwarz.lean        -- Self-contained 5-line proof of Psi(H)^2 <= Psi(H^2)
├── Lemma2_OperatorBall.lean   -- Closedness of SepCone, Hahn-Banach duality, Master Lemma 2
├── TheoremsAB.lean            -- Common PPT symmetrization, Theorem A, Theorem B, GL_15(R) cor.
├── BlindSpot.lean             -- Pure-vector Clifford/sp(2) norms & rank-1-output Delta_1 = 0
├── TheoremC.lean              -- Rank-<= 4 & local-rank-3 reduction to d = 3 (conditional)
└── Witnesses.lean             -- Exact integer BT22 Schur-complement falsification & Clifford ball
```

---

## 3. Module-by-Module Formalization Specification

### 3.1 `CliffordSp2.lean`
- **Definitions:** Concrete `Fin 4 → Fin 4 → ℂ` matrices `gamma : Fin 5 → Mat 4`, `Vsymp : Mat 4`, `Lgen : Fin 10 → Mat 4`, `tau (Y : Mat 4) := Vsympᴴ * Yᵀ * Vsymp`, `spinFactor : Submodule ℂ (Mat 4)`, and `sp2Compl : Submodule ℂ (Mat 4)`.
- **Theorems (all finite `Fin 4` computations proved by `ext i j; fin_cases i <;> fin_cases j <;> norm_num` or `ring`):**
  - `gamma_isHermitian`, `gamma_sq_eq_one`, `gamma_anticomm`, `gamma_prod_five : gamma 0 * gamma 1 * gamma 2 * gamma 3 * gamma 4 = -1`.
  - `Vsymp_skew : Vsympᵀ = -Vsymp`, `Vsymp_unitary : Vsympᴴ * Vsymp = 1`.
  - `basis16_gram : ∀ α β : Fin 16, (B α * B β).trace = if α = β then 4 else 0`.
  - `tau_gamma : ∀ k, tau (gamma k) = gamma k`, `tau_Lgen : ∀ a, tau (Lgen a) = -Lgen a`.
  - `choi_compose_clifford_sp2` (Exact Composition Eq. (1)): for any `Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4`, `Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂`, and `T : GL (Fin 4) ℂ`,
    ```lean
    4 • choi (Φ₂.comp Φ₁) =
      kron (F0 Φ₁ T) (G0 Φ₂ T)
      + ∑ k : Fin 5, kron (Fk Φ₁ T k) (Gk Φ₂ T k)
      + ∑ a : Fin 10, kron (Ea Φ₁ T a) (Ha Φ₂ T a)
    ```
    Proved by expanding `Φ₁ (E i j)` in the orthogonal basis `{B α / 2}` and applying linearity of `Φ₂`.

### 3.2 `Lemma1_CliffordBall.lean`
- **Main Statement:**
  ```lean
  theorem lemma1_clifford_ball {d : ℕ}
      (F0 : Mat d) (F : Fin 5 → Mat d)
      (hH0 : F0.IsHermitian) (hHk : ∀ k, (F k).IsHermitian)
      (hρ : (kron F0 1 + ∑ k : Fin 5, kron (F k) (gamma k)).PosSemidef) :
      ∃ (hF0 : F0.PosSemidef),
        (∀ k v, F0.mulVec v = 0 → (F k).mulVec v = 0) ∧
        LoewnerLE (∑ k : Fin 5, F k * psdPinv F0 hF0 * F k) F0
  ```
- **Proof Architecture:**
  1. `hF0` from `partialTraceB_posSemidef` (`4 • F0 = partialTraceB ρ`).
  2. Kernel inclusion from `∑ m : Fin 4, star (v ⊗ e m) ⬝ᵥ ρ.mulVec (v ⊗ e m) = 0`, `PosSemidef.mulVec_eq_zero_iff`, and linear independence of `gamma` (immediate from `basis16_gram`).
  3. Compress to `r := F0.rank` via an isometry `U0 : Matrix (Fin d) (Fin r) ℂ` onto `ran(F0)` so `F0_hat : Mat r` is `PosDef`.
  4. Define `ρ_tilde := kron 1 1 + ∑ k, kron (F_tilde k) (gamma k)` and note `partialTransposeB ρ_tilde = (1 ⊗ Vsymp) * ρ_tilde * (1 ⊗ Vsymp)ᴴ` is `PosSemidef`.
  5. From the spectral decomposition of `partialTransposeB ρ_tilde`, build Kraus matrices `M : Fin (4 * r) → Matrix (Fin r) (Fin 4) ℂ` for `Θ(W) := (1/4) • partialTraceB (ρ_tilde * kron 1 W)`, verify `Θ(gamma i * gamma j) = δ_{ij} I_r`, form the Stinespring isometry `V_Θ` and block-row matrix `R` with `Rᴴ * R = 1`, deduce `R * Rᴴ ≼ 1` (via `Matrix.PosSemidef` of `1 - R * Rᴴ` since `(R * Rᴴ)^2 = R * Rᴴ` is an orthogonal projection!), and conjugate `X * Xᴴ = V_Θᴴ * (R * Rᴴ) * V_Θ ≼ 1` back by `U0 * F0_hat^(1/2)`.
  - *Lean 4 simplification:* Notice `Rᴴ * R = 1` implies `P := R * Rᴴ` satisfies `Pᴴ = P` and `P * P = P`, so `(1 - P) = (1 - P)ᴴ * (1 - P)` is `PosSemidef` in one line (`Matrix.posSemidef_conjTranspose_mul_self`) without needing singular values!

### 3.3 `KadisonSchwarz.lean`
- **Main Statement:**
  ```lean
  theorem kadison_schwarz {n s : ℕ}
      (Ψ : Mat n →ₗ[ℂ] Mat s)
      (hPos : ∀ Y, Y.PosSemidef → (Ψ Y).PosSemidef)
      (hUnit : Ψ 1 = 1)
      (H : Mat n) (hH : H.IsHermitian) :
      LoewnerLE (Ψ H * Ψ H) (Ψ (H * H))
  ```
- **Proof Architecture:** Spectral decomposition `H = ∑ j, λ_j • P_j`, set `Q_j := Ψ P_j` (`PosSemidef`, `∑ Q_j = 1`), form the block-row contraction `U : Matrix (Fin s) (Fin n × Fin s) ℂ` with blocks `Q_j^(1/2)`. Then `U * Uᴴ = 1`, hence `Uᴴ * U ≼ 1` (again a one-line projection identity `(1 - Uᴴ * U) = (1 - Uᴴ * U)ᴴ * (1 - Uᴴ * U)`!), so for any `x : Fin s → ℂ` and `y := fun (j, a) => λ_j * (Q_j^(1/2).mulVec x a)`, `‖U y‖² = ⟨y, Uᴴ U y⟩ ≤ ‖y‖² = ⟨x, Ψ(H²) x⟩`. Zero operator-norm library overhead needed!

### 3.4 `Lemma2_OperatorBall.lean`
- **Main Statement:**
  ```lean
  theorem lemma2_operator_ball {dA dB m : ℕ}
      (P : Mat dA) (Q : Mat dB) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
      (A : Fin m → Mat dA) (B : Fin m → Mat dB)
      (hHA : ∀ k, (A k).IsHermitian) (hHB : ∀ k, (B k).IsHermitian)
      (hKerA : ∀ k v, P.mulVec v = 0 → (A k).mulVec v = 0)
      (hKerB : ∀ k v, Q.mulVec v = 0 → (B k).mulVec v = 0)
      (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α * β ≤ 1)
      (hA : LoewnerLE (∑ k, A k * psdPinv P hP * A k) (α • P))
      (hB : LoewnerLE (∑ k, B k * psdPinv Q hQ * B k) (β • Q)) :
      IsSeparable (kron P Q + ∑ k, kron (A k) (B k))
  ```
- **Key Sublemmas:**
  1. `sepCone_isClosed`: Prove `SepCone rA rB` is closed in the finite-dimensional real inner product space `Herm(BiMat rA rB)` via Caratheodory's theorem (`convexHull_eq_union` / `IsCompact.convexHull` in Mathlib `Analysis.Convex.Caratheodory`) applied to the compact set of trace-1 pure product projectors `S_1 := { |a⟩⟨a| ⊗ |b⟩⟨b| : ‖a‖ = ‖b‖ = 1 }`, using that `0 ∉ convexHull ℝ S_1` (since every element of `convexHull ℝ S_1` has trace `1`).
  2. `separable_iff_blockPositive`: Apply `geometric_hahn_banach_point_closed` on `SepCone rA rB` using the Frobenius inner product `⟨X, Y⟩ := Re Tr(X * Y)`.
  3. `reduce_to_identity_marginals`: Handle `α = 0`, `β = 0`, `P = 0`, `Q = 0`; rescale by `t = (β/α)^(1/4)`; compress to `ran(P) ⊗ ran(Q)` via `U_A P_hat^(1/2) ⊗ U_B Q_hat^(1/2)`.
  4. `blockPositive_eval_nonneg`: Construct `Λ(Y) := partialTraceB (W_ew * kron 1 Yᵀ)`, prove `ker(D) ⊆ ker(Λ(Y))`, compress to `ran(D)` via `J` to obtain the unital positive map `Ψ`, apply `Finset.sum_mul_sq_le_sq_mul_sq` / Frobenius Cauchy-Schwarz on `U_k = D_s^(1/2) A'_k`, `V_k = B'_k D_s^(1/2)`, and close the right factor with `kadison_schwarz`.

### 3.5 `TheoremsAB.lean`
- `ppt_spin_factor_symmetrization`: From `IsPPT Φ₁` and `IsPPT Φ₂`, prove `ker(F_0) ⊆ ker(F_k) ∩ ker(E_a)`, `ker(G_0) ⊆ ker(G_k) ∩ ker(H_a)`, `LoewnerLE (S_F T) (F_0 T)`, and `LoewnerLE (S_G T) (G_0 T)` using `lemma1_clifford_ball`.
- `theoremA_one_sided_spin_factor`: Both Case (1) (`ran Φ₁ ⊆ T S_C Tᴴ`) and Case (2) (`ran Φ₂^* ⊆ (Tᴴ)⁻¹ S_C T⁻¹`), proving automatic PPT of the spin-factor side and applying `lemma2_operator_ball` with `m = 5, α = β = 1`.
- `theoremB_spectral_margin`: Main `(c, s)` criterion and `μ₁(T) * μ₂(T) ≤ 1` specialization (handling `μ₁ = 0`, `μ₂ = 0`, and `μ₁, μ₂ ∈ (0, ∞)` via closedness of `PosSemidef`).
- `corollary_theoremB_GL15`: Direct 10-line corollary applying `lemma2_operator_ball` after linear mixing `M ∈ GL_15(ℝ)` on `(F_1..F_5, E_1..E_10)` and `(M⁻¹)ᵀ` on `(G_1..G_5, H_1..H_10)`.

### 3.6 `BlindSpot.lean`
- `pure_vector_clifford_sp2_norms`: For every `v : Fin 4 → ℂ`,
  ```lean
  ∑ k : Fin 5, (Complex.re (star v ⬝ᵥ (gamma k).mulVec v)) ^ 2 = (∑ i, ‖v i‖ ^ 2) ^ 2
  ∑ a : Fin 10, (Complex.re (star v ⬝ᵥ (Lgen a).mulVec v)) ^ 2 = 2 * (∑ i, ‖v i‖ ^ 2) ^ 2
  ```
  Proved in one line by `ring` after expanding in real/imaginary parts of `v 0, v 1, v 2, v 3` (or conceptually from `⟨v, Vᴴ v̄⟩ = 0` and `Tr(ρ_v²) = (1/2) ‖v‖⁴`).
- `rank1_output_blind_spot`: If `Φ₁` is CP and `∃ x v ≠ 0, Φ₁ (|x⟩⟨x|) = |v⟩⟨v|`, then for every `T : GL (Fin 4) ℂ`, `u := star x` satisfies `⟨u, Δ₁(T) u⟩ = 0` and `⟨u, S_E(T) u⟩ ≥ 2 ‖T⁻¹ v‖² > 0`, whence `μ₁(T) = ⊤` and any `(c, s)` witness must obey `c² + 2 s² ≤ 1`. Consequently classical dephasing `Φ_deph` satisfies `Δ₁(T) = 0` and `S_E(T) = 2 F_0(T)` identically for all `T ∈ GL_4(ℂ)`.

### 3.7 `TheoremC.lean` and `Witnesses.lean`
- `TheoremC.lean`: Isolates two explicit axioms (`rank_le_four_ppt_dichotomy` for HLVC 2000 / Chen-Djokovic 2011-2013, and `ppt2_dim3` for Christandl-Muller-Hermes-Wolf 2019 / Chen-Yang-Tang 2019) and proves all three cases of Theorem C completely inside Lean via local-rank support compression `Φ(X) = P_B Φ(P_Aᵀ X P_Aᵀ) P_B` and `3`-dimensional isometries `J₁, K₁, K₂`.
- `Witnesses.lean`:
  1. `werner_exact_boundary`: For all `d ≥ 2`, verifies Lemma 2 attains the exact Werner separability boundary `I_{d²} - (1/d) F_d`.
  2. `bt22_exact_integer_falsification`: Concrete `0/1/2`-entry `16 × 16` matrix `X_bt`, proving `X_bt.PosSemidef`, `(partialTransposeB X_bt).PosSemidef`, minimal Schur complements `C_L, C_R`, and `det([[2, 1], [1, 0]]) = -1 < 0` on `(C_L ∘ C_R)|_{QP}^{T_B}` entirely by `norm_num` / `decide`.

---

## 4. Verification Effort Estimate and Risk Notes

- **Purely elementary / zero-axiom core (`CliffordSp2`, `Lemma1`, `KadisonSchwarz`, `Lemma2`, `TheoremsAB`, `BlindSpot`, `Witnesses`):** Approximately `1,100` to `1,400` lines of idiomatic Lean 4.33.1. Every single analytic step reduces to finite-dimensional spectral theory, `Matrix.posSemidef_conjTranspose_mul_self`, Caratheodory's theorem on the compact product-state base, and `geometric_hahn_banach_point_closed`.
- **No numerical/float axioms required:** Both the Clifford-ball Gurvits-Barnum separation (`3/40 > 1/15`) and the exact integer `2+2` Schur-complement falsification (`det([[2,1],[1,0]]) = -1 < 0`) are exact rational/integer certificates checkable by `norm_num`. Even the pinned Gaussian-rational certificates `C_ex` and `Φ_1` live in `ℚ(√2)[i]` and are amenable to exact algebraic verification via Sylvester minor criteria.
