module

public import TranspositionAlpha.Quadratic
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 7.1 and 7.2: Weighted Product-Unitary Second Moment and Coupled Bounds

This module formalizes Sections 7.1 and 7.2 of the paper:
- Normalized trace conventions and left-unitary normalization `A_+ = A`, `A_- = U B`;
- Lemma 7.1 (`lem:weighted-res`): weighted residual bound
  `τ(J⁻¹ L²) = τ(J⁻¹ Y²) - 4 c² ≤ Δ` and `|L|₂² ≤ M₀ Δ`;
- Lemma 7.2 (`lem:lower-T`): product-unitary lower bound
  `τ(Y² T) ≥ -P₀ - (γ + M) Δ - z₁ - z₂ w²`;
- Eq. (7.4) (`eq:Y2T-exp`): exact bilinear expansion
  `τ(Y² T) = ∑_{i,j} ε_i ε_j Re(conj(F_{ij}) G_{ij})`;
- Lemma 7.3 (`lem:upper-T`): five-group upper bound with both `N₁` and `N₂`, quadratic
  elimination of `w`, and the necessary inequalities `G_N(s, h, ℓ) ≤ 0` for `N ∈ {N₁, N₂}`;
- Eq. (7.7) (`eq:coupled`): coupled `(s, ℓ, h)` bound `r (3 s² + (1 - 2 s) ℓ) ≤ (1 + s)² h`;
- Slope reduction to `G_N(s, h_*(s), l(h_*(s))) ≤ 0` for `N ∈ {N₁, N₂}`.
-/

open scoped Matrix MatrixOrder ComplexOrder Kronecker BigOperators

@[expose] public section

namespace TranspositionAlpha

noncomputable section SecondMomentDefs

/-- Exact rational universal constant `C = 3289 / 5000 = 0.6578`. -/
def C_univ : ℝ := 3289 / 5000

/-- Exact rational upper bound `k = 31831 / 50000 = 0.636620 > 2 / π > k_d`. -/
def k_univ : ℝ := 31831 / 50000

/-- Exact rational constant `r = 4 C^2 = 10817521 / 6250000`. -/
def r_univ : ℝ := 4 * C_univ ^ 2

/-- Young parameter `γ = 11 / 2`. -/
def gamma_univ : ℝ := 11 / 2

/-- `M(s) = (2 - s) / r`. -/
def M_val (s : ℝ) : ℝ := (2 - s) / r_univ

/-- `z₀(s) = r M^3 / 11`. -/
def z0_val (s : ℝ) : ℝ := r_univ * M_val s ^ 3 / 11

/-- `P₀(s) = (M^2 - 1)^2 / (2 M^2)`. -/
def P0_val (s : ℝ) : ℝ := (M_val s ^ 2 - 1) ^ 2 / (2 * M_val s ^ 2)

/-- `z₁(s) = (z₀ / 2)(1 + 1 / M)`. -/
def z1_val (s : ℝ) : ℝ := z0_val s / 2 * (1 + 1 / M_val s)

/-- `z₂(s) = (z₀ / 2)(3 - 1 / M)`. -/
def z2_val (s : ℝ) : ℝ := z0_val s / 2 * (3 - 1 / M_val s)

/-- `u₀(s) = 1 - s`. -/
def u0_val (s : ℝ) : ℝ := 1 - s

/-- `v₀(s) = 2 - s - M(s)`. -/
def v0_val (s : ℝ) : ℝ := 2 - s - M_val s

/-- `a₀(s) = M(s) - 1 + s / 2`. -/
def a0_val (s : ℝ) : ℝ := M_val s - 1 + s / 2

/-- `Δ(s, h) = 2 - s - r - (1 - 2 s) h`. -/
def Delta_val (s h : ℝ) : ℝ := 2 - s - r_univ - (1 - 2 * s) * h

/-- First same-sign residual-leading upper bound `N₁(s)`. -/
def N1_val (s : ℝ) : ℝ := s * (2 - (u0_val s ^ 2 + v0_val s ^ 2) / 2) - s ^ 2

/-- Second same-sign residual-leading upper bound `N₂(s, h, ℓ)`. -/
def N2_val (s h ell : ℝ) : ℝ := 4 * M_val s * (s * h + s - ell)

/-- Necessary second-moment functional `G_N(s, h)` from Eq. (7.6). -/
def GN_val (N s h : ℝ) : ℝ :=
  u0_val s * v0_val s - 2 * M_val s * s * h - a0_val s ^ 2 / 2 - N -
    s * (M_val s - 1 + s / 2) - s ^ 2 - P0_val s -
    (gamma_univ + M_val s) * Delta_val s h - z1_val s -
    4 * a0_val s ^ 2 * z2_val s / (M_val s ^ 2 - z2_val s)

/-- Lower envelope `l(h)` for `ℓ` from Proposition 5.2. -/
def l_fn (s h : ℝ) : ℝ := ((4 - 2 * s) * (C_univ - k_univ) - s * h) / (2 * C_univ - k_univ)

/-- Denominator `Q_den(s)` in `h_*(s)`. -/
def Qden_fn (s : ℝ) : ℝ := s * (1 - 2 * s) + (1 + s) ^ 2 * (2 * C_univ - k_univ) / r_univ

/-- Lower envelope `h_*(s)` for `h` from Eq. (7.7) and Proposition 5.2. -/
def hstar_fn (s : ℝ) : ℝ :=
  ((4 - 2 * s) * (C_univ - k_univ) * (1 - 2 * s) + 3 * (2 * C_univ - k_univ) * s ^ 2) /
    Qden_fn s

lemma r_univ_eq : r_univ = 10817521 / 6250000 := by
  simp only [r_univ, C_univ]; norm_num

lemma r_univ_pos : 0 < r_univ := by
  rw [r_univ_eq]; norm_num

lemma r_univ_gt_three_halves : (3 / 2 : ℝ) < r_univ := by
  rw [r_univ_eq]; norm_num

lemma kVal_lt_k_univ {d : ℕ} (hd : 2 ≤ d) : kVal d < k_univ := by
  have h1 : kVal d < 2 / Real.pi := kVal_lt_two_div_pi (by omega)
  have h2 : 2 / Real.pi < k_univ := by
    rw [div_lt_iff₀ Real.pi_pos]
    simp only [k_univ]
    linarith [Real.pi_gt_d6]
  exact h1.trans h2

lemma M_val_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 5) :
    1 < M_val s ∧ M_val s < 6 / 5 := by
  simp only [M_val, r_univ_eq]
  constructor <;> linarith

lemma u0_val_pos {s : ℝ} (hs1 : s ≤ 1 / 5) : 0 < u0_val s := by
  simp only [u0_val]; linarith

lemma v0_val_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 5) : 0 < v0_val s := by
  have hM := (M_val_bounds hs0 hs1).2
  simp only [v0_val]; linarith

lemma a0_val_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 5) : 0 < a0_val s := by
  have hM := (M_val_bounds hs0 hs1).1
  simp only [a0_val]; linarith

lemma z2_val_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 5) : 0 < z2_val s := by
  have hM := (M_val_bounds hs0 hs1).1
  have hr : 0 < r_univ := r_univ_pos
  have h1 : 1 / M_val s < 1 := by rw [div_lt_iff₀ (by linarith)]; linarith
  simp only [z2_val, z0_val]
  have hpos1 : 0 < r_univ * M_val s ^ 3 / 11 / 2 := by positivity
  exact mul_pos hpos1 (by linarith)

lemma z2_div_M_sq {s : ℝ} (_hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 5) :
    z2_val s / M_val s ^ 2 = (6 - 3 * s - r_univ) / 22 := by
  have h2s_ne : 2 - s ≠ 0 := by linarith
  have hr_ne : r_univ ≠ 0 := r_univ_pos.ne'
  simp only [z2_val, z0_val, M_val]
  field_simp [h2s_ne, hr_ne]
  ring

lemma z2_lt_M_sq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 5) :
    z2_val s < M_val s ^ 2 := by
  have hM_pos : 0 < M_val s := by linarith [(M_val_bounds hs0 hs1).1]
  have h1 := z2_div_M_sq hs0 hs1
  have h2 : (6 - 3 * s - r_univ) / 22 < 1 := by rw [r_univ_eq]; linarith
  have h3 : z2_val s / M_val s ^ 2 < 1 := by linarith
  exact (div_lt_one (sq_pos_of_pos hM_pos)).mp h3

lemma z2_div_M_sq_sub_z2 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 5) :
    z2_val s / (M_val s ^ 2 - z2_val s) = (6 - 3 * s - r_univ) / (16 + 3 * s + r_univ) := by
  have hM_pos : 0 < M_val s := by linarith [(M_val_bounds hs0 hs1).1]
  have hden1 : M_val s ^ 2 - z2_val s ≠ 0 := (sub_pos.mpr (z2_lt_M_sq hs0 hs1)).ne'
  have hden2 : 16 + 3 * s + r_univ ≠ 0 := by rw [r_univ_eq]; linarith
  have h1 := z2_div_M_sq hs0 hs1
  have hz2_eq : z2_val s = M_val s ^ 2 * ((6 - 3 * s - r_univ) / 22) := by
    rw [← h1]; field_simp [hM_pos.ne']
  rw [div_eq_div_iff hden1 hden2, hz2_eq]
  ring

lemma Qden_fn_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 5) : 0 < Qden_fn s := by
  simp only [Qden_fn, C_univ, k_univ, r_univ_eq]
  nlinarith

end SecondMomentDefs

section NormalizedTrace

/-- Normalized trace `τ(A) = d⁻¹ Tr(A)` on `M_d(ℂ)`. -/
noncomputable def ntrace₁ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  (((d : ℝ)⁻¹ : ℝ) : ℂ) * A.trace

/-- Normalized trace `τ(X) = d⁻² Tr(X)` on `M_{d²}(ℂ)`. -/
noncomputable def ntrace₂ {d : ℕ} (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : ℂ :=
  ((((d : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * X.trace

/-- Normalized trace norm `|A|₁ = d⁻¹ ‖A‖₁` on `M_d(ℂ)`. -/
noncomputable def nNorm1 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (d : ℝ)⁻¹ * traceNorm A

/-- Normalized Hilbert-Schmidt norm `|A|₂ = d⁻¹/² ‖A‖₂` on `M_d(ℂ)`. -/
noncomputable def nNorm2 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt ((d : ℝ)⁻¹) * hsNorm A

/-- Normalized Hilbert-Schmidt norm `|X|₂ = d⁻¹ ‖X‖₂` on `M_{d²}(ℂ)`. -/
noncomputable def nNorm2₂ {d : ℕ} (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : ℝ :=
  (d : ℝ)⁻¹ * hsNorm X

lemma ntrace₁_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ntrace₁ (A + B) = ntrace₁ A + ntrace₁ B := by
  simp only [ntrace₁, Matrix.trace_add, mul_add]

lemma ntrace₁_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ntrace₁ (A - B) = ntrace₁ A - ntrace₁ B := by
  simp only [ntrace₁, Matrix.trace_sub, mul_sub]

lemma ntrace₁_smul {d : ℕ} (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    ntrace₁ (c • A) = c * ntrace₁ A := by
  simp only [ntrace₁, Matrix.trace_smul, smul_eq_mul]; ring

lemma ntrace₁_one {d : ℕ} (hd : 0 < d) :
    ntrace₁ (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  have hd_ne : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hd)
  simp only [ntrace₁, Matrix.trace_one, Fintype.card_fin]
  push_cast
  exact inv_mul_cancel₀ hd_ne

lemma ntrace₁_mul_comm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ntrace₁ (A * B) = ntrace₁ (B * A) := by
  rw [ntrace₁, ntrace₁, Matrix.trace_mul_comm]

lemma ntrace₁_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ntrace₁ Aᴴ = star (ntrace₁ A) := by
  simp only [ntrace₁, Matrix.trace_conjTranspose, star_mul', Complex.star_def,
    Complex.conj_ofReal, mul_comm]

lemma ntrace₁_re_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (ntrace₁ A).re = (d : ℝ)⁻¹ * A.trace.re := by
  simp only [ntrace₁, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma ntrace₂_add {d : ℕ} (X Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ntrace₂ (X + Y) = ntrace₂ X + ntrace₂ Y := by
  simp only [ntrace₂, Matrix.trace_add, mul_add]

lemma ntrace₂_sub {d : ℕ} (X Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ntrace₂ (X - Y) = ntrace₂ X - ntrace₂ Y := by
  simp only [ntrace₂, Matrix.trace_sub, mul_sub]

lemma ntrace₂_smul {d : ℕ} (c : ℂ) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ntrace₂ (c • X) = c * ntrace₂ X := by
  simp only [ntrace₂, Matrix.trace_smul, smul_eq_mul]; ring

lemma ntrace₂_mul_comm {d : ℕ} (X Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ntrace₂ (X * Y) = ntrace₂ (Y * X) := by
  rw [ntrace₂, ntrace₂, Matrix.trace_mul_comm]

lemma ntrace₂_conjTranspose {d : ℕ} (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ntrace₂ Xᴴ = star (ntrace₂ X) := by
  simp only [ntrace₂, Matrix.trace_conjTranspose, star_mul', Complex.star_def,
    Complex.conj_ofReal, mul_comm]

lemma ntrace₂_re_eq {d : ℕ} (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (ntrace₂ X).re = ((d : ℝ) ^ 2)⁻¹ * X.trace.re := by
  simp only [ntrace₂, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma ntrace₂_kronecker {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ntrace₂ (A ⊗ₖ B) = ntrace₁ A * ntrace₁ B := by
  simp only [ntrace₂, ntrace₁, Matrix.trace_kronecker]
  push_cast; ring

lemma nNorm1_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ nNorm1 A :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) (traceNorm_nonneg A)

lemma nNorm2_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ nNorm2 A :=
  mul_nonneg (Real.sqrt_nonneg _) (hsNorm_nonneg A)

lemma nNorm2₂_nonneg {d : ℕ} (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : 0 ≤ nNorm2₂ X :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) (hsNorm_nonneg X)

lemma nNorm2_sq_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    nNorm2 A ^ 2 = (ntrace₁ (Aᴴ * A)).re := by
  rw [nNorm2, mul_pow, Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg d)),
    hsNorm_sq_eq_trace_re, ntrace₁_re_eq]

lemma nNorm2_sq_eq_herm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    nNorm2 A ^ 2 = (ntrace₁ (A * A)).re := by
  rw [nNorm2_sq_eq, hA.eq]

lemma nNorm2₂_sq_eq {d : ℕ} (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    nNorm2₂ X ^ 2 = (ntrace₂ (Xᴴ * X)).re := by
  rw [nNorm2₂, mul_pow, inv_pow, hsNorm_sq_eq_trace_re, ntrace₂_re_eq]

lemma nNorm1_le_nNorm2 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : nNorm1 A ≤ nNorm2 A := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [nNorm1, nNorm2]
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have h1 := traceNorm_le_sqrt_card_mul_hsNorm A
    simp only [Fintype.card_fin] at h1
    rw [nNorm1, nNorm2]
    calc (d : ℝ)⁻¹ * traceNorm A
        ≤ (d : ℝ)⁻¹ * (Real.sqrt (d : ℝ) * hsNorm A) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hd_pos.le)
      _ = Real.sqrt ((d : ℝ)⁻¹) * hsNorm A := by
          rw [Real.sqrt_inv, ← mul_assoc]
          congr 1
          have hsq : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
          field_simp [hd_pos.ne', hsq]
          exact Real.sq_sqrt hd_pos.le

lemma norm_ntrace₁_conjTranspose_mul_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ‖ntrace₁ (Aᴴ * B)‖ ≤ nNorm2 A * nNorm2 B := by
  have hd_inv_nn : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg d)
  simp only [ntrace₁, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hd_inv_nn, nNorm2]
  have h1 := norm_trace_conjTranspose_mul_le A B
  calc (d : ℝ)⁻¹ * ‖(Aᴴ * B).trace‖
      ≤ (d : ℝ)⁻¹ * (hsNorm A * hsNorm B) :=
        mul_le_mul_of_nonneg_left h1 hd_inv_nn
    _ = Real.sqrt ((d : ℝ)⁻¹) * hsNorm A * (Real.sqrt ((d : ℝ)⁻¹) * hsNorm B) := by
        have hsq : Real.sqrt ((d : ℝ)⁻¹) * Real.sqrt ((d : ℝ)⁻¹) = (d : ℝ)⁻¹ :=
          Real.mul_self_sqrt hd_inv_nn
        linear_combination -(hsNorm A * hsNorm B) * hsq

lemma norm_ntrace₁_mul_le_nNorm2 {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ‖ntrace₁ (A * B)‖ ≤ nNorm2 A * nNorm2 B := by
  have h := norm_ntrace₁_conjTranspose_mul_le Aᴴ B
  rw [Matrix.conjTranspose_conjTranspose] at h
  simpa only [nNorm2, hsNorm_conjTranspose] using h

lemma norm_ntrace₁_mul_le_opNorm_nNorm1 {d : ℕ} (B A : Matrix (Fin d) (Fin d) ℂ) :
    ‖ntrace₁ (B * A)‖ ≤ opNorm B * nNorm1 A := by
  have hd_inv_nn : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg d)
  simp only [ntrace₁, nNorm1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hd_inv_nn]
  have h1 := norm_trace_mul_le B A
  calc (d : ℝ)⁻¹ * ‖(B * A).trace‖
      ≤ (d : ℝ)⁻¹ * (opNorm B * traceNorm A) :=
        mul_le_mul_of_nonneg_left h1 hd_inv_nn
    _ = opNorm B * ((d : ℝ)⁻¹ * traceNorm A) := by ring

lemma norm_ntrace₂_conjTranspose_mul_le {d : ℕ}
    (X Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ‖ntrace₂ (Xᴴ * Y)‖ ≤ nNorm2₂ X * nNorm2₂ Y := by
  have hd2_inv_nn : (0 : ℝ) ≤ ((d : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  simp only [ntrace₂, nNorm2₂, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hd2_inv_nn]
  have h1 := norm_trace_conjTranspose_mul_le X Y
  calc ((d : ℝ) ^ 2)⁻¹ * ‖(Xᴴ * Y).trace‖
      ≤ ((d : ℝ) ^ 2)⁻¹ * (hsNorm X * hsNorm Y) :=
        mul_le_mul_of_nonneg_left h1 hd2_inv_nn
    _ = (d : ℝ)⁻¹ * hsNorm X * ((d : ℝ)⁻¹ * hsNorm Y) := by
        rw [← inv_pow]; ring

lemma nNorm2_unitary_mul {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    nNorm2 (U * A) = nNorm2 A := by
  simp only [nNorm2, hsNorm_unitary_mul hU]

lemma nNorm2_mul_unitary {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    nNorm2 (A * U) = nNorm2 A := by
  simp only [nNorm2, hsNorm_mul_unitary A hU]

lemma nNorm2_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    nNorm2 Aᴴ = nNorm2 A := by
  simp only [nNorm2, hsNorm_conjTranspose]

lemma posSemidef_transpose {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) : Aᵀ.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun hA.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using (congrArg star h).symm
  · intro x
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (star x)
    have heq : star x ⬝ᵥ Aᵀ *ᵥ x = star (star x) ⬝ᵥ A *ᵥ star x := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply,
        star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [heq]; exact h

lemma le_transpose_of_le {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (h : A ≤ B) : Aᵀ ≤ Bᵀ := by
  rw [Matrix.le_iff] at h ⊢
  simpa [Matrix.transpose_sub] using posSemidef_transpose h

lemma sqrtMat_transpose {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) : sqrtMat Aᵀ = (sqrtMat A)ᵀ := by
  refine sqrtMat_unique (posSemidef_transpose (sqrtMat_posSemidef hA)) ?_
  rw [← Matrix.transpose_mul, sqrtMat_mul_self hA]

lemma ntrace₁_nonneg_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) : 0 ≤ (ntrace₁ A).re := by
  rw [ntrace₁_re_eq]
  have hle : (0 : Matrix (Fin d) (Fin d) ℂ) ≤ A := Matrix.le_iff.mpr (by simpa using hA)
  have htr : 0 ≤ A.trace.re := by simpa using trace_re_le_of_le hle
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) htr

lemma ntrace₁_le_of_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (h : A ≤ B) : (ntrace₁ A).re ≤ (ntrace₁ B).re := by
  rw [ntrace₁_re_eq, ntrace₁_re_eq]
  exact mul_le_mul_of_nonneg_left (trace_re_le_of_le h) (inv_nonneg.mpr (Nat.cast_nonneg d))

lemma ntrace₁_mul_nonneg {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (ntrace₁ (A * B)).re := by
  rw [ntrace₁_re_eq]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) (trace_re_mul_nonneg hA hB)

lemma ntrace₁_mul_le_of_le {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hBC : B ≤ C) :
    (ntrace₁ (A * B)).re ≤ (ntrace₁ (A * C)).re := by
  rw [ntrace₁_re_eq, ntrace₁_re_eq]
  exact mul_le_mul_of_nonneg_left (trace_re_mul_le_of_le hA hBC)
    (inv_nonneg.mpr (Nat.cast_nonneg d))

lemma posSemidef_sq_le_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {c : ℝ} (hA : A.PosSemidef) (hc : 0 ≤ c)
    (hAc : A ≤ (c : ℂ) • (1 : Matrix n n ℂ)) :
    A * A ≤ (c : ℂ) • A := by
  have heig : ∀ i, 0 ≤ hA.isHermitian.eigenvalues i ∧ hA.isHermitian.eigenvalues i ≤ c := fun i => by
    refine ⟨hA.eigenvalues_nonneg i, ?_⟩
    have h := (opNorm_le_iff_of_posSemidef hA hc).mpr hAc
    rw [opNorm_of_isHermitian hA.isHermitian, pi_norm_le_iff_of_nonneg hc] at h
    have hi := h i
    rw [Real.norm_eq_abs, abs_of_nonneg (hA.eigenvalues_nonneg i)] at hi
    exact hi
  have hAA : A * A = cfc (fun x : ℝ => x * x) A := by
    conv_lhs => rw [← cfc_id_eq hA.isHermitian]
    rw [cfc_mul_cfc hA.isHermitian]
  rw [hAA]
  conv_rhs => arg 2; rw [← cfc_id_eq hA.isHermitian]
  rw [cfc_smul_eq hA.isHermitian]
  exact cfc_le_cfc_of_eigenvalues hA.isHermitian fun i => by nlinarith [heig i]

lemma posSemidef_sq_le_sq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {c : ℝ} (hA : A.PosSemidef) (hc : 0 ≤ c)
    (hAc : A ≤ (c : ℂ) • (1 : Matrix n n ℂ)) :
    A * A ≤ ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  have h1 := posSemidef_sq_le_smul hA hc hAc
  have h2 : (c : ℂ) • A ≤ (c : ℂ) • ((c : ℂ) • (1 : Matrix n n ℂ)) := by
    rw [Matrix.le_iff] at hAc ⊢
    rw [← smul_sub]
    exact hAc.smul (by exact_mod_cast hc)
  have h3 : (c : ℂ) • ((c : ℂ) • (1 : Matrix n n ℂ)) = ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [smul_smul]; congr 1; push_cast; ring
  exact h1.trans (h2.trans_eq h3)

/-- Spectral pure-state decomposition of a PSD matrix: `A = ∑ k, pureState (v k)` with
pairwise orthogonal vectors `v k`. -/
lemma posSemidef_spectral_pureState_sum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ v : n → (n → ℂ),
      A = ∑ k, pureState (v k) ∧
      ∀ i j, i ≠ j → star (v i) ⬝ᵥ v j = 0 := by
  let U : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup n ℂ := hA.isHermitian.eigenvectorUnitary.property
  let lam : n → ℝ := hA.isHermitian.eigenvalues
  let v : n → (n → ℂ) := fun k i => (Real.sqrt (lam k) : ℂ) * U i k
  refine ⟨v, ?_, ?_⟩
  · have hspec := hA.isHermitian.spectral_theorem
    have hspec' : A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Matrix.star_eq_conjTranspose] using hspec
    ext i j
    rw [hspec', Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, pureState, ketBra,
      Matrix.vecMulVec_apply, Pi.star_apply, v, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsq : ((Real.sqrt (lam k) : ℂ) * (Real.sqrt (lam k) : ℂ)) = (lam k : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hA.eigenvalues_nonneg k)
    linear_combination U i k * (starRingEnd ℂ) (U j k) * hsq.symm
  · intro i j hij
    have hUU : (Uᴴ * U) i j = 0 := by
      rw [unitary_conjTranspose_mul_self hU, Matrix.one_apply_ne hij]
    simp only [dotProduct, Pi.star_apply, v, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hsum : ∑ x : n, (Real.sqrt (lam i) : ℂ) * (starRingEnd ℂ) (U x i) * ((Real.sqrt (lam j) : ℂ) * U x j) =
        (Real.sqrt (lam i) : ℂ) * (Real.sqrt (lam j) : ℂ) * (Uᴴ * U) i j := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Matrix.conjTranspose_apply, Complex.star_def]; ring
    rw [hsum, hUU, mul_zero]

lemma trace_re_pureState_mul_pureState {n : Type*} [Fintype n] (a b : n → ℂ) :
    (pureState a * pureState b).trace.re = ‖star a ⬝ᵥ b‖ ^ 2 := by
  have htr : (pureState a * pureState b).trace = (star a ⬝ᵥ b) * (starRingEnd ℂ) (star a ⬝ᵥ b) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState, ketBra,
      Matrix.vecMulVec_apply, Pi.star_apply, dotProduct, ← Complex.star_def, star_sum,
      star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [htr, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

end NormalizedTrace

section LeftUnitaryConjugation

/-- Left local unitary conjugation of a `BetaOptimizer`, preserving `R` and the optimal value. -/
def BetaOptimizer.conjLeft {d : ℕ} (opt : BetaOptimizer d)
    (V : Matrix (Fin d) (Fin d) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    BetaOptimizer d where
  X := (V ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * opt.X * (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))
  P := (V ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * opt.P * (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))
  Q := (V ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * opt.Q * (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))
  R := opt.R
  hP := by
    have h := opt.hP.conjTranspose_mul_mul_same (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))
    simpa [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] using h
  hQ := by
    have h := opt.hQ.conjTranspose_mul_mul_same (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))
    simpa [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] using h
  hPQ := by
    have hW : (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * (V ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
      rw [← Matrix.mul_kronecker_mul, unitary_conjTranspose_mul_self hV, mul_one,
        Matrix.one_kronecker_one]
    calc (V ⊗ₖ 1) * opt.P * (Vᴴ ⊗ₖ 1) * ((V ⊗ₖ 1) * opt.Q * (Vᴴ ⊗ₖ 1))
        = (V ⊗ₖ 1) * opt.P * ((Vᴴ ⊗ₖ 1) * (V ⊗ₖ 1)) * opt.Q * (Vᴴ ⊗ₖ 1) := by
            simp only [Matrix.mul_assoc]
      _ = (V ⊗ₖ 1) * (opt.P * opt.Q) * (Vᴴ ⊗ₖ 1) := by
            rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [opt.hPQ, Matrix.mul_zero, Matrix.zero_mul]
  hX_eq := by rw [opt.hX_eq, Matrix.mul_sub, Matrix.sub_mul]
  hP_tr := by
    have hW : (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * (V ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
      rw [← Matrix.mul_kronecker_mul, unitary_conjTranspose_mul_self hV, mul_one,
        Matrix.one_kronecker_one]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul, opt.hP_tr]
  hQ_tr := by
    have hW : (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * (V ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
      rw [← Matrix.mul_kronecker_mul, unitary_conjTranspose_mul_self hV, mul_one,
        Matrix.one_kronecker_one]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul, opt.hQ_tr]
  hPR := by
    rw [partialTrace₁_local_unitary_conj hV opt.P, opt.hPR]
  hQR := by
    rw [partialTrace₁_local_unitary_conj hV opt.Q, opt.hQR]
  hopt := by
    rw [traceNorm_partialTranspose_local_unitary_left hV opt.X, opt.hopt]

end LeftUnitaryConjugation

section SecondMomentCore

/-- Index type for all spectral terms of `P'` (`inl`) and `Q'` (`inr`): `none` is the
leading term, `some k` runs over residual spectral terms. -/
abbrev SMIdx (d : ℕ) := Option (Fin d × Fin d) ⊕ Option (Fin d × Fin d)

/-- Sign `ε_i ∈ {+1, -1}` associated to spectral index `i`. -/
def smEps {d : ℕ} : SMIdx d → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => -1

/-- Core Section 7 workspace bundled at an optimizer with `3 ≤ d` and `C_univ ≤ β(d)`. -/
structure SMData (d : ℕ) where
  hd : 3 ≤ d
  opt : BetaOptimizer d
  ld : LeadingData opt
  hbeta : C_univ ≤ beta d
  vPos : (Fin d × Fin d) → (Fin d × Fin d → ℂ)
  vNeg : (Fin d × Fin d) → (Fin d × Fin d → ℂ)
  hvPos_sum :
    let W := ld.V_posᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
    W * (opt.P - pureState ld.a) * Wᴴ = ∑ k, pureState (vPos k)
  hvNeg_sum :
    let W := ld.V_posᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
    W * (opt.Q - pureState ld.b) * Wᴴ = ∑ k, pureState (vNeg k)
  hvPos_orth : ∀ i j, i ≠ j → star (vPos i) ⬝ᵥ vPos j = 0
  hvNeg_orth : ∀ i j, i ≠ j → star (vNeg i) ⬝ᵥ vNeg j = 0

lemma exists_SMData {d : ℕ} (hd : 3 ≤ d) (hbeta : C_univ ≤ beta d) : Nonempty (SMData d) := by
  obtain ⟨opt⟩ := exists_beta_optimizer (by omega : 2 ≤ d)
  obtain ⟨ld⟩ := exists_leadingData (by omega : 2 ≤ d) opt
  let W : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := ld.V_posᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
  have hPres' : (W * (opt.P - pureState ld.a) * Wᴴ).PosSemidef := by
    have h := ld.hPres_psd.conjTranspose_mul_mul_same Wᴴ
    simpa [Matrix.conjTranspose_conjTranspose] using h
  have hQres' : (W * (opt.Q - pureState ld.b) * Wᴴ).PosSemidef := by
    have h := ld.hQres_psd.conjTranspose_mul_mul_same Wᴴ
    simpa [Matrix.conjTranspose_conjTranspose] using h
  obtain ⟨vPos, hvPos_sum, hvPos_orth⟩ := posSemidef_spectral_pureState_sum hPres'
  obtain ⟨vNeg, hvNeg_sum, hvNeg_orth⟩ := posSemidef_spectral_pureState_sum hQres'
  exact ⟨⟨hd, opt, ld, hbeta, vPos, vNeg, hvPos_sum, hvNeg_sum, hvPos_orth, hvNeg_orth⟩⟩

namespace SMData

variable {d : ℕ} (sm : SMData d)

lemma hd2 (sm : SMData d) : 2 ≤ d := by have := sm.hd; omega
lemma hd0 (sm : SMData d) : 0 < d := by have := sm.hd; omega
lemma hd_pos (sm : SMData d) : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr sm.hd0
lemma hd_ne (sm : SMData d) : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by have := sm.hd; omega)

def eps (_ : SMData d) : SMIdx d → ℝ := smEps

def W : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  sm.ld.V_posᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)

def U : Matrix (Fin d) (Fin d) ℂ := sm.ld.V_posᴴ * sm.ld.V_neg

def opt' : BetaOptimizer d :=
  sm.opt.conjLeft sm.ld.V_posᴴ (unitary_conjTranspose_mem sm.ld.hV_pos)

noncomputable def A : Matrix (Fin d) (Fin d) ℂ := (Real.sqrt (d : ℝ) : ℂ) • sm.ld.S_Eᵀ
noncomputable def B : Matrix (Fin d) (Fin d) ℂ := (Real.sqrt (d : ℝ) : ℂ) • sm.ld.S_Fᵀ
def rho : Matrix (Fin d) (Fin d) ℂ := (d : ℂ) • sm.opt.Rᵀ
def E' : Matrix (Fin d) (Fin d) ℂ := (d : ℂ) • sm.ld.Eᵀ
def F' : Matrix (Fin d) (Fin d) ℂ := (d : ℂ) • sm.ld.Fᵀ
def J : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (d : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sm.opt.R)
def Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := (d : ℂ) • partialTranspose sm.opt'.X
noncomputable def L : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  absMat sm.Y - ((2 * beta d : ℝ) : ℂ) • sm.J
def O : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := sm.U.map star ⊗ₖ sm.Uᵀ
noncomputable def T : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (sm.O + sm.Oᴴ)

noncomputable def vec : SMIdx d → (Fin d × Fin d → ℂ)
  | Sum.inl none => vecOfMat sm.ld.S_Eᵀ
  | Sum.inl (some k) => sm.vPos k
  | Sum.inr none => vecOfMat (sm.U * sm.ld.S_Fᵀ)
  | Sum.inr (some k) => sm.vNeg k

noncomputable def Amat (i : SMIdx d) : Matrix (Fin d) (Fin d) ℂ :=
  (Real.sqrt (d : ℝ) : ℂ) • matOfVec (sm.vec i)

noncomputable def pwt (i : SMIdx d) : ℝ := vecNorm (sm.vec i) ^ 2

noncomputable def F_ij (i j : SMIdx d) : ℂ := ntrace₁ ((sm.Amat i)ᴴ * sm.U * sm.Amat j)
noncomputable def G_ij (i j : SMIdx d) : ℂ := ntrace₁ ((sm.Amat i)ᴴ * sm.Amat j * sm.U)

noncomputable def M0 : ℝ := (2 - sm.ld.s) / (4 * beta d ^ 2)
noncomputable def wU : ℝ := ‖ntrace₁ (sm.U * sm.U)‖
noncomputable def mU : ℝ := ‖ntrace₁ sm.U‖

lemma hU : sm.U ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  Submonoid.mul_mem _ (unitary_conjTranspose_mem sm.ld.hV_pos) sm.ld.hV_neg

lemma hW : sm.W ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simp only [W, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul,
    unitary_conjTranspose_mul_self sm.ld.hV_pos, mul_one, Matrix.one_kronecker_one]

lemma hbeta_sq (sm : SMData d) : r_univ ≤ 4 * beta d ^ 2 := by
  have hC : 0 < C_univ := by simp only [C_univ]; norm_num
  have : C_univ ^ 2 ≤ beta d ^ 2 := by nlinarith [sm.hbeta]
  simp only [r_univ]; linarith

lemma hbeta_gt (sm : SMData d) : (3 / 2 : ℝ) < 4 * beta d ^ 2 :=
  lt_of_lt_of_le r_univ_gt_three_halves sm.hbeta_sq

lemma hbeta_pos (sm : SMData d) : 0 < beta d :=
  lt_of_lt_of_le (by simp only [C_univ]; norm_num) sm.hbeta

lemma hs_lt_one_fifth : sm.ld.s < 1 / 5 := by
  have ⟨hhs1, hhs2, _⟩ := sm.ld.hs_purity_bounds sm.hd2
  have hs_lt_half : sm.ld.s < 1 / 2 := sm.ld.hs_lt_half sm.hd2 sm.hbeta_gt
  have h1 : r_univ ≤ 2 - 2 * sm.ld.s + 2 * (sm.ld.e ^ 2 + sm.ld.f ^ 2) :=
    sm.hbeta_sq.trans (hhs1.trans hhs2)
  have h2 : sm.ld.e ^ 2 + sm.ld.f ^ 2 ≤ sm.ld.s ^ 2 := by
    simp only [LeadingData.s]
    nlinarith [sm.ld.he_nn, sm.ld.hf_nn]
  have h3 : r_univ ≤ 2 - 2 * sm.ld.s + 2 * sm.ld.s ^ 2 := by linarith
  by_contra hge; push Not at hge
  have h4 : 2 - 2 * sm.ld.s + 2 * sm.ld.s ^ 2 ≤ 2 - 2 * (1 / 5 : ℝ) + 2 * (1 / 5 : ℝ) ^ 2 := by
    have : (2 - 2 * (1 / 5 : ℝ) + 2 * (1 / 5 : ℝ) ^ 2) - (2 - 2 * sm.ld.s + 2 * sm.ld.s ^ 2) =
        2 * (sm.ld.s - 1 / 5) * (4 / 5 - sm.ld.s) := by ring
    nlinarith
  rw [r_univ_eq] at h3
  linarith

lemma hs_le_one_fifth : sm.ld.s ≤ 1 / 5 := sm.hs_lt_one_fifth.le

lemma hM0_bounds : 1 ≤ sm.M0 ∧ sm.M0 ≤ M_val sm.ld.s := by
  have ⟨hhs1, _, hhs3⟩ := sm.ld.hs_purity_bounds sm.hd2
  constructor
  · rw [M0, one_le_div (by linarith [sm.hbeta_gt])]
    exact hhs1.trans hhs3
  · exact div_le_div_of_nonneg_left (by linarith [sm.hs_lt_one_fifth]) r_univ_pos sm.hbeta_sq

lemma hDelta_nn : 0 ≤ Delta_val sm.ld.s sm.ld.h := by
  have h1 := (sm.ld.op_bound_and_h_le sm.hd2 sm.hbeta_gt).2
  have h12s : 0 < 1 - 2 * sm.ld.s := by linarith [sm.hs_lt_one_fifth]
  have h2 := (le_div_iff₀ h12s).mp h1
  simp only [Delta_val]; linarith [sm.hbeta_sq]

lemma hp_pos : 0 < sm.ld.p := by
  have : sm.ld.e ≤ sm.ld.s := by simp only [LeadingData.s]; linarith [sm.ld.hf_nn]
  rw [sm.ld.hp_eq]; linarith [sm.hs_lt_one_fifth]

lemma hq_pos : 0 < sm.ld.q := by
  have : sm.ld.f ≤ sm.ld.s := by simp only [LeadingData.s]; linarith [sm.ld.he_nn]
  rw [sm.ld.hq_eq]; linarith [sm.hs_lt_one_fifth]

lemma hWa : sm.W *ᵥ sm.ld.a = sm.vec (Sum.inl none) := by
  simp only [W, vec]
  rw [sm.ld.ha_eq, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
    unitary_conjTranspose_mul_self sm.ld.hV_pos, mul_one, Matrix.one_kronecker_one,
    Matrix.one_mulVec]
  rfl

lemma hWb : sm.W *ᵥ sm.ld.b = sm.vec (Sum.inr none) := by
  simp only [W, vec, U]
  rw [sm.ld.hb_eq, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, mul_one,
    kronecker_mulVec_vecOfMat, Matrix.transpose_one, Matrix.mul_one]
  rfl

lemma hP'_eq :
    sm.opt'.P = pureState (sm.vec (Sum.inl none)) + ∑ k, pureState (sm.vPos k) := by
  have h1 : sm.opt'.P - pureState (sm.W *ᵥ sm.ld.a) =
      sm.W * (sm.opt.P - pureState sm.ld.a) * sm.Wᴴ := by
    rw [← pureState_mulVec_conj]
    simp only [opt', BetaOptimizer.conjLeft, W, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub,
      Matrix.sub_mul]
  rw [sm.hWa] at h1
  have h2 : sm.opt'.P - pureState (sm.vec (Sum.inl none)) = ∑ k, pureState (sm.vPos k) := by
    rw [h1]; exact sm.hvPos_sum
  calc sm.opt'.P = pureState (sm.vec (Sum.inl none)) +
        (sm.opt'.P - pureState (sm.vec (Sum.inl none))) := by abel
    _ = pureState (sm.vec (Sum.inl none)) + ∑ k, pureState (sm.vPos k) := by rw [h2]

lemma hQ'_eq :
    sm.opt'.Q = pureState (sm.vec (Sum.inr none)) + ∑ k, pureState (sm.vNeg k) := by
  have h1 : sm.opt'.Q - pureState (sm.W *ᵥ sm.ld.b) =
      sm.W * (sm.opt.Q - pureState sm.ld.b) * sm.Wᴴ := by
    rw [← pureState_mulVec_conj]
    simp only [opt', BetaOptimizer.conjLeft, W, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub,
      Matrix.sub_mul]
  rw [sm.hWb] at h1
  have h2 : sm.opt'.Q - pureState (sm.vec (Sum.inr none)) = ∑ k, pureState (sm.vNeg k) := by
    rw [h1]; exact sm.hvNeg_sum
  calc sm.opt'.Q = pureState (sm.vec (Sum.inr none)) +
        (sm.opt'.Q - pureState (sm.vec (Sum.inr none))) := by abel
    _ = pureState (sm.vec (Sum.inr none)) + ∑ k, pureState (sm.vNeg k) := by rw [h2]

lemma hX'_eq_sum :
    sm.opt'.X = ∑ i : SMIdx d, (smEps i : ℂ) • pureState (sm.vec i) := by
  rw [sm.opt'.hX_eq, sm.hP'_eq, sm.hQ'_eq, Fintype.sum_sum_type, Fintype.sum_option,
    Fintype.sum_option]
  simp only [smEps, Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul,
    Finset.sum_neg_distrib, vec]
  abel

lemma hvec_orth {i j : SMIdx d} (hij : i ≠ j) :
    star (sm.vec i) ⬝ᵥ sm.vec j = 0 := by
  have h_pos_lead : ∀ k, star (sm.vPos k) ⬝ᵥ sm.vec (Sum.inl none) = 0 := by
    have hmul : (∑ k, pureState (sm.vPos k)) * pureState (sm.vec (Sum.inl none)) = 0 := by
      have hvP : ∑ k, pureState (sm.vPos k) = sm.W * (sm.opt.P - pureState sm.ld.a) * sm.Wᴴ :=
        sm.hvPos_sum.symm
      rw [hvP, ← sm.hWa, ← pureState_mulVec_conj]
      have hWW : sm.Wᴴ * sm.W = 1 := unitary_conjTranspose_mul_self sm.hW
      calc sm.W * (sm.opt.P - pureState sm.ld.a) * sm.Wᴴ * (sm.W * pureState sm.ld.a * sm.Wᴴ)
          = sm.W * (sm.opt.P - pureState sm.ld.a) * (sm.Wᴴ * sm.W) * pureState sm.ld.a * sm.Wᴴ := by
              simp only [Matrix.mul_assoc]
        _ = sm.W * ((sm.opt.P - pureState sm.ld.a) * pureState sm.ld.a) * sm.Wᴴ := by
              rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [sm.ld.hPres_orth, Matrix.mul_zero, Matrix.zero_mul]
    have htr : ∑ k, ‖star (sm.vPos k) ⬝ᵥ sm.vec (Sum.inl none)‖ ^ 2 = 0 := by
      have h := congrArg (fun M : Matrix _ _ ℂ => M.trace.re) hmul
      rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Matrix.trace_zero,
        Complex.zero_re] at h
      simpa only [trace_re_pureState_mul_pureState] using h
    intro k
    have hk : ‖star (sm.vPos k) ⬝ᵥ sm.vec (Sum.inl none)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp htr k (Finset.mem_univ k)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)
  have h_neg_lead : ∀ k, star (sm.vNeg k) ⬝ᵥ sm.vec (Sum.inr none) = 0 := by
    have hmul : (∑ k, pureState (sm.vNeg k)) * pureState (sm.vec (Sum.inr none)) = 0 := by
      have hvQ : ∑ k, pureState (sm.vNeg k) = sm.W * (sm.opt.Q - pureState sm.ld.b) * sm.Wᴴ :=
        sm.hvNeg_sum.symm
      rw [hvQ, ← sm.hWb, ← pureState_mulVec_conj]
      have hWW : sm.Wᴴ * sm.W = 1 := unitary_conjTranspose_mul_self sm.hW
      calc sm.W * (sm.opt.Q - pureState sm.ld.b) * sm.Wᴴ * (sm.W * pureState sm.ld.b * sm.Wᴴ)
          = sm.W * (sm.opt.Q - pureState sm.ld.b) * (sm.Wᴴ * sm.W) * pureState sm.ld.b * sm.Wᴴ := by
              simp only [Matrix.mul_assoc]
        _ = sm.W * ((sm.opt.Q - pureState sm.ld.b) * pureState sm.ld.b) * sm.Wᴴ := by
              rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [sm.ld.hQres_orth, Matrix.mul_zero, Matrix.zero_mul]
    have htr : ∑ k, ‖star (sm.vNeg k) ⬝ᵥ sm.vec (Sum.inr none)‖ ^ 2 = 0 := by
      have h := congrArg (fun M : Matrix _ _ ℂ => M.trace.re) hmul
      rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Matrix.trace_zero,
        Complex.zero_re] at h
      simpa only [trace_re_pureState_mul_pureState] using h
    intro k
    have hk : ‖star (sm.vNeg k) ⬝ᵥ sm.vec (Sum.inr none)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp htr k (Finset.mem_univ k)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)
  have h_cross : ∀ (a b : Option (Fin d × Fin d)),
      star (sm.vec (Sum.inl a)) ⬝ᵥ sm.vec (Sum.inr b) = 0 := by
    have hP_sum : sm.opt'.P = ∑ a : Option (Fin d × Fin d), pureState (sm.vec (Sum.inl a)) := by
      rw [Fintype.sum_option]; exact sm.hP'_eq
    have hQ_sum : sm.opt'.Q = ∑ b : Option (Fin d × Fin d), pureState (sm.vec (Sum.inr b)) := by
      rw [Fintype.sum_option]; exact sm.hQ'_eq
    have hPQ0 := congrArg (fun M : Matrix _ _ ℂ => M.trace.re) sm.opt'.hPQ
    rw [hP_sum, hQ_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum,
      Matrix.trace_zero, Complex.zero_re] at hPQ0
    have htr : ∑ a : Option (Fin d × Fin d), ∑ b : Option (Fin d × Fin d),
        ‖star (sm.vec (Sum.inl a)) ⬝ᵥ sm.vec (Sum.inr b)‖ ^ 2 = 0 := by
      simpa only [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum,
        trace_re_pureState_mul_pureState] using hPQ0
    intro a b
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp htr a (Finset.mem_univ a)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp ha b (Finset.mem_univ b)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hb)
  have hsymm : ∀ x y : Fin d × Fin d → ℂ, star x ⬝ᵥ y = 0 → star y ⬝ᵥ x = 0 := by
    intro x y h
    have : star y ⬝ᵥ x = star (star x ⬝ᵥ y) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [this, h, star_zero]
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      cases a with
      | none =>
        cases b with
        | none => exact absurd rfl hij
        | some k => exact hsymm _ _ (h_pos_lead k)
      | some k =>
        cases b with
        | none => exact h_pos_lead k
        | some l => exact sm.hvPos_orth k l (fun h => hij (by rw [h]))
    | inr b => exact h_cross a b
  | inr a =>
    cases j with
    | inl b => exact hsymm _ _ (h_cross b a)
    | inr b =>
      cases a with
      | none =>
        cases b with
        | none => exact absurd rfl hij
        | some k => exact hsymm _ _ (h_neg_lead k)
      | some k =>
        cases b with
        | none => exact h_neg_lead k
        | some l => exact sm.hvNeg_orth k l (fun h => hij (by rw [h]))

lemma hAmat_inl_none : sm.Amat (Sum.inl none) = sm.A := by
  ext i j; simp [Amat, A, vec, matOfVec, vecOfMat]

lemma hAmat_inr_none : sm.Amat (Sum.inr none) = sm.U * sm.B := by
  ext i j; simp [Amat, B, vec, matOfVec, vecOfMat]

lemma hAmat_inner (i j : SMIdx d) :
    ntrace₁ ((sm.Amat i)ᴴ * sm.Amat j) = if i = j then (sm.pwt i : ℂ) else 0 := by
  have hd_ne := sm.hd_ne
  have hsq : ((Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ)) = ((d : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d)
  have htr : ntrace₁ ((sm.Amat i)ᴴ * sm.Amat j) = star (sm.vec i) ⬝ᵥ sm.vec j := by
    simp only [ntrace₁, Amat, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, Matrix.trace_smul, smul_eq_mul]
    rw [← mul_assoc]
    have hinv : (((d : ℝ)⁻¹ : ℝ) : ℂ) * ((d : ℝ) : ℂ) = 1 := by
      push_cast; exact inv_mul_cancel₀ hd_ne
    rw [hinv, one_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      matOfVec, dotProduct, Pi.star_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [htr]
  split_ifs with h
  · subst h
    rw [star_dotProduct_self_eq_vecNorm_sq]; rfl
  · exact sm.hvec_orth h

lemma hnNorm2_Amat (i : SMIdx d) : nNorm2 (sm.Amat i) ^ 2 = sm.pwt i := by
  rw [nNorm2_sq_eq, sm.hAmat_inner i i]; simp

lemma hpwt_inl_none : sm.pwt (Sum.inl none) = sm.ld.p := by
  simpa [pwt, vec, LeadingData.u] using sm.ld.hu_norm

lemma hpwt_inr_none : sm.pwt (Sum.inr none) = sm.ld.q := by
  have h1 : sm.vec (Sum.inr none) = sm.W *ᵥ sm.ld.b := sm.hWb.symm
  rw [pwt, h1, vecNorm_unitary_mulVec sm.hW, sm.ld.hb_norm]

lemma hsum_pwt_pos_res : ∑ k : Fin d × Fin d, sm.pwt (Sum.inl (some k)) = sm.ld.e := by
  have h1 : (sm.W * (sm.opt.P - pureState sm.ld.a) * sm.Wᴴ).trace = ((sm.ld.e : ℝ) : ℂ) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul_self sm.hW,
      Matrix.one_mul, sm.ld.hPres_tr]; rfl
  have hvP : sm.W * (sm.opt.P - pureState sm.ld.a) * sm.Wᴴ = ∑ k, pureState (sm.vPos k) :=
    sm.hvPos_sum
  rw [hvP, Matrix.trace_sum] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.re_sum, Complex.ofReal_re] at h2
  simpa only [trace_pureState, Complex.ofReal_re, pwt, vec] using h2

lemma hsum_pwt_neg_res : ∑ k : Fin d × Fin d, sm.pwt (Sum.inr (some k)) = sm.ld.f := by
  have h1 : (sm.W * (sm.opt.Q - pureState sm.ld.b) * sm.Wᴴ).trace = ((sm.ld.f : ℝ) : ℂ) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul_self sm.hW,
      Matrix.one_mul, sm.ld.hQres_tr]; rfl
  have hvQ : sm.W * (sm.opt.Q - pureState sm.ld.b) * sm.Wᴴ = ∑ k, pureState (sm.vNeg k) :=
    sm.hvNeg_sum
  rw [hvQ, Matrix.trace_sum] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.re_sum, Complex.ofReal_re] at h2
  simpa only [trace_pureState, Complex.ofReal_re, pwt, vec] using h2

lemma hAmat_conj_mul_eq (i : SMIdx d) :
    (sm.Amat i)ᴴ * sm.Amat i = (d : ℂ) • (partialTrace₁ (pureState (sm.vec i)))ᵀ := by
  have hsq : ((Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ)) = (d : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d)
  ext b₁ b₂
  simp only [Amat, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    matOfVec, Matrix.transpose_apply, partialTrace₁_apply, pureState, ketBra,
    Matrix.vecMulVec_apply, Pi.star_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ => mul_comm _ _

lemma hsum_pos_res_sq :
    ∑ k : Fin d × Fin d, (sm.Amat (Sum.inl (some k)))ᴴ * sm.Amat (Sum.inl (some k)) = sm.E' := by
  have hpt : partialTrace₁ (∑ k, pureState (sm.vPos k)) = sm.ld.E := by
    rw [← sm.hvPos_sum]
    simpa [W, LeadingData.E, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose] using
      partialTrace₁_local_unitary_conj (unitary_conjTranspose_mem sm.ld.hV_pos)
        (sm.opt.P - pureState sm.ld.a)
  simp only [hAmat_conj_mul_eq, vec, ← Finset.smul_sum, ← Matrix.transpose_sum,
    ← partialTrace₁_sum, hpt, E']

lemma hsum_neg_res_sq :
    ∑ k : Fin d × Fin d, (sm.Amat (Sum.inr (some k)))ᴴ * sm.Amat (Sum.inr (some k)) = sm.F' := by
  have hpt : partialTrace₁ (∑ k, pureState (sm.vNeg k)) = sm.ld.F := by
    rw [← sm.hvNeg_sum]
    simpa [W, LeadingData.F, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose] using
      partialTrace₁_local_unitary_conj (unitary_conjTranspose_mem sm.ld.hV_pos)
        (sm.opt.Q - pureState sm.ld.b)
  simp only [hAmat_conj_mul_eq, vec, ← Finset.smul_sum, ← Matrix.transpose_sum,
    ← partialTrace₁_sum, hpt, F']

lemma hrho_psd : sm.rho.PosSemidef :=
  (posSemidef_transpose sm.opt.hR).smul (by exact_mod_cast (Nat.cast_nonneg d))

lemma hrho_ntrace : ntrace₁ sm.rho = 1 := by
  have hd_ne := sm.hd_ne
  simp only [ntrace₁, rho, Matrix.trace_smul, smul_eq_mul, Matrix.trace_transpose, sm.opt.hR_tr,
    mul_one]
  push_cast
  exact inv_mul_cancel₀ hd_ne

lemma hrho_le_M0 : sm.rho ≤ (sm.M0 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hop := (sm.ld.op_bound_and_h_le sm.hd2 sm.hbeta_gt).1
  have h12s_nn : 0 ≤ 1 - 2 * sm.ld.s := by linarith [sm.hs_lt_one_fifth]
  have hL_psd : (sm.ld.L_E + sm.ld.L_F).PosSemidef := sm.ld.hL_E_psd.add sm.ld.hL_F_psd
  have hR_le : ((4 * beta d ^ 2 * (d : ℝ) : ℝ) : ℂ) • sm.opt.R ≤
      ((2 - sm.ld.s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    have hsub : ((2 - sm.ld.s : ℝ) : ℂ) • suppProj sm.opt.R -
        ((1 - 2 * sm.ld.s : ℝ) : ℂ) • (sm.ld.L_E + sm.ld.L_F) ≤
        ((2 - sm.ld.s : ℝ) : ℂ) • suppProj sm.opt.R := by
      rw [Matrix.le_iff, sub_sub_cancel]
      exact hL_psd.smul (by exact_mod_cast h12s_nn)
    have hsupp : ((2 - sm.ld.s : ℝ) : ℂ) • suppProj sm.opt.R ≤
        ((2 - sm.ld.s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp (suppProj_le_one sm.opt.hR)).smul
        (by exact_mod_cast (show 0 ≤ 2 - sm.ld.s by linarith [sm.hs_lt_one_fifth]))
    exact hop.trans (hsub.trans hsupp)
  have h4c_pos : 0 < 4 * beta d ^ 2 := by linarith [sm.hbeta_gt]
  have hscaled : (((4 * beta d ^ 2)⁻¹ : ℝ) : ℂ) •
        (((4 * beta d ^ 2 * (d : ℝ) : ℝ) : ℂ) • sm.opt.R) ≤
      (((4 * beta d ^ 2)⁻¹ : ℝ) : ℂ) •
        (((2 - sm.ld.s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hR_le).smul (by exact_mod_cast (inv_nonneg.mpr h4c_pos.le))
  have hlhs : (((4 * beta d ^ 2)⁻¹ : ℝ) : ℂ) •
      (((4 * beta d ^ 2 * (d : ℝ) : ℝ) : ℂ) • sm.opt.R) = (d : ℂ) • sm.opt.R := by
    rw [smul_smul]; congr 1
    exact_mod_cast (by field_simp [h4c_pos.ne', sm.hbeta_pos.ne'] : (4 * beta d ^ 2)⁻¹ * (4 * beta d ^ 2 * (d : ℝ)) = (d : ℝ))
  have hrhs : (((4 * beta d ^ 2)⁻¹ : ℝ) : ℂ) •
      (((2 - sm.ld.s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      (sm.M0 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [smul_smul]; congr 1
    simp only [M0]; push_cast; ring
  rw [hlhs, hrhs] at hscaled
  simpa [rho, Matrix.transpose_smul, Matrix.transpose_one] using le_transpose_of_le hscaled

lemma hrho_le_M : sm.rho ≤ (M_val sm.ld.s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  refine sm.hrho_le_M0.trans ?_
  rw [Matrix.le_iff, ← sub_smul]
  have hnn : 0 ≤ M_val sm.ld.s - sm.M0 := sub_nonneg.mpr sm.hM0_bounds.2
  have h1 : (1 : Matrix (Fin d) (Fin d) ℂ).PosSemidef := Matrix.PosSemidef.one
  have : ((M_val sm.ld.s : ℂ) - (sm.M0 : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) =
      ((M_val sm.ld.s - sm.M0 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by push_cast; rfl
  rw [this]
  exact h1.smul (by exact_mod_cast hnn)

lemma hA_psd : sm.A.PosSemidef :=
  (posSemidef_transpose sm.ld.hS_E_psd).smul (by exact_mod_cast Real.sqrt_nonneg _)

lemma hB_psd : sm.B.PosSemidef :=
  (posSemidef_transpose sm.ld.hS_F_psd).smul (by exact_mod_cast Real.sqrt_nonneg _)

lemma hA_sq : sm.A * sm.A = sm.rho - sm.E' := by
  have hsq : ((Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ)) = (d : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d)
  simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, ← Matrix.transpose_mul,
    sm.ld.hS_E_sq, Matrix.transpose_sub, smul_sub, rho, E']

lemma hB_sq : sm.B * sm.B = sm.rho - sm.F' := by
  have hsq : ((Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ)) = (d : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d)
  simp only [B, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, ← Matrix.transpose_mul,
    sm.ld.hS_F_sq, Matrix.transpose_sub, smul_sub, rho, F']

lemma hA_le_sqrtM :
    sm.A ≤ (Real.sqrt (M_val sm.ld.s) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hM_nn : 0 ≤ M_val sm.ld.s := by linarith [(M_val_bounds sm.ld.hs_nn sm.hs_le_one_fifth).1]
  have hAA_le : sm.A * sm.A ≤ (M_val sm.ld.s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [sm.hA_sq]
    have hE'_psd : sm.E'.PosSemidef :=
      (posSemidef_transpose sm.ld.hE_psd).smul (by exact_mod_cast Nat.cast_nonneg d)
    have h1 : sm.rho - sm.E' ≤ sm.rho := by rw [Matrix.le_iff, sub_sub_cancel]; exact hE'_psd
    exact h1.trans sm.hrho_le_M
  have hAA_psd : (sm.A * sm.A).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self sm.A
    rwa [sm.hA_psd.isHermitian.eq] at h
  have hM1_psd : ((M_val sm.ld.s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast hM_nn)
  have hmono := sqrtMat_mono hAA_psd hM1_psd hAA_le
  have h1 : sqrtMat (sm.A * sm.A) = sm.A := sqrtMat_unique sm.hA_psd rfl
  have h2 : sqrtMat ((M_val sm.ld.s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      (Real.sqrt (M_val sm.ld.s) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [sqrtMat_smul Matrix.PosSemidef.one hM_nn,
      sqrtMat_unique Matrix.PosSemidef.one (Matrix.one_mul 1)]
  rwa [h1, h2] at hmono

lemma hB_le_sqrtM :
    sm.B ≤ (Real.sqrt (M_val sm.ld.s) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hM_nn : 0 ≤ M_val sm.ld.s := by linarith [(M_val_bounds sm.ld.hs_nn sm.hs_le_one_fifth).1]
  have hBB_le : sm.B * sm.B ≤ (M_val sm.ld.s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [sm.hB_sq]
    have hF'_psd : sm.F'.PosSemidef :=
      (posSemidef_transpose sm.ld.hF_psd).smul (by exact_mod_cast Nat.cast_nonneg d)
    have h1 : sm.rho - sm.F' ≤ sm.rho := by rw [Matrix.le_iff, sub_sub_cancel]; exact hF'_psd
    exact h1.trans sm.hrho_le_M
  have hBB_psd : (sm.B * sm.B).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self sm.B
    rwa [sm.hB_psd.isHermitian.eq] at h
  have hM1_psd : ((M_val sm.ld.s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast hM_nn)
  have hmono := sqrtMat_mono hBB_psd hM1_psd hBB_le
  have h1 : sqrtMat (sm.B * sm.B) = sm.B := sqrtMat_unique sm.hB_psd rfl
  have h2 : sqrtMat ((M_val sm.ld.s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      (Real.sqrt (M_val sm.ld.s) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [sqrtMat_smul Matrix.PosSemidef.one hM_nn,
      sqrtMat_unique Matrix.PosSemidef.one (Matrix.one_mul 1)]
  rwa [h1, h2] at hmono

lemma hopNorm_A_le : opNorm sm.A ≤ Real.sqrt (M_val sm.ld.s) :=
  (opNorm_le_iff_of_posSemidef sm.hA_psd (Real.sqrt_nonneg _)).mpr sm.hA_le_sqrtM

lemma hopNorm_B_le : opNorm sm.B ≤ Real.sqrt (M_val sm.ld.s) :=
  (opNorm_le_iff_of_posSemidef sm.hB_psd (Real.sqrt_nonneg _)).mpr sm.hB_le_sqrtM

lemma hA_sub_B_eq : sm.A - sm.B = (Real.sqrt (d : ℝ) : ℂ) • (sm.ld.D_F - sm.ld.D_E)ᵀ := by
  simp only [A, B, LeadingData.D_E, LeadingData.D_F, ← smul_sub, ← Matrix.transpose_sub]
  congr 2; abel

lemma hnNorm2_A_sub_B_sq : nNorm2 (sm.A - sm.B) ^ 2 = sm.ld.ell := by
  rw [sm.hA_sub_B_eq, nNorm2, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), hsNorm_transpose, ← mul_assoc,
    ← Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg d)), inv_mul_cancel₀ sm.hd_pos.ne',
    Real.sqrt_one, one_mul]
  have hneg : hsNorm (sm.ld.D_F - sm.ld.D_E) = hsNorm (sm.ld.D_E - sm.ld.D_F) := by
    rw [show sm.ld.D_F - sm.ld.D_E = -(sm.ld.D_E - sm.ld.D_F) by abel, hsNorm_neg]
  rw [hneg, sm.ld.hell_eq_hsNorm_sq]

lemma hnNorm1_A_sub_B_sq_le : nNorm1 (sm.A - sm.B) ^ 2 ≤ sm.ld.s * sm.ld.h := by
  have hd_pos := sm.hd_pos
  have h1 : nNorm1 (sm.A - sm.B) = (Real.sqrt (d : ℝ))⁻¹ * traceNorm (matOfVec sm.ld.z) := by
    rw [nNorm1, sm.hA_sub_B_eq, traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), ← sm.ld.hmatOfVec_z, ← mul_assoc]
    congr 1
    have hsq : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    field_simp [hd_pos.ne', hsq]
    exact Real.sq_sqrt hd_pos.le
  rw [h1, mul_pow, inv_pow, Real.sq_sqrt hd_pos.le]
  have hdisc := (sm.ld.discrepancy_estimates sm.hd2 sm.hbeta_gt).2
  calc (d : ℝ)⁻¹ * traceNorm (matOfVec sm.ld.z) ^ 2
      ≤ (d : ℝ)⁻¹ * ((d : ℝ) * sm.ld.s * sm.ld.h) :=
        mul_le_mul_of_nonneg_left hdisc (inv_nonneg.mpr hd_pos.le)
    _ = sm.ld.s * sm.ld.h := by field_simp [hd_pos.ne']

lemma hA_nNorm2_sq : nNorm2 sm.A ^ 2 = sm.ld.p := by
  rw [← sm.hAmat_inl_none, sm.hnNorm2_Amat, sm.hpwt_inl_none]

lemma hB_nNorm2_sq : nNorm2 sm.B ^ 2 = sm.ld.q := by
  have h1 : nNorm2 sm.B = nNorm2 (sm.U * sm.B) := (nNorm2_unitary_mul sm.hU sm.B).symm
  rw [h1, ← sm.hAmat_inr_none, sm.hnNorm2_Amat, sm.hpwt_inr_none]

lemma hsqrtM_ntrace_A_ge : sm.ld.p ≤ Real.sqrt (M_val sm.ld.s) * (ntrace₁ sm.A).re := by
  have h1 := posSemidef_sq_le_smul sm.hA_psd (Real.sqrt_nonneg _) sm.hA_le_sqrtM
  have h2 := ntrace₁_le_of_le h1
  rw [ntrace₁_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h2
  rw [← sm.hA_nNorm2_sq, nNorm2_sq_eq_herm sm.hA_psd.isHermitian]
  exact h2

lemma hsqrtM_ntrace_B_ge : sm.ld.q ≤ Real.sqrt (M_val sm.ld.s) * (ntrace₁ sm.B).re := by
  have h1 := posSemidef_sq_le_smul sm.hB_psd (Real.sqrt_nonneg _) sm.hB_le_sqrtM
  have h2 := ntrace₁_le_of_le h1
  rw [ntrace₁_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h2
  rw [← sm.hB_nNorm2_sq, nNorm2_sq_eq_herm sm.hB_psd.isHermitian]
  exact h2

/-! ### Lemma 7.1 (`lem:weighted-res`): Weighted residual bound -/

lemma hJ_psd : sm.J.PosSemidef := by
  have h1 : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sm.opt.R).PosSemidef :=
    Matrix.PosSemidef.one.kronecker sm.opt.hR
  exact h1.smul (by exact_mod_cast (Nat.cast_nonneg d))

lemma hY_herm : sm.Y.IsHermitian := by
  have h1 : (partialTranspose sm.opt'.X).IsHermitian := sm.opt'.hX_pt_herm
  simpa [Y, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    using congrArg ((d : ℂ) • ·) h1.eq

lemma hL_herm : sm.L.IsHermitian := by
  refine (absMat_posSemidef sm.Y).isHermitian.sub ?_
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    using congrArg (((2 * beta d : ℝ) : ℂ) • ·) sm.hJ_psd.isHermitian.eq

/-- **Lemma 7.1 (`lem:weighted-res`)**: Weighted residual identity and `|L|₂² ≤ M₀ Δ`. -/
theorem weighted_res_bound :
    let Jinv : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      (((d : ℝ)⁻¹ : ℝ) : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ pinv sm.opt.R)
    (ntrace₂ (Jinv * (sm.L * sm.L))).re =
      (ntrace₂ (Jinv * (sm.Y * sm.Y))).re - 4 * beta d ^ 2 ∧
    (ntrace₂ (Jinv * (sm.L * sm.L))).re ≤ Delta_val sm.ld.s sm.ld.h ∧
    nNorm2₂ sm.L ^ 2 ≤ sm.M0 * Delta_val sm.ld.s sm.ld.h := by
  intro Jinv
  have hd_pos := sm.hd_pos
  have hd_ne := sm.hd_ne
  have hd_gt0 : 0 < d := by have := sm.hd; omega
  let PS : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ suppProj sm.opt.R
  have hPS_herm : PS.IsHermitian := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [PS, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    have h1 := congrFun (congrFun (suppProj_posSemidef sm.opt.hR).isHermitian.eq b₁) b₂
    simp only [Matrix.conjTranspose_apply] at h1
    by_cases ha : a₁ = a₂
    · subst ha; simp [h1]
    · simp [ha, Ne.symm ha]
  have hPS_idem : PS * PS = PS := by
    simp only [PS, ← Matrix.mul_kronecker_mul, mul_one, suppProj_mul_self sm.opt.hR]
  have h1mPS_eq : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - PS =
      (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ ((1 : Matrix (Fin d) (Fin d) ℂ) - suppProj sm.opt.R) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [PS, Matrix.sub_apply, Matrix.one_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  have h1mPS_psd : (1 - PS).PosSemidef := by
    rw [h1mPS_eq]
    exact Matrix.PosSemidef.one.kronecker (Matrix.le_iff.mp (suppProj_le_one sm.opt.hR))
  -- Support containment: PS * Y = Y, PS * absMat Y = absMat Y, PS * L = L
  have hPS_X : PS * sm.opt'.X = sm.opt'.X := by
    have hPS_pos : ∀ {M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ},
        M.PosSemidef → partialTrace₁ M = sm.opt.R → PS * M = M := by
      intro M hM hMR
      have htr0 : ((1 - PS) * M).trace.re = 0 := by
        rw [h1mPS_eq, ← trace_partialTrace₁, partialTrace₁_kronecker_one_mul, hMR,
          Matrix.sub_mul, Matrix.one_mul, suppProj_mul_eq_self_of_le sm.opt.hR sm.opt.hR le_rfl,
          sub_self, Matrix.trace_zero, Complex.zero_re]
      have h0 := posSemidef_mul_eq_zero_of_trace_re_eq_zero h1mPS_psd hM htr0
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0
      exact h0.symm
    rw [sm.opt'.hX_eq, Matrix.mul_sub, hPS_pos sm.opt'.hP sm.opt'.hPR,
      hPS_pos sm.opt'.hQ sm.opt'.hQR]
  have hPS_Y : PS * sm.Y = sm.Y := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have h := congrFun (congrFun hPS_X (a₂, b₁)) (a₁, b₂)
    simp only [PS, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul] at h
    rw [Finset.sum_comm] at h
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
    simp only [PS, Y, Matrix.smul_apply, smul_eq_mul, partialTranspose_apply,
      Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hfactor : (∑ x : Fin d, suppProj sm.opt.R b₁ x * ((d : ℂ) * sm.opt'.X (a₂, x) (a₁, b₂))) =
        (d : ℂ) * ∑ x : Fin d, suppProj sm.opt.R b₁ x * sm.opt'.X (a₂, x) (a₁, b₂) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hfactor, h]
  have hPS_absY : PS * absMat sm.Y = absMat sm.Y := by
    have h1mY : (1 - PS) * sm.Y = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPS_Y, sub_self]
    have htr0 : (((1 - PS) * absMat sm.Y)ᴴ * ((1 - PS) * absMat sm.Y)).trace.re = 0 := by
      have h1m_idem : (1 - PS) * (1 - PS) = 1 - PS := by
        calc (1 - PS) * (1 - PS) = 1 - PS - PS + PS * PS := by noncomm_ring
          _ = 1 - PS := by rw [hPS_idem]; abel
      have h2 : (((1 - PS) * absMat sm.Y)ᴴ * ((1 - PS) * absMat sm.Y)).trace =
          ((1 - PS) * (absMat sm.Y * absMat sm.Y)).trace := by
        rw [Matrix.conjTranspose_mul, h1mPS_psd.isHermitian.eq,
          (absMat_posSemidef sm.Y).isHermitian.eq]
        calc (absMat sm.Y * (1 - PS) * ((1 - PS) * absMat sm.Y)).trace
            = (absMat sm.Y * ((1 - PS) * (1 - PS)) * absMat sm.Y).trace := by
                simp only [Matrix.mul_assoc]
          _ = (absMat sm.Y * (1 - PS) * absMat sm.Y).trace := by rw [h1m_idem]
          _ = (absMat sm.Y * (absMat sm.Y * (1 - PS))).trace := by
                rw [Matrix.trace_mul_comm]
          _ = ((1 - PS) * (absMat sm.Y * absMat sm.Y)).trace := by
                rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      rw [h2, absMat_mul_self, sm.hY_herm.eq, ← Matrix.mul_assoc, h1mY,
        Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    have h0 : (1 - PS) * absMat sm.Y = 0 := by
      rw [← hsNorm_eq_zero, ← sq_eq_zero_iff, hsNorm_sq_eq_trace_re]
      exact htr0
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0
    exact h0.symm
  have hJinv_J : Jinv * sm.J = PS := by
    simp only [Jinv, J, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul,
      mul_one, pinv_mul sm.opt.hR, PS]
    have hinv : (d : ℂ) * (((d : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by push_cast; exact mul_inv_cancel₀ hd_ne
    rw [hinv, one_smul]
  have hJ_Jinv : sm.J * Jinv = PS := by
    simp only [Jinv, J, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul,
      mul_one, mul_pinv sm.opt.hR, PS]
    have hinv : (((d : ℝ)⁻¹ : ℝ) : ℂ) * (d : ℂ) = 1 := by push_cast; exact inv_mul_cancel₀ hd_ne
    rw [hinv, one_smul]
  have hPS_J : PS * sm.J = sm.J := by
    simp only [PS, J, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, mul_one,
      suppProj_mul_eq_self_of_le sm.opt.hR sm.opt.hR le_rfl]
  have hPS_L : PS * sm.L = sm.L := by
    rw [L, Matrix.mul_sub, Matrix.mul_smul, hPS_absY, hPS_J]
  -- Marginal identity on opt' gives τ₂(|Y|) = 2 c and τ₂(J) = 1
  have htr_absY : ntrace₂ (absMat sm.Y) = ((2 * beta d : ℝ) : ℂ) := by
    have ⟨hmarg1, hmarg2, _, _⟩ := marginal_identity_and_cauchy_schwarz sm.hd2 sm.opt'
    have h1 : absMat sm.Y = (d : ℂ) • absMat (partialTranspose sm.opt'.X) := by
      have hpsd : ((d : ℂ) • absMat (partialTranspose sm.opt'.X)).PosSemidef :=
        (absMat_posSemidef _).smul (by exact_mod_cast Nat.cast_nonneg d)
      refine sqrtMat_unique hpsd ?_
      simp only [Y, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_smul,
        Complex.star_def, map_natCast, absMat_mul_self]
    rw [h1, ntrace₂_smul, ntrace₂, ← trace_partialTrace₁, hmarg1, hmarg2]
    simp only [opt', BetaOptimizer.conjLeft, Matrix.trace_smul, smul_eq_mul, sm.opt.hR_tr, mul_one]
    push_cast
    field_simp [hd_ne]
  have htr_J : ntrace₂ sm.J = 1 := by
    rw [J, ntrace₂_smul, ntrace₂_kronecker, ntrace₁_one hd_gt0, one_mul, ntrace₁,
      sm.opt.hR_tr, mul_one]
    push_cast
    exact mul_inv_cancel₀ hd_ne
  -- Identity 1: τ₂(J⁻¹ L²) = τ₂(J⁻¹ Y²) - 4 c²
  have hident : (ntrace₂ (Jinv * (sm.L * sm.L))).re =
      (ntrace₂ (Jinv * (sm.Y * sm.Y))).re - 4 * beta d ^ 2 := by
    have hLsq : sm.L * sm.L = sm.Y * sm.Y - ((2 * beta d : ℝ) : ℂ) • (absMat sm.Y * sm.J) -
        ((2 * beta d : ℝ) : ℂ) • (sm.J * absMat sm.Y) +
        ((4 * beta d ^ 2 : ℝ) : ℂ) • (sm.J * sm.J) := by
      have h1 : absMat sm.Y * absMat sm.Y = sm.Y * sm.Y := by
        rw [absMat_mul_self, sm.hY_herm.eq]
      simp only [L]
      calc (absMat sm.Y - ((2 * beta d : ℝ) : ℂ) • sm.J) *
              (absMat sm.Y - ((2 * beta d : ℝ) : ℂ) • sm.J)
          = absMat sm.Y * absMat sm.Y -
              ((2 * beta d : ℝ) : ℂ) • (absMat sm.Y * sm.J) -
              ((2 * beta d : ℝ) : ℂ) • (sm.J * absMat sm.Y) +
              (((2 * beta d : ℝ) : ℂ) * ((2 * beta d : ℝ) : ℂ)) • (sm.J * sm.J) := by
                ext i j
                simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
                  Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
                ring
        _ = _ := by rw [h1]; congr 2; push_cast; ring
    have hterm1 : ntrace₂ (Jinv * (absMat sm.Y * sm.J)) = ((2 * beta d : ℝ) : ℂ) := by
      rw [← Matrix.mul_assoc, ntrace₂_mul_comm (Jinv * absMat sm.Y), ← Matrix.mul_assoc,
        hJ_Jinv, hPS_absY, htr_absY]
    have hterm2 : ntrace₂ (Jinv * (sm.J * absMat sm.Y)) = ((2 * beta d : ℝ) : ℂ) := by
      rw [← Matrix.mul_assoc, hJinv_J, hPS_absY, htr_absY]
    have hterm3 : ntrace₂ (Jinv * (sm.J * sm.J)) = 1 := by
      rw [← Matrix.mul_assoc, hJinv_J, hPS_J, htr_J]
    rw [hLsq, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, ntrace₂_add, ntrace₂_sub, ntrace₂_sub, ntrace₂_smul, ntrace₂_smul,
      ntrace₂_smul, hterm1, hterm2, hterm3]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im]
    ring
  -- Bound 2: τ₂(J⁻¹ Y²) ≤ 2 - s - (1 - 2 s) h, hence τ₂(J⁻¹ L²) ≤ Δ
  have hY2_le : (ntrace₂ (Jinv * (sm.Y * sm.Y))).re ≤ 2 - sm.ld.s - (1 - 2 * sm.ld.s) * sm.ld.h := by
    have htr_Y2 : ntrace₂ (Jinv * (sm.Y * sm.Y)) =
        (((d : ℝ)⁻¹ : ℝ) : ℂ) * (pinv sm.opt.R * partialTrace₁ (sm.opt.X * sm.opt.X)).trace := by
      have hX'_sq : partialTrace₁ (sm.opt'.X * sm.opt'.X) = partialTrace₁ (sm.opt.X * sm.opt.X) := by
        have h1 : sm.opt'.X * sm.opt'.X = sm.W * (sm.opt.X * sm.opt.X) * sm.Wᴴ := by
          have hWW : sm.Wᴴ * sm.W = 1 := unitary_conjTranspose_mul_self sm.hW
          have hX' : sm.opt'.X = sm.W * sm.opt.X * sm.Wᴴ := by
            simp only [opt', BetaOptimizer.conjLeft, W, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
          rw [hX']
          calc sm.W * sm.opt.X * sm.Wᴴ * (sm.W * sm.opt.X * sm.Wᴴ)
              = sm.W * sm.opt.X * (sm.Wᴴ * sm.W) * sm.opt.X * sm.Wᴴ := by
                  simp only [Matrix.mul_assoc]
            _ = sm.W * (sm.opt.X * sm.opt.X) * sm.Wᴴ := by
                  rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [h1]
        simpa [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          Matrix.conjTranspose_conjTranspose] using
          partialTrace₁_local_unitary_conj (unitary_conjTranspose_mem sm.ld.hV_pos)
            (sm.opt.X * sm.opt.X)
      have hYY : sm.Y * sm.Y = ((d : ℂ) * (d : ℂ)) •
          (partialTranspose sm.opt'.X * partialTranspose sm.opt'.X) := by
        simp only [Y, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [hYY, Matrix.mul_smul, ntrace₂_smul, ntrace₂]
      simp only [Jinv, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      rw [← trace_partialTrace₁, partialTrace₁_kronecker_one_mul,
        partialTrace₁_partialTranspose_sq, hX'_sq]
      push_cast; field_simp [hd_ne]
    rw [htr_Y2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hle := trace_re_mul_le_of_le (pinv_posSemidef sm.opt.hR) (sm.ld.partialTrace₁_X_sq_le sm.hd2)
    have hrhs : (pinv sm.opt.R * (((2 - sm.ld.s : ℝ) : ℂ) • sm.opt.R -
        ((1 - 2 * sm.ld.s : ℝ) : ℂ) • (sm.ld.E + sm.ld.F))).trace.re ≤
        (d : ℝ) * (2 - sm.ld.s - (1 - 2 * sm.ld.s) * sm.ld.h) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, pinv_mul sm.opt.hR]
      have hpinv_EF : (pinv sm.opt.R * (sm.ld.E + sm.ld.F)).trace =
          (sm.ld.L_E + sm.ld.L_F).trace := by
        have h1 : pinv sm.opt.R = pinvSqrt sm.opt.R * pinvSqrt sm.opt.R :=
          (pinvSqrt_mul_self sm.opt.hR).symm
        rw [h1, Matrix.mul_assoc, Matrix.trace_mul_comm (pinvSqrt sm.opt.R),
          Matrix.mul_add, Matrix.add_mul]
        rfl
      rw [hpinv_EF, Complex.sub_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im, zero_mul, zero_mul,
        sub_zero, sub_zero]
      have hsupp : (suppProj sm.opt.R).trace.re ≤ (d : ℝ) := by
        have h := trace_re_le_of_le (suppProj_le_one sm.opt.hR)
        simpa [Matrix.trace_one, Fintype.card_fin] using h
      have hh : (sm.ld.L_E + sm.ld.L_F).trace.re = (d : ℝ) * sm.ld.h := by
        simp only [LeadingData.h]; field_simp [hd_pos.ne']
      rw [hh]
      have h2s : 0 ≤ 2 - sm.ld.s := by linarith [sm.hs_lt_one_fifth]
      nlinarith
    have htot := hle.trans hrhs
    calc (d : ℝ)⁻¹ * (pinv sm.opt.R * partialTrace₁ (sm.opt.X * sm.opt.X)).trace.re
        ≤ (d : ℝ)⁻¹ * ((d : ℝ) * (2 - sm.ld.s - (1 - 2 * sm.ld.s) * sm.ld.h)) :=
          mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hd_pos.le)
      _ = 2 - sm.ld.s - (1 - 2 * sm.ld.s) * sm.ld.h := by field_simp [hd_pos.ne']
  have hDelta_le : (ntrace₂ (Jinv * (sm.L * sm.L))).re ≤ Delta_val sm.ld.s sm.ld.h := by
    rw [hident]
    simp only [Delta_val]; linarith [sm.hbeta_sq]
  -- Bound 3: |L|₂² ≤ M₀ τ₂(J⁻¹ L²) ≤ M₀ Δ
  have hL2_le : nNorm2₂ sm.L ^ 2 ≤ sm.M0 * Delta_val sm.ld.s sm.ld.h := by
    let Jps : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ pinvSqrt sm.opt.R)
    have hJps_herm : Jps.IsHermitian := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Jps, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul', Complex.star_def,
        Complex.conj_ofReal]
      have h1 := congrFun (congrFun (pinvSqrt_posSemidef sm.opt.hR).isHermitian.eq b₁) b₂
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at h1
      by_cases ha : a₁ = a₂
      · subst ha; simp [h1]
      · simp [ha, Ne.symm ha]
    have hJps_sq : Jps * Jps = Jinv := by
      have hsq : (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹ = (d : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
      simp only [Jps, Jinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← Matrix.mul_kronecker_mul, mul_one, pinvSqrt_mul_self sm.opt.hR]
      congr 1; exact_mod_cast hsq
    have hJs_sq : ((Real.sqrt (d : ℝ) : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sqrtMat sm.opt.R)) *
        Jps = PS := by
      have hinv : (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ) = 1 := by
        exact_mod_cast inv_mul_cancel₀ (Real.sqrt_pos.mpr hd_pos).ne'
      simp only [Jps, PS, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hinv, one_smul,
        ← Matrix.mul_kronecker_mul, mul_one, sqrtMat_mul_pinvSqrt sm.opt.hR]
    have hJ_le_M0 : sm.J ≤ (sm.M0 : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
      have hR_le : (d : ℂ) • sm.opt.R ≤ (sm.M0 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        have h := le_transpose_of_le sm.hrho_le_M0
        simpa [rho, Matrix.transpose_smul, Matrix.transpose_one] using h
      rw [Matrix.le_iff] at hR_le ⊢
      have heq : (sm.M0 : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - sm.J =
          (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ ((sm.M0 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
            (d : ℂ) • sm.opt.R) := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [J, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
          Matrix.kroneckerMap_apply, Prod.mk.injEq]
        by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
      rw [heq]
      exact Matrix.PosSemidef.one.kronecker hR_le
    have hA_psd : (Jps * (sm.L * sm.L) * Jps).PosSemidef := by
      have hLL : (sm.L * sm.L).PosSemidef := by
        have h := Matrix.posSemidef_conjTranspose_mul_self sm.L
        rwa [sm.hL_herm.eq] at h
      simpa [hJps_herm.eq] using hLL.conjTranspose_mul_mul_same Jps
    have htr_le := trace_re_mul_le_of_le hA_psd hJ_le_M0
    have hlhs_tr : (Jps * (sm.L * sm.L) * Jps * sm.J).trace = (sm.L * sm.L).trace := by
      have hJ_eq : sm.J =
          ((Real.sqrt (d : ℝ) : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sqrtMat sm.opt.R)) *
          ((Real.sqrt (d : ℝ) : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sqrtMat sm.opt.R)) := by
        have hsq : ((Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ)) = (d : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d)
        simp only [J, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq,
          ← Matrix.mul_kronecker_mul, mul_one, sqrtMat_mul_self sm.opt.hR]
      have hJps_s : Jps *
          ((Real.sqrt (d : ℝ) : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sqrtMat sm.opt.R)) = PS := by
        have hinv : (Real.sqrt (d : ℝ) : ℂ) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
          exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr hd_pos).ne'
        simp only [Jps, PS, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hinv, one_smul,
          ← Matrix.mul_kronecker_mul, mul_one, pinvSqrt_mul_sqrtMat sm.opt.hR]
      have hL_PS : sm.L * PS = sm.L := by
        have h := congrArg Matrix.conjTranspose hPS_L
        rwa [Matrix.conjTranspose_mul, sm.hL_herm.eq, hPS_herm.eq] at h
      calc (Jps * (sm.L * sm.L) * Jps * sm.J).trace
          = (((Real.sqrt (d : ℝ) : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sqrtMat sm.opt.R)) *
              Jps * (sm.L * sm.L) * (Jps *
              ((Real.sqrt (d : ℝ) : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sqrtMat sm.opt.R)))).trace := by
                conv_lhs => rw [hJ_eq]
                rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
                simp only [Matrix.mul_assoc]
        _ = (PS * (sm.L * sm.L) * PS).trace := by rw [hJs_sq, hJps_s]
        _ = (sm.L * sm.L).trace := by
              rw [← Matrix.mul_assoc, hPS_L, Matrix.mul_assoc, hL_PS]
    have hrhs_tr : (Jps * (sm.L * sm.L) * Jps * ((sm.M0 : ℂ) • 1)).trace =
        (sm.M0 : ℂ) * (Jinv * (sm.L * sm.L)).trace := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_mul_comm (Jps * (sm.L * sm.L)), ← Matrix.mul_assoc, hJps_sq]
    rw [hlhs_tr, hrhs_tr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at htr_le
    have hL2_eq : nNorm2₂ sm.L ^ 2 = ((d : ℝ) ^ 2)⁻¹ * (sm.L * sm.L).trace.re := by
      rw [nNorm2₂_sq_eq, sm.hL_herm.eq, ntrace₂_re_eq]
    rw [hL2_eq]
    have hmul : ((d : ℝ) ^ 2)⁻¹ * (sm.L * sm.L).trace.re ≤
        sm.M0 * (ntrace₂ (Jinv * (sm.L * sm.L))).re := by
      rw [ntrace₂_re_eq]
      calc ((d : ℝ) ^ 2)⁻¹ * (sm.L * sm.L).trace.re
          ≤ ((d : ℝ) ^ 2)⁻¹ * (sm.M0 * (Jinv * (sm.L * sm.L)).trace.re) :=
            mul_le_mul_of_nonneg_left htr_le (inv_nonneg.mpr (sq_nonneg _))
        _ = sm.M0 * (((d : ℝ) ^ 2)⁻¹ * (Jinv * (sm.L * sm.L)).trace.re) := by ring
    exact hmul.trans (mul_le_mul_of_nonneg_left hDelta_le (by linarith [sm.hM0_bounds.1]))
  exact ⟨hident, hDelta_le, hL2_le⟩

/-! ### Lemma 7.2 (`lem:lower-T`): Lower bound on `τ(Y² T)` -/

lemma hO_unitary : sm.O ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
  have hUc : sm.U.map star ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have h1 := unitary_mul_conjTranspose_self sm.hU
    ext i j
    have hij := congrFun (congrFun h1 i) j
    have hstar := congrArg star hij
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, star_sum, star_mul', star_star] using hstar
  have hUt : sm.Uᵀ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have h1 := unitary_conjTranspose_mul_self sm.hU
    ext i j
    have hij := congrFun (congrFun h1 j) i
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Matrix.one_apply, eq_comm, mul_comm] using hij
  rw [Matrix.mem_unitaryGroup_iff]
  simp only [O, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, unitary_mul_conjTranspose_self hUc,
    unitary_mul_conjTranspose_self hUt, Matrix.one_kronecker_one]

lemma hT_herm : sm.T.IsHermitian := by
  simp only [T, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

lemma hopNorm_T_le_one : opNorm sm.T ≤ 1 := by
  calc opNorm sm.T
      = ‖(((1 / 2 : ℝ) : ℂ))‖ * opNorm (sm.O + sm.Oᴴ) := opNorm_smul _ _
    _ ≤ (1 / 2 : ℝ) * (opNorm sm.O + opNorm sm.Oᴴ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left (opNorm_add_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (1 + 1) := by
        have h1 : opNorm sm.O ≤ 1 := opNorm_unitary_le sm.hO_unitary
        have h2 : opNorm sm.Oᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact h1
        linarith
    _ = 1 := by norm_num

lemma hntrace₂_J_sq_O_pow (k : ℕ) :
    ntrace₂ (sm.J * sm.J * sm.O ^ k) =
      star (ntrace₁ (sm.U ^ k)) * ntrace₁ (sm.rho * sm.rho * sm.U ^ k) := by
  have hOk : sm.O ^ k = (sm.U ^ k).map star ⊗ₖ (sm.U ^ k)ᵀ := by
    induction k with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, ih, pow_succ, O, ← Matrix.mul_kronecker_mul]
        congr 1
        · ext i j; simp [Matrix.mul_apply]
        · rw [← Matrix.transpose_mul, ← pow_succ', pow_succ]
  have hJ2 : sm.J * sm.J = (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (sm.rhoᵀ * sm.rhoᵀ) := by
    simp only [J, rho, Matrix.transpose_smul, Matrix.transpose_transpose,
      Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, mul_one,
      Matrix.kronecker_smul]
  rw [hJ2, hOk, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ntrace₂_kronecker]
  congr 1
  · simp only [ntrace₁, Matrix.trace, Matrix.diag, Matrix.map_apply, star_mul',
      Complex.star_def, Complex.conj_ofReal, star_sum]
  · have htr : (sm.rhoᵀ * sm.rhoᵀ * (sm.U ^ k)ᵀ).trace = (sm.rho * sm.rho * sm.U ^ k).trace := by
      have h1 : sm.rhoᵀ * sm.rhoᵀ * (sm.U ^ k)ᵀ = (sm.U ^ k * (sm.rho * sm.rho))ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [h1, Matrix.trace_transpose, Matrix.trace_mul_comm]
    simp only [ntrace₁, htr]

lemma hntrace₁_rho_sq_ge_one : 1 ≤ (ntrace₁ (sm.rho * sm.rho)).re := by
  have h1 : (ntrace₁ ((sm.rho - 1) * (sm.rho - 1))).re ≥ 0 := by
    have hpsd : ((sm.rho - 1) * (sm.rho - 1)).PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self (sm.rho - 1)
      have hh : (sm.rho - 1).IsHermitian := sm.hrho_psd.isHermitian.sub Matrix.isHermitian_one
      rwa [hh.eq] at h
    exact ntrace₁_nonneg_of_posSemidef hpsd
  have hexp : (sm.rho - 1) * (sm.rho - 1) = sm.rho * sm.rho - (2 : ℂ) • sm.rho + 1 := by
    noncomm_ring
    ext i j; simp [two_smul]; ring
  rw [hexp, ntrace₁_add, ntrace₁_sub, ntrace₁_smul, sm.hrho_ntrace,
    ntrace₁_one sm.hd0] at h1
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.one_im,
    Complex.re_ofNat, Complex.im_ofNat] at h1
  linarith

lemma hntrace₁_rho_sq_le_M : (ntrace₁ (sm.rho * sm.rho)).re ≤ M_val sm.ld.s := by
  have h1 := posSemidef_sq_le_smul sm.hrho_psd
    (by linarith [(M_val_bounds sm.ld.hs_nn sm.hs_le_one_fifth).1]) sm.hrho_le_M
  have h2 := ntrace₁_le_of_le h1
  rw [ntrace₁_smul, sm.hrho_ntrace, mul_one, Complex.ofReal_re] at h2
  exact h2

lemma hwU_le_one : sm.wU ≤ 1 := by
  have h1 : ‖ntrace₁ (sm.U * sm.U)‖ ≤ opNorm (sm.U * sm.U) * nNorm1 (1 : Matrix (Fin d) (Fin d) ℂ) := by
    simpa [Matrix.mul_one] using norm_ntrace₁_mul_le_opNorm_nNorm1 (sm.U * sm.U) 1
  have h2 : opNorm (sm.U * sm.U) ≤ 1 :=
    opNorm_unitary_le (Submonoid.mul_mem _ sm.hU sm.hU)
  have h3 : nNorm1 (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
    rw [nNorm1, traceNorm_of_posSemidef Matrix.PosSemidef.one, Matrix.trace_one,
      Fintype.card_fin, Complex.natCast_re, inv_mul_cancel₀ sm.hd_pos.ne']
  rw [h3, mul_one] at h1
  exact h1.trans h2

/-- **Lemma 7.2 (`lem:lower-T`)**: Product-unitary lower bound on `τ(Y² T)`. -/
theorem lower_T_bound :
    -P0_val sm.ld.s - (gamma_univ + M_val sm.ld.s) * Delta_val sm.ld.s sm.ld.h -
      z1_val sm.ld.s - z2_val sm.ld.s * sm.wU ^ 2 ≤ (ntrace₂ (sm.Y * sm.Y * sm.T)).re := by
  let M : ℝ := M_val sm.ld.s
  have hM_gt1 : 1 < M := (M_val_bounds sm.ld.hs_nn sm.hs_le_one_fifth).1
  have hM_pos : 0 < M := by linarith
  have hDelta_nn := sm.hDelta_nn
  have hL2_le := sm.weighted_res_bound.2.2
  have hrho2_psd : (sm.rho * sm.rho).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self sm.rho
    rwa [sm.hrho_psd.isHermitian.eq] at h
  have hrho2_le : sm.rho * sm.rho ≤ ((M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) :=
    posSemidef_sq_le_sq_smul sm.hrho_psd hM_pos.le sm.hrho_le_M
  have hM2_sub_psd : (((M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sm.rho * sm.rho).PosSemidef :=
    Matrix.le_iff.mp hrho2_le
  -- Helper: for any Hermitian A, Re τ₂(A * T) = Re τ₂(A * O)
  have hre_T_eq_O : ∀ {A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}, A.IsHermitian →
      (ntrace₂ (A * sm.T)).re = (ntrace₂ (A * sm.O)).re := by
    intro A hA
    have hconj : ntrace₂ (A * sm.Oᴴ) = star (ntrace₂ (A * sm.O)) := by
      have h1 : (A * sm.Oᴴ)ᴴ = sm.O * A := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.eq]
      rw [← star_star (ntrace₂ (A * sm.Oᴴ)), ← ntrace₂_conjTranspose, h1, ntrace₂_mul_comm]
    simp only [T, Matrix.mul_smul, Matrix.mul_add, ntrace₂_smul, ntrace₂_add, hconj,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.star_def,
      Complex.conj_re]
    ring
  -- Step 1: 4 c² τ₂(J² T) ≥ -P₀
  have hJ2T_ge : -((M ^ 2 - 1) ^ 2 / (4 * M ^ 2)) ≤ (ntrace₂ (sm.J * sm.J * sm.T)).re := by
    have hJ2_herm : (sm.J * sm.J).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, sm.hJ_psd.isHermitian.eq]
    rw [hre_T_eq_O hJ2_herm]
    have h1 := sm.hntrace₂_J_sq_O_pow 1
    simp only [pow_one] at h1
    rw [h1]
    have hdecomp : sm.rho * sm.rho * sm.U = ((M ^ 2 : ℝ) : ℂ) • sm.U -
        (((M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sm.rho * sm.rho) * sm.U := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]; abel
    rw [hdecomp, ntrace₁_sub, ntrace₁_smul, mul_sub]
    have hmain : (star (ntrace₁ sm.U) * (((M ^ 2 : ℝ) : ℂ) * ntrace₁ sm.U)).re =
        M ^ 2 * sm.mU ^ 2 := by
      have h : star (ntrace₁ sm.U) * (((M ^ 2 : ℝ) : ℂ) * ntrace₁ sm.U) =
          ((M ^ 2 : ℝ) : ℂ) * (ntrace₁ sm.U * (starRingEnd ℂ) (ntrace₁ sm.U)) := by
        rw [Complex.star_def]; ring
      rw [h, Complex.mul_conj', ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im]
      simp [mU]
    have herr : ‖star (ntrace₁ sm.U) *
        ntrace₁ ((((M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sm.rho * sm.rho) * sm.U)‖ ≤
        (M ^ 2 - 1) * sm.mU := by
      rw [norm_mul, norm_star]
      have htr_le : ‖ntrace₁ ((((M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          sm.rho * sm.rho) * sm.U)‖ ≤ M ^ 2 - 1 := by
        rw [ntrace₁_mul_comm]
        have h2 := norm_ntrace₁_mul_le_opNorm_nNorm1 sm.U
          (((M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sm.rho * sm.rho)
        have h3 : opNorm sm.U ≤ 1 := opNorm_unitary_le sm.hU
        have h4 : nNorm1 (((M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sm.rho * sm.rho) =
            M ^ 2 - (ntrace₁ (sm.rho * sm.rho)).re := by
          rw [nNorm1, traceNorm_of_posSemidef hM2_sub_psd, ← ntrace₁_re_eq, ntrace₁_sub,
            ntrace₁_smul, ntrace₁_one sm.hd0, mul_one, Complex.sub_re,
            Complex.ofReal_re]
        have h5 : nNorm1 (((M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sm.rho * sm.rho) ≤
            M ^ 2 - 1 := by linarith [sm.hntrace₁_rho_sq_ge_one]
        exact h2.trans ((mul_le_mul_of_nonneg_right h3 (nNorm1_nonneg _)).trans (by linarith))
      exact (mul_le_mul_of_nonneg_left htr_le (norm_nonneg _)).trans_eq (by simp [mU, mul_comm])
    have herr_re := (Complex.re_le_norm _).trans herr
    rw [Complex.sub_re, hmain]
    have hquad : -((M ^ 2 - 1) ^ 2 / (4 * M ^ 2)) ≤ M ^ 2 * sm.mU ^ 2 - (M ^ 2 - 1) * sm.mU := by
      have hsq : 0 ≤ (M * sm.mU - (M ^ 2 - 1) / (2 * M)) ^ 2 := sq_nonneg _
      have hid : M ^ 2 * sm.mU ^ 2 - (M ^ 2 - 1) * sm.mU + (M ^ 2 - 1) ^ 2 / (4 * M ^ 2) =
          (M * sm.mU - (M ^ 2 - 1) / (2 * M)) ^ 2 := by
        field_simp [hM_pos.ne']; ring
      linarith
    linarith
  have h4cJ2T : -P0_val sm.ld.s ≤ 4 * beta d ^ 2 * (ntrace₂ (sm.J * sm.J * sm.T)).re := by
    have h4c_le2 : 4 * beta d ^ 2 ≤ 2 := by
      have ⟨h1, h2, _⟩ := sm.ld.hs_purity_bounds sm.hd2
      linarith [sm.ld.hs_nn]
    have h4c_pos : 0 < 4 * beta d ^ 2 := by linarith [sm.hbeta_gt]
    have h1 : -(4 * beta d ^ 2 * ((M ^ 2 - 1) ^ 2 / (4 * M ^ 2))) ≤
        4 * beta d ^ 2 * (ntrace₂ (sm.J * sm.J * sm.T)).re := by
      have := mul_le_mul_of_nonneg_left hJ2T_ge h4c_pos.le
      linarith
    have h2 : 4 * beta d ^ 2 * ((M ^ 2 - 1) ^ 2 / (4 * M ^ 2)) ≤ P0_val sm.ld.s := by
      have hnn : 0 ≤ (M ^ 2 - 1) ^ 2 / (4 * M ^ 2) := by positivity
      have h3 := mul_le_mul_of_nonneg_right h4c_le2 hnn
      have h4 : 2 * ((M ^ 2 - 1) ^ 2 / (4 * M ^ 2)) = P0_val sm.ld.s := by
        simp only [P0_val, M]; field_simp [hM_pos.ne']; ring
      linarith
    linarith
  -- Step 2: |τ₂(L² T)| ≤ |L|₂² ≤ M Δ
  have hL2T : -(M * Delta_val sm.ld.s sm.ld.h) ≤ (ntrace₂ (sm.L * sm.L * sm.T)).re := by
    have h1 : ‖ntrace₂ (sm.L * sm.L * sm.T)‖ ≤ nNorm2₂ sm.L ^ 2 := by
      have hLL_psd : (sm.L * sm.L).PosSemidef := by
        have h := Matrix.posSemidef_conjTranspose_mul_self sm.L
        rwa [sm.hL_herm.eq] at h
      rw [ntrace₂_mul_comm]
      have htr := norm_trace_mul_le sm.T (sm.L * sm.L)
      rw [traceNorm_of_posSemidef hLL_psd] at htr
      have h2 : ‖ntrace₂ (sm.T * (sm.L * sm.L))‖ = ((d : ℝ) ^ 2)⁻¹ * ‖(sm.T * (sm.L * sm.L)).trace‖ := by
        have hd2_inv_nn : (0 : ℝ) ≤ ((d : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
        simp only [ntrace₂, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hd2_inv_nn]
      rw [h2]
      calc ((d : ℝ) ^ 2)⁻¹ * ‖(sm.T * (sm.L * sm.L)).trace‖
          ≤ ((d : ℝ) ^ 2)⁻¹ * (opNorm sm.T * (sm.L * sm.L).trace.re) :=
            mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr (sq_nonneg _))
        _ ≤ ((d : ℝ) ^ 2)⁻¹ * (1 * (sm.L * sm.L).trace.re) := by
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
            have hL2_nn : 0 ≤ (sm.L * sm.L).trace.re := by
              have h := hsNorm_sq_eq_trace_re sm.L
              rw [sm.hL_herm.eq] at h
              linarith [sq_nonneg (hsNorm sm.L)]
            exact mul_le_mul_of_nonneg_right sm.hopNorm_T_le_one hL2_nn
        _ = nNorm2₂ sm.L ^ 2 := by
            rw [one_mul, nNorm2₂_sq_eq, sm.hL_herm.eq, ntrace₂_re_eq]
    have hre : -(nNorm2₂ sm.L ^ 2) ≤ (ntrace₂ (sm.L * sm.L * sm.T)).re := by
      have := Complex.abs_re_le_norm (ntrace₂ (sm.L * sm.L * sm.T))
      linarith [neg_abs_le (ntrace₂ (sm.L * sm.L * sm.T)).re]
    have h3 : sm.M0 * Delta_val sm.ld.s sm.ld.h ≤ M * Delta_val sm.ld.s sm.ld.h :=
      mul_le_mul_of_nonneg_right sm.hM0_bounds.2 hDelta_nn
    linarith
  -- Step 3: |JT|₂² ≤ (M² + M)/4 + (3 M² - M)/4 w²
  have hJT_sq : nNorm2₂ (sm.J * sm.T) ^ 2 ≤
      (M ^ 2 + M) / 4 + (3 * M ^ 2 - M) / 4 * sm.wU ^ 2 := by
    have h2JT : 2 * nNorm2₂ (sm.J * sm.T) ^ 2 =
        (ntrace₁ (sm.rho * sm.rho)).re +
          (star (ntrace₁ (sm.U * sm.U)) * ntrace₁ (sm.rho * sm.rho * (sm.U * sm.U))).re := by
      have hTT : sm.T * sm.T = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
          ((1 / 4 : ℝ) : ℂ) • (sm.O * sm.O) + ((1 / 4 : ℝ) : ℂ) • (sm.Oᴴ * sm.Oᴴ) := by
        have hOO : sm.O * sm.Oᴴ = 1 := unitary_mul_conjTranspose_self sm.hO_unitary
        have hOO' : sm.Oᴴ * sm.O = 1 := unitary_conjTranspose_mul_self sm.hO_unitary
        simp only [T, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
          Matrix.mul_add, hOO, hOO']
        ext i j; simp; ring
      have hnorm : nNorm2₂ (sm.J * sm.T) ^ 2 = (ntrace₂ (sm.J * sm.J * (sm.T * sm.T))).re := by
        rw [nNorm2₂_sq_eq, Matrix.conjTranspose_mul, sm.hJ_psd.isHermitian.eq, sm.hT_herm.eq,
          Matrix.mul_assoc, ntrace₂_mul_comm sm.T]
        simp only [Matrix.mul_assoc]
      rw [hnorm, hTT, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.mul_one, ntrace₂_add, ntrace₂_add, ntrace₂_smul, ntrace₂_smul,
        ntrace₂_smul]
      have hJ2_1 : ntrace₂ (sm.J * sm.J) = ntrace₁ (sm.rho * sm.rho) := by
        have h := sm.hntrace₂_J_sq_O_pow 0
        simpa [Matrix.mul_one, pow_zero, ntrace₁_one sm.hd0, star_one] using h
      have hJ2_O2 : ntrace₂ (sm.J * sm.J * (sm.O * sm.O)) =
          star (ntrace₁ (sm.U * sm.U)) * ntrace₁ (sm.rho * sm.rho * (sm.U * sm.U)) := by
        simpa [sq] using sm.hntrace₂_J_sq_O_pow 2
      have hJ2_Oh2 : ntrace₂ (sm.J * sm.J * (sm.Oᴴ * sm.Oᴴ)) =
          star (ntrace₂ (sm.J * sm.J * (sm.O * sm.O))) := by
        have h1 : (sm.J * sm.J * (sm.Oᴴ * sm.Oᴴ))ᴴ = sm.O * sm.O * (sm.J * sm.J) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            sm.hJ_psd.isHermitian.eq, Matrix.mul_assoc]
        rw [← star_star (ntrace₂ (sm.J * sm.J * (sm.Oᴴ * sm.Oᴴ))), ← ntrace₂_conjTranspose,
          h1, ntrace₂_mul_comm]
      rw [hJ2_1, hJ2_Oh2, hJ2_O2]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re]
      ring
    -- Upper bound the real part of star τ(U²) τ(ρ² U²)
    have hre_le : (star (ntrace₁ (sm.U * sm.U)) *
          ntrace₁ (sm.rho * sm.rho * (sm.U * sm.U))).re ≤
        M ^ 2 * sm.wU ^ 2 + (M ^ 2 - (ntrace₁ (sm.rho * sm.rho)).re) * sm.wU := by
      have hdecomp : sm.rho * sm.rho * (sm.U * sm.U) = ((M ^ 2 : ℝ) : ℂ) • (sm.U * sm.U) -
          (((M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sm.rho * sm.rho) *
            (sm.U * sm.U) := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]; abel
      rw [hdecomp, ntrace₁_sub, ntrace₁_smul, mul_sub, Complex.sub_re]
      have hmain : (star (ntrace₁ (sm.U * sm.U)) *
          (((M ^ 2 : ℝ) : ℂ) * ntrace₁ (sm.U * sm.U))).re = M ^ 2 * sm.wU ^ 2 := by
        have h : star (ntrace₁ (sm.U * sm.U)) * (((M ^ 2 : ℝ) : ℂ) * ntrace₁ (sm.U * sm.U)) =
            ((M ^ 2 : ℝ) : ℂ) * (ntrace₁ (sm.U * sm.U) * (starRingEnd ℂ) (ntrace₁ (sm.U * sm.U))) := by
          rw [Complex.star_def]; ring
        rw [h, Complex.mul_conj', ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im]
        simp [wU]
      have herr : ‖star (ntrace₁ (sm.U * sm.U)) *
          ntrace₁ ((((M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sm.rho * sm.rho) *
            (sm.U * sm.U))‖ ≤
          (M ^ 2 - (ntrace₁ (sm.rho * sm.rho)).re) * sm.wU := by
        rw [norm_mul, norm_star]
        have htr_le : ‖ntrace₁ ((((M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
            sm.rho * sm.rho) * (sm.U * sm.U))‖ ≤
            M ^ 2 - (ntrace₁ (sm.rho * sm.rho)).re := by
          rw [ntrace₁_mul_comm]
          have h2 := norm_ntrace₁_mul_le_opNorm_nNorm1 (sm.U * sm.U)
            (((M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sm.rho * sm.rho)
          have h3 : opNorm (sm.U * sm.U) ≤ 1 :=
            opNorm_unitary_le (Submonoid.mul_mem _ sm.hU sm.hU)
          have h4 : nNorm1 (((M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sm.rho * sm.rho) =
              M ^ 2 - (ntrace₁ (sm.rho * sm.rho)).re := by
            rw [nNorm1, traceNorm_of_posSemidef hM2_sub_psd, ← ntrace₁_re_eq, ntrace₁_sub,
              ntrace₁_smul, ntrace₁_one sm.hd0, mul_one, Complex.sub_re,
              Complex.ofReal_re]
          rw [← h4]
          exact h2.trans ((mul_le_mul_of_nonneg_right h3 (nNorm1_nonneg _)).trans (by linarith))
        exact (mul_le_mul_of_nonneg_left htr_le (norm_nonneg _)).trans_eq (by simp [wU, mul_comm])
      have herr_neg : -((M ^ 2 - (ntrace₁ (sm.rho * sm.rho)).re) * sm.wU) ≤
          (star (ntrace₁ (sm.U * sm.U)) *
            ntrace₁ ((((M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sm.rho * sm.rho) *
              (sm.U * sm.U))).re := by
        have := Complex.abs_re_le_norm (star (ntrace₁ (sm.U * sm.U)) *
            ntrace₁ ((((M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sm.rho * sm.rho) *
              (sm.U * sm.U)))
        linarith [neg_abs_le (star (ntrace₁ (sm.U * sm.U)) *
            ntrace₁ ((((M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sm.rho * sm.rho) *
              (sm.U * sm.U))).re]
      linarith
    have h1w : 0 ≤ 1 - sm.wU := sub_nonneg.mpr sm.hwU_le_one
    have hrho_M : (ntrace₁ (sm.rho * sm.rho)).re * (1 - sm.wU) ≤ M * (1 - sm.wU) :=
      mul_le_mul_of_nonneg_right sm.hntrace₁_rho_sq_le_M h1w
    have h2w : 2 * sm.wU ≤ 1 + sm.wU ^ 2 := by nlinarith [sq_nonneg (sm.wU - 1)]
    have hM2M : 0 ≤ M ^ 2 - M := by nlinarith
    nlinarith
  -- Step 4: Cross term 2 c τ₂((LJ + JL) T) ≥ -γ Δ - z₁ - z₂ w²
  have hcross : -(gamma_univ * Delta_val sm.ld.s sm.ld.h + z1_val sm.ld.s +
      z2_val sm.ld.s * sm.wU ^ 2) ≤
      (2 * beta d) * (ntrace₂ ((sm.L * sm.J + sm.J * sm.L) * sm.T)).re := by
    have hTJ : nNorm2₂ (sm.T * sm.J) = nNorm2₂ (sm.J * sm.T) := by
      have h : (sm.J * sm.T)ᴴ = sm.T * sm.J := by
        rw [Matrix.conjTranspose_mul, sm.hJ_psd.isHermitian.eq, sm.hT_herm.eq]
      rw [← h, nNorm2₂, hsNorm_conjTranspose]; rfl
    have hcs1 : ‖ntrace₂ (sm.L * (sm.J * sm.T))‖ ≤ nNorm2₂ sm.L * nNorm2₂ (sm.J * sm.T) := by
      have h := norm_ntrace₂_conjTranspose_mul_le sm.L (sm.J * sm.T)
      rwa [sm.hL_herm.eq] at h
    have hcs2 : ‖ntrace₂ (sm.L * (sm.T * sm.J))‖ ≤ nNorm2₂ sm.L * nNorm2₂ (sm.J * sm.T) := by
      have h := norm_ntrace₂_conjTranspose_mul_le sm.L (sm.T * sm.J)
      rwa [sm.hL_herm.eq, hTJ] at h
    have hcs_tot : ‖ntrace₂ ((sm.L * sm.J + sm.J * sm.L) * sm.T)‖ ≤
        2 * nNorm2₂ sm.L * nNorm2₂ (sm.J * sm.T) := by
      have h2 : ntrace₂ (sm.J * sm.L * sm.T) = ntrace₂ (sm.L * (sm.T * sm.J)) := by
        rw [Matrix.mul_assoc, ntrace₂_mul_comm sm.J, Matrix.mul_assoc]
      rw [Matrix.add_mul, ntrace₂_add, Matrix.mul_assoc sm.L sm.J sm.T, h2]
      have h3 := norm_add_le (ntrace₂ (sm.L * (sm.J * sm.T))) (ntrace₂ (sm.L * (sm.T * sm.J)))
      linarith
    have h4cL : 4 * beta d * nNorm2₂ sm.L ≤ 2 * Real.sqrt ((2 - sm.ld.s) * Delta_val sm.ld.s sm.ld.h) := by
      have hsq : (4 * beta d * nNorm2₂ sm.L) ^ 2 ≤ 4 * ((2 - sm.ld.s) * Delta_val sm.ld.s sm.ld.h) := by
        have h4cM0 : 4 * beta d ^ 2 * sm.M0 = 2 - sm.ld.s := by
          simp only [M0]; field_simp [(show 4 * beta d ^ 2 ≠ 0 by linarith [sm.hbeta_gt]),
            sm.hbeta_pos.ne']
        have h1 : (4 * beta d * nNorm2₂ sm.L) ^ 2 = 4 * (4 * beta d ^ 2) * nNorm2₂ sm.L ^ 2 := by ring
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_left hL2_le (show 0 ≤ 4 * (4 * beta d ^ 2) by positivity)
        calc 4 * (4 * beta d ^ 2) * nNorm2₂ sm.L ^ 2
            ≤ 4 * (4 * beta d ^ 2) * (sm.M0 * Delta_val sm.ld.s sm.ld.h) := h2
          _ = 4 * ((4 * beta d ^ 2 * sm.M0) * Delta_val sm.ld.s sm.ld.h) := by ring
          _ = 4 * ((2 - sm.ld.s) * Delta_val sm.ld.s sm.ld.h) := by rw [h4cM0]
      have hnn : 0 ≤ 4 * beta d * nNorm2₂ sm.L := mul_nonneg (by linarith [sm.hbeta_pos]) (nNorm2₂_nonneg _)
      have hnn2 : 0 ≤ 2 * Real.sqrt ((2 - sm.ld.s) * Delta_val sm.ld.s sm.ld.h) := by positivity
      have hsq2 : (2 * Real.sqrt ((2 - sm.ld.s) * Delta_val sm.ld.s sm.ld.h)) ^ 2 =
          4 * ((2 - sm.ld.s) * Delta_val sm.ld.s sm.ld.h) := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (by linarith [sm.hs_lt_one_fifth]) hDelta_nn)]; norm_num
      nlinarith
    have hbound : 2 * beta d * ‖ntrace₂ ((sm.L * sm.J + sm.J * sm.L) * sm.T)‖ ≤
        gamma_univ * Delta_val sm.ld.s sm.ld.h +
        (2 - sm.ld.s) * nNorm2₂ (sm.J * sm.T) ^ 2 / gamma_univ := by
      have h1 : 2 * beta d * ‖ntrace₂ ((sm.L * sm.J + sm.J * sm.L) * sm.T)‖ ≤
          (4 * beta d * nNorm2₂ sm.L) * nNorm2₂ (sm.J * sm.T) := by
        have := mul_le_mul_of_nonneg_left hcs_tot (by linarith [sm.hbeta_pos] : 0 ≤ 2 * beta d)
        linarith
      have h2 : (4 * beta d * nNorm2₂ sm.L) * nNorm2₂ (sm.J * sm.T) ≤
          2 * Real.sqrt ((2 - sm.ld.s) * Delta_val sm.ld.s sm.ld.h) * nNorm2₂ (sm.J * sm.T) :=
        mul_le_mul_of_nonneg_right h4cL (nNorm2₂_nonneg _)
      have hyoung : 2 * Real.sqrt ((2 - sm.ld.s) * Delta_val sm.ld.s sm.ld.h) * nNorm2₂ (sm.J * sm.T) ≤
          gamma_univ * Delta_val sm.ld.s sm.ld.h +
            (2 - sm.ld.s) * nNorm2₂ (sm.J * sm.T) ^ 2 / gamma_univ := by
        have hgam_pos : 0 < gamma_univ := by simp only [gamma_univ]; norm_num
        have hsq : 0 ≤ (Real.sqrt gamma_univ * Real.sqrt (Delta_val sm.ld.s sm.ld.h) -
            Real.sqrt (2 - sm.ld.s) * nNorm2₂ (sm.J * sm.T) / Real.sqrt gamma_univ) ^ 2 :=
          sq_nonneg _
        have hsqrt_prod : Real.sqrt ((2 - sm.ld.s) * Delta_val sm.ld.s sm.ld.h) =
            Real.sqrt (2 - sm.ld.s) * Real.sqrt (Delta_val sm.ld.s sm.ld.h) :=
          Real.sqrt_mul (by linarith [sm.hs_lt_one_fifth]) _
        rw [hsqrt_prod]
        have hg1 : Real.sqrt gamma_univ ^ 2 = gamma_univ := Real.sq_sqrt hgam_pos.le
        have hg2 : Real.sqrt gamma_univ ≠ 0 := (Real.sqrt_pos.mpr hgam_pos).ne'
        have hd1 : Real.sqrt (Delta_val sm.ld.s sm.ld.h) ^ 2 = Delta_val sm.ld.s sm.ld.h :=
          Real.sq_sqrt hDelta_nn
        have h2s1 : Real.sqrt (2 - sm.ld.s) ^ 2 = 2 - sm.ld.s :=
          Real.sq_sqrt (by linarith [sm.hs_lt_one_fifth])
        have hexp : (Real.sqrt gamma_univ * Real.sqrt (Delta_val sm.ld.s sm.ld.h) -
            Real.sqrt (2 - sm.ld.s) * nNorm2₂ (sm.J * sm.T) / Real.sqrt gamma_univ) ^ 2 =
            gamma_univ * Delta_val sm.ld.s sm.ld.h +
              (2 - sm.ld.s) * nNorm2₂ (sm.J * sm.T) ^ 2 / gamma_univ -
              2 * (Real.sqrt (2 - sm.ld.s) * Real.sqrt (Delta_val sm.ld.s sm.ld.h)) *
                nNorm2₂ (sm.J * sm.T) := by
          rw [sub_sq, mul_pow, div_pow, mul_pow, hg1, hd1, h2s1]
          field_simp [hg2, hgam_pos.ne']
          ring
        linarith
      exact h1.trans (h2.trans hyoung)
    have h2s_eq : 2 - sm.ld.s = r_univ * M := by
      simp only [M, M_val]; field_simp [r_univ_pos.ne']
    have hz_eq : (2 - sm.ld.s) * ((M ^ 2 + M) / 4 + (3 * M ^ 2 - M) / 4 * sm.wU ^ 2) / gamma_univ =
        z1_val sm.ld.s + z2_val sm.ld.s * sm.wU ^ 2 := by
      have hM_ne : M_val sm.ld.s ≠ 0 := hM_pos.ne'
      rw [h2s_eq]
      simp only [z1_val, z2_val, z0_val, gamma_univ, M]
      field_simp [hM_ne]
      ring
    have hzy : (2 - sm.ld.s) * nNorm2₂ (sm.J * sm.T) ^ 2 / gamma_univ ≤
        z1_val sm.ld.s + z2_val sm.ld.s * sm.wU ^ 2 := by
      rw [← hz_eq]
      have hgam_pos : 0 < gamma_univ := by simp only [gamma_univ]; norm_num
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hJT_sq (by linarith [sm.hs_lt_one_fifth])) hgam_pos.le
    have hre_neg : -(2 * beta d * ‖ntrace₂ ((sm.L * sm.J + sm.J * sm.L) * sm.T)‖) ≤
        2 * beta d * (ntrace₂ ((sm.L * sm.J + sm.J * sm.L) * sm.T)).re := by
      have := Complex.abs_re_le_norm (ntrace₂ ((sm.L * sm.J + sm.J * sm.L) * sm.T))
      have hneg := neg_abs_le (ntrace₂ ((sm.L * sm.J + sm.J * sm.L) * sm.T)).re
      nlinarith [sm.hbeta_pos]
    linarith
  -- Step 5: Expand Y² = (L + 2 c J)²
  have hY2_exp : sm.Y * sm.Y =
      ((4 * beta d ^ 2 : ℝ) : ℂ) • (sm.J * sm.J) + sm.L * sm.L +
      ((2 * beta d : ℝ) : ℂ) • (sm.L * sm.J + sm.J * sm.L) := by
    have hYabs : absMat sm.Y = sm.L + ((2 * beta d : ℝ) : ℂ) • sm.J := by
      simp only [L]; abel
    have h1 : sm.Y * sm.Y = absMat sm.Y * absMat sm.Y := by
      rw [absMat_mul_self, sm.hY_herm.eq]
    rw [h1, hYabs]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      smul_add]
    have h4 : ((2 * beta d : ℝ) : ℂ) * ((2 * beta d : ℝ) : ℂ) = ((4 * beta d ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h4]; abel
  rw [hY2_exp, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    ntrace₂_add, ntrace₂_add, ntrace₂_smul, ntrace₂_smul]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  linarith

/-! ### Eq. (7.4) (`eq:Y2T-exp`): Exact bilinear trace expansion -/

/-- **Eq. (7.4) (`eq:Y2T-exp`)**: Exact spectral expansion
`τ(Y² T) = ∑_{i,j} ε_i ε_j Re(conj(F_{ij}) G_{ij})`. -/
theorem Y2T_expansion :
    (ntrace₂ (sm.Y * sm.Y * sm.T)).re =
      ∑ i : SMIdx d, ∑ j : SMIdx d, smEps i * smEps j * (star (sm.F_ij i j) * sm.G_ij i j).re := by
  have hd_ne := sm.hd_ne
  have hY2_herm : (sm.Y * sm.Y).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, sm.hY_herm.eq]
  have hre_T : (ntrace₂ (sm.Y * sm.Y * sm.T)).re = (ntrace₂ (sm.Y * sm.Y * sm.O)).re := by
    have hconj : ntrace₂ (sm.Y * sm.Y * sm.Oᴴ) = star (ntrace₂ (sm.Y * sm.Y * sm.O)) := by
      have h1 : (sm.Y * sm.Y * sm.Oᴴ)ᴴ = sm.O * (sm.Y * sm.Y) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hY2_herm.eq]
      rw [← star_star (ntrace₂ (sm.Y * sm.Y * sm.Oᴴ)), ← ntrace₂_conjTranspose, h1,
        ntrace₂_mul_comm]
    simp only [T, Matrix.mul_smul, Matrix.mul_add, ntrace₂_smul, ntrace₂_add, hconj,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.star_def,
      Complex.conj_re]
    ring
  rw [hre_T]
  let S : SMIdx d → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    fun i => (d : ℂ) • partialTranspose (pureState (sm.vec i))
  have hS_entry : ∀ (i : SMIdx d) (a' b a b' : Fin d),
      S i (a', b) (a, b') = sm.Amat i a b * star (sm.Amat i a' b') := by
    intro i a' b a b'
    have hsq : ((Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ)) = (d : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d)
    simp only [S, Amat, Matrix.smul_apply, smul_eq_mul, partialTranspose_apply, pureState,
      ketBra, Matrix.vecMulVec_apply, Pi.star_apply, matOfVec, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    linear_combination sm.vec i (a, b) * (starRingEnd ℂ) (sm.vec i (a', b')) * hsq.symm
  have hY_sum : sm.Y = ∑ i : SMIdx d, (smEps i : ℂ) • S i := by
    rw [Y, sm.hX'_eq_sum]
    have hpt_sum : partialTranspose (∑ i : SMIdx d, (smEps i : ℂ) • pureState (sm.vec i)) =
        ∑ i : SMIdx d, (smEps i : ℂ) • partialTranspose (pureState (sm.vec i)) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [partialTranspose_apply, Matrix.sum_apply]
    rw [hpt_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [S, smul_smul, mul_comm]
  have hpair : ∀ (i j : SMIdx d), ntrace₂ (S j * S i * sm.O) = star (sm.F_ij i j) * sm.G_ij i j := by
    intro i j
    have htr : (S j * S i * sm.O).trace =
        star ((sm.Amat i)ᴴ * sm.U * sm.Amat j).trace * ((sm.Amat i)ᴴ * sm.Amat j * sm.U).trace := by
      -- Expand LHS over 6 Fin d indices
      have hlhs : (S j * S i * sm.O).trace =
          ∑ a₁ : Fin d, ∑ b₁ : Fin d, ∑ a₂ : Fin d, ∑ b₂ : Fin d, ∑ a₃ : Fin d, ∑ b₃ : Fin d,
            (star (sm.Amat j a₁ b₃) * sm.Amat i a₂ b₃ * star (sm.U a₂ a₁)) *
            (star (sm.Amat i a₃ b₂) * sm.Amat j a₃ b₁ * sm.U b₁ b₂) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, O, Matrix.kroneckerMap_apply,
          Matrix.map_apply, Matrix.transpose_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
        refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₃ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₃ _ => ?_
        rw [hS_entry j a₁ b₁ a₃ b₃, hS_entry i a₃ b₃ a₂ b₂]
        ring
      have hf1 : ∑ a₁ : Fin d, ∑ a₂ : Fin d, ∑ b₃ : Fin d,
            star (sm.Amat j a₁ b₃) * sm.Amat i a₂ b₃ * star (sm.U a₂ a₁) =
          star ((sm.Amat i)ᴴ * sm.U * sm.Amat j).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          star_sum, star_mul', star_star, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext a₂
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₃ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
        ring
      have hf2 : ∑ b₁ : Fin d, ∑ b₂ : Fin d, ∑ a₃ : Fin d,
            star (sm.Amat i a₃ b₂) * sm.Amat j a₃ b₁ * sm.U b₁ b₂ =
          ((sm.Amat i)ᴴ * sm.Amat j * sm.U).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hlhs, ← hf1, ← hf2]
      let P1 : Fin d → Fin d → ℂ := fun a₁ a₂ =>
        ∑ b₃ : Fin d, star (sm.Amat j a₁ b₃) * sm.Amat i a₂ b₃ * star (sm.U a₂ a₁)
      let P2 : Fin d → Fin d → ℂ := fun b₁ b₂ =>
        ∑ a₃ : Fin d, star (sm.Amat i a₃ b₂) * sm.Amat j a₃ b₁ * sm.U b₁ b₂
      have hinner : ∀ a₁ b₁ a₂ b₂ : Fin d,
          ∑ a₃ : Fin d, ∑ b₃ : Fin d,
            (star (sm.Amat j a₁ b₃) * sm.Amat i a₂ b₃ * star (sm.U a₂ a₁)) *
            (star (sm.Amat i a₃ b₂) * sm.Amat j a₃ b₁ * sm.U b₁ b₂) = P1 a₁ a₂ * P2 b₁ b₂ := by
        intro a₁ b₁ a₂ b₂
        simp only [P1, P2, Finset.mul_sum, Finset.sum_mul]
      simp_rw [hinner]
      calc ∑ a₁ : Fin d, ∑ b₁ : Fin d, ∑ a₂ : Fin d, ∑ b₂ : Fin d, P1 a₁ a₂ * P2 b₁ b₂
          = ∑ a₁ : Fin d, ∑ a₂ : Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d, P1 a₁ a₂ * P2 b₁ b₂ := by
              refine Finset.sum_congr rfl fun a₁ _ => ?_
              rw [Finset.sum_comm]
        _ = (∑ a₁ : Fin d, ∑ a₂ : Fin d, P1 a₁ a₂) * (∑ b₁ : Fin d, ∑ b₂ : Fin d, P2 b₁ b₂) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp only [ntrace₂, F_ij, G_ij, ntrace₁, htr, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  have hY2O : ntrace₂ (sm.Y * sm.Y * sm.O) =
      ∑ i : SMIdx d, ∑ j : SMIdx d,
        ((smEps i * smEps j : ℝ) : ℂ) * (star (sm.F_ij i j) * sm.G_ij i j) := by
    rw [hY_sum, Finset.sum_mul, Finset.sum_mul]
    simp only [ntrace₂, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    have hp := hpair i j
    simp only [ntrace₂] at hp
    rw [← hp]; push_cast; ring
  rw [hY2O, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-! ### Lemma 7.3 (`lem:upper-T`): Five-group upper bounds on `τ(Y² T)` -/

lemma group1_bound :
    sm.eps (Sum.inl none) * sm.eps (Sum.inl none) *
        (star (sm.F_ij (Sum.inl none) (Sum.inl none)) * sm.G_ij (Sum.inl none) (Sum.inl none)).re +
    sm.eps (Sum.inr none) * sm.eps (Sum.inr none) *
        (star (sm.F_ij (Sum.inr none) (Sum.inr none)) * sm.G_ij (Sum.inr none) (Sum.inr none)).re ≤
      2 * M_val sm.ld.s * sm.ld.s * sm.ld.h := by
  have hM_nn : 0 ≤ M_val sm.ld.s := by linarith [(M_val_bounds sm.ld.hs_nn sm.hs_le_one_fifth).1]
  have horth : ntrace₁ (sm.A * sm.U * sm.B) = 0 := by
    have h := sm.hAmat_inner (Sum.inl none) (Sum.inr none)
    simp only [Sum.inl_ne_inr, ↓reduceIte, sm.hAmat_inl_none, sm.hAmat_inr_none,
      sm.hA_psd.isHermitian.eq, ← Matrix.mul_assoc] at h
    exact h
  have hFpp : sm.F_ij (Sum.inl none) (Sum.inl none) = ntrace₁ (sm.A * sm.U * (sm.A - sm.B)) := by
    rw [F_ij, sm.hAmat_inl_none, sm.hA_psd.isHermitian.eq, Matrix.mul_sub, ntrace₁_sub, horth,
      sub_zero]
  have hGpp : sm.G_ij (Sum.inl none) (Sum.inl none) = sm.F_ij (Sum.inl none) (Sum.inl none) := by
    rw [F_ij, G_ij, sm.hAmat_inl_none, sm.hA_psd.isHermitian.eq, Matrix.mul_assoc,
      ntrace₁_mul_comm sm.A]
  have hFmm : sm.F_ij (Sum.inr none) (Sum.inr none) = ntrace₁ (sm.U * sm.B * (sm.B - sm.A)) := by
    have horth' : ntrace₁ (sm.U * sm.B * sm.A) = 0 := by
      rw [Matrix.mul_assoc sm.A sm.U sm.B, ntrace₁_mul_comm sm.A] at horth
      exact horth
    rw [F_ij, sm.hAmat_inr_none, Matrix.conjTranspose_mul, sm.hB_psd.isHermitian.eq,
      Matrix.mul_assoc sm.B, unitary_conjTranspose_mul_self sm.hU, Matrix.mul_one,
      ntrace₁_mul_comm sm.B, Matrix.mul_sub, ntrace₁_sub, horth', sub_zero]
  have hGmm : sm.G_ij (Sum.inr none) (Sum.inr none) = sm.F_ij (Sum.inr none) (Sum.inr none) := by
    rw [F_ij, G_ij, sm.hAmat_inr_none, Matrix.conjTranspose_mul, sm.hB_psd.isHermitian.eq]
    have h1 : sm.B * sm.Uᴴ * sm.U * (sm.U * sm.B) = sm.B * (sm.U * sm.B) := by
      simp only [Matrix.mul_assoc, unitary_conjTranspose_mul_self sm.hU, Matrix.one_mul]
    have h2 : sm.B * sm.Uᴴ * (sm.U * sm.B) * sm.U = sm.B * sm.B * sm.U := by
      rw [Matrix.mul_assoc sm.B sm.Uᴴ (sm.U * sm.B), ← Matrix.mul_assoc sm.Uᴴ sm.U sm.B,
        unitary_conjTranspose_mul_self sm.hU, Matrix.one_mul]
    rw [h1, h2, Matrix.mul_assoc sm.B sm.B sm.U, ntrace₁_mul_comm sm.B (sm.B * sm.U),
      ← Matrix.mul_assoc]
  have hpp_norm : ‖sm.F_ij (Sum.inl none) (Sum.inl none)‖ ≤
      Real.sqrt (M_val sm.ld.s) * nNorm1 (sm.A - sm.B) := by
    rw [hFpp]
    have h1 := norm_ntrace₁_mul_le_opNorm_nNorm1 (sm.A * sm.U) (sm.A - sm.B)
    have h2 : opNorm (sm.A * sm.U) ≤ Real.sqrt (M_val sm.ld.s) := by
      rw [opNorm_mul_unitary sm.A sm.hU]; exact sm.hopNorm_A_le
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (nNorm1_nonneg _))
  have hmm_norm : ‖sm.F_ij (Sum.inr none) (Sum.inr none)‖ ≤
      Real.sqrt (M_val sm.ld.s) * nNorm1 (sm.A - sm.B) := by
    rw [hFmm]
    have h1 := norm_ntrace₁_mul_le_opNorm_nNorm1 (sm.U * sm.B) (sm.B - sm.A)
    have h2 : opNorm (sm.U * sm.B) ≤ Real.sqrt (M_val sm.ld.s) := by
      rw [opNorm_unitary_mul sm.hU]; exact sm.hopNorm_B_le
    have h3 : nNorm1 (sm.B - sm.A) = nNorm1 (sm.A - sm.B) := by
      rw [show sm.B - sm.A = -(sm.A - sm.B) by abel, nNorm1, traceNorm_neg]; rfl
    rw [h3] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (nNorm1_nonneg _))
  have hsq1 : (star (sm.F_ij (Sum.inl none) (Sum.inl none)) *
      sm.G_ij (Sum.inl none) (Sum.inl none)).re ≤ M_val sm.ld.s * nNorm1 (sm.A - sm.B) ^ 2 := by
    rw [hGpp, mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hnn1 : 0 ≤ Real.sqrt (M_val sm.ld.s) * nNorm1 (sm.A - sm.B) :=
      mul_nonneg (Real.sqrt_nonneg _) (nNorm1_nonneg _)
    have h := sq_le_sq' (by linarith [norm_nonneg (sm.F_ij (Sum.inl none) (Sum.inl none))]) hpp_norm
    rwa [mul_pow, Real.sq_sqrt hM_nn] at h
  have hsq2 : (star (sm.F_ij (Sum.inr none) (Sum.inr none)) *
      sm.G_ij (Sum.inr none) (Sum.inr none)).re ≤ M_val sm.ld.s * nNorm1 (sm.A - sm.B) ^ 2 := by
    rw [hGmm, mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hnn2 : 0 ≤ Real.sqrt (M_val sm.ld.s) * nNorm1 (sm.A - sm.B) :=
      mul_nonneg (Real.sqrt_nonneg _) (nNorm1_nonneg _)
    have h := sq_le_sq' (by linarith [norm_nonneg (sm.F_ij (Sum.inr none) (Sum.inr none))]) hmm_norm
    rwa [mul_pow, Real.sq_sqrt hM_nn] at h
  have hAB := mul_le_mul_of_nonneg_left sm.hnNorm1_A_sub_B_sq_le hM_nn
  simp only [eps, smEps]
  linarith

lemma group2_F_G_bounds :
    (sm.F_ij (Sum.inr none) (Sum.inl none)).im = 0 ∧
    u0_val sm.ld.s ≤ (sm.F_ij (Sum.inr none) (Sum.inl none)).re ∧
    (sm.G_ij (Sum.inr none) (Sum.inl none)).im = 0 ∧
    v0_val sm.ld.s ≤ (sm.G_ij (Sum.inr none) (Sum.inl none)).re := by
  have hM_nn : 0 ≤ M_val sm.ld.s := by linarith [(M_val_bounds sm.ld.hs_nn sm.hs_le_one_fifth).1]
  have hF_eq : sm.F_ij (Sum.inr none) (Sum.inl none) = ntrace₁ (sm.B * sm.A) := by
    rw [F_ij, sm.hAmat_inr_none, sm.hAmat_inl_none, Matrix.conjTranspose_mul,
      sm.hB_psd.isHermitian.eq, Matrix.mul_assoc sm.B, unitary_conjTranspose_mul_self sm.hU,
      Matrix.mul_one]
  have hG_eq : sm.G_ij (Sum.inr none) (Sum.inl none) = ntrace₁ (sm.B * sm.Uᴴ * sm.A * sm.U) := by
    rw [G_ij, sm.hAmat_inr_none, sm.hAmat_inl_none, Matrix.conjTranspose_mul,
      sm.hB_psd.isHermitian.eq]
  have hF_real : (sm.F_ij (Sum.inr none) (Sum.inl none)).im = 0 := by
    rw [hF_eq]
    have h : star (ntrace₁ (sm.B * sm.A)) = ntrace₁ (sm.B * sm.A) := by
      rw [← ntrace₁_conjTranspose, Matrix.conjTranspose_mul, sm.hA_psd.isHermitian.eq,
        sm.hB_psd.isHermitian.eq, ntrace₁_mul_comm]
    have him := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hF_ge : u0_val sm.ld.s ≤ (sm.F_ij (Sum.inr none) (Sum.inl none)).re := by
    rw [hF_eq]
    have hAB_sq : (sm.A - sm.B) * (sm.A - sm.B) =
        sm.A * sm.A + sm.B * sm.B - sm.A * sm.B - sm.B * sm.A := by noncomm_ring
    have htr := congrArg Complex.re (congrArg ntrace₁ hAB_sq)
    rw [← nNorm2_sq_eq_herm (sm.hA_psd.isHermitian.sub sm.hB_psd.isHermitian),
      sm.hnNorm2_A_sub_B_sq, ntrace₁_sub, ntrace₁_sub, ntrace₁_add,
      ntrace₁_mul_comm sm.A sm.B] at htr
    simp only [Complex.sub_re, Complex.add_re] at htr
    rw [← nNorm2_sq_eq_herm sm.hA_psd.isHermitian, sm.hA_nNorm2_sq,
      ← nNorm2_sq_eq_herm sm.hB_psd.isHermitian, sm.hB_nNorm2_sq] at htr
    have hell := sm.ld.ell_le_s.2.2
    have hpq := sm.ld.hp_add_q
    simp only [u0_val]; linarith
  have hG_real : (sm.G_ij (Sum.inr none) (Sum.inl none)).im = 0 := by
    rw [hG_eq]
    have h : star (ntrace₁ (sm.B * sm.Uᴴ * sm.A * sm.U)) =
        ntrace₁ (sm.B * sm.Uᴴ * sm.A * sm.U) := by
      rw [← ntrace₁_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        sm.hA_psd.isHermitian.eq, sm.hB_psd.isHermitian.eq,
        ntrace₁_mul_comm sm.Uᴴ, Matrix.mul_assoc sm.A,
        ntrace₁_mul_comm sm.A, Matrix.mul_assoc sm.U, Matrix.mul_assoc sm.U,
        ntrace₁_mul_comm sm.U]
    have him := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hG_ge : v0_val sm.ld.s ≤ (sm.G_ij (Sum.inr none) (Sum.inl none)).re := by
    rw [hG_eq]
    have h1 : ((Real.sqrt (M_val sm.ld.s) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sm.B).PosSemidef :=
      Matrix.le_iff.mp sm.hB_le_sqrtM
    have h2 : ((Real.sqrt (M_val sm.ld.s) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        sm.Uᴴ * sm.A * sm.U).PosSemidef := by
      have hA := Matrix.le_iff.mp sm.hA_le_sqrtM
      have hconj := hA.conjTranspose_mul_mul_same sm.U
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        unitary_conjTranspose_mul_self sm.hU] at hconj
      exact hconj
    have hnn := ntrace₁_mul_nonneg h1 h2
    have hexp : ((Real.sqrt (M_val sm.ld.s) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sm.B) *
        ((Real.sqrt (M_val sm.ld.s) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          sm.Uᴴ * sm.A * sm.U) =
        (M_val sm.ld.s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        (Real.sqrt (M_val sm.ld.s) : ℂ) • (sm.Uᴴ * sm.A * sm.U) -
        (Real.sqrt (M_val sm.ld.s) : ℂ) • sm.B + sm.B * sm.Uᴴ * sm.A * sm.U := by
      have hsq : ((Real.sqrt (M_val sm.ld.s) : ℂ) * (Real.sqrt (M_val sm.ld.s) : ℂ)) =
          (M_val sm.ld.s : ℂ) := by exact_mod_cast Real.mul_self_sqrt hM_nn
      ext i j
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      linear_combination ((1 : Matrix (Fin d) (Fin d) ℂ) i j) * hsq
    rw [hexp, ntrace₁_add, ntrace₁_sub, ntrace₁_sub, ntrace₁_smul, ntrace₁_smul, ntrace₁_smul,
      ntrace₁_one sm.hd0, mul_one] at hnn
    have htr_UAU : ntrace₁ (sm.Uᴴ * sm.A * sm.U) = ntrace₁ sm.A := by
      rw [ntrace₁_mul_comm (sm.Uᴴ * sm.A), ← Matrix.mul_assoc,
        unitary_mul_conjTranspose_self sm.hU, Matrix.one_mul]
    rw [htr_UAU] at hnn
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hnn
    have hA_tr := sm.hsqrtM_ntrace_A_ge
    have hB_tr := sm.hsqrtM_ntrace_B_ge
    have hpq := sm.ld.hp_add_q
    simp only [v0_val]; linarith
  exact ⟨hF_real, hF_ge, hG_real, hG_ge⟩

lemma group2_bound :
    sm.eps (Sum.inr none) * sm.eps (Sum.inl none) *
      (star (sm.F_ij (Sum.inr none) (Sum.inl none)) * sm.G_ij (Sum.inr none) (Sum.inl none)).re ≤
      -(u0_val sm.ld.s * v0_val sm.ld.s) := by
  have ⟨hFi, hFr, hGi, hGr⟩ := sm.group2_F_G_bounds
  have hu := u0_val_pos sm.hs_le_one_fifth
  have hv := v0_val_pos sm.ld.hs_nn sm.hs_le_one_fifth
  simp only [eps, smEps, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    hFi, hGi, neg_zero, mul_zero, sub_zero]
  nlinarith

/-- Commutator Hilbert-Schmidt bound `|[U, S]|₂² ≤ 2 (M - |S|₂²)` for `0 ≤ S ≤ √M I`. -/
lemma commutator_nNorm2_sq_le {S : Matrix (Fin d) (Fin d) ℂ}
    (hS : S.PosSemidef) (hS_le : S ≤ (Real.sqrt (M_val sm.ld.s) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    nNorm2 (sm.U * S - S * sm.U) ^ 2 ≤ 2 * (M_val sm.ld.s - nNorm2 S ^ 2) := by
  have hM_nn : 0 ≤ M_val sm.ld.s := by linarith [(M_val_bounds sm.ld.hs_nn sm.hs_le_one_fifth).1]
  let ΔS : Matrix (Fin d) (Fin d) ℂ :=
    (Real.sqrt (M_val sm.ld.s) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - S
  have hΔS_psd : ΔS.PosSemidef := Matrix.le_iff.mp hS_le
  have hcomm_eq : sm.U * S - S * sm.U = -(sm.U * ΔS - ΔS * sm.U) := by
    simp only [ΔS, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]; abel
  have hcomm_sq : nNorm2 (sm.U * S - S * sm.U) ^ 2 =
      2 * (ntrace₁ (ΔS * ΔS)).re - 2 * (ntrace₁ (ΔS * sm.Uᴴ * ΔS * sm.U)).re := by
    rw [hcomm_eq, nNorm2, hsNorm_neg]
    change nNorm2 (sm.U * ΔS - ΔS * sm.U) ^ 2 = _
    rw [nNorm2_sq_eq]
    have hexp : (sm.U * ΔS - ΔS * sm.U)ᴴ * (sm.U * ΔS - ΔS * sm.U) =
        ΔS * ΔS - ΔS * sm.Uᴴ * ΔS * sm.U - sm.Uᴴ * ΔS * sm.U * ΔS + sm.Uᴴ * ΔS * ΔS * sm.U := by
      have hgen : ∀ D : Matrix (Fin d) (Fin d) ℂ, D.IsHermitian →
          (sm.U * D - D * sm.U)ᴴ * (sm.U * D - D * sm.U) =
            D * D - D * sm.Uᴴ * D * sm.U - sm.Uᴴ * D * sm.U * D + sm.Uᴴ * D * D * sm.U := by
        intro D hD
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hD.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
        have h1 : D * sm.Uᴴ * (sm.U * D) = D * D := by
          rw [Matrix.mul_assoc D sm.Uᴴ, ← Matrix.mul_assoc sm.Uᴴ sm.U,
            unitary_conjTranspose_mul_self sm.hU, Matrix.one_mul]
        rw [h1]
        simp only [Matrix.mul_assoc]
        abel
      exact hgen ΔS hΔS_psd.isHermitian
    rw [hexp, ntrace₁_add, ntrace₁_sub, ntrace₁_sub]
    have ht1 : ntrace₁ (sm.Uᴴ * ΔS * ΔS * sm.U) = ntrace₁ (ΔS * ΔS) := by
      rw [ntrace₁_mul_comm (sm.Uᴴ * ΔS * ΔS), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        unitary_mul_conjTranspose_self sm.hU, Matrix.one_mul]
    have ht2 : ntrace₁ (sm.Uᴴ * ΔS * sm.U * ΔS) = ntrace₁ (ΔS * sm.Uᴴ * ΔS * sm.U) := by
      rw [ntrace₁_mul_comm (sm.Uᴴ * ΔS * sm.U)]; simp [Matrix.mul_assoc]
    rw [ht1, ht2]
    simp only [Complex.add_re, Complex.sub_re]; ring
  have hnonneg : 0 ≤ (ntrace₁ (ΔS * sm.Uᴴ * ΔS * sm.U)).re := by
    have hconj : (sm.Uᴴ * ΔS * sm.U).PosSemidef := hΔS_psd.conjTranspose_mul_mul_same sm.U
    simpa [Matrix.mul_assoc] using ntrace₁_mul_nonneg hΔS_psd hconj
  have hΔS_sq_le : (ntrace₁ (ΔS * ΔS)).re ≤ M_val sm.ld.s - nNorm2 S ^ 2 := by
    have hexp : ΔS * ΔS = (M_val sm.ld.s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        ((2 * Real.sqrt (M_val sm.ld.s) : ℝ) : ℂ) • S + S * S := by
      have hsq : ((Real.sqrt (M_val sm.ld.s) : ℂ) * (Real.sqrt (M_val sm.ld.s) : ℂ)) =
          (M_val sm.ld.s : ℂ) := by exact_mod_cast Real.mul_self_sqrt hM_nn
      ext i j
      simp only [ΔS, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      push_cast
      linear_combination ((1 : Matrix (Fin d) (Fin d) ℂ) i j) * hsq
    rw [hexp, ntrace₁_add, ntrace₁_sub, ntrace₁_smul, ntrace₁_smul,
      ntrace₁_one sm.hd0, mul_one]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [← nNorm2_sq_eq_herm hS.isHermitian]
    have htr_S : nNorm2 S ^ 2 ≤ Real.sqrt (M_val sm.ld.s) * (ntrace₁ S).re := by
      have h1 := posSemidef_sq_le_smul hS (Real.sqrt_nonneg _) hS_le
      have h2 := ntrace₁_le_of_le h1
      rw [ntrace₁_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h2
      rwa [nNorm2_sq_eq_herm hS.isHermitian]
    linarith
  linarith

lemma group3_bound :
    sm.eps (Sum.inl none) * sm.eps (Sum.inr none) *
      (star (sm.F_ij (Sum.inl none) (Sum.inr none)) * sm.G_ij (Sum.inl none) (Sum.inr none)).re ≤
      -(max (M_val sm.ld.s * sm.wU - 2 * a0_val sm.ld.s) 0) ^ 2 + a0_val sm.ld.s ^ 2 / 2 := by
  let M : ℝ := M_val sm.ld.s
  have hM_gt1 : 1 < M := (M_val_bounds sm.ld.hs_nn sm.hs_le_one_fifth).1
  have hM_nn : 0 ≤ M := by linarith
  let F : ℂ := sm.F_ij (Sum.inl none) (Sum.inr none)
  let G : ℂ := sm.G_ij (Sum.inl none) (Sum.inr none)
  have hF_eq : F = ntrace₁ (sm.A * (sm.U * sm.U) * sm.B) := by
    simp only [F, F_ij, sm.hAmat_inl_none, sm.hAmat_inr_none, sm.hA_psd.isHermitian.eq,
      Matrix.mul_assoc]
  have hG_eq : G = ntrace₁ (sm.A * sm.U * sm.B * sm.U) := by
    simp only [G, G_ij, sm.hAmat_inl_none, sm.hAmat_inr_none, sm.hA_psd.isHermitian.eq,
      Matrix.mul_assoc]
  let ΔA : Matrix (Fin d) (Fin d) ℂ := (Real.sqrt M : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sm.A
  let ΔB : Matrix (Fin d) (Fin d) ℂ := (Real.sqrt M : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sm.B
  have hΔA_psd : ΔA.PosSemidef := Matrix.le_iff.mp sm.hA_le_sqrtM
  have hΔB_psd : ΔB.PosSemidef := Matrix.le_iff.mp sm.hB_le_sqrtM
  have hΔA_tr : Real.sqrt M * nNorm1 ΔA ≤ M - sm.ld.p := by
    rw [nNorm1, traceNorm_of_posSemidef hΔA_psd, ← ntrace₁_re_eq]
    simp only [ΔA, ntrace₁_sub, ntrace₁_smul, ntrace₁_one sm.hd0, mul_one,
      Complex.sub_re, Complex.ofReal_re]
    rw [mul_sub, Real.mul_self_sqrt hM_nn]
    linarith [sm.hsqrtM_ntrace_A_ge]
  have hΔB_tr : Real.sqrt M * nNorm1 ΔB ≤ M - sm.ld.q := by
    rw [nNorm1, traceNorm_of_posSemidef hΔB_psd, ← ntrace₁_re_eq]
    simp only [ΔB, ntrace₁_sub, ntrace₁_smul, ntrace₁_one sm.hd0, mul_one,
      Complex.sub_re, Complex.ofReal_re]
    rw [mul_sub, Real.mul_self_sqrt hM_nn]
    linarith [sm.hsqrtM_ntrace_B_ge]
  have h2a0 : (M - sm.ld.p) + (M - sm.ld.q) = 2 * a0_val sm.ld.s := by
    have hpq := sm.ld.hp_add_q
    simp only [a0_val, M]; linarith
  have hF_dist : ‖F - (M : ℂ) * ntrace₁ (sm.U * sm.U)‖ ≤ 2 * a0_val sm.ld.s := by
    have hsq : ((Real.sqrt M : ℂ) * (Real.sqrt M : ℂ)) = (M : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hM_nn
    have hsub : F - (M : ℂ) * ntrace₁ (sm.U * sm.U) =
        -(ntrace₁ (sm.U * sm.U * sm.B * ΔA) +
          (Real.sqrt M : ℂ) * ntrace₁ (sm.U * sm.U * ΔB)) := by
      rw [hF_eq]
      have h1 : sm.A * (sm.U * sm.U) * sm.B - (M : ℂ) • (sm.U * sm.U) =
          -(ΔA * (sm.U * sm.U) * sm.B) - (Real.sqrt M : ℂ) • (sm.U * sm.U * ΔB) := by
        ext i j
        simp only [ΔA, ΔB, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
          smul_eq_mul]
        linear_combination ((sm.U * sm.U) i j) * hsq
      have h2 := congrArg ntrace₁ h1
      rw [ntrace₁_sub, ntrace₁_smul, ntrace₁_sub, ntrace₁_smul] at h2
      have h3 : ntrace₁ (-(ΔA * (sm.U * sm.U) * sm.B)) = -ntrace₁ (sm.U * sm.U * sm.B * ΔA) := by
        rw [show -(ΔA * (sm.U * sm.U) * sm.B) = (-1 : ℂ) • (ΔA * (sm.U * sm.U) * sm.B) by simp,
          ntrace₁_smul, Matrix.mul_assoc ΔA, ntrace₁_mul_comm ΔA]
        simp [Matrix.mul_assoc]
      rw [h3] at h2; linear_combination h2
    rw [hsub, norm_neg]
    have h1 := norm_add_le (ntrace₁ (sm.U * sm.U * sm.B * ΔA))
      ((Real.sqrt M : ℂ) * ntrace₁ (sm.U * sm.U * ΔB))
    have hb1 : ‖ntrace₁ (sm.U * sm.U * sm.B * ΔA)‖ ≤ Real.sqrt M * nNorm1 ΔA := by
      have h := norm_ntrace₁_mul_le_opNorm_nNorm1 (sm.U * sm.U * sm.B) ΔA
      have hop : opNorm (sm.U * sm.U * sm.B) ≤ Real.sqrt M := by
        rw [opNorm_unitary_mul (Submonoid.mul_mem _ sm.hU sm.hU)]; exact sm.hopNorm_B_le
      exact h.trans (mul_le_mul_of_nonneg_right hop (nNorm1_nonneg _))
    have hb2 : ‖(Real.sqrt M : ℂ) * ntrace₁ (sm.U * sm.U * ΔB)‖ ≤ Real.sqrt M * nNorm1 ΔB := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg M)]
      have h := norm_ntrace₁_mul_le_opNorm_nNorm1 (sm.U * sm.U) ΔB
      have hop : opNorm (sm.U * sm.U) ≤ 1 := opNorm_unitary_le (Submonoid.mul_mem _ sm.hU sm.hU)
      exact mul_le_mul_of_nonneg_left
        (h.trans ((mul_le_mul_of_nonneg_right hop (nNorm1_nonneg _)).trans (by linarith)))
        (Real.sqrt_nonneg M)
    linarith
  have hG_dist : ‖G - (M : ℂ) * ntrace₁ (sm.U * sm.U)‖ ≤ 2 * a0_val sm.ld.s := by
    have hsq : ((Real.sqrt M : ℂ) * (Real.sqrt M : ℂ)) = (M : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hM_nn
    have hsub : G - (M : ℂ) * ntrace₁ (sm.U * sm.U) =
        -(ntrace₁ (sm.U * sm.B * sm.U * ΔA) +
          (Real.sqrt M : ℂ) * ntrace₁ (sm.U * sm.U * ΔB)) := by
      rw [hG_eq]
      have h1 : sm.A * sm.U * sm.B * sm.U - (M : ℂ) • (sm.U * sm.U) =
          -(ΔA * sm.U * sm.B * sm.U) - (Real.sqrt M : ℂ) • (sm.U * ΔB * sm.U) := by
        ext i j
        simp only [ΔA, ΔB, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.smul_apply, smul_eq_mul]
        linear_combination ((sm.U * sm.U) i j) * hsq
      have h2 := congrArg ntrace₁ h1
      rw [ntrace₁_sub, ntrace₁_smul, ntrace₁_sub, ntrace₁_smul] at h2
      have h3 : ntrace₁ (-(ΔA * sm.U * sm.B * sm.U)) = -ntrace₁ (sm.U * sm.B * sm.U * ΔA) := by
        rw [show -(ΔA * sm.U * sm.B * sm.U) = (-1 : ℂ) • (ΔA * sm.U * sm.B * sm.U) by simp,
          ntrace₁_smul, Matrix.mul_assoc ΔA, Matrix.mul_assoc ΔA, ntrace₁_mul_comm ΔA]
        simp [Matrix.mul_assoc]
      have h4 : ntrace₁ (sm.U * ΔB * sm.U) = ntrace₁ (sm.U * sm.U * ΔB) := by
        rw [ntrace₁_mul_comm (sm.U * ΔB), ← Matrix.mul_assoc]
      rw [h3, h4] at h2; linear_combination h2
    rw [hsub, norm_neg]
    have h1 := norm_add_le (ntrace₁ (sm.U * sm.B * sm.U * ΔA))
      ((Real.sqrt M : ℂ) * ntrace₁ (sm.U * sm.U * ΔB))
    have hb1 : ‖ntrace₁ (sm.U * sm.B * sm.U * ΔA)‖ ≤ Real.sqrt M * nNorm1 ΔA := by
      have h := norm_ntrace₁_mul_le_opNorm_nNorm1 (sm.U * sm.B * sm.U) ΔA
      have hop : opNorm (sm.U * sm.B * sm.U) ≤ Real.sqrt M := by
        rw [opNorm_mul_unitary _ sm.hU, opNorm_unitary_mul sm.hU]; exact sm.hopNorm_B_le
      exact h.trans (mul_le_mul_of_nonneg_right hop (nNorm1_nonneg _))
    have hb2 : ‖(Real.sqrt M : ℂ) * ntrace₁ (sm.U * sm.U * ΔB)‖ ≤ Real.sqrt M * nNorm1 ΔB := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg M)]
      have h := norm_ntrace₁_mul_le_opNorm_nNorm1 (sm.U * sm.U) ΔB
      have hop : opNorm (sm.U * sm.U) ≤ 1 := opNorm_unitary_le (Submonoid.mul_mem _ sm.hU sm.hU)
      exact mul_le_mul_of_nonneg_left
        (h.trans ((mul_le_mul_of_nonneg_right hop (nNorm1_nonneg _)).trans (by linarith)))
        (Real.sqrt_nonneg M)
    linarith
  have havg_ge : max (M * sm.wU - 2 * a0_val sm.ld.s) 0 ≤ ‖(F + G) / 2‖ := by
    refine max_le ?_ (norm_nonneg _)
    have h1 : ‖(F + G) / 2 - (M : ℂ) * ntrace₁ (sm.U * sm.U)‖ ≤ 2 * a0_val sm.ld.s := by
      have heq : (F + G) / 2 - (M : ℂ) * ntrace₁ (sm.U * sm.U) =
          (F - (M : ℂ) * ntrace₁ (sm.U * sm.U)) / 2 +
            (G - (M : ℂ) * ntrace₁ (sm.U * sm.U)) / 2 := by ring
      rw [heq]
      have htri := norm_add_le ((F - (M : ℂ) * ntrace₁ (sm.U * sm.U)) / 2)
        ((G - (M : ℂ) * ntrace₁ (sm.U * sm.U)) / 2)
      rw [norm_div, norm_div, Complex.norm_ofNat] at htri
      linarith
    have h2 : ‖(M : ℂ) * ntrace₁ (sm.U * sm.U)‖ = M * sm.wU := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM_nn]; rfl
    have h3 := norm_sub_norm_le ((M : ℂ) * ntrace₁ (sm.U * sm.U)) ((F + G) / 2)
    rw [norm_sub_rev] at h3
    linarith
  -- Difference |F - G|² ≤ 2 a₀²
  have hdiff_sq : ‖(F - G) / 2‖ ^ 2 ≤ a0_val sm.ld.s ^ 2 / 2 := by
    have hFG : F - G = -ntrace₁ (ΔA * (sm.U * (sm.U * sm.B - sm.B * sm.U))) := by
      rw [hF_eq, hG_eq, ← ntrace₁_sub]
      have hcomm_tr : ntrace₁ (sm.U * (sm.U * sm.B - sm.B * sm.U)) = 0 := by
        rw [Matrix.mul_sub, ntrace₁_sub, ← Matrix.mul_assoc sm.U sm.B sm.U,
          ntrace₁_mul_comm (sm.U * sm.B) sm.U, ← Matrix.mul_assoc, sub_self]
      have h1 : sm.A * (sm.U * sm.U) * sm.B - sm.A * sm.U * sm.B * sm.U =
          -(ΔA * (sm.U * (sm.U * sm.B - sm.B * sm.U))) +
            (Real.sqrt M : ℂ) • (sm.U * (sm.U * sm.B - sm.B * sm.U)) := by
        ext i j
        simp only [ΔA, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
          Matrix.smul_apply, smul_eq_mul]
        ring
      rw [h1, ntrace₁_add, ntrace₁_smul, hcomm_tr, mul_zero, add_zero]
      rw [show -(ΔA * (sm.U * (sm.U * sm.B - sm.B * sm.U))) =
        (-1 : ℂ) • (ΔA * (sm.U * (sm.U * sm.B - sm.B * sm.U))) by simp, ntrace₁_smul]
      ring
    have hcs : ‖F - G‖ ≤ nNorm2 ΔA * nNorm2 (sm.U * sm.B - sm.B * sm.U) := by
      rw [hFG, norm_neg]
      have h := norm_ntrace₁_mul_le_nNorm2 ΔA (sm.U * (sm.U * sm.B - sm.B * sm.U))
      rwa [nNorm2_unitary_mul sm.hU] at h
    have hΔA_sq : nNorm2 ΔA ^ 2 ≤ M - sm.ld.p := by
      rw [nNorm2_sq_eq_herm hΔA_psd.isHermitian]
      have hexp : ΔA * ΔA = (M : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          ((2 * Real.sqrt M : ℝ) : ℂ) • sm.A + sm.A * sm.A := by
        have hsq : ((Real.sqrt M : ℂ) * (Real.sqrt M : ℂ)) = (M : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt hM_nn
        ext i j
        simp only [ΔA, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]
        push_cast
        linear_combination ((1 : Matrix (Fin d) (Fin d) ℂ) i j) * hsq
      rw [hexp, ntrace₁_add, ntrace₁_sub, ntrace₁_smul, ntrace₁_smul,
        ntrace₁_one sm.hd0, mul_one]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rw [← nNorm2_sq_eq_herm sm.hA_psd.isHermitian, sm.hA_nNorm2_sq]
      linarith [sm.hsqrtM_ntrace_A_ge]
    have hcomm_B : nNorm2 (sm.U * sm.B - sm.B * sm.U) ^ 2 ≤ 2 * (M - sm.ld.q) := by
      have h := sm.commutator_nNorm2_sq_le sm.hB_psd sm.hB_le_sqrtM
      rwa [sm.hB_nNorm2_sq] at h
    have hFG_sq : ‖F - G‖ ^ 2 ≤ 2 * a0_val sm.ld.s ^ 2 := by
      have h1 : ‖F - G‖ ^ 2 ≤ nNorm2 ΔA ^ 2 * nNorm2 (sm.U * sm.B - sm.B * sm.U) ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg (F - G)) hcs 2
        rwa [mul_pow] at this
      have h2 : nNorm2 ΔA ^ 2 * nNorm2 (sm.U * sm.B - sm.B * sm.U) ^ 2 ≤
          (M - sm.ld.p) * (2 * (M - sm.ld.q)) :=
        mul_le_mul hΔA_sq hcomm_B (sq_nonneg _) (by linarith [sm.ld.hp_le1])
      have ham : (M - sm.ld.p) * (M - sm.ld.q) ≤ a0_val sm.ld.s ^ 2 := by
        nlinarith [sq_nonneg ((M - sm.ld.p) - (M - sm.ld.q)), h2a0]
      linarith
    rw [norm_div, Complex.norm_ofNat, div_pow]
    linarith
  -- Polarization identity: Re(conj F * G) = |(F+G)/2|² - |(F-G)/2|²
  have hpol : (star F * G).re = ‖(F + G) / 2‖ ^ 2 - ‖(F - G) / 2‖ ^ 2 := by
    have h1 : ‖(F + G) / 2‖ ^ 2 = ((F + G) / 2).re ^ 2 + ((F + G) / 2).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h2 : ‖(F - G) / 2‖ ^ 2 = ((F - G) / 2).re ^ 2 + ((F - G) / 2).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [h1, h2]
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  have havg_sq : max (M * sm.wU - 2 * a0_val sm.ld.s) 0 ^ 2 ≤ ‖(F + G) / 2‖ ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) havg_ge 2
  simp only [eps, smEps, one_mul, neg_mul]
  change -(star F * G).re ≤ _
  linarith

lemma group4_res_res_bound :
    ∑ k₁ : Fin d × Fin d, ∑ k₂ : Fin d × Fin d,
      (sm.eps (Sum.inl (some k₁)) * sm.eps (Sum.inl (some k₂)) *
        (star (sm.F_ij (Sum.inl (some k₁)) (Sum.inl (some k₂))) *
          sm.G_ij (Sum.inl (some k₁)) (Sum.inl (some k₂))).re +
       sm.eps (Sum.inl (some k₁)) * sm.eps (Sum.inr (some k₂)) *
        (star (sm.F_ij (Sum.inl (some k₁)) (Sum.inr (some k₂))) *
          sm.G_ij (Sum.inl (some k₁)) (Sum.inr (some k₂))).re +
       sm.eps (Sum.inr (some k₁)) * sm.eps (Sum.inl (some k₂)) *
        (star (sm.F_ij (Sum.inr (some k₁)) (Sum.inl (some k₂))) *
          sm.G_ij (Sum.inr (some k₁)) (Sum.inl (some k₂))).re +
       sm.eps (Sum.inr (some k₁)) * sm.eps (Sum.inr (some k₂)) *
        (star (sm.F_ij (Sum.inr (some k₁)) (Sum.inr (some k₂))) *
          sm.G_ij (Sum.inr (some k₁)) (Sum.inr (some k₂))).re) ≤ sm.ld.s ^ 2 := by
  have hterm : ∀ i j : SMIdx d,
      sm.eps i * sm.eps j * (star (sm.F_ij i j) * sm.G_ij i j).re ≤ sm.pwt i * sm.pwt j := by
    intro i j
    have hF : ‖sm.F_ij i j‖ ≤ nNorm2 (sm.Amat i) * nNorm2 (sm.Amat j) := by
      rw [F_ij, Matrix.mul_assoc]
      have h := norm_ntrace₁_conjTranspose_mul_le (sm.Amat i) (sm.U * sm.Amat j)
      rwa [nNorm2_unitary_mul sm.hU] at h
    have hG : ‖sm.G_ij i j‖ ≤ nNorm2 (sm.Amat i) * nNorm2 (sm.Amat j) := by
      rw [G_ij, Matrix.mul_assoc]
      have h := norm_ntrace₁_conjTranspose_mul_le (sm.Amat i) (sm.Amat j * sm.U)
      rwa [nNorm2_mul_unitary _ sm.hU] at h
    have hprod : ‖star (sm.F_ij i j) * sm.G_ij i j‖ ≤ sm.pwt i * sm.pwt j := by
      rw [norm_mul, norm_star]
      calc ‖sm.F_ij i j‖ * ‖sm.G_ij i j‖
          ≤ (nNorm2 (sm.Amat i) * nNorm2 (sm.Amat j)) *
              (nNorm2 (sm.Amat i) * nNorm2 (sm.Amat j)) :=
            mul_le_mul hF hG (norm_nonneg _) (mul_nonneg (nNorm2_nonneg _) (nNorm2_nonneg _))
        _ = nNorm2 (sm.Amat i) ^ 2 * nNorm2 (sm.Amat j) ^ 2 := by ring
        _ = sm.pwt i * sm.pwt j := by rw [sm.hnNorm2_Amat, sm.hnNorm2_Amat]
    have habs : |(star (sm.F_ij i j) * sm.G_ij i j).re| ≤ sm.pwt i * sm.pwt j :=
      (Complex.abs_re_le_norm _).trans hprod
    have heps : |sm.eps i * sm.eps j| = 1 := by
      cases i <;> cases j <;> simp [eps, smEps]
    have hle : sm.eps i * sm.eps j * (star (sm.F_ij i j) * sm.G_ij i j).re ≤
        |sm.eps i * sm.eps j * (star (sm.F_ij i j) * sm.G_ij i j).re| := le_abs_self _
    rw [abs_mul, heps, one_mul] at hle
    exact hle.trans habs
  calc _ ≤ ∑ k₁ : Fin d × Fin d, ∑ k₂ : Fin d × Fin d,
        (sm.pwt (Sum.inl (some k₁)) * sm.pwt (Sum.inl (some k₂)) +
         sm.pwt (Sum.inl (some k₁)) * sm.pwt (Sum.inr (some k₂)) +
         sm.pwt (Sum.inr (some k₁)) * sm.pwt (Sum.inl (some k₂)) +
         sm.pwt (Sum.inr (some k₁)) * sm.pwt (Sum.inr (some k₂))) := by
          refine Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => ?_
          have h1 := hterm (Sum.inl (some k₁)) (Sum.inl (some k₂))
          have h2 := hterm (Sum.inl (some k₁)) (Sum.inr (some k₂))
          have h3 := hterm (Sum.inr (some k₁)) (Sum.inl (some k₂))
          have h4 := hterm (Sum.inr (some k₁)) (Sum.inr (some k₂))
          linarith
    _ = (∑ k₁, (sm.pwt (Sum.inl (some k₁)) + sm.pwt (Sum.inr (some k₁)))) *
        (∑ k₂, (sm.pwt (Sum.inl (some k₂)) + sm.pwt (Sum.inr (some k₂)))) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
          ring
    _ = sm.ld.s ^ 2 := by
          rw [Finset.sum_add_distrib, sm.hsum_pwt_pos_res, sm.hsum_pwt_neg_res]
          simp only [LeadingData.s]; ring

lemma group4_opp_res_lead_bound :
    (∑ k : Fin d × Fin d,
      (sm.eps (Sum.inl (some k)) * sm.eps (Sum.inr none) *
        (star (sm.F_ij (Sum.inl (some k)) (Sum.inr none)) *
          sm.G_ij (Sum.inl (some k)) (Sum.inr none)).re +
       sm.eps (Sum.inr none) * sm.eps (Sum.inl (some k)) *
        (star (sm.F_ij (Sum.inr none) (Sum.inl (some k))) *
          sm.G_ij (Sum.inr none) (Sum.inl (some k))).re)) +
    (∑ k : Fin d × Fin d,
      (sm.eps (Sum.inr (some k)) * sm.eps (Sum.inl none) *
        (star (sm.F_ij (Sum.inr (some k)) (Sum.inl none)) *
          sm.G_ij (Sum.inr (some k)) (Sum.inl none)).re +
       sm.eps (Sum.inl none) * sm.eps (Sum.inr (some k)) *
        (star (sm.F_ij (Sum.inl none) (Sum.inr (some k))) *
          sm.G_ij (Sum.inl none) (Sum.inr (some k))).re)) ≤
      sm.ld.s * (M_val sm.ld.s - 1 + sm.ld.s / 2) := by
  have hpol_neg : ∀ F G : ℂ, -(star F * G).re ≤ ‖F - G‖ ^ 2 / 4 := by
    intro F G
    have h1 : ‖(F + G) / 2‖ ^ 2 = ((F + G) / 2).re ^ 2 + ((F + G) / 2).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h2 : ‖F - G‖ ^ 2 = (F - G).re ^ 2 + (F - G).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hpol : (star F * G).re = ‖(F + G) / 2‖ ^ 2 - ‖F - G‖ ^ 2 / 4 := by
      rw [h1, h2]
      simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    linarith [sq_nonneg ‖(F + G) / 2‖]
  have hcomm_adj : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      nNorm2 (sm.U * Mᴴ - Mᴴ * sm.U) = nNorm2 (sm.U * M - M * sm.U) := by
    intro M
    have h1 : (sm.U * Mᴴ - Mᴴ * sm.U)ᴴ = M * sm.Uᴴ - sm.Uᴴ * M := by
      simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
    have h2 : sm.U * (M * sm.Uᴴ - sm.Uᴴ * M) * sm.U = sm.U * M - M * sm.U := by
      calc sm.U * (M * sm.Uᴴ - sm.Uᴴ * M) * sm.U
          = sm.U * M * (sm.Uᴴ * sm.U) - (sm.U * sm.Uᴴ) * M * sm.U := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = sm.U * M - M * sm.U := by
              rw [unitary_conjTranspose_mul_self sm.hU, unitary_mul_conjTranspose_self sm.hU,
                Matrix.mul_one, Matrix.one_mul]
    rw [← nNorm2_conjTranspose, h1, ← nNorm2_unitary_mul sm.hU, ← nNorm2_mul_unitary _ sm.hU, h2]
  have hpair_opp : ∀ i j : SMIdx d,
      -(star (sm.F_ij i j) * sm.G_ij i j).re + -(star (sm.F_ij j i) * sm.G_ij j i).re ≤
        sm.pwt i * nNorm2 (sm.U * sm.Amat j - sm.Amat j * sm.U) ^ 2 / 2 := by
    intro i j
    have h1 : ‖sm.F_ij i j - sm.G_ij i j‖ ^ 2 ≤
        sm.pwt i * nNorm2 (sm.U * sm.Amat j - sm.Amat j * sm.U) ^ 2 := by
      have heq : sm.F_ij i j - sm.G_ij i j =
          ntrace₁ ((sm.Amat i)ᴴ * (sm.U * sm.Amat j - sm.Amat j * sm.U)) := by
        simp only [F_ij, G_ij, Matrix.mul_sub, ntrace₁_sub, Matrix.mul_assoc]
      rw [heq]
      have hcs := norm_ntrace₁_conjTranspose_mul_le (sm.Amat i) (sm.U * sm.Amat j - sm.Amat j * sm.U)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
      rwa [mul_pow, sm.hnNorm2_Amat] at hsq
    have h2 : ‖sm.F_ij j i - sm.G_ij j i‖ ^ 2 ≤
        sm.pwt i * nNorm2 (sm.U * sm.Amat j - sm.Amat j * sm.U) ^ 2 := by
      have heq : sm.F_ij j i - sm.G_ij j i =
          -ntrace₁ ((sm.U * (sm.Amat j)ᴴ - (sm.Amat j)ᴴ * sm.U) * sm.Amat i) := by
        simp only [F_ij, G_ij, Matrix.sub_mul, ntrace₁_sub, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (sm.Amat j)ᴴ (sm.Amat i) sm.U,
          ntrace₁_mul_comm ((sm.Amat j)ᴴ * sm.Amat i) sm.U]
        ring
      rw [heq, norm_neg]
      have hcs := norm_ntrace₁_mul_le_nNorm2 (sm.U * (sm.Amat j)ᴴ - (sm.Amat j)ᴴ * sm.U) (sm.Amat i)
      rw [hcomm_adj] at hcs
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
      rw [mul_pow, sm.hnNorm2_Amat, mul_comm] at hsq
      exact hsq
    linarith [hpol_neg (sm.F_ij i j) (sm.G_ij i j), hpol_neg (sm.F_ij j i) (sm.G_ij j i)]
  have hcomm_A : nNorm2 (sm.U * sm.Amat (Sum.inl none) - sm.Amat (Sum.inl none) * sm.U) ^ 2 ≤
      2 * (M_val sm.ld.s - sm.ld.p) := by
    rw [sm.hAmat_inl_none]
    have h := sm.commutator_nNorm2_sq_le sm.hA_psd sm.hA_le_sqrtM
    rwa [sm.hA_nNorm2_sq] at h
  have hcomm_B : nNorm2 (sm.U * sm.Amat (Sum.inr none) - sm.Amat (Sum.inr none) * sm.U) ^ 2 ≤
      2 * (M_val sm.ld.s - sm.ld.q) := by
    rw [sm.hAmat_inr_none]
    have h1 : sm.U * (sm.U * sm.B) - sm.U * sm.B * sm.U = sm.U * (sm.U * sm.B - sm.B * sm.U) := by
      simp [Matrix.mul_sub, Matrix.mul_assoc]
    rw [h1, nNorm2_unitary_mul sm.hU]
    have h := sm.commutator_nNorm2_sq_le sm.hB_psd sm.hB_le_sqrtM
    rwa [sm.hB_nNorm2_sq] at h
  have hsum1 : ∑ k : Fin d × Fin d,
      (sm.eps (Sum.inl (some k)) * sm.eps (Sum.inr none) *
        (star (sm.F_ij (Sum.inl (some k)) (Sum.inr none)) *
          sm.G_ij (Sum.inl (some k)) (Sum.inr none)).re +
       sm.eps (Sum.inr none) * sm.eps (Sum.inl (some k)) *
        (star (sm.F_ij (Sum.inr none) (Sum.inl (some k))) *
          sm.G_ij (Sum.inr none) (Sum.inl (some k))).re) ≤
      sm.ld.e * (M_val sm.ld.s - sm.ld.q) := by
    calc _ ≤ ∑ k : Fin d × Fin d, sm.pwt (Sum.inl (some k)) * (M_val sm.ld.s - sm.ld.q) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hp := hpair_opp (Sum.inl (some k)) (Sum.inr none)
          have hpwt_nn : 0 ≤ sm.pwt (Sum.inl (some k)) := sq_nonneg _
          have hmul : sm.pwt (Sum.inl (some k)) *
              nNorm2 (sm.U * sm.Amat (Sum.inr none) - sm.Amat (Sum.inr none) * sm.U) ^ 2 ≤
              sm.pwt (Sum.inl (some k)) * (2 * (M_val sm.ld.s - sm.ld.q)) :=
            mul_le_mul_of_nonneg_left hcomm_B hpwt_nn
          simp only [eps, smEps]
          linarith
      _ = sm.ld.e * (M_val sm.ld.s - sm.ld.q) := by
          rw [← Finset.sum_mul, sm.hsum_pwt_pos_res]
  have hsum2 : ∑ k : Fin d × Fin d,
      (sm.eps (Sum.inr (some k)) * sm.eps (Sum.inl none) *
        (star (sm.F_ij (Sum.inr (some k)) (Sum.inl none)) *
          sm.G_ij (Sum.inr (some k)) (Sum.inl none)).re +
       sm.eps (Sum.inl none) * sm.eps (Sum.inr (some k)) *
        (star (sm.F_ij (Sum.inl none) (Sum.inr (some k))) *
          sm.G_ij (Sum.inl none) (Sum.inr (some k))).re) ≤
      sm.ld.f * (M_val sm.ld.s - sm.ld.p) := by
    calc _ ≤ ∑ k : Fin d × Fin d, sm.pwt (Sum.inr (some k)) * (M_val sm.ld.s - sm.ld.p) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hp := hpair_opp (Sum.inr (some k)) (Sum.inl none)
          have hpwt_nn : 0 ≤ sm.pwt (Sum.inr (some k)) := sq_nonneg _
          have hmul : sm.pwt (Sum.inr (some k)) *
              nNorm2 (sm.U * sm.Amat (Sum.inl none) - sm.Amat (Sum.inl none) * sm.U) ^ 2 ≤
              sm.pwt (Sum.inr (some k)) * (2 * (M_val sm.ld.s - sm.ld.p)) :=
            mul_le_mul_of_nonneg_left hcomm_A hpwt_nn
          simp only [eps, smEps]
          linarith
      _ = sm.ld.f * (M_val sm.ld.s - sm.ld.p) := by
          rw [← Finset.sum_mul, sm.hsum_pwt_neg_res]
  have halg : sm.ld.e * (M_val sm.ld.s - sm.ld.q) + sm.ld.f * (M_val sm.ld.s - sm.ld.p) ≤
      sm.ld.s * (M_val sm.ld.s - 1 + sm.ld.s / 2) := by
    rw [sm.ld.hp_eq, sm.ld.hq_eq]
    simp only [LeadingData.s]
    nlinarith [sq_nonneg (sm.ld.e - sm.ld.f)]
  linarith

/-- Orthogonal-projection Cauchy-Schwarz lemma in Hilbert-Schmidt space. -/
lemma orth_proj_inner_sq_le {X Y Z : Matrix (Fin d) (Fin d) ℂ}
    (hXZ : ntrace₁ (Xᴴ * Z) = 0) (hZ_pos : 0 < nNorm2 Z ^ 2) :
    ‖ntrace₁ (Xᴴ * Y)‖ ^ 2 ≤
      nNorm2 X ^ 2 * (nNorm2 Y ^ 2 - ‖ntrace₁ (Zᴴ * Y)‖ ^ 2 / nNorm2 Z ^ 2) := by
  let α : ℂ := ntrace₁ (Zᴴ * Y) / ((nNorm2 Z ^ 2 : ℝ) : ℂ)
  let Y' : Matrix (Fin d) (Fin d) ℂ := Y - α • Z
  have hinner : ntrace₁ (Xᴴ * Y) = ntrace₁ (Xᴴ * Y') := by
    simp only [Y', Matrix.mul_sub, Matrix.mul_smul, ntrace₁_sub, ntrace₁_smul, hXZ, mul_zero,
      sub_zero]
  have hY'_sq : nNorm2 Y' ^ 2 = nNorm2 Y ^ 2 - ‖ntrace₁ (Zᴴ * Y)‖ ^ 2 / nNorm2 Z ^ 2 := by
    rw [nNorm2_sq_eq]
    have hexp : Y'ᴴ * Y' = Yᴴ * Y - α • (Yᴴ * Z) - star α • (Zᴴ * Y) + (star α * α) • (Zᴴ * Z) := by
      ext i j
      simp only [Y', Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp, ntrace₁_add, ntrace₁_sub, ntrace₁_sub, ntrace₁_smul, ntrace₁_smul, ntrace₁_smul]
    have hYZ : ntrace₁ (Yᴴ * Z) = star (ntrace₁ (Zᴴ * Y)) := by
      rw [← ntrace₁_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hZZ : ntrace₁ (Zᴴ * Z) = ((nNorm2 Z ^ 2 : ℝ) : ℂ) := by
      have hreal : (ntrace₁ (Zᴴ * Z)).im = 0 := by
        have h : star (ntrace₁ (Zᴴ * Z)) = ntrace₁ (Zᴴ * Z) := by
          rw [← ntrace₁_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        have him := congrArg Complex.im h
        simp only [Complex.star_def, Complex.conj_im] at him; linarith
      apply Complex.ext
      · rw [Complex.ofReal_re, nNorm2_sq_eq]
      · rw [Complex.ofReal_im, hreal]
    rw [hYZ, hZZ]
    have hZ_ne : ((nNorm2 Z ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hZ_pos.ne'
    have hZ_ne1 : (nNorm2 Z : ℂ) ≠ 0 := by
      intro h0
      have h0r : nNorm2 Z = 0 := by exact_mod_cast h0
      rw [h0r, zero_pow two_ne_zero] at hZ_pos
      exact lt_irrefl 0 hZ_pos
    have h1 : α * star (ntrace₁ (Zᴴ * Y)) =
        (((‖ntrace₁ (Zᴴ * Y)‖ ^ 2 / nNorm2 Z ^ 2 : ℝ) : ℂ)) := by
      simp only [α, div_mul_eq_mul_div, Complex.star_def, Complex.mul_conj']
      push_cast; rfl
    have h2 : star α * ntrace₁ (Zᴴ * Y) =
        (((‖ntrace₁ (Zᴴ * Y)‖ ^ 2 / nNorm2 Z ^ 2 : ℝ) : ℂ)) := by
      have hst : star α = star (ntrace₁ (Zᴴ * Y)) / ((nNorm2 Z ^ 2 : ℝ) : ℂ) := by
        simp only [α, star_div₀, Complex.star_def, Complex.conj_ofReal]
      rw [hst, div_mul_eq_mul_div, mul_comm, Complex.star_def, Complex.mul_conj']
      push_cast; rfl
    have h3 : star α * α * ((nNorm2 Z ^ 2 : ℝ) : ℂ) =
        (((‖ntrace₁ (Zᴴ * Y)‖ ^ 2 / nNorm2 Z ^ 2 : ℝ) : ℂ)) := by
      have hst : star α = star (ntrace₁ (Zᴴ * Y)) / ((nNorm2 Z ^ 2 : ℝ) : ℂ) := by
        simp only [α, star_div₀, Complex.star_def, Complex.conj_ofReal]
      rw [hst]
      simp only [α]
      have h4 : star (ntrace₁ (Zᴴ * Y)) * ntrace₁ (Zᴴ * Y) = ((‖ntrace₁ (Zᴴ * Y)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      push_cast
      field_simp [hZ_ne, hZ_ne1]
      rw [h4]; push_cast; ring
    rw [h1, h2, h3, Complex.add_re, Complex.sub_re, Complex.sub_re,
      Complex.ofReal_re, ← nNorm2_sq_eq]
    ring
  rw [hinner, ← hY'_sq]
  have hcs := norm_ntrace₁_conjTranspose_mul_le X Y'
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
  rwa [mul_pow] at hsq

lemma group5_N1_bound :
    (∑ k : Fin d × Fin d,
      (sm.eps (Sum.inl (some k)) * sm.eps (Sum.inl none) *
        (star (sm.F_ij (Sum.inl (some k)) (Sum.inl none)) *
          sm.G_ij (Sum.inl (some k)) (Sum.inl none)).re +
       sm.eps (Sum.inl none) * sm.eps (Sum.inl (some k)) *
        (star (sm.F_ij (Sum.inl none) (Sum.inl (some k))) *
          sm.G_ij (Sum.inl none) (Sum.inl (some k))).re)) +
    (∑ k : Fin d × Fin d,
      (sm.eps (Sum.inr (some k)) * sm.eps (Sum.inr none) *
        (star (sm.F_ij (Sum.inr (some k)) (Sum.inr none)) *
          sm.G_ij (Sum.inr (some k)) (Sum.inr none)).re +
       sm.eps (Sum.inr none) * sm.eps (Sum.inr (some k)) *
        (star (sm.F_ij (Sum.inr none) (Sum.inr (some k))) *
          sm.G_ij (Sum.inr none) (Sum.inr (some k))).re)) ≤
      N1_val sm.ld.s := by
  have ⟨hFi, hFr, hGi, hGr⟩ := sm.group2_F_G_bounds
  have hu := u0_val_pos sm.hs_le_one_fifth
  have hv := v0_val_pos sm.ld.hs_nn sm.hs_le_one_fifth
  have hp_pos := sm.hp_pos
  have hq_pos := sm.hq_pos
  have hF_norm : u0_val sm.ld.s ≤ ‖sm.F_ij (Sum.inr none) (Sum.inl none)‖ :=
    hFr.trans (Complex.re_le_norm _)
  have hG_norm : v0_val sm.ld.s ≤ ‖sm.G_ij (Sum.inr none) (Sum.inl none)‖ :=
    hGr.trans (Complex.re_le_norm _)
  have hF_sq : u0_val sm.ld.s ^ 2 ≤ ‖sm.F_ij (Sum.inr none) (Sum.inl none)‖ ^ 2 :=
    sq_le_sq' (by linarith) hF_norm
  have hG_sq : v0_val sm.ld.s ^ 2 ≤ ‖sm.G_ij (Sum.inr none) (Sum.inl none)‖ ^ 2 :=
    sq_le_sq' (by linarith) hG_norm
  have h_amgm : ∀ F G : ℂ, (star F * G).re ≤ (‖F‖ ^ 2 + ‖G‖ ^ 2) / 2 := by
    intro F G
    have h1 : (star F * G).re ≤ ‖star F * G‖ := Complex.re_le_norm _
    rw [norm_mul, norm_star] at h1
    nlinarith [sq_nonneg (‖F‖ - ‖G‖)]
  -- Positive residual terms
  have hpos_sum : ∑ k : Fin d × Fin d,
      ((star (sm.F_ij (Sum.inl (some k)) (Sum.inl none)) *
          sm.G_ij (Sum.inl (some k)) (Sum.inl none)).re +
       (star (sm.F_ij (Sum.inl none) (Sum.inl (some k))) *
          sm.G_ij (Sum.inl none) (Sum.inl (some k))).re) ≤
      sm.ld.e * (2 * sm.ld.p - (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / 2) := by
    calc _ ≤ ∑ k : Fin d × Fin d, sm.pwt (Sum.inl (some k)) *
          (2 * sm.ld.p - (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / 2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have horth : ntrace₁ ((sm.Amat (Sum.inl (some k)))ᴴ * sm.Amat (Sum.inr none)) = 0 := by
            rw [sm.hAmat_inner]; simp
          have hZ_sq : nNorm2 (sm.Amat (Sum.inr none)) ^ 2 = sm.ld.q := by
            rw [sm.hnNorm2_Amat, sm.hpwt_inr_none]
          have hZ_pos : 0 < nNorm2 (sm.Amat (Sum.inr none)) ^ 2 := by linarith
          have h1 := orth_proj_inner_sq_le (Y := sm.U * sm.Amat (Sum.inl none)) horth hZ_pos
          have h2 := orth_proj_inner_sq_le (Y := sm.Amat (Sum.inl none) * sm.U) horth hZ_pos
          rw [sm.hnNorm2_Amat, hZ_sq, nNorm2_unitary_mul sm.hU, sm.hnNorm2_Amat,
            sm.hpwt_inl_none] at h1
          rw [sm.hnNorm2_Amat, hZ_sq, nNorm2_mul_unitary _ sm.hU, sm.hnNorm2_Amat,
            sm.hpwt_inl_none] at h2
          have h1' : ‖sm.F_ij (Sum.inl (some k)) (Sum.inl none)‖ ^ 2 ≤
              sm.pwt (Sum.inl (some k)) * (sm.ld.p - u0_val sm.ld.s ^ 2 / sm.ld.q) := by
            have hF1 : sm.F_ij (Sum.inl (some k)) (Sum.inl none) =
                ntrace₁ ((sm.Amat (Sum.inl (some k)))ᴴ * (sm.U * sm.Amat (Sum.inl none))) := by
              simp only [F_ij, Matrix.mul_assoc]
            have hF2 : sm.F_ij (Sum.inr none) (Sum.inl none) =
                ntrace₁ ((sm.Amat (Sum.inr none))ᴴ * (sm.U * sm.Amat (Sum.inl none))) := by
              simp only [F_ij, Matrix.mul_assoc]
            rw [← hF1, ← hF2] at h1
            refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
            have := div_le_div_of_nonneg_right hF_sq hq_pos.le
            linarith
          have h2' : ‖sm.G_ij (Sum.inl (some k)) (Sum.inl none)‖ ^ 2 ≤
              sm.pwt (Sum.inl (some k)) * (sm.ld.p - v0_val sm.ld.s ^ 2 / sm.ld.q) := by
            have hG1 : sm.G_ij (Sum.inl (some k)) (Sum.inl none) =
                ntrace₁ ((sm.Amat (Sum.inl (some k)))ᴴ * (sm.Amat (Sum.inl none) * sm.U)) := by
              simp only [G_ij, Matrix.mul_assoc]
            have hG2 : sm.G_ij (Sum.inr none) (Sum.inl none) =
                ntrace₁ ((sm.Amat (Sum.inr none))ᴴ * (sm.Amat (Sum.inl none) * sm.U)) := by
              simp only [G_ij, Matrix.mul_assoc]
            rw [← hG1, ← hG2] at h2
            refine h2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
            have := div_le_div_of_nonneg_right hG_sq hq_pos.le
            linarith
          have hq_le1 : (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / 2 ≤
              (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / (2 * sm.ld.q) := by
            have hnn : 0 ≤ u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2 := by positivity
            have hq2 : 2 * sm.ld.q ≤ 2 := by linarith [sm.ld.hq_le1]
            exact div_le_div_of_nonneg_left hnn (by linarith) hq2
          have hord1 : (star (sm.F_ij (Sum.inl (some k)) (Sum.inl none)) *
              sm.G_ij (Sum.inl (some k)) (Sum.inl none)).re ≤
              sm.pwt (Sum.inl (some k)) *
                (sm.ld.p - (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / 2) := by
            have ham := h_amgm (sm.F_ij (Sum.inl (some k)) (Sum.inl none))
              (sm.G_ij (Sum.inl (some k)) (Sum.inl none))
            have hmid : (sm.pwt (Sum.inl (some k)) * (sm.ld.p - u0_val sm.ld.s ^ 2 / sm.ld.q) +
                sm.pwt (Sum.inl (some k)) * (sm.ld.p - v0_val sm.ld.s ^ 2 / sm.ld.q)) / 2 =
                sm.pwt (Sum.inl (some k)) *
                  (sm.ld.p - (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / (2 * sm.ld.q)) := by
              field_simp [hq_pos.ne']; ring
            have hstep : sm.pwt (Sum.inl (some k)) *
                (sm.ld.p - (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / (2 * sm.ld.q)) ≤
                sm.pwt (Sum.inl (some k)) *
                  (sm.ld.p - (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
            linarith
          have hord2 : (star (sm.F_ij (Sum.inl none) (Sum.inl (some k))) *
              sm.G_ij (Sum.inl none) (Sum.inl (some k))).re ≤
              sm.pwt (Sum.inl (some k)) * sm.ld.p := by
            have hF : ‖sm.F_ij (Sum.inl none) (Sum.inl (some k))‖ ≤
                nNorm2 (sm.Amat (Sum.inl none)) * nNorm2 (sm.Amat (Sum.inl (some k))) := by
              rw [F_ij, Matrix.mul_assoc]
              have h := norm_ntrace₁_conjTranspose_mul_le (sm.Amat (Sum.inl none))
                (sm.U * sm.Amat (Sum.inl (some k)))
              rwa [nNorm2_unitary_mul sm.hU] at h
            have hG : ‖sm.G_ij (Sum.inl none) (Sum.inl (some k))‖ ≤
                nNorm2 (sm.Amat (Sum.inl none)) * nNorm2 (sm.Amat (Sum.inl (some k))) := by
              rw [G_ij, Matrix.mul_assoc]
              have h := norm_ntrace₁_conjTranspose_mul_le (sm.Amat (Sum.inl none))
                (sm.Amat (Sum.inl (some k)) * sm.U)
              rwa [nNorm2_mul_unitary _ sm.hU] at h
            have hre := Complex.re_le_norm (star (sm.F_ij (Sum.inl none) (Sum.inl (some k))) *
              sm.G_ij (Sum.inl none) (Sum.inl (some k)))
            rw [norm_mul, norm_star] at hre
            calc (star (sm.F_ij (Sum.inl none) (Sum.inl (some k))) *
                  sm.G_ij (Sum.inl none) (Sum.inl (some k))).re
                ≤ (nNorm2 (sm.Amat (Sum.inl none)) * nNorm2 (sm.Amat (Sum.inl (some k)))) *
                  (nNorm2 (sm.Amat (Sum.inl none)) * nNorm2 (sm.Amat (Sum.inl (some k)))) :=
                    hre.trans (mul_le_mul hF hG (norm_nonneg _)
                      (mul_nonneg (nNorm2_nonneg _) (nNorm2_nonneg _)))
              _ = sm.pwt (Sum.inl (some k)) * sm.ld.p := by
                    have h1 := sm.hnNorm2_Amat (Sum.inl none)
                    have h2 := sm.hnNorm2_Amat (Sum.inl (some k))
                    rw [sm.hpwt_inl_none] at h1
                    calc (nNorm2 (sm.Amat (Sum.inl none)) * nNorm2 (sm.Amat (Sum.inl (some k)))) *
                          (nNorm2 (sm.Amat (Sum.inl none)) * nNorm2 (sm.Amat (Sum.inl (some k))))
                        = nNorm2 (sm.Amat (Sum.inl (some k))) ^ 2 * nNorm2 (sm.Amat (Sum.inl none)) ^ 2 := by ring
                      _ = sm.pwt (Sum.inl (some k)) * sm.ld.p := by rw [h1, h2]
          linarith
      _ = sm.ld.e * (2 * sm.ld.p - (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / 2) := by
          rw [← Finset.sum_mul, sm.hsum_pwt_pos_res]
  -- Negative residual terms (symmetric, projecting away A_+ = A)
  have hneg_sum : ∑ k : Fin d × Fin d,
      ((star (sm.F_ij (Sum.inr (some k)) (Sum.inr none)) *
          sm.G_ij (Sum.inr (some k)) (Sum.inr none)).re +
       (star (sm.F_ij (Sum.inr none) (Sum.inr (some k))) *
          sm.G_ij (Sum.inr none) (Sum.inr (some k))).re) ≤
      sm.ld.f * (2 * sm.ld.q - (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / 2) := by
    calc _ ≤ ∑ k : Fin d × Fin d, sm.pwt (Sum.inr (some k)) *
          (2 * sm.ld.q - (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / 2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have horth : ntrace₁ ((sm.Amat (Sum.inr (some k)))ᴴ * sm.Amat (Sum.inl none)) = 0 := by
            rw [sm.hAmat_inner]; simp
          have hZ_sq : nNorm2 (sm.Amat (Sum.inl none)) ^ 2 = sm.ld.p := by
            rw [sm.hnNorm2_Amat, sm.hpwt_inl_none]
          have hZ_pos : 0 < nNorm2 (sm.Amat (Sum.inl none)) ^ 2 := by linarith
          -- F_{-,k} = conj τ(A_kᴴ (Uᴴ A_-)) and G_{-,k} = conj τ(A_kᴴ (A_- Uᴴ))
          have hF_conj : ‖sm.F_ij (Sum.inr none) (Sum.inr (some k))‖ =
              ‖ntrace₁ ((sm.Amat (Sum.inr (some k)))ᴴ * (sm.Uᴴ * sm.Amat (Sum.inr none)))‖ := by
            have heq : star (sm.F_ij (Sum.inr none) (Sum.inr (some k))) =
                ntrace₁ ((sm.Amat (Sum.inr (some k)))ᴴ * (sm.Uᴴ * sm.Amat (Sum.inr none))) := by
              rw [F_ij, ← ntrace₁_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
                Matrix.conjTranspose_conjTranspose]
            rw [← norm_star, heq]
          have hG_conj : ‖sm.G_ij (Sum.inr none) (Sum.inr (some k))‖ =
              ‖ntrace₁ ((sm.Amat (Sum.inr (some k)))ᴴ * (sm.Amat (Sum.inr none) * sm.Uᴴ))‖ := by
            have heq : star (sm.G_ij (Sum.inr none) (Sum.inr (some k))) =
                ntrace₁ ((sm.Amat (Sum.inr (some k)))ᴴ * (sm.Amat (Sum.inr none) * sm.Uᴴ)) := by
              rw [G_ij, ← ntrace₁_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
                Matrix.conjTranspose_conjTranspose, ntrace₁_mul_comm sm.Uᴴ, Matrix.mul_assoc]
            rw [← norm_star, heq]
          have h1 := orth_proj_inner_sq_le (Y := sm.Uᴴ * sm.Amat (Sum.inr none)) horth hZ_pos
          have h2 := orth_proj_inner_sq_le (Y := sm.Amat (Sum.inr none) * sm.Uᴴ) horth hZ_pos
          rw [sm.hnNorm2_Amat, hZ_sq, nNorm2_unitary_mul (unitary_conjTranspose_mem sm.hU),
            sm.hnNorm2_Amat, sm.hpwt_inr_none] at h1
          rw [sm.hnNorm2_Amat, hZ_sq, nNorm2_mul_unitary _ (unitary_conjTranspose_mem sm.hU),
            sm.hnNorm2_Amat, sm.hpwt_inr_none] at h2
          have hZ_F : ‖ntrace₁ ((sm.Amat (Sum.inl none))ᴴ * (sm.Uᴴ * sm.Amat (Sum.inr none)))‖ =
              ‖sm.F_ij (Sum.inr none) (Sum.inl none)‖ := by
            have heq : star (sm.F_ij (Sum.inr none) (Sum.inl none)) =
                ntrace₁ ((sm.Amat (Sum.inl none))ᴴ * (sm.Uᴴ * sm.Amat (Sum.inr none))) := by
              rw [F_ij, ← ntrace₁_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
                Matrix.conjTranspose_conjTranspose]
            rw [← heq, norm_star]
          have hZ_G : ‖ntrace₁ ((sm.Amat (Sum.inl none))ᴴ * (sm.Amat (Sum.inr none) * sm.Uᴴ))‖ =
              ‖sm.G_ij (Sum.inr none) (Sum.inl none)‖ := by
            have heq : star (sm.G_ij (Sum.inr none) (Sum.inl none)) =
                ntrace₁ ((sm.Amat (Sum.inl none))ᴴ * (sm.Amat (Sum.inr none) * sm.Uᴴ)) := by
              rw [G_ij, ← ntrace₁_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
                Matrix.conjTranspose_conjTranspose, ntrace₁_mul_comm sm.Uᴴ, Matrix.mul_assoc]
            rw [← heq, norm_star]
          rw [← hF_conj, hZ_F] at h1
          rw [← hG_conj, hZ_G] at h2
          have h1' : ‖sm.F_ij (Sum.inr none) (Sum.inr (some k))‖ ^ 2 ≤
              sm.pwt (Sum.inr (some k)) * (sm.ld.q - u0_val sm.ld.s ^ 2 / sm.ld.p) := by
            refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
            have := div_le_div_of_nonneg_right hF_sq hp_pos.le
            linarith
          have h2' : ‖sm.G_ij (Sum.inr none) (Sum.inr (some k))‖ ^ 2 ≤
              sm.pwt (Sum.inr (some k)) * (sm.ld.q - v0_val sm.ld.s ^ 2 / sm.ld.p) := by
            refine h2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
            have := div_le_div_of_nonneg_right hG_sq hp_pos.le
            linarith
          have hp_le1 : (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / 2 ≤
              (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / (2 * sm.ld.p) := by
            have hnn : 0 ≤ u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2 := by positivity
            have hp2 : 2 * sm.ld.p ≤ 2 := by linarith [sm.ld.hp_le1]
            exact div_le_div_of_nonneg_left hnn (by linarith) hp2
          have hord2 : (star (sm.F_ij (Sum.inr none) (Sum.inr (some k))) *
              sm.G_ij (Sum.inr none) (Sum.inr (some k))).re ≤
              sm.pwt (Sum.inr (some k)) *
                (sm.ld.q - (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / 2) := by
            have ham := h_amgm (sm.F_ij (Sum.inr none) (Sum.inr (some k)))
              (sm.G_ij (Sum.inr none) (Sum.inr (some k)))
            have hmid : (sm.pwt (Sum.inr (some k)) * (sm.ld.q - u0_val sm.ld.s ^ 2 / sm.ld.p) +
                sm.pwt (Sum.inr (some k)) * (sm.ld.q - v0_val sm.ld.s ^ 2 / sm.ld.p)) / 2 =
                sm.pwt (Sum.inr (some k)) *
                  (sm.ld.q - (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / (2 * sm.ld.p)) := by
              field_simp [hp_pos.ne']; ring
            have hstep : sm.pwt (Sum.inr (some k)) *
                (sm.ld.q - (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / (2 * sm.ld.p)) ≤
                sm.pwt (Sum.inr (some k)) *
                  (sm.ld.q - (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
            linarith
          have hord1 : (star (sm.F_ij (Sum.inr (some k)) (Sum.inr none)) *
              sm.G_ij (Sum.inr (some k)) (Sum.inr none)).re ≤
              sm.pwt (Sum.inr (some k)) * sm.ld.q := by
            have hF : ‖sm.F_ij (Sum.inr (some k)) (Sum.inr none)‖ ≤
                nNorm2 (sm.Amat (Sum.inr (some k))) * nNorm2 (sm.Amat (Sum.inr none)) := by
              rw [F_ij, Matrix.mul_assoc]
              have h := norm_ntrace₁_conjTranspose_mul_le (sm.Amat (Sum.inr (some k)))
                (sm.U * sm.Amat (Sum.inr none))
              rwa [nNorm2_unitary_mul sm.hU] at h
            have hG : ‖sm.G_ij (Sum.inr (some k)) (Sum.inr none)‖ ≤
                nNorm2 (sm.Amat (Sum.inr (some k))) * nNorm2 (sm.Amat (Sum.inr none)) := by
              rw [G_ij, Matrix.mul_assoc]
              have h := norm_ntrace₁_conjTranspose_mul_le (sm.Amat (Sum.inr (some k)))
                (sm.Amat (Sum.inr none) * sm.U)
              rwa [nNorm2_mul_unitary _ sm.hU] at h
            have hre := Complex.re_le_norm (star (sm.F_ij (Sum.inr (some k)) (Sum.inr none)) *
              sm.G_ij (Sum.inr (some k)) (Sum.inr none))
            rw [norm_mul, norm_star] at hre
            calc (star (sm.F_ij (Sum.inr (some k)) (Sum.inr none)) *
                  sm.G_ij (Sum.inr (some k)) (Sum.inr none)).re
                ≤ (nNorm2 (sm.Amat (Sum.inr (some k))) * nNorm2 (sm.Amat (Sum.inr none))) *
                  (nNorm2 (sm.Amat (Sum.inr (some k))) * nNorm2 (sm.Amat (Sum.inr none))) :=
                    hre.trans (mul_le_mul hF hG (norm_nonneg _)
                      (mul_nonneg (nNorm2_nonneg _) (nNorm2_nonneg _)))
              _ = sm.pwt (Sum.inr (some k)) * sm.ld.q := by
                    have h1 := sm.hnNorm2_Amat (Sum.inr none)
                    have h2 := sm.hnNorm2_Amat (Sum.inr (some k))
                    rw [sm.hpwt_inr_none] at h1
                    calc (nNorm2 (sm.Amat (Sum.inr (some k))) * nNorm2 (sm.Amat (Sum.inr none))) *
                          (nNorm2 (sm.Amat (Sum.inr (some k))) * nNorm2 (sm.Amat (Sum.inr none)))
                        = nNorm2 (sm.Amat (Sum.inr (some k))) ^ 2 * nNorm2 (sm.Amat (Sum.inr none)) ^ 2 := by ring
                      _ = sm.pwt (Sum.inr (some k)) * sm.ld.q := by rw [h1, h2]
          linarith
      _ = sm.ld.f * (2 * sm.ld.q - (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / 2) := by
          rw [← Finset.sum_mul, sm.hsum_pwt_neg_res]
  have halg : sm.ld.e * (2 * sm.ld.p - (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / 2) +
      sm.ld.f * (2 * sm.ld.q - (u0_val sm.ld.s ^ 2 + v0_val sm.ld.s ^ 2) / 2) ≤
      N1_val sm.ld.s := by
    rw [sm.ld.hp_eq, sm.ld.hq_eq]
    simp only [N1_val, LeadingData.s]
    nlinarith [sq_nonneg (sm.ld.e - sm.ld.f)]
  simp only [eps, smEps, mul_one, neg_mul, neg_neg, one_mul]
  linarith

/-- Operator-monotonicity bound `∑_k |A_k|₁² ≤ τ(√(∑_k A_kᴴ A_k))²` from Eq. (7.5). -/
lemma sum_nNorm1_sq_le_ntrace_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Matrix (Fin d) (Fin d) ℂ) :
    ∑ k : ι, nNorm1 (M k) ^ 2 ≤ (ntrace₁ (sqrtMat (∑ k : ι, (M k)ᴴ * M k))).re ^ 2 := by
  let S : ℝ := ∑ k : ι, nNorm1 (M k) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ => sq_nonneg _
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · change S ≤ _; rw [← hS0]; exact sq_nonneg _
  · let b : ι → ℝ := fun k => nNorm1 (M k) / Real.sqrt S
    have hb_nn : ∀ k, 0 ≤ b k := fun k => div_nonneg (nNorm1_nonneg _) (Real.sqrt_nonneg _)
    have hb_sq : ∑ k : ι, b k ^ 2 = 1 := by
      simp only [b, div_pow, Real.sq_sqrt hS_nn, ← Finset.sum_div]
      exact div_self hS_pos.ne'
    let H : Matrix (Fin d) (Fin d) ℂ := ∑ k : ι, (b k : ℂ) • absMat (M k)
    have hH_psd : H.PosSemidef :=
      posSemidef_sum Finset.univ _ fun k _ =>
        (absMat_posSemidef (M k)).smul (by exact_mod_cast hb_nn k)
    let E : Matrix (Fin d) (Fin d) ℂ := ∑ k : ι, (M k)ᴴ * M k
    have hE_psd : E.PosSemidef :=
      posSemidef_sum Finset.univ _ fun k _ => Matrix.posSemidef_conjTranspose_mul_self (M k)
    have hH2_le : H * H ≤ E := by
      rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hE_psd.isHermitian.sub (by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hH_psd.isHermitian.eq]), ?_⟩
      intro x
      have hquad_H : (star x ⬝ᵥ (H * H) *ᵥ x).re = vecNorm (H *ᵥ x) ^ 2 := by
        have h1 : star x ⬝ᵥ (H * H) *ᵥ x = star (H *ᵥ x) ⬝ᵥ (H *ᵥ x) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          have : star x ᵥ* H = star (H *ᵥ x) := by
            ext i
            simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum,
              star_mul']
            refine Finset.sum_congr rfl fun j _ => ?_
            have hhi := congrFun (congrFun hH_psd.isHermitian.eq i) j
            simp only [Matrix.conjTranspose_apply] at hhi
            rw [← hhi, star_star]; ring
          rw [this]
        rw [h1, star_dotProduct_self_re]
      have hquad_E : (star x ⬝ᵥ E *ᵥ x).re = ∑ k : ι, vecNorm (absMat (M k) *ᵥ x) ^ 2 := by
        simp only [E, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : (M k)ᴴ * M k = absMat (M k) * absMat (M k) := by
          rw [absMat, sqrtMat_mul_self (Matrix.posSemidef_conjTranspose_mul_self (M k))]
        rw [h1]
        have h2 : star x ⬝ᵥ (absMat (M k) * absMat (M k)) *ᵥ x =
            star (absMat (M k) *ᵥ x) ⬝ᵥ (absMat (M k) *ᵥ x) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          have : star x ᵥ* absMat (M k) = star (absMat (M k) *ᵥ x) := by
            ext i
            simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum,
              star_mul']
            refine Finset.sum_congr rfl fun j _ => ?_
            have hhi := congrFun (congrFun (absMat_posSemidef (M k)).isHermitian.eq i) j
            simp only [Matrix.conjTranspose_apply] at hhi
            rw [← hhi, star_star]; ring
          rw [this]
        rw [h2, star_dotProduct_self_re]
      have hvec_cs : vecNorm (H *ᵥ x) ^ 2 ≤ ∑ k : ι, vecNorm (absMat (M k) *ᵥ x) ^ 2 := by
        have htri : vecNorm (H *ᵥ x) ≤ ∑ k : ι, b k * vecNorm (absMat (M k) *ᵥ x) := by
          simp only [H, Matrix.sum_mulVec, Matrix.smul_mulVec]
          have hsum_le : ∀ (s : Finset ι) (f : ι → (Fin d → ℂ)),
              vecNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, vecNorm (f k) := by
            intro s f
            induction s using Finset.induction_on with
            | empty => simp [vecNorm]
            | @insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha]
                exact (vecNorm_add_le _ _).trans (add_le_add (le_refl _) ih)
          refine (hsum_le Finset.univ _).trans_eq ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [vecNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb_nn k)]
        have hsq1 : vecNorm (H *ᵥ x) ^ 2 ≤ (∑ k : ι, b k * vecNorm (absMat (M k) *ᵥ x)) ^ 2 :=
          pow_le_pow_left₀ (vecNorm_nonneg _) htri 2
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun k => vecNorm (absMat (M k) *ᵥ x))
        rw [hb_sq, one_mul] at hcs
        exact hsq1.trans hcs
      have him : (star x ⬝ᵥ (E - H * H) *ᵥ x).im = 0 := by
        have hh : (E - H * H).IsHermitian :=
          hE_psd.isHermitian.sub (by
            rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hH_psd.isHermitian.eq])
        have hconj : star (star x ⬝ᵥ (E - H * H) *ᵥ x) = star x ⬝ᵥ (E - H * H) *ᵥ x := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hij := congrFun (congrFun hh.eq i) j
          simp only [Matrix.conjTranspose_apply] at hij
          rw [hij]; ring
        have him' := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at him'
        linarith
      rw [Complex.le_def]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Complex.zero_re]
        linarith
      · simp only [Complex.zero_im, him]
    have hH2_psd : (H * H).PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self H
      rwa [hH_psd.isHermitian.eq] at h
    have hmono := sqrtMat_mono hH2_psd hE_psd hH2_le
    rw [sqrtMat_unique hH_psd rfl] at hmono
    have htr := ntrace₁_le_of_le hmono
    have htr_H : (ntrace₁ H).re = Real.sqrt S := by
      have hsum : (ntrace₁ H).re = ∑ k : ι, b k * nNorm1 (M k) := by
        simp only [H, ntrace₁, Matrix.trace_sum, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.trace_smul, smul_eq_mul, nNorm1, traceNorm]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      rw [hsum]
      simp only [b, div_mul_eq_mul_div, ← sq, ← Finset.sum_div]
      change S / Real.sqrt S = Real.sqrt S
      rw [div_eq_iff (Real.sqrt_pos.mpr hS_pos).ne', Real.mul_self_sqrt hS_nn]
    rw [htr_H] at htr
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg S) htr 2
    rwa [Real.sq_sqrt hS_nn] at hsq

/-- Splitting estimate `τ(√(√ρ K √ρ)) ≤ √(t τ(K)) + √(t - τ(ρ K²))` from Eq. (7.5). -/
lemma sqrt_sandwich_ntrace_le {K : Matrix (Fin d) (Fin d) ℂ} {t : ℝ}
    (hK_psd : K.PosSemidef) (hK_le : K ≤ (1 : Matrix (Fin d) (Fin d) ℂ))
    (ht_eq : (ntrace₁ (sm.rho * K)).re = t) (ht_nn : 0 ≤ t) :
    (ntrace₁ (sqrtMat (sqrtMat sm.rho * K * sqrtMat sm.rho))).re ≤
      Real.sqrt (t * (ntrace₁ K).re) + Real.sqrt (t - (ntrace₁ (sm.rho * (K * K))).re) := by
  have hsK_psd : (sqrtMat K).PosSemidef := sqrtMat_posSemidef hK_psd
  have hsR_psd : (sqrtMat sm.rho).PosSemidef := sqrtMat_posSemidef sm.hrho_psd
  have hlhs_eq : (ntrace₁ (sqrtMat (sqrtMat sm.rho * K * sqrtMat sm.rho))).re =
      nNorm1 (sqrtMat K * sqrtMat sm.rho) := by
    have habs : absMat (sqrtMat K * sqrtMat sm.rho) =
        sqrtMat (sqrtMat sm.rho * K * sqrtMat sm.rho) := by
      simp only [absMat, Matrix.conjTranspose_mul, hsK_psd.isHermitian.eq, hsR_psd.isHermitian.eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc (sqrtMat K) (sqrtMat K), sqrtMat_mul_self hK_psd]
    rw [nNorm1, traceNorm, habs, ← ntrace₁_re_eq]
  rw [hlhs_eq]
  have hsplit : sqrtMat K * sqrtMat sm.rho =
      K * sqrtMat sm.rho + (sqrtMat K - K) * sqrtMat sm.rho := by
    rw [Matrix.sub_mul]; abel
  have htri : nNorm1 (sqrtMat K * sqrtMat sm.rho) ≤
      nNorm1 (K * sqrtMat sm.rho) + nNorm1 ((sqrtMat K - K) * sqrtMat sm.rho) := by
    rw [hsplit, nNorm1, nNorm1, nNorm1, ← mul_add]
    exact mul_le_mul_of_nonneg_left (traceNorm_add_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg d))
  -- Term 1: |K √ρ|₁ = |√K (√K √ρ)|₁ ≤ |√K|₂ |√K √ρ|₂ = √(t τ(K))
  have hterm1 : nNorm1 (K * sqrtMat sm.rho) ≤ Real.sqrt (t * (ntrace₁ K).re) := by
    have hK_fac : K * sqrtMat sm.rho = sqrtMat K * (sqrtMat K * sqrtMat sm.rho) := by
      rw [← Matrix.mul_assoc, sqrtMat_mul_self hK_psd]
    rw [hK_fac, nNorm1]
    have htn := traceNorm_mul_le_hsNorm_mul_hsNorm (sqrtMat K) (sqrtMat K * sqrtMat sm.rho)
    have h1 : (d : ℝ)⁻¹ * traceNorm (sqrtMat K * (sqrtMat K * sqrtMat sm.rho)) ≤
        nNorm2 (sqrtMat K) * nNorm2 (sqrtMat K * sqrtMat sm.rho) := by
      calc (d : ℝ)⁻¹ * traceNorm (sqrtMat K * (sqrtMat K * sqrtMat sm.rho))
          ≤ (d : ℝ)⁻¹ * (hsNorm (sqrtMat K) * hsNorm (sqrtMat K * sqrtMat sm.rho)) :=
            mul_le_mul_of_nonneg_left htn (inv_nonneg.mpr (Nat.cast_nonneg d))
        _ = nNorm2 (sqrtMat K) * nNorm2 (sqrtMat K * sqrtMat sm.rho) := by
            simp only [nNorm2]
            have hsq : Real.sqrt ((d : ℝ)⁻¹) * Real.sqrt ((d : ℝ)⁻¹) = (d : ℝ)⁻¹ :=
              Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg d))
            linear_combination -(hsNorm (sqrtMat K) * hsNorm (sqrtMat K * sqrtMat sm.rho)) * hsq
    have h2 : nNorm2 (sqrtMat K) ^ 2 = (ntrace₁ K).re := by
      rw [nNorm2_sq_eq_herm hsK_psd.isHermitian, sqrtMat_mul_self hK_psd]
    have h3 : nNorm2 (sqrtMat K * sqrtMat sm.rho) ^ 2 = t := by
      rw [nNorm2_sq_eq, Matrix.conjTranspose_mul, hsK_psd.isHermitian.eq, hsR_psd.isHermitian.eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc (sqrtMat K) (sqrtMat K), sqrtMat_mul_self hK_psd,
        ntrace₁_mul_comm (sqrtMat sm.rho), Matrix.mul_assoc K, sqrtMat_mul_self sm.hrho_psd,
        ntrace₁_mul_comm, ht_eq]
    have h4 : nNorm2 (sqrtMat K) = Real.sqrt (ntrace₁ K).re := by
      rw [← Real.sqrt_sq (nNorm2_nonneg _), h2]
    have h5 : nNorm2 (sqrtMat K * sqrtMat sm.rho) = Real.sqrt t := by
      rw [← Real.sqrt_sq (nNorm2_nonneg _), h3]
    rw [h4, h5, mul_comm (Real.sqrt (ntrace₁ K).re), ← Real.sqrt_mul ht_nn] at h1
    exact h1
  -- Term 2: |(√K - K) √ρ|₁ ≤ |(√K - K) √ρ|₂ ≤ √(t - τ(ρ K²))
  have hterm2 : nNorm1 ((sqrtMat K - K) * sqrtMat sm.rho) ≤
      Real.sqrt (t - (ntrace₁ (sm.rho * (K * K))).re) := by
    have h1 := nNorm1_le_nNorm2 ((sqrtMat K - K) * sqrtMat sm.rho)
    have hsq_le : (sqrtMat K - K) * (sqrtMat K - K) ≤ K - K * K := by
      have heig : ∀ i, 0 ≤ hK_psd.isHermitian.eigenvalues i ∧
          hK_psd.isHermitian.eigenvalues i ≤ 1 := fun i => by
        refine ⟨hK_psd.eigenvalues_nonneg i, ?_⟩
        have h := (opNorm_le_iff_of_posSemidef hK_psd zero_le_one).mpr (by simpa using hK_le)
        rw [opNorm_of_isHermitian hK_psd.isHermitian, pi_norm_le_iff_of_nonneg zero_le_one] at h
        have hi := h i
        rw [Real.norm_eq_abs, abs_of_nonneg (hK_psd.eigenvalues_nonneg i)] at hi
        exact hi
      have hLHS : (sqrtMat K - K) * (sqrtMat K - K) =
          cfc (fun x : ℝ => (Real.sqrt x - x) * (Real.sqrt x - x)) K := by
        rw [sqrtMat_eq_cfc hK_psd]
        conv_lhs =>
          arg 1; arg 2; rw [← cfc_id_eq hK_psd.isHermitian]
        conv_lhs =>
          arg 2; arg 2; rw [← cfc_id_eq hK_psd.isHermitian]
        rw [cfc_sub_cfc hK_psd.isHermitian, cfc_mul_cfc hK_psd.isHermitian]
      have hRHS : K - K * K = cfc (fun x : ℝ => x - x * x) K := by
        conv_lhs => rw [← cfc_id_eq hK_psd.isHermitian]
        rw [cfc_mul_cfc hK_psd.isHermitian, cfc_sub_cfc hK_psd.isHermitian]
      rw [hLHS, hRHS]
      refine cfc_le_cfc_of_eigenvalues hK_psd.isHermitian fun i => ?_
      have ⟨h0, h1⟩ := heig i
      have hs : Real.sqrt (hK_psd.isHermitian.eigenvalues i) ^ 2 =
          hK_psd.isHermitian.eigenvalues i := Real.sq_sqrt h0
      have hs_ge : hK_psd.isHermitian.eigenvalues i ≤ Real.sqrt (hK_psd.isHermitian.eigenvalues i) := by
        have hsq : hK_psd.isHermitian.eigenvalues i ^ 2 ≤
            Real.sqrt (hK_psd.isHermitian.eigenvalues i) ^ 2 := by rw [hs]; nlinarith
        nlinarith [Real.sqrt_nonneg (hK_psd.isHermitian.eigenvalues i)]
      nlinarith
    have h2 : nNorm2 ((sqrtMat K - K) * sqrtMat sm.rho) ^ 2 ≤
        t - (ntrace₁ (sm.rho * (K * K))).re := by
      have heq_tr : ntrace₁ (((sqrtMat K - K) * sqrtMat sm.rho)ᴴ * ((sqrtMat K - K) * sqrtMat sm.rho)) =
          ntrace₁ (sm.rho * ((sqrtMat K - K) * (sqrtMat K - K))) := by
        calc ntrace₁ (((sqrtMat K - K) * sqrtMat sm.rho)ᴴ * ((sqrtMat K - K) * sqrtMat sm.rho))
            = ntrace₁ ((sqrtMat sm.rho * (sqrtMat K - K)) * ((sqrtMat K - K) * sqrtMat sm.rho)) := by
                rw [Matrix.conjTranspose_mul, hsR_psd.isHermitian.eq,
                  (hsK_psd.isHermitian.sub hK_psd.isHermitian).eq]
          _ = ntrace₁ (((sqrtMat K - K) * sqrtMat sm.rho) * (sqrtMat sm.rho * (sqrtMat K - K))) := by
                rw [ntrace₁_mul_comm]
          _ = ntrace₁ ((sqrtMat K - K) * (sqrtMat sm.rho * sqrtMat sm.rho) * (sqrtMat K - K)) := by
                simp only [Matrix.mul_assoc]
          _ = ntrace₁ ((sqrtMat K - K) * sm.rho * (sqrtMat K - K)) := by
                rw [sqrtMat_mul_self sm.hrho_psd]
          _ = ntrace₁ (sm.rho * ((sqrtMat K - K) * (sqrtMat K - K))) := by
                rw [Matrix.mul_assoc (sqrtMat K - K) sm.rho, ntrace₁_mul_comm (sqrtMat K - K),
                  Matrix.mul_assoc]
      rw [nNorm2_sq_eq, heq_tr]
      have htr := ntrace₁_mul_le_of_le sm.hrho_psd hsq_le
      have hrhs : (ntrace₁ (sm.rho * (K - K * K))).re = t - (ntrace₁ (sm.rho * (K * K))).re := by
        rw [Matrix.mul_sub, ntrace₁_sub, Complex.sub_re, ht_eq]
      rwa [hrhs] at htr
    have h3 : nNorm2 ((sqrtMat K - K) * sqrtMat sm.rho) ≤
        Real.sqrt (t - (ntrace₁ (sm.rho * (K * K))).re) := by
      rw [← Real.sqrt_sq (nNorm2_nonneg _)]
      exact Real.sqrt_le_sqrt h2
    exact h1.trans h3
  linarith

lemma group5_N2_bound :
    (∑ k : Fin d × Fin d,
      (sm.eps (Sum.inl (some k)) * sm.eps (Sum.inl none) *
        (star (sm.F_ij (Sum.inl (some k)) (Sum.inl none)) *
          sm.G_ij (Sum.inl (some k)) (Sum.inl none)).re +
       sm.eps (Sum.inl none) * sm.eps (Sum.inl (some k)) *
        (star (sm.F_ij (Sum.inl none) (Sum.inl (some k))) *
          sm.G_ij (Sum.inl none) (Sum.inl (some k))).re)) +
    (∑ k : Fin d × Fin d,
      (sm.eps (Sum.inr (some k)) * sm.eps (Sum.inr none) *
        (star (sm.F_ij (Sum.inr (some k)) (Sum.inr none)) *
          sm.G_ij (Sum.inr (some k)) (Sum.inr none)).re +
       sm.eps (Sum.inr none) * sm.eps (Sum.inr (some k)) *
        (star (sm.F_ij (Sum.inr none) (Sum.inr (some k))) *
          sm.G_ij (Sum.inr none) (Sum.inr (some k))).re)) ≤
      N2_val sm.ld.s sm.ld.h sm.ld.ell := by
  let M : ℝ := M_val sm.ld.s
  have hM_nn : 0 ≤ M := by linarith [(M_val_bounds sm.ld.hs_nn sm.hs_le_one_fifth).1]
  have hop_lead : ∀ j : SMIdx d, (j = Sum.inl none ∨ j = Sum.inr none) →
      opNorm (sm.Amat j) ≤ Real.sqrt M := by
    intro j hj
    rcases hj with rfl | rfl
    · rw [sm.hAmat_inl_none]; exact sm.hopNorm_A_le
    · rw [sm.hAmat_inr_none, opNorm_unitary_mul sm.hU]; exact sm.hopNorm_B_le
  have hpair_N2 : ∀ i j : SMIdx d, (j = Sum.inl none ∨ j = Sum.inr none) →
      (star (sm.F_ij i j) * sm.G_ij i j).re + (star (sm.F_ij j i) * sm.G_ij j i).re ≤
        2 * M * nNorm1 (sm.Amat i) ^ 2 := by
    intro i j hj
    have hop := hop_lead j hj
    have hFij : ‖sm.F_ij i j‖ ≤ Real.sqrt M * nNorm1 (sm.Amat i) := by
      rw [F_ij, Matrix.mul_assoc, ntrace₁_mul_comm (sm.Amat i)ᴴ]
      have h := norm_ntrace₁_mul_le_opNorm_nNorm1 (sm.U * sm.Amat j) (sm.Amat i)ᴴ
      rw [opNorm_unitary_mul sm.hU, nNorm1, traceNorm_conjTranspose] at h
      exact h.trans (mul_le_mul_of_nonneg_right hop (nNorm1_nonneg _))
    have hGij : ‖sm.G_ij i j‖ ≤ Real.sqrt M * nNorm1 (sm.Amat i) := by
      rw [G_ij, Matrix.mul_assoc, ntrace₁_mul_comm (sm.Amat i)ᴴ]
      have h := norm_ntrace₁_mul_le_opNorm_nNorm1 (sm.Amat j * sm.U) (sm.Amat i)ᴴ
      rw [opNorm_mul_unitary _ sm.hU, nNorm1, traceNorm_conjTranspose] at h
      exact h.trans (mul_le_mul_of_nonneg_right hop (nNorm1_nonneg _))
    have hFji : ‖sm.F_ij j i‖ ≤ Real.sqrt M * nNorm1 (sm.Amat i) := by
      rw [F_ij]
      have h := norm_ntrace₁_mul_le_opNorm_nNorm1 ((sm.Amat j)ᴴ * sm.U) (sm.Amat i)
      rw [opNorm_mul_unitary _ sm.hU, opNorm_conjTranspose] at h
      exact h.trans (mul_le_mul_of_nonneg_right hop (nNorm1_nonneg _))
    have hGji : ‖sm.G_ij j i‖ ≤ Real.sqrt M * nNorm1 (sm.Amat i) := by
      rw [G_ij, ntrace₁_mul_comm _ sm.U, ← Matrix.mul_assoc]
      have h := norm_ntrace₁_mul_le_opNorm_nNorm1 (sm.U * (sm.Amat j)ᴴ) (sm.Amat i)
      rw [opNorm_unitary_mul sm.hU, opNorm_conjTranspose] at h
      exact h.trans (mul_le_mul_of_nonneg_right hop (nNorm1_nonneg _))
    have h1 : (star (sm.F_ij i j) * sm.G_ij i j).re ≤ M * nNorm1 (sm.Amat i) ^ 2 := by
      have hre := Complex.re_le_norm (star (sm.F_ij i j) * sm.G_ij i j)
      rw [norm_mul, norm_star] at hre
      have hmul := mul_le_mul hFij hGij (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg M) (nNorm1_nonneg _))
      have hsq : (Real.sqrt M * nNorm1 (sm.Amat i)) * (Real.sqrt M * nNorm1 (sm.Amat i)) =
          M * nNorm1 (sm.Amat i) ^ 2 := by
        rw [← sq, mul_pow, Real.sq_sqrt hM_nn]
      exact hre.trans (hmul.trans_eq hsq)
    have h2 : (star (sm.F_ij j i) * sm.G_ij j i).re ≤ M * nNorm1 (sm.Amat i) ^ 2 := by
      have hre := Complex.re_le_norm (star (sm.F_ij j i) * sm.G_ij j i)
      rw [norm_mul, norm_star] at hre
      have hmul := mul_le_mul hFji hGji (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg M) (nNorm1_nonneg _))
      have hsq : (Real.sqrt M * nNorm1 (sm.Amat i)) * (Real.sqrt M * nNorm1 (sm.Amat i)) =
          M * nNorm1 (sm.Amat i) ^ 2 := by
        rw [← sq, mul_pow, Real.sq_sqrt hM_nn]
      exact hre.trans (hmul.trans_eq hsq)
    linarith
  -- Apply Eq. (7.5) to E' and F'
  let KE : Matrix (Fin d) (Fin d) ℂ := sm.ld.L_Eᵀ
  let KF : Matrix (Fin d) (Fin d) ℂ := sm.ld.L_Fᵀ
  have hsqrt_rho : sqrtMat sm.rho = (Real.sqrt (d : ℝ) : ℂ) • (sqrtMat sm.opt.R)ᵀ := by
    have hrho_eq : sm.rho = ((d : ℝ) : ℂ) • sm.opt.Rᵀ := by simp [rho]
    rw [hrho_eq, sqrtMat_smul (posSemidef_transpose sm.opt.hR) (Nat.cast_nonneg d),
      sqrtMat_transpose sm.opt.hR]
  have hE'_eq : sm.E' = sqrtMat sm.rho * KE * sqrtMat sm.rho := by
    have hE_sand : sqrtMat sm.opt.R * sm.ld.L_E * sqrtMat sm.opt.R = sm.ld.E := by
      simpa [LeadingData.L_E] using
        sqrtMat_mul_pinvSqrt_conj_eq sm.opt.hR sm.ld.hE_psd sm.ld.hE_le_R
    have hsq : ((Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ)) = (d : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d)
    rw [hsqrt_rho]
    simp only [KE, E', Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, ← Matrix.transpose_mul]
    rw [← Matrix.mul_assoc (sqrtMat sm.opt.R), hE_sand]
  have hF'_eq : sm.F' = sqrtMat sm.rho * KF * sqrtMat sm.rho := by
    have hF_sand : sqrtMat sm.opt.R * sm.ld.L_F * sqrtMat sm.opt.R = sm.ld.F := by
      simpa [LeadingData.L_F] using
        sqrtMat_mul_pinvSqrt_conj_eq sm.opt.hR sm.ld.hF_psd sm.ld.hF_le_R
    have hsq : ((Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ)) = (d : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d)
    rw [hsqrt_rho]
    simp only [KF, F', Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, ← Matrix.transpose_mul]
    rw [← Matrix.mul_assoc (sqrtMat sm.opt.R), hF_sand]
  have hKE_tr : (ntrace₁ (sm.rho * KE)).re = sm.ld.e := by
    have h1 : (sm.rho * KE).trace = (d : ℂ) * sm.ld.e := by
      have hE_sand : sqrtMat sm.opt.R * sm.ld.L_E * sqrtMat sm.opt.R = sm.ld.E := by
        simpa [LeadingData.L_E] using
          sqrtMat_mul_pinvSqrt_conj_eq sm.opt.hR sm.ld.hE_psd sm.ld.hE_le_R
      have htr : (sm.opt.R * sm.ld.L_E).trace = sm.ld.E.trace := by
        conv_lhs => rw [← sqrtMat_mul_self sm.opt.hR]
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm (sqrtMat sm.opt.R), hE_sand]
      simp only [rho, KE, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      rw [← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm, htr, sm.ld.hE_tr]
    rw [ntrace₁_re_eq, h1, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im]
    field_simp [sm.hd_pos.ne']; ring
  have hKF_tr : (ntrace₁ (sm.rho * KF)).re = sm.ld.f := by
    have h1 : (sm.rho * KF).trace = (d : ℂ) * sm.ld.f := by
      have hF_sand : sqrtMat sm.opt.R * sm.ld.L_F * sqrtMat sm.opt.R = sm.ld.F := by
        simpa [LeadingData.L_F] using
          sqrtMat_mul_pinvSqrt_conj_eq sm.opt.hR sm.ld.hF_psd sm.ld.hF_le_R
      have htr : (sm.opt.R * sm.ld.L_F).trace = sm.ld.F.trace := by
        conv_lhs => rw [← sqrtMat_mul_self sm.opt.hR]
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm (sqrtMat sm.opt.R), hF_sand]
      simp only [rho, KF, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      rw [← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm, htr, sm.ld.hF_tr]
    rw [ntrace₁_re_eq, h1, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im]
    field_simp [sm.hd_pos.ne']; ring
  have hchain_E : ∑ k : Fin d × Fin d, nNorm1 (sm.Amat (Sum.inl (some k))) ^ 2 ≤
      2 * (sm.ld.e * (ntrace₁ KE).re + (sm.ld.e - (ntrace₁ (sm.rho * (KE * KE))).re)) := by
    have h1 := sum_nNorm1_sq_le_ntrace_sqrt (fun k => sm.Amat (Sum.inl (some k)))
    rw [sm.hsum_pos_res_sq, hE'_eq] at h1
    have h2 := sm.sqrt_sandwich_ntrace_le (posSemidef_transpose sm.ld.hL_E_psd)
      (by simpa [Matrix.transpose_one] using le_transpose_of_le sm.ld.hL_E_le_one)
      hKE_tr sm.ld.he_nn
    have hnn1 : 0 ≤ (ntrace₁ (sqrtMat (sqrtMat sm.rho * KE * sqrtMat sm.rho))).re :=
      ntrace₁_nonneg_of_posSemidef (sqrtMat_posSemidef (by
        rw [← hE'_eq]; exact (posSemidef_transpose sm.ld.hE_psd).smul (by exact_mod_cast Nat.cast_nonneg d)))
    have h3 : (ntrace₁ (sqrtMat (sqrtMat sm.rho * KE * sqrtMat sm.rho))).re ^ 2 ≤
        (Real.sqrt (sm.ld.e * (ntrace₁ KE).re) +
          Real.sqrt (sm.ld.e - (ntrace₁ (sm.rho * (KE * KE))).re)) ^ 2 :=
      pow_le_pow_left₀ hnn1 h2 2
    have hsub_nn : 0 ≤ sm.ld.e - (ntrace₁ (sm.rho * (KE * KE))).re := by
      have hsq_le : KE * KE ≤ KE := by
        simpa using posSemidef_sq_le_smul (posSemidef_transpose sm.ld.hL_E_psd)
          zero_le_one (by simpa [Matrix.transpose_one] using le_transpose_of_le sm.ld.hL_E_le_one)
      have htr := ntrace₁_mul_le_of_le sm.hrho_psd hsq_le
      linarith
    have hprod_nn : 0 ≤ sm.ld.e * (ntrace₁ KE).re :=
      mul_nonneg sm.ld.he_nn (ntrace₁_nonneg_of_posSemidef (posSemidef_transpose sm.ld.hL_E_psd))
    have ham : (Real.sqrt (sm.ld.e * (ntrace₁ KE).re) +
        Real.sqrt (sm.ld.e - (ntrace₁ (sm.rho * (KE * KE))).re)) ^ 2 ≤
        2 * (sm.ld.e * (ntrace₁ KE).re + (sm.ld.e - (ntrace₁ (sm.rho * (KE * KE))).re)) := by
      have hs1 := Real.sq_sqrt hprod_nn
      have hs2 := Real.sq_sqrt hsub_nn
      nlinarith [sq_nonneg (Real.sqrt (sm.ld.e * (ntrace₁ KE).re) -
        Real.sqrt (sm.ld.e - (ntrace₁ (sm.rho * (KE * KE))).re))]
    exact h1.trans (h3.trans ham)
  have hchain_F : ∑ k : Fin d × Fin d, nNorm1 (sm.Amat (Sum.inr (some k))) ^ 2 ≤
      2 * (sm.ld.f * (ntrace₁ KF).re + (sm.ld.f - (ntrace₁ (sm.rho * (KF * KF))).re)) := by
    have h1 := sum_nNorm1_sq_le_ntrace_sqrt (fun k => sm.Amat (Sum.inr (some k)))
    rw [sm.hsum_neg_res_sq, hF'_eq] at h1
    have h2 := sm.sqrt_sandwich_ntrace_le (posSemidef_transpose sm.ld.hL_F_psd)
      (by simpa [Matrix.transpose_one] using le_transpose_of_le sm.ld.hL_F_le_one)
      hKF_tr sm.ld.hf_nn
    have hnn1 : 0 ≤ (ntrace₁ (sqrtMat (sqrtMat sm.rho * KF * sqrtMat sm.rho))).re :=
      ntrace₁_nonneg_of_posSemidef (sqrtMat_posSemidef (by
        rw [← hF'_eq]; exact (posSemidef_transpose sm.ld.hF_psd).smul (by exact_mod_cast Nat.cast_nonneg d)))
    have h3 : (ntrace₁ (sqrtMat (sqrtMat sm.rho * KF * sqrtMat sm.rho))).re ^ 2 ≤
        (Real.sqrt (sm.ld.f * (ntrace₁ KF).re) +
          Real.sqrt (sm.ld.f - (ntrace₁ (sm.rho * (KF * KF))).re)) ^ 2 :=
      pow_le_pow_left₀ hnn1 h2 2
    have hsub_nn : 0 ≤ sm.ld.f - (ntrace₁ (sm.rho * (KF * KF))).re := by
      have hsq_le : KF * KF ≤ KF := by
        simpa using posSemidef_sq_le_smul (posSemidef_transpose sm.ld.hL_F_psd)
          zero_le_one (by simpa [Matrix.transpose_one] using le_transpose_of_le sm.ld.hL_F_le_one)
      have htr := ntrace₁_mul_le_of_le sm.hrho_psd hsq_le
      linarith
    have hprod_nn : 0 ≤ sm.ld.f * (ntrace₁ KF).re :=
      mul_nonneg sm.ld.hf_nn (ntrace₁_nonneg_of_posSemidef (posSemidef_transpose sm.ld.hL_F_psd))
    have ham : (Real.sqrt (sm.ld.f * (ntrace₁ KF).re) +
        Real.sqrt (sm.ld.f - (ntrace₁ (sm.rho * (KF * KF))).re)) ^ 2 ≤
        2 * (sm.ld.f * (ntrace₁ KF).re + (sm.ld.f - (ntrace₁ (sm.rho * (KF * KF))).re)) := by
      have hs1 := Real.sq_sqrt hprod_nn
      have hs2 := Real.sq_sqrt hsub_nn
      nlinarith [sq_nonneg (Real.sqrt (sm.ld.f * (ntrace₁ KF).re) -
        Real.sqrt (sm.ld.f - (ntrace₁ (sm.rho * (KF * KF))).re))]
    exact h1.trans (h3.trans ham)
  -- Combine E and F bounds using τ(K_E + K_F) = h and τ(ρ (K_E² + K_F²)) ≥ ℓ
  have htr_Ksum : (ntrace₁ KE).re + (ntrace₁ KF).re = sm.ld.h := by
    simp only [KE, KF, ntrace₁_re_eq, Matrix.trace_transpose, LeadingData.h, Matrix.trace_add,
      Complex.add_re]
    ring
  have htr_rho_K2 : sm.ld.ell ≤
      (ntrace₁ (sm.rho * (KE * KE))).re + (ntrace₁ (sm.rho * (KF * KF))).re := by
    have h1 : (ntrace₁ (sm.rho * (KE * KE))).re = (sm.opt.R * (sm.ld.L_E * sm.ld.L_E)).trace.re := by
      have htr : (sm.rho * (KE * KE)).trace = (d : ℂ) * (sm.opt.R * (sm.ld.L_E * sm.ld.L_E)).trace := by
        simp only [rho, KE, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.trace_transpose,
          Matrix.trace_mul_comm]
      rw [ntrace₁_re_eq, htr, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
        sub_zero]
      field_simp [sm.hd_pos.ne']
    have h2 : (ntrace₁ (sm.rho * (KF * KF))).re = (sm.opt.R * (sm.ld.L_F * sm.ld.L_F)).trace.re := by
      have htr : (sm.rho * (KF * KF)).trace = (d : ℂ) * (sm.opt.R * (sm.ld.L_F * sm.ld.L_F)).trace := by
        simp only [rho, KF, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.trace_transpose,
          Matrix.trace_mul_comm]
      rw [ntrace₁_re_eq, htr, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
        sub_zero]
      field_simp [sm.hd_pos.ne']
    rw [h1, h2]
    have hell := sm.ld.ell_le_trace_R_sq.2.2.2
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re] at hell
    exact hell
  have hres_sum : (∑ k : Fin d × Fin d, nNorm1 (sm.Amat (Sum.inl (some k))) ^ 2) +
      (∑ k : Fin d × Fin d, nNorm1 (sm.Amat (Sum.inr (some k))) ^ 2) ≤
      2 * (sm.ld.s * sm.ld.h + sm.ld.s - sm.ld.ell) := by
    have hKE_nn : 0 ≤ (ntrace₁ KE).re :=
      ntrace₁_nonneg_of_posSemidef (posSemidef_transpose sm.ld.hL_E_psd)
    have hKF_nn : 0 ≤ (ntrace₁ KF).re :=
      ntrace₁_nonneg_of_posSemidef (posSemidef_transpose sm.ld.hL_F_psd)
    have hcross : sm.ld.e * (ntrace₁ KE).re + sm.ld.f * (ntrace₁ KF).re ≤ sm.ld.s * sm.ld.h := by
      have : sm.ld.s * sm.ld.h - (sm.ld.e * (ntrace₁ KE).re + sm.ld.f * (ntrace₁ KF).re) =
          sm.ld.e * (ntrace₁ KF).re + sm.ld.f * (ntrace₁ KE).re := by
        rw [← htr_Ksum]; simp only [LeadingData.s]; ring
      nlinarith [sm.ld.he_nn, sm.ld.hf_nn]
    have hs_eq : sm.ld.e + sm.ld.f = sm.ld.s := rfl
    linarith
  simp only [eps, smEps, mul_one, neg_mul, neg_neg, one_mul]
  have h1 : (∑ k : Fin d × Fin d,
      ((star (sm.F_ij (Sum.inl (some k)) (Sum.inl none)) *
          sm.G_ij (Sum.inl (some k)) (Sum.inl none)).re +
       (star (sm.F_ij (Sum.inl none) (Sum.inl (some k))) *
          sm.G_ij (Sum.inl none) (Sum.inl (some k))).re)) ≤
      2 * M * ∑ k : Fin d × Fin d, nNorm1 (sm.Amat (Sum.inl (some k))) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hpair_N2 (Sum.inl (some k)) (Sum.inl none) (Or.inl rfl)
  have h2 : (∑ k : Fin d × Fin d,
      ((star (sm.F_ij (Sum.inr (some k)) (Sum.inr none)) *
          sm.G_ij (Sum.inr (some k)) (Sum.inr none)).re +
       (star (sm.F_ij (Sum.inr none) (Sum.inr (some k))) *
          sm.G_ij (Sum.inr none) (Sum.inr (some k))).re)) ≤
      2 * M * ∑ k : Fin d × Fin d, nNorm1 (sm.Amat (Sum.inr (some k))) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hpair_N2 (Sum.inr (some k)) (Sum.inr none) (Or.inr rfl)
  have h3 := mul_le_mul_of_nonneg_left hres_sum (show 0 ≤ 2 * M by linarith)
  simp only [N2_val, M] at h1 h2 h3 ⊢
  linarith

/-- **Lemma 7.3 (`lem:upper-T`)**: Coupled necessary inequalities `G_{N₁} ≤ 0` and `G_{N₂} ≤ 0`
from Eq. (7.6). -/
theorem upper_T_GN_le_zero :
    GN_val (N1_val sm.ld.s) sm.ld.s sm.ld.h ≤ 0 ∧
    GN_val (N2_val sm.ld.s sm.ld.h sm.ld.ell) sm.ld.s sm.ld.h ≤ 0 := by
  -- Partition the full double sum over SMIdx d × SMIdx d into the 5 groups
  let f : SMIdx d → SMIdx d → ℝ :=
    fun i j => sm.eps i * sm.eps j * (star (sm.F_ij i j) * sm.G_ij i j).re
  have hdecomp : ∑ i : SMIdx d, ∑ j : SMIdx d, f i j =
      (f (Sum.inl none) (Sum.inl none) + f (Sum.inr none) (Sum.inr none)) +
      f (Sum.inr none) (Sum.inl none) +
      f (Sum.inl none) (Sum.inr none) +
      (∑ k₁ : Fin d × Fin d, ∑ k₂ : Fin d × Fin d,
        (f (Sum.inl (some k₁)) (Sum.inl (some k₂)) +
         f (Sum.inl (some k₁)) (Sum.inr (some k₂)) +
         f (Sum.inr (some k₁)) (Sum.inl (some k₂)) +
         f (Sum.inr (some k₁)) (Sum.inr (some k₂)))) +
      ((∑ k : Fin d × Fin d,
        (f (Sum.inl (some k)) (Sum.inr none) + f (Sum.inr none) (Sum.inl (some k)))) +
       (∑ k : Fin d × Fin d,
        (f (Sum.inr (some k)) (Sum.inl none) + f (Sum.inl none) (Sum.inr (some k))))) +
      ((∑ k : Fin d × Fin d,
        (f (Sum.inl (some k)) (Sum.inl none) + f (Sum.inl none) (Sum.inl (some k)))) +
       (∑ k : Fin d × Fin d,
        (f (Sum.inr (some k)) (Sum.inr none) + f (Sum.inr none) (Sum.inr (some k))))) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_option, Finset.sum_add_distrib]
    ring
  have hY2T : (ntrace₂ (sm.Y * sm.Y * sm.T)).re = ∑ i : SMIdx d, ∑ j : SMIdx d, f i j :=
    sm.Y2T_expansion
  have hlow := sm.lower_T_bound
  have hg1 := sm.group1_bound
  have hg2 := sm.group2_bound
  have hg3 := sm.group3_bound
  have hg4a := sm.group4_res_res_bound
  have hg4b := sm.group4_opp_res_lead_bound
  have hg5_1 := sm.group5_N1_bound
  have hg5_2 := sm.group5_N2_bound
  -- Quadratic elimination of w ≥ 0: z₂ w² - (M w - 2 a₀)₊² ≤ 4 a₀² z₂ / (M² - z₂)
  have hw_elim : z2_val sm.ld.s * sm.wU ^ 2 -
      max (M_val sm.ld.s * sm.wU - 2 * a0_val sm.ld.s) 0 ^ 2 ≤
      4 * a0_val sm.ld.s ^ 2 * z2_val sm.ld.s / (M_val sm.ld.s ^ 2 - z2_val sm.ld.s) := by
    let M : ℝ := M_val sm.ld.s
    let z2 : ℝ := z2_val sm.ld.s
    let a0 : ℝ := a0_val sm.ld.s
    have hM_pos : 0 < M := by linarith [(M_val_bounds sm.ld.hs_nn sm.hs_le_one_fifth).1]
    have hz2_pos : 0 < z2 := z2_val_pos sm.ld.hs_nn sm.hs_le_one_fifth
    have hz2_lt : z2 < M ^ 2 := z2_lt_M_sq sm.ld.hs_nn sm.hs_le_one_fifth
    have hden_pos : 0 < M ^ 2 - z2 := sub_pos.mpr hz2_lt
    have ha0_pos : 0 < a0 := a0_val_pos sm.ld.hs_nn sm.hs_le_one_fifth
    have hw_nn : 0 ≤ sm.wU := norm_nonneg _
    rcases le_total (M * sm.wU) (2 * a0) with hle | hge
    · have hmax : max (M * sm.wU - 2 * a0) 0 = 0 := max_eq_right (by linarith)
      rw [hmax, zero_pow two_ne_zero, sub_zero]
      have hw_sq : M ^ 2 * sm.wU ^ 2 ≤ 4 * a0 ^ 2 := by
        nlinarith [mul_nonneg hM_pos.le hw_nn]
      have h1 : z2 * sm.wU ^ 2 ≤ 4 * a0 ^ 2 * z2 / M ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hM_pos)]
        nlinarith
      have h2 : 4 * a0 ^ 2 * z2 / M ^ 2 ≤ 4 * a0 ^ 2 * z2 / (M ^ 2 - z2) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
      exact h1.trans h2
    · have hmax : max (M * sm.wU - 2 * a0) 0 = M * sm.wU - 2 * a0 := max_eq_left (by linarith)
      rw [hmax]
      have hcomp : 4 * a0 ^ 2 * z2 / (M ^ 2 - z2) - (z2 * sm.wU ^ 2 - (M * sm.wU - 2 * a0) ^ 2) =
          (M ^ 2 - z2) * (sm.wU - 2 * M * a0 / (M ^ 2 - z2)) ^ 2 := by
        field_simp [hden_pos.ne']; ring
      have hnn : 0 ≤ (M ^ 2 - z2) * (sm.wU - 2 * M * a0 / (M ^ 2 - z2)) ^ 2 :=
        mul_nonneg hden_pos.le (sq_nonneg _)
      linarith
  constructor <;> { simp only [GN_val]; linarith }

/-! ### Eq. (7.7) (`eq:coupled`) and Slope Reduction to `h_*(s)` -/

/-- **Eq. (7.7) (`eq:coupled`)**: Coupled `(s, ℓ, h)` bound
`r (3 s² + (1 - 2 s) ℓ) ≤ (1 + s)² h`. -/
theorem coupled_s_ell_h_bound :
    r_univ * (3 * sm.ld.s ^ 2 + (1 - 2 * sm.ld.s) * sm.ld.ell) ≤
      (1 + sm.ld.s) ^ 2 * sm.ld.h := by
  have hd_pos := sm.hd_pos
  have hs_nn := sm.ld.hs_nn
  have h12s_nn : 0 ≤ 1 - 2 * sm.ld.s := by linarith [sm.hs_lt_one_fifth]
  have hop := (sm.ld.op_bound_and_h_le sm.hd2 sm.hbeta_gt).1
  -- Single-side helper for A ∈ {E, F}
  have hside : ∀ {L_A L_B : Matrix (Fin d) (Fin d) ℂ},
      L_A.PosSemidef → L_A ≤ suppProj sm.opt.R → L_A ≤ (1 : Matrix (Fin d) (Fin d) ℂ) →
      L_B.PosSemidef →
      ((4 * beta d ^ 2 * (d : ℝ) : ℝ) : ℂ) • sm.opt.R ≤
        ((2 - sm.ld.s : ℝ) : ℂ) • suppProj sm.opt.R -
          ((1 - 2 * sm.ld.s : ℝ) : ℂ) • (L_A + L_B) →
      4 * beta d ^ 2 * (d : ℝ) *
        (3 * sm.ld.s * (sm.opt.R * L_A).trace.re +
          (1 - 2 * sm.ld.s) * (sm.opt.R * (L_A * L_A)).trace.re) ≤
        (1 + sm.ld.s) ^ 2 * L_A.trace.re := by
    intro L_A L_B hLA_psd hLA_supp hLA_le1 hLB_psd hop_AB
    let W_A : Matrix (Fin d) (Fin d) ℂ :=
      ((3 * sm.ld.s : ℝ) : ℂ) • L_A + ((1 - 2 * sm.ld.s : ℝ) : ℂ) • (L_A * L_A)
    have hLA2_psd : (L_A * L_A).PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self L_A
      rwa [hLA_psd.isHermitian.eq] at h
    have hWA_psd : W_A.PosSemidef :=
      (hLA_psd.smul (by exact_mod_cast (show 0 ≤ 3 * sm.ld.s by linarith))).add
        (hLA2_psd.smul (by exact_mod_cast h12s_nn))
    have htr_le := trace_re_mul_le_of_le hWA_psd hop_AB
    have hlhs : (W_A * (((4 * beta d ^ 2 * (d : ℝ) : ℝ) : ℂ) • sm.opt.R)).trace.re =
        4 * beta d ^ 2 * (d : ℝ) *
          (3 * sm.ld.s * (sm.opt.R * L_A).trace.re +
            (1 - 2 * sm.ld.s) * (sm.opt.R * (L_A * L_A)).trace.re) := by
      simp only [W_A, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_smul,
        Matrix.trace_add, smul_eq_mul, Matrix.trace_mul_comm _ sm.opt.R]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    have hsupp_WA : W_A * suppProj sm.opt.R = W_A := by
      have hL1 : L_A * suppProj sm.opt.R = L_A := by
        have hQ : (1 - suppProj sm.opt.R).PosSemidef := Matrix.le_iff.mp (suppProj_le_one sm.opt.hR)
        have hPQ : (1 - suppProj sm.opt.R) * suppProj sm.opt.R = 0 := by
          rw [Matrix.sub_mul, Matrix.one_mul, suppProj_mul_self sm.opt.hR, sub_self]
        have htr_le' : ((1 - suppProj sm.opt.R) * L_A).trace.re ≤
            ((1 - suppProj sm.opt.R) * suppProj sm.opt.R).trace.re :=
          trace_re_mul_le_of_le hQ hLA_supp
        rw [hPQ, Matrix.trace_zero, Complex.zero_re] at htr_le'
        have htr_nn : 0 ≤ ((1 - suppProj sm.opt.R) * L_A).trace.re :=
          trace_re_mul_nonneg hQ hLA_psd
        have h0 : (1 - suppProj sm.opt.R) * L_A = 0 :=
          posSemidef_mul_eq_zero_of_trace_re_eq_zero hQ hLA_psd (le_antisymm htr_le' htr_nn)
        have hleft : suppProj sm.opt.R * L_A = L_A := by
          rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0
          exact h0.symm
        have h := congrArg Matrix.conjTranspose hleft
        rw [Matrix.conjTranspose_mul, hLA_psd.isHermitian.eq,
          (suppProj_posSemidef sm.opt.hR).isHermitian.eq] at h
        exact h
      simp only [W_A, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hL1]
    have hdrop : 0 ≤ (1 - 2 * sm.ld.s) * (W_A * L_B).trace.re :=
      mul_nonneg h12s_nn (trace_re_mul_nonneg hWA_psd hLB_psd)
    have hcfc_le : ((2 - sm.ld.s : ℝ) : ℂ) • W_A - ((1 - 2 * sm.ld.s : ℝ) : ℂ) • (W_A * L_A) ≤
        (((1 + sm.ld.s) ^ 2 : ℝ) : ℂ) • L_A := by
      have heig : ∀ i, 0 ≤ hLA_psd.isHermitian.eigenvalues i ∧
          hLA_psd.isHermitian.eigenvalues i ≤ 1 := fun i => by
        refine ⟨hLA_psd.eigenvalues_nonneg i, ?_⟩
        have h := (opNorm_le_iff_of_posSemidef hLA_psd zero_le_one).mpr (by simpa using hLA_le1)
        rw [opNorm_of_isHermitian hLA_psd.isHermitian, pi_norm_le_iff_of_nonneg zero_le_one] at h
        have hi := h i
        rw [Real.norm_eq_abs, abs_of_nonneg (hLA_psd.eigenvalues_nonneg i)] at hi
        exact hi
      have hW_cfc : W_A = cfc (fun x : ℝ => 3 * sm.ld.s * x + (1 - 2 * sm.ld.s) * (x * x)) L_A := by
        simp only [W_A]
        conv_lhs =>
          arg 1; arg 2; rw [← cfc_id_eq hLA_psd.isHermitian]
        conv_lhs =>
          arg 2; arg 2; rw [← cfc_id_eq hLA_psd.isHermitian]
        rw [cfc_mul_cfc hLA_psd.isHermitian, cfc_smul_eq hLA_psd.isHermitian,
          cfc_smul_eq hLA_psd.isHermitian, cfc_add_cfc hLA_psd.isHermitian]
      have hLHS_cfc : ((2 - sm.ld.s : ℝ) : ℂ) • W_A -
          ((1 - 2 * sm.ld.s : ℝ) : ℂ) • (W_A * L_A) =
          cfc (fun x : ℝ => (2 - sm.ld.s) * (3 * sm.ld.s * x + (1 - 2 * sm.ld.s) * (x * x)) -
            (1 - 2 * sm.ld.s) * ((3 * sm.ld.s * x + (1 - 2 * sm.ld.s) * (x * x)) * x)) L_A := by
        rw [hW_cfc]
        conv_lhs =>
          arg 2; arg 2; arg 2; rw [← cfc_id_eq hLA_psd.isHermitian]
        rw [cfc_mul_cfc hLA_psd.isHermitian, cfc_smul_eq hLA_psd.isHermitian,
          cfc_smul_eq hLA_psd.isHermitian, cfc_sub_cfc hLA_psd.isHermitian]
      have hRHS_cfc : (((1 + sm.ld.s) ^ 2 : ℝ) : ℂ) • L_A =
          cfc (fun x : ℝ => (1 + sm.ld.s) ^ 2 * x) L_A := by
        conv_lhs => arg 2; rw [← cfc_id_eq hLA_psd.isHermitian]
        rw [cfc_smul_eq hLA_psd.isHermitian]
      rw [hLHS_cfc, hRHS_cfc]
      refine cfc_le_cfc_of_eigenvalues hLA_psd.isHermitian fun i => ?_
      have ⟨h0, _⟩ := heig i
      let x := hLA_psd.isHermitian.eigenvalues i
      have hid : (1 + sm.ld.s) ^ 2 * x -
          ((2 - sm.ld.s) * (3 * sm.ld.s * x + (1 - 2 * sm.ld.s) * (x * x)) -
            (1 - 2 * sm.ld.s) * ((3 * sm.ld.s * x + (1 - 2 * sm.ld.s) * (x * x)) * x)) =
          x * ((1 - 2 * sm.ld.s) * (1 - x)) ^ 2 := by ring
      have hnn : 0 ≤ x * ((1 - 2 * sm.ld.s) * (1 - x)) ^ 2 := mul_nonneg h0 (sq_nonneg _)
      linarith
    have htr_rhs : (W_A * (((2 - sm.ld.s : ℝ) : ℂ) • suppProj sm.opt.R -
        ((1 - 2 * sm.ld.s : ℝ) : ℂ) • (L_A + L_B))).trace.re ≤
        (1 + sm.ld.s) ^ 2 * L_A.trace.re := by
      have hexp : W_A * (((2 - sm.ld.s : ℝ) : ℂ) • suppProj sm.opt.R -
          ((1 - 2 * sm.ld.s : ℝ) : ℂ) • (L_A + L_B)) =
          (((2 - sm.ld.s : ℝ) : ℂ) • W_A - ((1 - 2 * sm.ld.s : ℝ) : ℂ) • (W_A * L_A)) -
          ((1 - 2 * sm.ld.s : ℝ) : ℂ) • (W_A * L_B) := by
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, smul_add, hsupp_WA]
        abel
      rw [hexp, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have h1 := trace_re_le_of_le hcfc_le
      rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at h1
      linarith
    rw [hlhs] at htr_le
    exact htr_le.trans htr_rhs
  have hE_side := hside sm.ld.hL_E_psd sm.ld.hL_E_le_supp sm.ld.hL_E_le_one
    sm.ld.hL_F_psd hop
  have hF_side := hside sm.ld.hL_F_psd sm.ld.hL_F_le_supp sm.ld.hL_F_le_one
    sm.ld.hL_E_psd (by rwa [add_comm] at hop)
  -- Identify Tr(R (L_E + L_F)) = s and Tr(R (L_E² + L_F²)) ≥ ℓ
  have hRL_E : (sm.opt.R * sm.ld.L_E).trace.re = sm.ld.e := by
    have hE_sand : sqrtMat sm.opt.R * sm.ld.L_E * sqrtMat sm.opt.R = sm.ld.E := by
      simpa [LeadingData.L_E] using
        sqrtMat_mul_pinvSqrt_conj_eq sm.opt.hR sm.ld.hE_psd sm.ld.hE_le_R
    have htr : (sm.opt.R * sm.ld.L_E).trace = sm.ld.E.trace := by
      conv_lhs => rw [← sqrtMat_mul_self sm.opt.hR]
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm (sqrtMat sm.opt.R), hE_sand]
    rw [htr, sm.ld.hE_tr, Complex.ofReal_re]
  have hRL_F : (sm.opt.R * sm.ld.L_F).trace.re = sm.ld.f := by
    have hF_sand : sqrtMat sm.opt.R * sm.ld.L_F * sqrtMat sm.opt.R = sm.ld.F := by
      simpa [LeadingData.L_F] using
        sqrtMat_mul_pinvSqrt_conj_eq sm.opt.hR sm.ld.hF_psd sm.ld.hF_le_R
    have htr : (sm.opt.R * sm.ld.L_F).trace = sm.ld.F.trace := by
      conv_lhs => rw [← sqrtMat_mul_self sm.opt.hR]
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm (sqrtMat sm.opt.R), hF_sand]
    rw [htr, sm.ld.hF_tr, Complex.ofReal_re]
  have hL_sum : sm.ld.L_E.trace.re + sm.ld.L_F.trace.re = (d : ℝ) * sm.ld.h := by
    simp only [LeadingData.h, Matrix.trace_add, Complex.add_re]
    field_simp [hd_pos.ne']
  have hell_R := sm.ld.ell_le_trace_R_sq.2.2.2
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re] at hell_R
  have hsum : 4 * beta d ^ 2 * (d : ℝ) * (3 * sm.ld.s ^ 2 + (1 - 2 * sm.ld.s) * sm.ld.ell) ≤
      (1 + sm.ld.s) ^ 2 * ((d : ℝ) * sm.ld.h) := by
    have h1 : 3 * sm.ld.s * (sm.opt.R * sm.ld.L_E).trace.re +
        3 * sm.ld.s * (sm.opt.R * sm.ld.L_F).trace.re = 3 * sm.ld.s ^ 2 := by
      rw [hRL_E, hRL_F]; simp only [LeadingData.s]; ring
    have h2 : (1 - 2 * sm.ld.s) * sm.ld.ell ≤
        (1 - 2 * sm.ld.s) * ((sm.opt.R * (sm.ld.L_E * sm.ld.L_E)).trace.re +
          (sm.opt.R * (sm.ld.L_F * sm.ld.L_F)).trace.re) :=
      mul_le_mul_of_nonneg_left hell_R h12s_nn
    have h4cd_nn : 0 ≤ 4 * beta d ^ 2 * (d : ℝ) := by positivity
    have hstep := mul_le_mul_of_nonneg_left (show 3 * sm.ld.s ^ 2 + (1 - 2 * sm.ld.s) * sm.ld.ell ≤
        (3 * sm.ld.s * (sm.opt.R * sm.ld.L_E).trace.re +
          (1 - 2 * sm.ld.s) * (sm.opt.R * (sm.ld.L_E * sm.ld.L_E)).trace.re) +
        (3 * sm.ld.s * (sm.opt.R * sm.ld.L_F).trace.re +
          (1 - 2 * sm.ld.s) * (sm.opt.R * (sm.ld.L_F * sm.ld.L_F)).trace.re) by linarith) h4cd_nn
    rw [← hL_sum, mul_add]
    rw [mul_add] at hstep
    linarith
  have h3_nn : 0 ≤ 3 * sm.ld.s ^ 2 + (1 - 2 * sm.ld.s) * sm.ld.ell := by
    have hell_nn : 0 ≤ sm.ld.ell := sq_nonneg _
    nlinarith
  have hr_step : r_univ * (3 * sm.ld.s ^ 2 + (1 - 2 * sm.ld.s) * sm.ld.ell) ≤
      4 * beta d ^ 2 * (3 * sm.ld.s ^ 2 + (1 - 2 * sm.ld.s) * sm.ld.ell) :=
    mul_le_mul_of_nonneg_right sm.hbeta_sq h3_nn
  have hdiv : 4 * beta d ^ 2 * (3 * sm.ld.s ^ 2 + (1 - 2 * sm.ld.s) * sm.ld.ell) ≤
      (1 + sm.ld.s) ^ 2 * sm.ld.h := by
    refine le_of_mul_le_mul_left ?_ hd_pos
    linarith
  exact hr_step.trans hdiv

/-- Slope reduction of Eq. (7.6) from `(s, h, ℓ)` to `(s, h_*(s), l(h_*(s)))`. -/
theorem GN_at_hstar_le_zero :
    GN_val (N1_val sm.ld.s) sm.ld.s (hstar_fn sm.ld.s) ≤ 0 ∧
    GN_val (N2_val sm.ld.s (hstar_fn sm.ld.s) (l_fn sm.ld.s (hstar_fn sm.ld.s)))
      sm.ld.s (hstar_fn sm.ld.s) ≤ 0 := by
  let s : ℝ := sm.ld.s
  have hs0 : 0 ≤ s := sm.ld.hs_nn
  have hs1 : s < 1 / 5 := sm.hs_lt_one_fifth
  have hM := M_val_bounds hs0 hs1.le
  have h2Ck_pos : 0 < 2 * C_univ - k_univ := by simp only [C_univ, k_univ]; norm_num
  have hQden_pos : 0 < Qden_fn s := Qden_fn_pos hs0 hs1.le
  -- Step 1: ℓ ≥ l(h) from Proposition 5.2
  have hell_ge : l_fn s sm.ld.h ≤ sm.ld.ell := by
    have hquad := sm.ld.quadratic_discrepancy_inequality sm.hd2 sm.hbeta_gt
    have hk_lt : kVal d < k_univ := kVal_lt_k_univ sm.hd2
    have h4sl : 0 < 4 - 2 * s - sm.ld.ell := by linarith [sm.ld.ell_le_s.2.2]
    have h4s2l : 0 < 4 - 2 * s - 2 * sm.ld.ell := by linarith [sm.ld.ell_le_s.2.2]
    have hmono : (C_univ - k_univ) * (4 - 2 * s - sm.ld.ell) - C_univ * sm.ld.ell ≤
        (beta d - kVal d) * (4 - 2 * s - sm.ld.ell) - beta d * sm.ld.ell := by
      have hid : ((beta d - kVal d) * (4 - 2 * s - sm.ld.ell) - beta d * sm.ld.ell) -
          ((C_univ - k_univ) * (4 - 2 * s - sm.ld.ell) - C_univ * sm.ld.ell) =
          (beta d - C_univ) * (4 - 2 * s - 2 * sm.ld.ell) +
          (k_univ - kVal d) * (4 - 2 * s - sm.ld.ell) := by ring
      have hp1 : 0 ≤ (beta d - C_univ) * (4 - 2 * s - 2 * sm.ld.ell) :=
        mul_nonneg (by linarith [sm.hbeta]) h4s2l.le
      have hp2 : 0 ≤ (k_univ - kVal d) * (4 - 2 * s - sm.ld.ell) :=
        mul_nonneg (by linarith) h4sl.le
      linarith
    rw [l_fn, div_le_iff₀ h2Ck_pos]
    linarith
  -- Step 2: h ≥ h_*(s) from Eq. (7.7) + ℓ ≥ l(h)
  have hh_ge : hstar_fn s ≤ sm.ld.h := by
    have hcoup := sm.coupled_s_ell_h_bound
    have h12s_nn : 0 ≤ 1 - 2 * s := by linarith
    have h1 : r_univ * (3 * s ^ 2 + (1 - 2 * s) * l_fn s sm.ld.h) ≤ (1 + s) ^ 2 * sm.ld.h := by
      have hmul := mul_le_mul_of_nonneg_left hell_ge h12s_nn
      have hmul2 := mul_le_mul_of_nonneg_left (show 3 * s ^ 2 + (1 - 2 * s) * l_fn s sm.ld.h ≤
        3 * s ^ 2 + (1 - 2 * s) * sm.ld.ell by linarith) r_univ_pos.le
      exact hmul2.trans hcoup
    -- Multiply by (2 C - k) / r > 0 and rearrange to Q_den(s) * h ≥ num(h_*(s))
    rw [hstar_fn, div_le_iff₀ hQden_pos]
    have hscale := mul_le_mul_of_nonneg_left h1 (div_pos h2Ck_pos r_univ_pos).le
    have hlhs_eq : (2 * C_univ - k_univ) / r_univ *
        (r_univ * (3 * s ^ 2 + (1 - 2 * s) * l_fn s sm.ld.h)) =
        (4 - 2 * s) * (C_univ - k_univ) * (1 - 2 * s) + 3 * (2 * C_univ - k_univ) * s ^ 2 -
        s * (1 - 2 * s) * sm.ld.h := by
      simp only [l_fn]; field_simp [r_univ_pos.ne', h2Ck_pos.ne']; ring
    have hrhs_eq : (2 * C_univ - k_univ) / r_univ * ((1 + s) ^ 2 * sm.ld.h) =
        Qden_fn s * sm.ld.h - s * (1 - 2 * s) * sm.ld.h := by
      simp only [Qden_fn]; field_simp [r_univ_pos.ne']; ring
    linarith
  -- Step 3: Slope monotonicity in ℓ and h
  have ⟨hGN1, hGN2⟩ := sm.upper_T_GN_le_zero
  have hslope2 : (51 / 50 : ℝ) <
      (gamma_univ + M_val s) * (1 - 2 * s) - 6 * M_val s * s -
        4 * M_val s * s / (2 * C_univ - k_univ) := by
    have h1 : (11 / 2 + 1) * (3 / 5 : ℝ) < (gamma_univ + M_val s) * (1 - 2 * s) := by
      simp only [gamma_univ]; nlinarith [hM.1]
    have h2 : 6 * M_val s * s < 6 * (6 / 5) * (1 / 5 : ℝ) := by nlinarith [hM.1, hM.2]
    have h3 : 4 * M_val s * s / (2 * C_univ - k_univ) <
        4 * (6 / 5) * (1 / 5 : ℝ) / (2 / 3 : ℝ) := by
      have hden_gt : (2 / 3 : ℝ) < 2 * C_univ - k_univ := by simp only [C_univ, k_univ]; norm_num
      have hnum_lt : 4 * M_val s * s < 4 * (6 / 5) * (1 / 5 : ℝ) := by nlinarith [hM.1, hM.2]
      have hstep1 : 4 * M_val s * s / (2 * C_univ - k_univ) <
          4 * (6 / 5) * (1 / 5 : ℝ) / (2 * C_univ - k_univ) :=
        div_lt_div_of_pos_right hnum_lt h2Ck_pos
      have hstep2 : 4 * (6 / 5) * (1 / 5 : ℝ) / (2 * C_univ - k_univ) ≤
          4 * (6 / 5) * (1 / 5 : ℝ) / (2 / 3 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_gt.le
      exact lt_of_lt_of_le hstep1 hstep2
    linarith
  have hslope1 : 0 < (gamma_univ + M_val s) * (1 - 2 * s) - 2 * M_val s * s := by
    have hnn1 : 0 ≤ 4 * M_val s * s := mul_nonneg (by linarith [hM.1]) hs0
    have hnn2 : 0 ≤ 4 * M_val s * s / (2 * C_univ - k_univ) := div_nonneg hnn1 h2Ck_pos.le
    linarith
  constructor
  · have hdiff : GN_val (N1_val s) s sm.ld.h - GN_val (N1_val s) s (hstar_fn s) =
        ((gamma_univ + M_val s) * (1 - 2 * s) - 2 * M_val s * s) * (sm.ld.h - hstar_fn s) := by
      simp only [GN_val, Delta_val]; ring
    have hnn : 0 ≤ ((gamma_univ + M_val s) * (1 - 2 * s) - 2 * M_val s * s) *
        (sm.ld.h - hstar_fn s) := mul_nonneg hslope1.le (sub_nonneg.mpr hh_ge)
    linarith
  · have hstep_l : GN_val (N2_val s sm.ld.h (l_fn s sm.ld.h)) s sm.ld.h ≤
        GN_val (N2_val s sm.ld.h sm.ld.ell) s sm.ld.h := by
      have hdiff : GN_val (N2_val s sm.ld.h sm.ld.ell) s sm.ld.h -
          GN_val (N2_val s sm.ld.h (l_fn s sm.ld.h)) s sm.ld.h =
          4 * M_val s * (sm.ld.ell - l_fn s sm.ld.h) := by
        simp only [GN_val, N2_val]; ring
      have hnn : 0 ≤ 4 * M_val s * (sm.ld.ell - l_fn s sm.ld.h) :=
        mul_nonneg (by linarith [hM.1]) (sub_nonneg.mpr hell_ge)
      linarith
    have hdiff_h : GN_val (N2_val s sm.ld.h (l_fn s sm.ld.h)) s sm.ld.h -
        GN_val (N2_val s (hstar_fn s) (l_fn s (hstar_fn s))) s (hstar_fn s) =
        ((gamma_univ + M_val s) * (1 - 2 * s) - 6 * M_val s * s -
          4 * M_val s * s / (2 * C_univ - k_univ)) * (sm.ld.h - hstar_fn s) := by
      simp only [GN_val, N2_val, Delta_val, l_fn]
      field_simp [h2Ck_pos.ne']; ring
    have hnn : 0 ≤ ((gamma_univ + M_val s) * (1 - 2 * s) - 6 * M_val s * s -
        4 * M_val s * s / (2 * C_univ - k_univ)) * (sm.ld.h - hstar_fn s) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hh_ge)
    linarith

end SMData

/-- Master Section 7.1-7.2 theorem: if `3 ≤ d` and `C_univ ≤ β(d)`, then there exists
`s ∈ [0, 1/5]` with both `G_{N₁}(s, h_*(s)) ≤ 0` and `G_{N₂}(s, h_*(s), l(h_*(s))) ≤ 0`. -/
theorem exists_s_GN_at_hstar_le_zero {d : ℕ} (hd : 3 ≤ d) (hbeta : C_univ ≤ beta d) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 / 5 ∧
      GN_val (N1_val s) s (hstar_fn s) ≤ 0 ∧
      GN_val (N2_val s (hstar_fn s) (l_fn s (hstar_fn s))) s (hstar_fn s) ≤ 0 := by
  obtain ⟨sm⟩ := exists_SMData hd hbeta
  exact ⟨sm.ld.s, sm.ld.hs_nn, sm.hs_le_one_fifth, sm.GN_at_hstar_le_zero⟩

end SecondMomentCore

end TranspositionAlpha
