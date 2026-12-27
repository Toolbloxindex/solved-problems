module

public import BerestyckiRomik.FormalResidues

@[expose] public section

open Finset PowerSeries

namespace BerestyckiRomik

noncomputable section

/-!
# Lemma 3: The Three Formal Residue / Coefficient Identities (eqs. 4, 5, 6, 7, 9, 10)

Proves all three identities of Lemma 3 in `DYADIC-KERNEL.md`:
- `lemma3_pos_int` (eq. 5): complete-sum vanishing for all integers `r ≥ 2`.
- `lemma3_half_int` (eq. 6): half-integer sum evaluation for all integers `t ≥ 1`.
- `lemma3_neg_int` (eq. 7): negative-integer sum evaluation for all integers `s ≥ 1`.
-/

/-- Explicit coefficient table for `B_a(U)` (columns 0..4, rows `i = 0..3`). -/
def B_row_coeff : Fin 4 → Fin 5 → ℚ
  | ⟨0, _⟩, ⟨0, _⟩ => -8
  | ⟨0, _⟩, ⟨1, _⟩ => -26
  | ⟨0, _⟩, ⟨2, _⟩ => -30
  | ⟨0, _⟩, ⟨3, _⟩ => -14
  | ⟨0, _⟩, ⟨4, _⟩ => -2
  | ⟨1, _⟩, ⟨0, _⟩ => 8
  | ⟨1, _⟩, ⟨1, _⟩ => 49 / 2
  | ⟨1, _⟩, ⟨2, _⟩ => 27
  | ⟨1, _⟩, ⟨3, _⟩ => 25 / 2
  | ⟨1, _⟩, ⟨4, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => -8
  | ⟨2, _⟩, ⟨1, _⟩ => -49 / 2
  | ⟨2, _⟩, ⟨2, _⟩ => -111 / 4
  | ⟨2, _⟩, ⟨3, _⟩ => -53 / 4
  | ⟨2, _⟩, ⟨4, _⟩ => -2
  | ⟨3, _⟩, ⟨0, _⟩ => 8
  | ⟨3, _⟩, ⟨1, _⟩ => 55 / 2
  | ⟨3, _⟩, ⟨2, _⟩ => 225 / 8
  | ⟨3, _⟩, ⟨3, _⟩ => 103 / 8
  | ⟨3, _⟩, ⟨4, _⟩ => 2

/-- Explicit coefficient table for `L_a(U)` (columns 0..4, rows `i = 0..3`). -/
def L_row_coeff : Fin 4 → Fin 5 → ℚ
  | ⟨0, _⟩, ⟨0, _⟩ => 2
  | ⟨0, _⟩, ⟨1, _⟩ => 8
  | ⟨0, _⟩, ⟨2, _⟩ => 12
  | ⟨0, _⟩, ⟨3, _⟩ => 8
  | ⟨0, _⟩, ⟨4, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩ => -2
  | ⟨1, _⟩, ⟨1, _⟩ => -19 / 2
  | ⟨1, _⟩, ⟨2, _⟩ => -15
  | ⟨1, _⟩, ⟨3, _⟩ => -19 / 2
  | ⟨1, _⟩, ⟨4, _⟩ => -2
  | ⟨2, _⟩, ⟨0, _⟩ => 2
  | ⟨2, _⟩, ⟨1, _⟩ => 8
  | ⟨2, _⟩, ⟨2, _⟩ => 51 / 4
  | ⟨2, _⟩, ⟨3, _⟩ => 35 / 4
  | ⟨2, _⟩, ⟨4, _⟩ => 2
  | ⟨3, _⟩, ⟨0, _⟩ => -2
  | ⟨3, _⟩, ⟨1, _⟩ => -19 / 2
  | ⟨3, _⟩, ⟨2, _⟩ => -117 / 8
  | ⟨3, _⟩, ⟨3, _⟩ => -73 / 8
  | ⟨3, _⟩, ⟨4, _⟩ => -2

/-- Coefficient `[U^k] B_a(U)`. -/
def B_coeff (a : ℚ) (k : Fin 5) : ℚ :=
  ∑ i : Fin 4, xCoeff a i * B_row_coeff i k

/-- Coefficient `[U^k] L_a(U)`. -/
def L_coeff (a : ℚ) (k : Fin 5) : ℚ :=
  ∑ i : Fin 4, xCoeff a i * L_row_coeff i k

private lemma eq_of_scale_eq {R : Type*} [CommRing R] [Algebra ℚ R] (c : ℚ) (hc : c ≠ 0)
    {x y : R} (h : algebraMap ℚ R c * x = algebraMap ℚ R c * y) : x = y := by
  have hinv : algebraMap ℚ R c⁻¹ * algebraMap ℚ R c = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  calc
    x = 1 * x := (one_mul x).symm
    _ = (algebraMap ℚ R c⁻¹ * algebraMap ℚ R c) * x := by rw [hinv]
    _ = algebraMap ℚ R c⁻¹ * (algebraMap ℚ R c * x) := by ring
    _ = algebraMap ℚ R c⁻¹ * (algebraMap ℚ R c * y) := by rw [h]
    _ = (algebraMap ℚ R c⁻¹ * algebraMap ℚ R c) * y := by ring
    _ = y := by rw [hinv, one_mul]

private lemma alg_mul_int {R : Type*} [CommRing R] [Algebra ℚ R] (p q : ℚ) (n : ℤ)
    (h : p * q = (n : ℚ)) :
    algebraMap ℚ R p * algebraMap ℚ R q = (n : R) := by
  rw [← map_mul, h, map_intCast]

private lemma alg_mul3_int {R : Type*} [CommRing R] [Algebra ℚ R] (p q r : ℚ) (n : ℤ)
    (h : p * (q * r) = (n : ℚ)) :
    algebraMap ℚ R p * (algebraMap ℚ R q * algebraMap ℚ R r) = (n : R) := by
  rw [← map_mul, ← map_mul, h, map_intCast]

private lemma pRec_explicit_0 : pRec 0 = Polynomial.C 2 - Polynomial.X := rfl

private lemma pRec_explicit_1 :
    pRec 1 = Polynomial.C (-2) - Polynomial.X - Polynomial.C (1 / 2) * Polynomial.X ^ 2 := by
  apply Polynomial.funext; intro x
  simp only [pRec, Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero, Nat.cast_zero]
  ring

private lemma pRec_explicit_2 :
    pRec 2 = Polynomial.C 2 + Polynomial.C 3 * Polynomial.X -
      Polynomial.C (1 / 4) * Polynomial.X ^ 3 := by
  have h1 := pRec_explicit_1
  have hd1 : Polynomial.derivative (pRec 1) = Polynomial.C (-1) - Polynomial.X := by
    rw [h1]
    apply Polynomial.funext; intro x
    simp only [Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_zero]
    ring
  change (1 + Polynomial.X) * (Polynomial.X * Polynomial.derivative (pRec 1) - pRec 1) +
      Polynomial.C ((1 / 2 : ℚ) - (1 : ℕ)) * Polynomial.X * pRec 1 = _
  rw [hd1, h1]
  apply Polynomial.funext; intro x
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Nat.cast_one]
  ring

private lemma pRec_explicit_3 :
    pRec 3 = Polynomial.C (-2) - Polynomial.C 5 * Polynomial.X -
      Polynomial.C (9 / 2) * Polynomial.X ^ 2 - Polynomial.C (1 / 2) * Polynomial.X ^ 3 -
      Polynomial.C (1 / 8) * Polynomial.X ^ 4 := by
  have h2 := pRec_explicit_2
  have hd2 : Polynomial.derivative (pRec 2) =
      Polynomial.C 3 - Polynomial.C (3 / 4) * Polynomial.X ^ 2 := by
    rw [h2]
    apply Polynomial.funext; intro x
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero]
    ring
  change (1 + Polynomial.X) * (Polynomial.X * Polynomial.derivative (pRec 2) - pRec 2) +
      Polynomial.C ((1 / 2 : ℚ) - (2 : ℕ)) * Polynomial.X * pRec 2 = _
  rw [hd2, h2]
  apply Polynomial.funext; intro x
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Nat.cast_ofNat]
  ring

private lemma Q_row_poly_0 :
    (1 + Polynomial.X) ^ 3 * pRec 0 =
      Polynomial.C 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 3 * Polynomial.X ^ 2 -
        Polynomial.X ^ 3 - Polynomial.X ^ 4 := by
  rw [pRec_explicit_0]
  apply Polynomial.funext; intro x
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  ring

private lemma Q_row_poly_1 :
    (1 + Polynomial.X) ^ 2 * pRec 1 =
      Polynomial.C (-2) - Polynomial.C 5 * Polynomial.X - Polynomial.C (9 / 2) * Polynomial.X ^ 2 -
        Polynomial.C 2 * Polynomial.X ^ 3 - Polynomial.C (1 / 2) * Polynomial.X ^ 4 := by
  rw [pRec_explicit_1]
  apply Polynomial.funext; intro x
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  ring

private lemma Q_row_poly_2 :
    (1 + Polynomial.X) ^ 1 * pRec 2 =
      Polynomial.C 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 3 * Polynomial.X ^ 2 -
        Polynomial.C (1 / 4) * Polynomial.X ^ 3 - Polynomial.C (1 / 4) * Polynomial.X ^ 4 := by
  rw [pRec_explicit_2]
  apply Polynomial.funext; intro x
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  ring

private lemma Q_row_poly_3 :
    (1 + Polynomial.X) ^ 0 * pRec 3 =
      Polynomial.C (-2) - Polynomial.C 5 * Polynomial.X -
        Polynomial.C (9 / 2) * Polynomial.X ^ 2 - Polynomial.C (1 / 2) * Polynomial.X ^ 3 -
        Polynomial.C (1 / 8) * Polynomial.X ^ 4 := by
  rw [pRec_explicit_3]
  apply Polynomial.funext; intro x
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  ring

/-! ### Algebraic decomposition identities for Substitutions 1 and 2 -/

private lemma fin5_val_3 : ((3 : Fin 5) : ℕ) = 3 := rfl
private lemma fin5_val_4 : ((4 : Fin 5) : ℕ) = 4 := rfl

/-- **Substitution 1 algebraic identity** (table rows 0..3):
In any commutative `ℚ`-algebra, if `z^2 = 1 + u * z`, then
`P_a^*(z^4 - z^2) = z^9 * ((1/2) u B_a(u^2) + (1/2) (2z - u) L_a(u^2))`. -/
lemma P_star_subst1 {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℚ) {z u : R}
    (hz2 : z ^ 2 = 1 + u * z) :
    Polynomial.aeval (z ^ 4 - z ^ 2) (P_star a) =
      z ^ 9 *
        (algebraMap ℚ R (1 / 2) * u *
            (∑ k : Fin 5, algebraMap ℚ R (B_coeff a k) * (u ^ 2) ^ (k : ℕ)) +
          algebraMap ℚ R (1 / 2) * (2 * z - u) *
            (∑ k : Fin 5, algebraMap ℚ R (L_coeff a k) * (u ^ 2) ^ (k : ℕ))) := by
  have hv : z ^ 4 - z ^ 2 = u ^ 2 + (u ^ 3 + u) * z := by
    calc z ^ 4 - z ^ 2 = z ^ 2 * (z ^ 2 - 1) := by ring
      _ = (1 + u * z) * (u * z) := by rw [hz2]; ring
      _ = u * z + u ^ 2 * z ^ 2 := by ring
      _ = u * z + u ^ 2 * (1 + u * z) := by rw [hz2]
      _ = u ^ 2 + (u ^ 3 + u) * z := by ring
  have hmul : ∀ A B C D : R,
      (A + B * z) * (C + D * z) = (A * C + B * D) + (A * D + B * C + B * D * u) * z := by
    intro A B C D
    calc (A + B * z) * (C + D * z) = A * C + (A * D + B * C) * z + B * D * z ^ 2 := by ring
      _ = A * C + (A * D + B * C) * z + B * D * (1 + u * z) := by rw [hz2]
      _ = (A * C + B * D) + (A * D + B * C + B * D * u) * z := by ring
  have hz4 : z ^ 4 = (u ^ 2 + 1) + (u ^ 3 + 2 * u) * z := by
    calc z ^ 4 = z ^ 2 * z ^ 2 := by ring
      _ = (1 + u * z) * (1 + u * z) := by rw [hz2]
      _ = (u ^ 2 + 1) + (u ^ 3 + 2 * u) * z := by rw [hmul]; ring
  have hz8 : z ^ 8 = (u ^ 6 + 5 * u ^ 4 + 6 * u ^ 2 + 1) +
      (u ^ 7 + 6 * u ^ 5 + 10 * u ^ 3 + 4 * u) * z := by
    calc z ^ 8 = z ^ 4 * z ^ 4 := by ring
      _ = ((u ^ 2 + 1) + (u ^ 3 + 2 * u) * z) * ((u ^ 2 + 1) + (u ^ 3 + 2 * u) * z) := by rw [hz4]
      _ = _ := by rw [hmul]; ring
  have hz9 : z ^ 9 = (u ^ 7 + 6 * u ^ 5 + 10 * u ^ 3 + 4 * u) +
      (u ^ 8 + 7 * u ^ 6 + 15 * u ^ 4 + 10 * u ^ 2 + 1) * z := by
    calc z ^ 9 = z ^ 8 * (0 + 1 * z) := by ring
      _ = _ := by rw [hz8, hmul]; ring
  set v : R := z ^ 4 - z ^ 2
  have hv2 : v ^ 2 = (u ^ 6 + 3 * u ^ 4 + u ^ 2) + (u ^ 7 + 4 * u ^ 5 + 3 * u ^ 3) * z := by
    calc v ^ 2 = v * v := by ring
      _ = (u ^ 2 + (u ^ 3 + u) * z) * (u ^ 2 + (u ^ 3 + u) * z) := by rw [hv]
      _ = _ := by rw [hmul]; ring
  have hv3 : v ^ 3 = (u ^ 10 + 6 * u ^ 8 + 10 * u ^ 6 + 4 * u ^ 4) +
      (u ^ 11 + 7 * u ^ 9 + 15 * u ^ 7 + 10 * u ^ 5 + u ^ 3) * z := by
    calc v ^ 3 = v ^ 2 * v := by ring
      _ = _ := by rw [hv2, hv, hmul]; ring
  have hv4 : v ^ 4 =
      (u ^ 14 + 9 * u ^ 12 + 28 * u ^ 10 + 35 * u ^ 8 + 15 * u ^ 6 + u ^ 4) +
      (u ^ 15 + 10 * u ^ 13 + 36 * u ^ 11 + 56 * u ^ 9 + 35 * u ^ 7 + 6 * u ^ 5) * z := by
    calc v ^ 4 = v ^ 2 * v ^ 2 := by ring
      _ = _ := by rw [hv2, hmul]; ring
  have hrow : ∀ i : Fin 4,
      Polynomial.aeval v ((1 + Polynomial.X) ^ (3 - (i : ℕ)) * pRec i) =
        z ^ 9 *
          (algebraMap ℚ R (1 / 2) * u *
              (∑ k : Fin 5, algebraMap ℚ R (B_row_coeff i k) * (u ^ 2) ^ (k : ℕ)) +
            algebraMap ℚ R (1 / 2) * (2 * z - u) *
              (∑ k : Fin 5, algebraMap ℚ R (L_row_coeff i k) * (u ^ 2) ^ (k : ℕ))) := by
    intro i
    apply eq_of_scale_eq (16 : ℚ) (by norm_num)
    fin_cases i <;> dsimp only
    · rw [Q_row_poly_0]
      simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Fin.sum_univ_five, B_row_coeff, L_row_coeff, Fin.val_zero, Fin.val_one, Fin.val_two,
        fin5_val_3, fin5_val_4]
      have hlhs : algebraMap ℚ R 16 *
          (algebraMap ℚ R 2 + algebraMap ℚ R 5 * v + algebraMap ℚ R 3 * v ^ 2 - v ^ 3 - v ^ 4) =
          32 + 80 * v + 48 * v ^ 2 - 16 * v ^ 3 - 16 * v ^ 4 := by
        simp only [map_ofNat]; ring
      have hrhs : algebraMap ℚ R 16 * (z ^ 9 *
          (algebraMap ℚ R (1 / 2) * u *
              (algebraMap ℚ R (-8) * (u ^ 2) ^ 0 + algebraMap ℚ R (-26) * (u ^ 2) ^ 1 +
                algebraMap ℚ R (-30) * (u ^ 2) ^ 2 + algebraMap ℚ R (-14) * (u ^ 2) ^ 3 +
                algebraMap ℚ R (-2) * (u ^ 2) ^ 4) +
            algebraMap ℚ R (1 / 2) * (2 * z - u) *
              (algebraMap ℚ R 2 * (u ^ 2) ^ 0 + algebraMap ℚ R 8 * (u ^ 2) ^ 1 +
                algebraMap ℚ R 12 * (u ^ 2) ^ 2 + algebraMap ℚ R 8 * (u ^ 2) ^ 3 +
                algebraMap ℚ R 2 * (u ^ 2) ^ 4))) =
          z ^ 9 *
            ((-80 * u - 272 * u ^ 3 - 336 * u ^ 5 - 176 * u ^ 7 - 32 * u ^ 9) +
              (32 + 128 * u ^ 2 + 192 * u ^ 4 + 128 * u ^ 6 + 32 * u ^ 8) * z) := by
        have h162 : algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2) = (8 : R) := by
          simpa using alg_mul_int (R := R) 16 (1 / 2) 8 (by norm_num)
        calc _ = z ^ 9 * ((algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) *
              (u * (algebraMap ℚ R (-8) + algebraMap ℚ R (-26) * u ^ 2 +
                  algebraMap ℚ R (-30) * u ^ 4 + algebraMap ℚ R (-14) * u ^ 6 +
                  algebraMap ℚ R (-2) * u ^ 8) +
                (2 * z - u) * (algebraMap ℚ R 2 + algebraMap ℚ R 8 * u ^ 2 +
                  algebraMap ℚ R 12 * u ^ 4 + algebraMap ℚ R 8 * u ^ 6 +
                  algebraMap ℚ R 2 * u ^ 8))) := by ring
          _ = _ := by rw [h162]; simp only [map_neg, map_ofNat]; ring
      rw [hlhs, hrhs, hv4, hv3, hv2, hv, hz9, hmul]; ring
    · rw [Q_row_poly_1]
      simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Fin.sum_univ_five, B_row_coeff, L_row_coeff, Fin.val_zero, Fin.val_one, Fin.val_two,
        fin5_val_3, fin5_val_4]
      have hlhs : algebraMap ℚ R 16 *
          (algebraMap ℚ R (-2) - algebraMap ℚ R 5 * v - algebraMap ℚ R (9 / 2) * v ^ 2 -
            algebraMap ℚ R 2 * v ^ 3 - algebraMap ℚ R (1 / 2) * v ^ 4) =
          -32 - 80 * v - 72 * v ^ 2 - 32 * v ^ 3 - 8 * v ^ 4 := by
        have h92 : algebraMap ℚ R 16 * algebraMap ℚ R (9 / 2) = 72 := by
          simpa using alg_mul_int (R := R) 16 (9 / 2) 72 (by norm_num)
        have h12 : algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2) = 8 := by
          simpa using alg_mul_int (R := R) 16 (1 / 2) 8 (by norm_num)
        calc _ = algebraMap ℚ R 16 * algebraMap ℚ R (-2) -
              algebraMap ℚ R 16 * algebraMap ℚ R 5 * v -
              (algebraMap ℚ R 16 * algebraMap ℚ R (9 / 2)) * v ^ 2 -
              algebraMap ℚ R 16 * algebraMap ℚ R 2 * v ^ 3 -
              (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * v ^ 4 := by ring
          _ = _ := by rw [h92, h12]; simp only [map_neg, map_ofNat]; ring
      have hrhs : algebraMap ℚ R 16 * (z ^ 9 *
          (algebraMap ℚ R (1 / 2) * u *
              (algebraMap ℚ R 8 * (u ^ 2) ^ 0 + algebraMap ℚ R (49 / 2) * (u ^ 2) ^ 1 +
                algebraMap ℚ R 27 * (u ^ 2) ^ 2 + algebraMap ℚ R (25 / 2) * (u ^ 2) ^ 3 +
                algebraMap ℚ R 2 * (u ^ 2) ^ 4) +
            algebraMap ℚ R (1 / 2) * (2 * z - u) *
              (algebraMap ℚ R (-2) * (u ^ 2) ^ 0 + algebraMap ℚ R (-19 / 2) * (u ^ 2) ^ 1 +
                algebraMap ℚ R (-15) * (u ^ 2) ^ 2 + algebraMap ℚ R (-19 / 2) * (u ^ 2) ^ 3 +
                algebraMap ℚ R (-2) * (u ^ 2) ^ 4))) =
          z ^ 9 *
            ((80 * u + 272 * u ^ 3 + 336 * u ^ 5 + 176 * u ^ 7 + 32 * u ^ 9) +
              (-32 - 152 * u ^ 2 - 240 * u ^ 4 - 152 * u ^ 6 - 32 * u ^ 8) * z) := by
        have c1 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (49 / 2)) = 196 := by
          simpa using alg_mul3_int (R := R) 16 (1 / 2) (49 / 2) 196 (by norm_num)
        have c2 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (25 / 2)) = 100 := by
          simpa using alg_mul3_int (R := R) 16 (1 / 2) (25 / 2) 100 (by norm_num)
        have c3 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (-19 / 2)) = -76 := by
          simpa using alg_mul3_int (R := R) 16 (1 / 2) (-19 / 2) (-76) (by norm_num)
        have c4 : algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2) = 8 := by
          simpa using alg_mul_int (R := R) 16 (1 / 2) 8 (by norm_num)
        calc _ = z ^ 9 * (u * ((algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * algebraMap ℚ R 8 +
                (algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (49 / 2))) * u ^ 2 +
                (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * algebraMap ℚ R 27 * u ^ 4 +
                (algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (25 / 2))) * u ^ 6 +
                (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * algebraMap ℚ R 2 * u ^ 8) +
              (2 * z - u) * ((algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * algebraMap ℚ R (-2) +
                (algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (-19 / 2))) * u ^ 2 +
                (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * algebraMap ℚ R (-15) * u ^ 4 +
                (algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (-19 / 2))) * u ^ 6 +
                (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * algebraMap ℚ R (-2) * u ^ 8)) := by ring
          _ = _ := by rw [c1, c2, c3, c4]; simp only [map_neg, map_ofNat]; ring
      rw [hlhs, hrhs, hv4, hv3, hv2, hv, hz9, hmul]; ring
    · rw [Q_row_poly_2]
      simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Fin.sum_univ_five, B_row_coeff, L_row_coeff, Fin.val_zero, Fin.val_one, Fin.val_two,
        fin5_val_3, fin5_val_4]
      have hlhs : algebraMap ℚ R 16 *
          (algebraMap ℚ R 2 + algebraMap ℚ R 5 * v + algebraMap ℚ R 3 * v ^ 2 -
            algebraMap ℚ R (1 / 4) * v ^ 3 - algebraMap ℚ R (1 / 4) * v ^ 4) =
          32 + 80 * v + 48 * v ^ 2 - 4 * v ^ 3 - 4 * v ^ 4 := by
        have h14 : algebraMap ℚ R 16 * algebraMap ℚ R (1 / 4) = 4 := by
          simpa using alg_mul_int (R := R) 16 (1 / 4) 4 (by norm_num)
        calc _ = algebraMap ℚ R 16 * algebraMap ℚ R 2 +
              algebraMap ℚ R 16 * algebraMap ℚ R 5 * v +
              algebraMap ℚ R 16 * algebraMap ℚ R 3 * v ^ 2 -
              (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 4)) * v ^ 3 -
              (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 4)) * v ^ 4 := by ring
          _ = _ := by rw [h14]; simp only [map_ofNat]; ring
      have hrhs : algebraMap ℚ R 16 * (z ^ 9 *
          (algebraMap ℚ R (1 / 2) * u *
              (algebraMap ℚ R (-8) * (u ^ 2) ^ 0 + algebraMap ℚ R (-49 / 2) * (u ^ 2) ^ 1 +
                algebraMap ℚ R (-111 / 4) * (u ^ 2) ^ 2 + algebraMap ℚ R (-53 / 4) * (u ^ 2) ^ 3 +
                algebraMap ℚ R (-2) * (u ^ 2) ^ 4) +
            algebraMap ℚ R (1 / 2) * (2 * z - u) *
              (algebraMap ℚ R 2 * (u ^ 2) ^ 0 + algebraMap ℚ R 8 * (u ^ 2) ^ 1 +
                algebraMap ℚ R (51 / 4) * (u ^ 2) ^ 2 + algebraMap ℚ R (35 / 4) * (u ^ 2) ^ 3 +
                algebraMap ℚ R 2 * (u ^ 2) ^ 4))) =
          z ^ 9 *
            ((-80 * u - 260 * u ^ 3 - 324 * u ^ 5 - 176 * u ^ 7 - 32 * u ^ 9) +
              (32 + 128 * u ^ 2 + 204 * u ^ 4 + 140 * u ^ 6 + 32 * u ^ 8) * z) := by
        have c1 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (-49 / 2)) = -196 := by
          simpa using alg_mul3_int (R := R) 16 (1 / 2) (-49 / 2) (-196) (by norm_num)
        have c2 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (-111 / 4)) = -222 := by
          simpa using alg_mul3_int (R := R) 16 (1 / 2) (-111 / 4) (-222) (by norm_num)
        have c3 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (-53 / 4)) = -106 := by
          simpa using alg_mul3_int (R := R) 16 (1 / 2) (-53 / 4) (-106) (by norm_num)
        have c4 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (51 / 4)) = 102 := by
          simpa using alg_mul3_int (R := R) 16 (1 / 2) (51 / 4) 102 (by norm_num)
        have c5 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (35 / 4)) = 70 := by
          simpa using alg_mul3_int (R := R) 16 (1 / 2) (35 / 4) 70 (by norm_num)
        have c6 : algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2) = 8 := by
          simpa using alg_mul_int (R := R) 16 (1 / 2) 8 (by norm_num)
        calc _ = z ^ 9 * (u * ((algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * algebraMap ℚ R (-8) +
                (algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (-49 / 2))) * u ^ 2 +
                (algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (-111 / 4))) * u ^ 4 +
                (algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (-53 / 4))) * u ^ 6 +
                (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * algebraMap ℚ R (-2) * u ^ 8) +
              (2 * z - u) * ((algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * algebraMap ℚ R 2 +
                (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * algebraMap ℚ R 8 * u ^ 2 +
                (algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (51 / 4))) * u ^ 4 +
                (algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (35 / 4))) * u ^ 6 +
                (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * algebraMap ℚ R 2 * u ^ 8)) := by ring
          _ = _ := by rw [c1, c2, c3, c4, c5, c6]; simp only [map_neg, map_ofNat]; ring
      rw [hlhs, hrhs, hv4, hv3, hv2, hv, hz9, hmul]; ring
    · rw [Q_row_poly_3]
      simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Fin.sum_univ_five, B_row_coeff, L_row_coeff, Fin.val_zero, Fin.val_one, Fin.val_two,
        fin5_val_3, fin5_val_4]
      have hlhs : algebraMap ℚ R 16 *
          (algebraMap ℚ R (-2) - algebraMap ℚ R 5 * v - algebraMap ℚ R (9 / 2) * v ^ 2 -
            algebraMap ℚ R (1 / 2) * v ^ 3 - algebraMap ℚ R (1 / 8) * v ^ 4) =
          -32 - 80 * v - 72 * v ^ 2 - 8 * v ^ 3 - 2 * v ^ 4 := by
        have h92 : algebraMap ℚ R 16 * algebraMap ℚ R (9 / 2) = 72 := by
          simpa using alg_mul_int (R := R) 16 (9 / 2) 72 (by norm_num)
        have h12 : algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2) = 8 := by
          simpa using alg_mul_int (R := R) 16 (1 / 2) 8 (by norm_num)
        have h18 : algebraMap ℚ R 16 * algebraMap ℚ R (1 / 8) = 2 := by
          simpa using alg_mul_int (R := R) 16 (1 / 8) 2 (by norm_num)
        calc _ = algebraMap ℚ R 16 * algebraMap ℚ R (-2) -
              algebraMap ℚ R 16 * algebraMap ℚ R 5 * v -
              (algebraMap ℚ R 16 * algebraMap ℚ R (9 / 2)) * v ^ 2 -
              (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * v ^ 3 -
              (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 8)) * v ^ 4 := by ring
          _ = _ := by rw [h92, h12, h18]; simp only [map_neg, map_ofNat]; ring
      have hrhs : algebraMap ℚ R 16 * (z ^ 9 *
          (algebraMap ℚ R (1 / 2) * u *
              (algebraMap ℚ R 8 * (u ^ 2) ^ 0 + algebraMap ℚ R (55 / 2) * (u ^ 2) ^ 1 +
                algebraMap ℚ R (225 / 8) * (u ^ 2) ^ 2 + algebraMap ℚ R (103 / 8) * (u ^ 2) ^ 3 +
                algebraMap ℚ R 2 * (u ^ 2) ^ 4) +
            algebraMap ℚ R (1 / 2) * (2 * z - u) *
              (algebraMap ℚ R (-2) * (u ^ 2) ^ 0 + algebraMap ℚ R (-19 / 2) * (u ^ 2) ^ 1 +
                algebraMap ℚ R (-117 / 8) * (u ^ 2) ^ 2 + algebraMap ℚ R (-73 / 8) * (u ^ 2) ^ 3 +
                algebraMap ℚ R (-2) * (u ^ 2) ^ 4))) =
          z ^ 9 *
            ((80 * u + 296 * u ^ 3 + 342 * u ^ 5 + 176 * u ^ 7 + 32 * u ^ 9) +
              (-32 - 152 * u ^ 2 - 234 * u ^ 4 - 146 * u ^ 6 - 32 * u ^ 8) * z) := by
        have c1 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (55 / 2)) = 220 := by
          simpa using alg_mul3_int (R := R) 16 (1 / 2) (55 / 2) 220 (by norm_num)
        have c2 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (225 / 8)) = 225 := by
          simpa using alg_mul3_int (R := R) 16 (1 / 2) (225 / 8) 225 (by norm_num)
        have c3 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (103 / 8)) = 103 := by
          simpa using alg_mul3_int (R := R) 16 (1 / 2) (103 / 8) 103 (by norm_num)
        have c4 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (-19 / 2)) = -76 := by
          simpa using alg_mul3_int (R := R) 16 (1 / 2) (-19 / 2) (-76) (by norm_num)
        have c5 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (-117 / 8)) = -117 := by
          simpa using alg_mul3_int (R := R) 16 (1 / 2) (-117 / 8) (-117) (by norm_num)
        have c6 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (-73 / 8)) = -73 := by
          simpa using alg_mul3_int (R := R) 16 (1 / 2) (-73 / 8) (-73) (by norm_num)
        have c7 : algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2) = 8 := by
          simpa using alg_mul_int (R := R) 16 (1 / 2) 8 (by norm_num)
        calc _ = z ^ 9 * (u * ((algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * algebraMap ℚ R 8 +
                (algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (55 / 2))) * u ^ 2 +
                (algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (225 / 8))) * u ^ 4 +
                (algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (103 / 8))) * u ^ 6 +
                (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * algebraMap ℚ R 2 * u ^ 8) +
              (2 * z - u) * ((algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * algebraMap ℚ R (-2) +
                (algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (-19 / 2))) * u ^ 2 +
                (algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (-117 / 8))) * u ^ 4 +
                (algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (-73 / 8))) * u ^ 6 +
                (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * algebraMap ℚ R (-2) * u ^ 8)) := by ring
          _ = _ := by rw [c1, c2, c3, c4, c5, c6, c7]; simp only [map_neg, map_ofNat]; ring
      rw [hlhs, hrhs, hv4, hv3, hv2, hv, hz9, hmul]; ring
  unfold P_star
  rw [map_sum]
  have hsum_lhs :
      ∑ i : Fin 4, Polynomial.aeval v
          (Polynomial.C (xCoeff a i) * (1 + Polynomial.X) ^ (3 - (i : ℕ)) * pRec i) =
      ∑ i : Fin 4, algebraMap ℚ R (xCoeff a i) *
        Polynomial.aeval v ((1 + Polynomial.X) ^ (3 - (i : ℕ)) * pRec i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, map_mul, Polynomial.aeval_C]
  rw [hsum_lhs]
  simp_rw [hrow]
  simp only [B_coeff, L_coeff, map_sum, map_mul]
  have hswap1 : ∑ k : Fin 5, (∑ i : Fin 4, algebraMap ℚ R (xCoeff a i) *
        algebraMap ℚ R (B_row_coeff i k)) * (u ^ 2) ^ (k : ℕ) =
      ∑ i : Fin 4, algebraMap ℚ R (xCoeff a i) *
        ∑ k : Fin 5, algebraMap ℚ R (B_row_coeff i k) * (u ^ 2) ^ (k : ℕ) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hswap2 : ∑ k : Fin 5, (∑ i : Fin 4, algebraMap ℚ R (xCoeff a i) *
        algebraMap ℚ R (L_row_coeff i k)) * (u ^ 2) ^ (k : ℕ) =
      ∑ i : Fin 4, algebraMap ℚ R (xCoeff a i) *
        ∑ k : Fin 5, algebraMap ℚ R (L_row_coeff i k) * (u ^ 2) ^ (k : ℕ) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hswap1, hswap2]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Substitution 2 algebraic identity** (eq. 9 of `DYADIC-KERNEL.md`):
In any commutative `ℚ`-algebra, if `z^2 = z - u` and `z * z_inv = 1`, then
`z^9 * P_a^*((1 - z) * z_inv^2) = -(1/2) * B_tilde_a(u) + (1/2) * (2z - 1) * L_tilde_a(u)`. -/
lemma P_star_subst2 {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℚ) {z z_inv u : R}
    (hz2 : z ^ 2 = z - u) (hinv : z * z_inv = 1) :
    z ^ 9 * Polynomial.aeval ((1 - z) * z_inv ^ 2) (P_star a) =
      algebraMap ℚ R (-1 / 2) *
          (∑ k : Fin 5, algebraMap ℚ R ((-1 : ℚ) ^ (k : ℕ) * B_coeff a k) * u ^ (4 - (k : ℕ))) +
        algebraMap ℚ R (1 / 2) * (2 * z - 1) *
          (∑ k : Fin 5, algebraMap ℚ R ((-1 : ℚ) ^ (k : ℕ) * L_coeff a k) * u ^ (4 - (k : ℕ))) := by
  have hz_cancel : ∀ k : ℕ, k ≤ 4 →
      z ^ 9 * ((1 - z) * z_inv ^ 2) ^ k = (1 - z) ^ k * z ^ (9 - 2 * k) := by
    intro k hk
    rw [mul_pow, ← pow_mul]
    have hsplit : z ^ 9 = z ^ (9 - 2 * k) * z ^ (2 * k) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit]
    have hzz : z ^ (2 * k) * z_inv ^ (2 * k) = 1 := by
      rw [← mul_pow, hinv, one_pow]
    calc
      z ^ (9 - 2 * k) * z ^ (2 * k) * ((1 - z) ^ k * z_inv ^ (2 * k))
          = (1 - z) ^ k * z ^ (9 - 2 * k) * (z ^ (2 * k) * z_inv ^ (2 * k)) := by ring
      _ = (1 - z) ^ k * z ^ (9 - 2 * k) := by rw [hzz, mul_one]
  have hz3 : z ^ 3 = -u + (1 - u) * z := by
    calc z ^ 3 = z ^ 2 * z := by ring
      _ = (z - u) * z := by rw [hz2]
      _ = z ^ 2 - u * z := by ring
      _ = (z - u) - u * z := by rw [hz2]
      _ = -u + (1 - u) * z := by ring
  have hstep : ∀ A B : R, (A + B * z) * z = (-B * u) + (A + B) * z := by
    intro A B
    calc (A + B * z) * z = A * z + B * z ^ 2 := by ring
      _ = A * z + B * (z - u) := by rw [hz2]
      _ = (-B * u) + (A + B) * z := by ring
  have hz4 : z ^ 4 = (u ^ 2 - u) + (1 - 2 * u) * z := by
    calc z ^ 4 = z ^ 3 * z := by ring
      _ = _ := by rw [hz3, hstep]; ring
  have hz5 : z ^ 5 = (2 * u ^ 2 - u) + (u ^ 2 - 3 * u + 1) * z := by
    calc z ^ 5 = z ^ 4 * z := by ring
      _ = _ := by rw [hz4, hstep]; ring
  have hz6 : z ^ 6 = (-u ^ 3 + 3 * u ^ 2 - u) + (3 * u ^ 2 - 4 * u + 1) * z := by
    calc z ^ 6 = z ^ 5 * z := by ring
      _ = _ := by rw [hz5, hstep]; ring
  have hz7 : z ^ 7 = (-3 * u ^ 3 + 4 * u ^ 2 - u) + (-u ^ 3 + 6 * u ^ 2 - 5 * u + 1) * z := by
    calc z ^ 7 = z ^ 6 * z := by ring
      _ = _ := by rw [hz6, hstep]; ring
  have hz8 : z ^ 8 = (u ^ 4 - 6 * u ^ 3 + 5 * u ^ 2 - u) +
      (-4 * u ^ 3 + 10 * u ^ 2 - 6 * u + 1) * z := by
    calc z ^ 8 = z ^ 7 * z := by ring
      _ = _ := by rw [hz7, hstep]; ring
  have hz9 : z ^ 9 = (4 * u ^ 4 - 10 * u ^ 3 + 6 * u ^ 2 - u) +
      (u ^ 4 - 10 * u ^ 3 + 15 * u ^ 2 - 7 * u + 1) * z := by
    calc z ^ 9 = z ^ 8 * z := by ring
      _ = _ := by rw [hz8, hstep]; ring
  have h1z : ∀ A B : R, (1 - z) * (A + B * z) = (A + B * u) + (-A) * z := by
    intro A B
    calc (1 - z) * (A + B * z) = A + (B - A) * z - B * z ^ 2 := by ring
      _ = A + (B - A) * z - B * (z - u) := by rw [hz2]
      _ = (A + B * u) + (-A) * z := by ring
  have ht1 : (1 - z) ^ 1 * z ^ 7 =
      (-u ^ 4 + 3 * u ^ 3 - u ^ 2) + (3 * u ^ 3 - 4 * u ^ 2 + u) * z := by
    rw [pow_one, hz7, h1z]; ring
  have ht2 : (1 - z) ^ 2 * z ^ 5 = (-u ^ 3) + (-u ^ 3 + u ^ 2) * z := by
    have h1 : (1 - z) * z ^ 5 = (u ^ 3 - u ^ 2) + (-2 * u ^ 2 + u) * z := by
      rw [hz5, h1z]; ring
    calc (1 - z) ^ 2 * z ^ 5 = (1 - z) * ((1 - z) * z ^ 5) := by ring
      _ = _ := by rw [h1, h1z]; ring
  have ht3 : (1 - z) ^ 3 * z ^ 3 = u ^ 3 := by
    have hu : (1 - z) * z = u := by rw [show (1 - z) * z = z - z ^ 2 by ring, hz2]; ring
    calc (1 - z) ^ 3 * z ^ 3 = ((1 - z) * z) ^ 3 := by ring
      _ = u ^ 3 := by rw [hu]
  have ht4 : (1 - z) ^ 4 * z ^ 1 = (u - 2 * u ^ 2) + (u ^ 2 - u) * z := by
    have hu : (1 - z) * z = u := by rw [show (1 - z) * z = z - z ^ 2 by ring, hz2]; ring
    have h2 : (1 - z) ^ 2 = (1 - u) + (-1 : R) * z := by
      calc (1 - z) ^ 2 = 1 - 2 * z + z ^ 2 := by ring
        _ = 1 - 2 * z + (z - u) := by rw [hz2]
        _ = (1 - u) + (-1 : R) * z := by ring
    have h3 : (1 - z) ^ 3 = (1 - 2 * u) + (u - 1) * z := by
      calc (1 - z) ^ 3 = (1 - z) * (1 - z) ^ 2 := by ring
        _ = _ := by rw [h2, h1z]; ring
    calc (1 - z) ^ 4 * z ^ 1 = (1 - z) ^ 3 * ((1 - z) * z) := by ring
      _ = ((1 - 2 * u) + (u - 1) * z) * u := by rw [h3, hu]
      _ = (u - 2 * u ^ 2) + (u ^ 2 - u) * z := by ring
  set v : R := (1 - z) * z_inv ^ 2
  have hrow : ∀ i : Fin 4,
      z ^ 9 * Polynomial.aeval v ((1 + Polynomial.X) ^ (3 - (i : ℕ)) * pRec i) =
        algebraMap ℚ R (-1 / 2) *
            (∑ k : Fin 5, algebraMap ℚ R ((-1 : ℚ) ^ (k : ℕ) * B_row_coeff i k) * u ^ (4 - (k : ℕ))) +
          algebraMap ℚ R (1 / 2) * (2 * z - 1) *
            (∑ k : Fin 5, algebraMap ℚ R ((-1 : ℚ) ^ (k : ℕ) * L_row_coeff i k) * u ^ (4 - (k : ℕ))) := by
    intro i
    apply eq_of_scale_eq (16 : ℚ) (by norm_num)
    fin_cases i <;> dsimp only
    · rw [Q_row_poly_0]
      conv_lhs => simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      conv_rhs => simp only [Fin.sum_univ_five, B_row_coeff, L_row_coeff, Fin.val_zero, Fin.val_one,
        Fin.val_two, fin5_val_3, fin5_val_4]
      have hlhs : algebraMap ℚ R 16 * (z ^ 9 *
          (algebraMap ℚ R 2 + algebraMap ℚ R 5 * v + algebraMap ℚ R 3 * v ^ 2 - v ^ 3 - v ^ 4)) =
          32 * z ^ 9 + 80 * (z ^ 9 * v ^ 1) + 48 * (z ^ 9 * v ^ 2) - 16 * (z ^ 9 * v ^ 3) -
            16 * (z ^ 9 * v ^ 4) := by simp only [map_ofNat]; ring
      have hrhs : algebraMap ℚ R 16 *
          (algebraMap ℚ R (-1 / 2) *
              (algebraMap ℚ R ((-1 : ℚ) ^ 0 * (-8)) * u ^ (4 - 0) +
                algebraMap ℚ R ((-1 : ℚ) ^ 1 * (-26)) * u ^ (4 - 1) +
                algebraMap ℚ R ((-1 : ℚ) ^ 2 * (-30)) * u ^ (4 - 2) +
                algebraMap ℚ R ((-1 : ℚ) ^ 3 * (-14)) * u ^ (4 - 3) +
                algebraMap ℚ R ((-1 : ℚ) ^ 4 * (-2)) * u ^ (4 - 4)) +
            algebraMap ℚ R (1 / 2) * (2 * z - 1) *
              (algebraMap ℚ R ((-1 : ℚ) ^ 0 * 2) * u ^ (4 - 0) +
                algebraMap ℚ R ((-1 : ℚ) ^ 1 * 8) * u ^ (4 - 1) +
                algebraMap ℚ R ((-1 : ℚ) ^ 2 * 12) * u ^ (4 - 2) +
                algebraMap ℚ R ((-1 : ℚ) ^ 3 * 8) * u ^ (4 - 3) +
                algebraMap ℚ R ((-1 : ℚ) ^ 4 * 2) * u ^ (4 - 4))) =
          (-8) * (-8 * u ^ 4 + 26 * u ^ 3 - 30 * u ^ 2 + 14 * u - 2) +
            8 * (2 * z - 1) * (2 * u ^ 4 - 8 * u ^ 3 + 12 * u ^ 2 - 8 * u + 2) := by
        have hm : algebraMap ℚ R 16 * algebraMap ℚ R (-1 / 2) = -8 := by
          rw [alg_mul_int (R := R) 16 (-1 / 2) (-8) (by norm_num)]; push_cast; rfl
        have hp : algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2) = 8 := by
          rw [alg_mul_int (R := R) 16 (1 / 2) 8 (by norm_num)]; push_cast; rfl
        calc _ = (algebraMap ℚ R 16 * algebraMap ℚ R (-1 / 2)) *
              (algebraMap ℚ R ((-1 : ℚ) ^ 0 * (-8)) * u ^ 4 +
                algebraMap ℚ R ((-1 : ℚ) ^ 1 * (-26)) * u ^ 3 +
                algebraMap ℚ R ((-1 : ℚ) ^ 2 * (-30)) * u ^ 2 +
                algebraMap ℚ R ((-1 : ℚ) ^ 3 * (-14)) * u +
                algebraMap ℚ R ((-1 : ℚ) ^ 4 * (-2))) +
              (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * (2 * z - 1) *
              (algebraMap ℚ R ((-1 : ℚ) ^ 0 * 2) * u ^ 4 +
                algebraMap ℚ R ((-1 : ℚ) ^ 1 * 8) * u ^ 3 +
                algebraMap ℚ R ((-1 : ℚ) ^ 2 * 12) * u ^ 2 +
                algebraMap ℚ R ((-1 : ℚ) ^ 3 * 8) * u +
                algebraMap ℚ R ((-1 : ℚ) ^ 4 * 2)) := by ring
          _ = _ := by rw [hm, hp]; norm_num; simp only [map_ofNat]; ring
      rw [hlhs, hrhs, hz_cancel 4 (by omega), hz_cancel 3 (by omega), hz_cancel 2 (by omega),
        hz_cancel 1 (by omega)]
      simp only [show 9 - 2 * 1 = 7 by omega, show 9 - 2 * 2 = 5 by omega,
        show 9 - 2 * 3 = 3 by omega, show 9 - 2 * 4 = 1 by omega]
      rw [hz9, ht1, ht2, ht3, ht4]; ring
    · rw [Q_row_poly_1]
      conv_lhs => simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      conv_rhs => simp only [Fin.sum_univ_five, B_row_coeff, L_row_coeff, Fin.val_zero, Fin.val_one,
        Fin.val_two, fin5_val_3, fin5_val_4]
      have hlhs : algebraMap ℚ R 16 * (z ^ 9 *
          (algebraMap ℚ R (-2) - algebraMap ℚ R 5 * v - algebraMap ℚ R (9 / 2) * v ^ 2 -
            algebraMap ℚ R 2 * v ^ 3 - algebraMap ℚ R (1 / 2) * v ^ 4)) =
          -32 * z ^ 9 - 80 * (z ^ 9 * v ^ 1) - 72 * (z ^ 9 * v ^ 2) - 32 * (z ^ 9 * v ^ 3) -
            8 * (z ^ 9 * v ^ 4) := by
        have h92 : algebraMap ℚ R 16 * algebraMap ℚ R (9 / 2) = 72 := by
          rw [alg_mul_int (R := R) 16 (9 / 2) 72 (by norm_num)]; push_cast; rfl
        have h12 : algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2) = 8 := by
          rw [alg_mul_int (R := R) 16 (1 / 2) 8 (by norm_num)]; push_cast; rfl
        calc _ = algebraMap ℚ R 16 * algebraMap ℚ R (-2) * z ^ 9 -
              algebraMap ℚ R 16 * algebraMap ℚ R 5 * (z ^ 9 * v ^ 1) -
              (algebraMap ℚ R 16 * algebraMap ℚ R (9 / 2)) * (z ^ 9 * v ^ 2) -
              algebraMap ℚ R 16 * algebraMap ℚ R 2 * (z ^ 9 * v ^ 3) -
              (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * (z ^ 9 * v ^ 4) := by ring
          _ = _ := by rw [h92, h12]; simp only [map_neg, map_ofNat]; ring
      have hrhs : algebraMap ℚ R 16 *
          (algebraMap ℚ R (-1 / 2) *
              (algebraMap ℚ R ((-1 : ℚ) ^ 0 * 8) * u ^ (4 - 0) +
                algebraMap ℚ R ((-1 : ℚ) ^ 1 * (49 / 2)) * u ^ (4 - 1) +
                algebraMap ℚ R ((-1 : ℚ) ^ 2 * 27) * u ^ (4 - 2) +
                algebraMap ℚ R ((-1 : ℚ) ^ 3 * (25 / 2)) * u ^ (4 - 3) +
                algebraMap ℚ R ((-1 : ℚ) ^ 4 * 2) * u ^ (4 - 4)) +
            algebraMap ℚ R (1 / 2) * (2 * z - 1) *
              (algebraMap ℚ R ((-1 : ℚ) ^ 0 * (-2)) * u ^ (4 - 0) +
                algebraMap ℚ R ((-1 : ℚ) ^ 1 * (-19 / 2)) * u ^ (4 - 1) +
                algebraMap ℚ R ((-1 : ℚ) ^ 2 * (-15)) * u ^ (4 - 2) +
                algebraMap ℚ R ((-1 : ℚ) ^ 3 * (-19 / 2)) * u ^ (4 - 3) +
                algebraMap ℚ R ((-1 : ℚ) ^ 4 * (-2)) * u ^ (4 - 4))) =
          (-64 * u ^ 4 + 196 * u ^ 3 - 216 * u ^ 2 + 100 * u - 16) +
            (2 * z - 1) * (-16 * u ^ 4 + 76 * u ^ 3 - 120 * u ^ 2 + 76 * u - 16) := by
        have b0 : algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 0 * 8)) = -64 := by
          rw [alg_mul3_int (R := R) 16 (-1 / 2) ((-1 : ℚ) ^ 0 * 8) (-64) (by norm_num)]; push_cast; rfl
        have b1 : algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 1 * (49 / 2))) = 196 := by
          rw [alg_mul3_int (R := R) 16 (-1 / 2) ((-1 : ℚ) ^ 1 * (49 / 2)) 196 (by norm_num)]; push_cast; rfl
        have b2 : algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 2 * 27)) = -216 := by
          rw [alg_mul3_int (R := R) 16 (-1 / 2) ((-1 : ℚ) ^ 2 * 27) (-216) (by norm_num)]; push_cast; rfl
        have b3 : algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 3 * (25 / 2))) = 100 := by
          rw [alg_mul3_int (R := R) 16 (-1 / 2) ((-1 : ℚ) ^ 3 * (25 / 2)) 100 (by norm_num)]; push_cast; rfl
        have b4 : algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 4 * 2)) = -16 := by
          rw [alg_mul3_int (R := R) 16 (-1 / 2) ((-1 : ℚ) ^ 4 * 2) (-16) (by norm_num)]; push_cast; rfl
        have l0 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 0 * (-2))) = -16 := by
          rw [alg_mul3_int (R := R) 16 (1 / 2) ((-1 : ℚ) ^ 0 * (-2)) (-16) (by norm_num)]; push_cast; rfl
        have l1 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 1 * (-19 / 2))) = 76 := by
          rw [alg_mul3_int (R := R) 16 (1 / 2) ((-1 : ℚ) ^ 1 * (-19 / 2)) 76 (by norm_num)]; push_cast; rfl
        have l2 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 2 * (-15))) = -120 := by
          rw [alg_mul3_int (R := R) 16 (1 / 2) ((-1 : ℚ) ^ 2 * (-15)) (-120) (by norm_num)]; push_cast; rfl
        have l3 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 3 * (-19 / 2))) = 76 := by
          rw [alg_mul3_int (R := R) 16 (1 / 2) ((-1 : ℚ) ^ 3 * (-19 / 2)) 76 (by norm_num)]; push_cast; rfl
        have l4 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 4 * (-2))) = -16 := by
          rw [alg_mul3_int (R := R) 16 (1 / 2) ((-1 : ℚ) ^ 4 * (-2)) (-16) (by norm_num)]; push_cast; rfl
        calc _ = (algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 0 * 8)) * u ^ 4 +
              algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 1 * (49 / 2))) * u ^ 3 +
              algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 2 * 27)) * u ^ 2 +
              algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 3 * (25 / 2))) * u +
              algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 4 * 2))) +
              (2 * z - 1) *
              (algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 0 * (-2))) * u ^ 4 +
              algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 1 * (-19 / 2))) * u ^ 3 +
              algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 2 * (-15))) * u ^ 2 +
              algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 3 * (-19 / 2))) * u +
              algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 4 * (-2)))) := by ring
          _ = _ := by rw [b0, b1, b2, b3, b4, l0, l1, l2, l3, l4]; ring
      rw [hlhs, hrhs, hz_cancel 4 (by omega), hz_cancel 3 (by omega), hz_cancel 2 (by omega),
        hz_cancel 1 (by omega)]
      simp only [show 9 - 2 * 1 = 7 by omega, show 9 - 2 * 2 = 5 by omega,
        show 9 - 2 * 3 = 3 by omega, show 9 - 2 * 4 = 1 by omega]
      rw [hz9, ht1, ht2, ht3, ht4]; ring
    · rw [Q_row_poly_2]
      conv_lhs => simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      conv_rhs => simp only [Fin.sum_univ_five, B_row_coeff, L_row_coeff, Fin.val_zero, Fin.val_one,
        Fin.val_two, fin5_val_3, fin5_val_4]
      have hlhs : algebraMap ℚ R 16 * (z ^ 9 *
          (algebraMap ℚ R 2 + algebraMap ℚ R 5 * v + algebraMap ℚ R 3 * v ^ 2 -
            algebraMap ℚ R (1 / 4) * v ^ 3 - algebraMap ℚ R (1 / 4) * v ^ 4)) =
          32 * z ^ 9 + 80 * (z ^ 9 * v ^ 1) + 48 * (z ^ 9 * v ^ 2) - 4 * (z ^ 9 * v ^ 3) -
            4 * (z ^ 9 * v ^ 4) := by
        have h14 : algebraMap ℚ R 16 * algebraMap ℚ R (1 / 4) = 4 := by
          rw [alg_mul_int (R := R) 16 (1 / 4) 4 (by norm_num)]; push_cast; rfl
        calc _ = algebraMap ℚ R 16 * algebraMap ℚ R 2 * z ^ 9 +
              algebraMap ℚ R 16 * algebraMap ℚ R 5 * (z ^ 9 * v ^ 1) +
              algebraMap ℚ R 16 * algebraMap ℚ R 3 * (z ^ 9 * v ^ 2) -
              (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 4)) * (z ^ 9 * v ^ 3) -
              (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 4)) * (z ^ 9 * v ^ 4) := by ring
          _ = _ := by rw [h14]; simp only [map_ofNat]; ring
      have hrhs : algebraMap ℚ R 16 *
          (algebraMap ℚ R (-1 / 2) *
              (algebraMap ℚ R ((-1 : ℚ) ^ 0 * (-8)) * u ^ (4 - 0) +
                algebraMap ℚ R ((-1 : ℚ) ^ 1 * (-49 / 2)) * u ^ (4 - 1) +
                algebraMap ℚ R ((-1 : ℚ) ^ 2 * (-111 / 4)) * u ^ (4 - 2) +
                algebraMap ℚ R ((-1 : ℚ) ^ 3 * (-53 / 4)) * u ^ (4 - 3) +
                algebraMap ℚ R ((-1 : ℚ) ^ 4 * (-2)) * u ^ (4 - 4)) +
            algebraMap ℚ R (1 / 2) * (2 * z - 1) *
              (algebraMap ℚ R ((-1 : ℚ) ^ 0 * 2) * u ^ (4 - 0) +
                algebraMap ℚ R ((-1 : ℚ) ^ 1 * 8) * u ^ (4 - 1) +
                algebraMap ℚ R ((-1 : ℚ) ^ 2 * (51 / 4)) * u ^ (4 - 2) +
                algebraMap ℚ R ((-1 : ℚ) ^ 3 * (35 / 4)) * u ^ (4 - 3) +
                algebraMap ℚ R ((-1 : ℚ) ^ 4 * 2) * u ^ (4 - 4))) =
          (64 * u ^ 4 - 196 * u ^ 3 + 222 * u ^ 2 - 106 * u + 16) +
            (2 * z - 1) * (16 * u ^ 4 - 64 * u ^ 3 + 102 * u ^ 2 - 70 * u + 16) := by
        have b0 : algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 0 * (-8))) = 64 := by
          rw [alg_mul3_int (R := R) 16 (-1 / 2) ((-1 : ℚ) ^ 0 * (-8)) 64 (by norm_num)]; push_cast; rfl
        have b1 : algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 1 * (-49 / 2))) = -196 := by
          rw [alg_mul3_int (R := R) 16 (-1 / 2) ((-1 : ℚ) ^ 1 * (-49 / 2)) (-196) (by norm_num)]; push_cast; rfl
        have b2 : algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 2 * (-111 / 4))) = 222 := by
          rw [alg_mul3_int (R := R) 16 (-1 / 2) ((-1 : ℚ) ^ 2 * (-111 / 4)) 222 (by norm_num)]; push_cast; rfl
        have b3 : algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 3 * (-53 / 4))) = -106 := by
          rw [alg_mul3_int (R := R) 16 (-1 / 2) ((-1 : ℚ) ^ 3 * (-53 / 4)) (-106) (by norm_num)]; push_cast; rfl
        have b4 : algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 4 * (-2))) = 16 := by
          rw [alg_mul3_int (R := R) 16 (-1 / 2) ((-1 : ℚ) ^ 4 * (-2)) 16 (by norm_num)]; push_cast; rfl
        have l0 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 0 * 2)) = 16 := by
          rw [alg_mul3_int (R := R) 16 (1 / 2) ((-1 : ℚ) ^ 0 * 2) 16 (by norm_num)]; push_cast; rfl
        have l1 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 1 * 8)) = -64 := by
          rw [alg_mul3_int (R := R) 16 (1 / 2) ((-1 : ℚ) ^ 1 * 8) (-64) (by norm_num)]; push_cast; rfl
        have l2 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 2 * (51 / 4))) = 102 := by
          rw [alg_mul3_int (R := R) 16 (1 / 2) ((-1 : ℚ) ^ 2 * (51 / 4)) 102 (by norm_num)]; push_cast; rfl
        have l3 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 3 * (35 / 4))) = -70 := by
          rw [alg_mul3_int (R := R) 16 (1 / 2) ((-1 : ℚ) ^ 3 * (35 / 4)) (-70) (by norm_num)]; push_cast; rfl
        have l4 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 4 * 2)) = 16 := by
          rw [alg_mul3_int (R := R) 16 (1 / 2) ((-1 : ℚ) ^ 4 * 2) 16 (by norm_num)]; push_cast; rfl
        calc _ = (algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 0 * (-8))) * u ^ 4 +
              algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 1 * (-49 / 2))) * u ^ 3 +
              algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 2 * (-111 / 4))) * u ^ 2 +
              algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 3 * (-53 / 4))) * u +
              algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 4 * (-2)))) +
              (2 * z - 1) *
              (algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 0 * 2)) * u ^ 4 +
              algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 1 * 8)) * u ^ 3 +
              algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 2 * (51 / 4))) * u ^ 2 +
              algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 3 * (35 / 4))) * u +
              algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 4 * 2))) := by ring
          _ = _ := by rw [b0, b1, b2, b3, b4, l0, l1, l2, l3, l4]; ring
      rw [hlhs, hrhs, hz_cancel 4 (by omega), hz_cancel 3 (by omega), hz_cancel 2 (by omega),
        hz_cancel 1 (by omega)]
      simp only [show 9 - 2 * 1 = 7 by omega, show 9 - 2 * 2 = 5 by omega,
        show 9 - 2 * 3 = 3 by omega, show 9 - 2 * 4 = 1 by omega]
      rw [hz9, ht1, ht2, ht3, ht4]; ring
    · rw [Q_row_poly_3]
      conv_lhs => simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      conv_rhs => simp only [Fin.sum_univ_five, B_row_coeff, L_row_coeff, Fin.val_zero, Fin.val_one,
        Fin.val_two, fin5_val_3, fin5_val_4]
      have hlhs : algebraMap ℚ R 16 * (z ^ 9 *
          (algebraMap ℚ R (-2) - algebraMap ℚ R 5 * v - algebraMap ℚ R (9 / 2) * v ^ 2 -
            algebraMap ℚ R (1 / 2) * v ^ 3 - algebraMap ℚ R (1 / 8) * v ^ 4)) =
          -32 * z ^ 9 - 80 * (z ^ 9 * v ^ 1) - 72 * (z ^ 9 * v ^ 2) - 8 * (z ^ 9 * v ^ 3) -
            2 * (z ^ 9 * v ^ 4) := by
        have h92 : algebraMap ℚ R 16 * algebraMap ℚ R (9 / 2) = 72 := by
          rw [alg_mul_int (R := R) 16 (9 / 2) 72 (by norm_num)]; push_cast; rfl
        have h12 : algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2) = 8 := by
          rw [alg_mul_int (R := R) 16 (1 / 2) 8 (by norm_num)]; push_cast; rfl
        have h18 : algebraMap ℚ R 16 * algebraMap ℚ R (1 / 8) = 2 := by
          rw [alg_mul_int (R := R) 16 (1 / 8) 2 (by norm_num)]; push_cast; rfl
        calc _ = algebraMap ℚ R 16 * algebraMap ℚ R (-2) * z ^ 9 -
              algebraMap ℚ R 16 * algebraMap ℚ R 5 * (z ^ 9 * v ^ 1) -
              (algebraMap ℚ R 16 * algebraMap ℚ R (9 / 2)) * (z ^ 9 * v ^ 2) -
              (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 2)) * (z ^ 9 * v ^ 3) -
              (algebraMap ℚ R 16 * algebraMap ℚ R (1 / 8)) * (z ^ 9 * v ^ 4) := by ring
          _ = _ := by rw [h92, h12, h18]; simp only [map_neg, map_ofNat]; ring
      have hrhs : algebraMap ℚ R 16 *
          (algebraMap ℚ R (-1 / 2) *
              (algebraMap ℚ R ((-1 : ℚ) ^ 0 * 8) * u ^ (4 - 0) +
                algebraMap ℚ R ((-1 : ℚ) ^ 1 * (55 / 2)) * u ^ (4 - 1) +
                algebraMap ℚ R ((-1 : ℚ) ^ 2 * (225 / 8)) * u ^ (4 - 2) +
                algebraMap ℚ R ((-1 : ℚ) ^ 3 * (103 / 8)) * u ^ (4 - 3) +
                algebraMap ℚ R ((-1 : ℚ) ^ 4 * 2) * u ^ (4 - 4)) +
            algebraMap ℚ R (1 / 2) * (2 * z - 1) *
              (algebraMap ℚ R ((-1 : ℚ) ^ 0 * (-2)) * u ^ (4 - 0) +
                algebraMap ℚ R ((-1 : ℚ) ^ 1 * (-19 / 2)) * u ^ (4 - 1) +
                algebraMap ℚ R ((-1 : ℚ) ^ 2 * (-117 / 8)) * u ^ (4 - 2) +
                algebraMap ℚ R ((-1 : ℚ) ^ 3 * (-73 / 8)) * u ^ (4 - 3) +
                algebraMap ℚ R ((-1 : ℚ) ^ 4 * (-2)) * u ^ (4 - 4))) =
          (-64 * u ^ 4 + 220 * u ^ 3 - 225 * u ^ 2 + 103 * u - 16) +
            (2 * z - 1) * (-16 * u ^ 4 + 76 * u ^ 3 - 117 * u ^ 2 + 73 * u - 16) := by
        have b0 : algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 0 * 8)) = -64 := by
          rw [alg_mul3_int (R := R) 16 (-1 / 2) ((-1 : ℚ) ^ 0 * 8) (-64) (by norm_num)]; push_cast; rfl
        have b1 : algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 1 * (55 / 2))) = 220 := by
          rw [alg_mul3_int (R := R) 16 (-1 / 2) ((-1 : ℚ) ^ 1 * (55 / 2)) 220 (by norm_num)]; push_cast; rfl
        have b2 : algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 2 * (225 / 8))) = -225 := by
          rw [alg_mul3_int (R := R) 16 (-1 / 2) ((-1 : ℚ) ^ 2 * (225 / 8)) (-225) (by norm_num)]; push_cast; rfl
        have b3 : algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 3 * (103 / 8))) = 103 := by
          rw [alg_mul3_int (R := R) 16 (-1 / 2) ((-1 : ℚ) ^ 3 * (103 / 8)) 103 (by norm_num)]; push_cast; rfl
        have b4 : algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 4 * 2)) = -16 := by
          rw [alg_mul3_int (R := R) 16 (-1 / 2) ((-1 : ℚ) ^ 4 * 2) (-16) (by norm_num)]; push_cast; rfl
        have l0 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 0 * (-2))) = -16 := by
          rw [alg_mul3_int (R := R) 16 (1 / 2) ((-1 : ℚ) ^ 0 * (-2)) (-16) (by norm_num)]; push_cast; rfl
        have l1 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 1 * (-19 / 2))) = 76 := by
          rw [alg_mul3_int (R := R) 16 (1 / 2) ((-1 : ℚ) ^ 1 * (-19 / 2)) 76 (by norm_num)]; push_cast; rfl
        have l2 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 2 * (-117 / 8))) = -117 := by
          rw [alg_mul3_int (R := R) 16 (1 / 2) ((-1 : ℚ) ^ 2 * (-117 / 8)) (-117) (by norm_num)]; push_cast; rfl
        have l3 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 3 * (-73 / 8))) = 73 := by
          rw [alg_mul3_int (R := R) 16 (1 / 2) ((-1 : ℚ) ^ 3 * (-73 / 8)) 73 (by norm_num)]; push_cast; rfl
        have l4 : algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 4 * (-2))) = -16 := by
          rw [alg_mul3_int (R := R) 16 (1 / 2) ((-1 : ℚ) ^ 4 * (-2)) (-16) (by norm_num)]; push_cast; rfl
        calc _ = (algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 0 * 8)) * u ^ 4 +
              algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 1 * (55 / 2))) * u ^ 3 +
              algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 2 * (225 / 8))) * u ^ 2 +
              algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 3 * (103 / 8))) * u +
              algebraMap ℚ R 16 * (algebraMap ℚ R (-1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 4 * 2))) +
              (2 * z - 1) *
              (algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 0 * (-2))) * u ^ 4 +
              algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 1 * (-19 / 2))) * u ^ 3 +
              algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 2 * (-117 / 8))) * u ^ 2 +
              algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 3 * (-73 / 8))) * u +
              algebraMap ℚ R 16 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R ((-1 : ℚ) ^ 4 * (-2)))) := by ring
          _ = _ := by rw [b0, b1, b2, b3, b4, l0, l1, l2, l3, l4]; ring
      rw [hlhs, hrhs, hz_cancel 4 (by omega), hz_cancel 3 (by omega), hz_cancel 2 (by omega),
        hz_cancel 1 (by omega)]
      simp only [show 9 - 2 * 1 = 7 by omega, show 9 - 2 * 2 = 5 by omega,
        show 9 - 2 * 3 = 3 by omega, show 9 - 2 * 4 = 1 by omega]
      rw [hz9, ht1, ht2, ht3, ht4]; ring
  unfold P_star
  rw [map_sum, Finset.mul_sum]
  have hsum_lhs :
      ∑ i : Fin 4, z ^ 9 * Polynomial.aeval v
          (Polynomial.C (xCoeff a i) * (1 + Polynomial.X) ^ (3 - (i : ℕ)) * pRec i) =
      ∑ i : Fin 4, algebraMap ℚ R (xCoeff a i) *
        (z ^ 9 * Polynomial.aeval v ((1 + Polynomial.X) ^ (3 - (i : ℕ)) * pRec i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, map_mul, Polynomial.aeval_C]; ring
  rw [hsum_lhs]
  simp_rw [hrow]
  simp only [B_coeff, L_coeff, map_sum, map_mul]
  have hswap1 : ∑ k : Fin 5, (algebraMap ℚ R ((-1 : ℚ) ^ (k : ℕ)) *
        ∑ i : Fin 4, algebraMap ℚ R (xCoeff a i) * algebraMap ℚ R (B_row_coeff i k)) * u ^ (4 - (k : ℕ)) =
      ∑ i : Fin 4, algebraMap ℚ R (xCoeff a i) *
        ∑ k : Fin 5, algebraMap ℚ R ((-1 : ℚ) ^ (k : ℕ)) * algebraMap ℚ R (B_row_coeff i k) *
          u ^ (4 - (k : ℕ)) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hswap2 : ∑ k : Fin 5, (algebraMap ℚ R ((-1 : ℚ) ^ (k : ℕ)) *
        ∑ i : Fin 4, algebraMap ℚ R (xCoeff a i) * algebraMap ℚ R (L_row_coeff i k)) * u ^ (4 - (k : ℕ)) =
      ∑ i : Fin 4, algebraMap ℚ R (xCoeff a i) *
        ∑ k : Fin 5, algebraMap ℚ R ((-1 : ℚ) ^ (k : ℕ)) * algebraMap ℚ R (L_row_coeff i k) *
          u ^ (4 - (k : ℕ)) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hswap1, hswap2]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-! ### Exact derivative identities (4) and reciprocal of (4) -/

/-- Certificate quadratic `S_a(U)` from `DYADIC-KERNEL.md` line 95. -/
def S_eval {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℚ) (U : R) : R :=
  algebraMap ℚ R (-6 * (a - 2) * (2 * a - 1)) +
    algebraMap ℚ R (-24 * a ^ 2 + 48 * a - 21) * U +
    algebraMap ℚ R (-6 * (a - 1) * (2 * a - 1)) * U ^ 2

/-- Derivative `S'_a(U)`. -/
def S_deriv_eval {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℚ) (U : R) : R :=
  algebraMap ℚ R (-24 * a ^ 2 + 48 * a - 21) +
    algebraMap ℚ R (-12 * (a - 1) * (2 * a - 1)) * U

/-- **Identity (4)** in `Polynomial ℚ`, transferred to any `ℚ`-algebra via `aeval`. -/
lemma identity_4 {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℚ) (U : R) :
    (∑ k : Fin 5, algebraMap ℚ R (B_coeff a k) * U ^ (k : ℕ)) =
      algebraMap ℚ R (2 - 2 * a) * ((1 + U) * (algebraMap ℚ R 4 + U)) * S_eval a U +
        algebraMap ℚ R 2 * U * ((1 + U) * (algebraMap ℚ R 4 + U)) * S_deriv_eval a U -
        U * (algebraMap ℚ R 11 + algebraMap ℚ R 2 * U) * S_eval a U := by
  have hpoly :
      (∑ k : Fin 5, Polynomial.C (B_coeff a k) * Polynomial.X ^ (k : ℕ)) =
        Polynomial.C (2 - 2 * a) * ((1 + Polynomial.X) * (Polynomial.C 4 + Polynomial.X)) *
          (Polynomial.C (-6 * (a - 2) * (2 * a - 1)) +
            Polynomial.C (-24 * a ^ 2 + 48 * a - 21) * Polynomial.X +
            Polynomial.C (-6 * (a - 1) * (2 * a - 1)) * Polynomial.X ^ 2) +
        Polynomial.C 2 * Polynomial.X * ((1 + Polynomial.X) * (Polynomial.C 4 + Polynomial.X)) *
          (Polynomial.C (-24 * a ^ 2 + 48 * a - 21) +
            Polynomial.C (-12 * (a - 1) * (2 * a - 1)) * Polynomial.X) -
        Polynomial.X * (Polynomial.C 11 + Polynomial.C 2 * Polynomial.X) *
          (Polynomial.C (-6 * (a - 2) * (2 * a - 1)) +
            Polynomial.C (-24 * a ^ 2 + 48 * a - 21) * Polynomial.X +
            Polynomial.C (-6 * (a - 1) * (2 * a - 1)) * Polynomial.X ^ 2) := by
    apply Polynomial.funext; intro x
    simp only [Fin.sum_univ_five, Fin.sum_univ_four, B_coeff, B_row_coeff, xCoeff,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_3, fin5_val_4,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    ring
  have h := congrArg (Polynomial.aeval U) hpoly
  simpa only [map_sum, map_add, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_C,
    Polynomial.aeval_X, S_eval, S_deriv_eval] using h

/-- Reciprocal certificate quadratic `T_a(u) = u^2 S_a(-1/u)` from line 143. -/
def T_eval {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℚ) (u : R) : R :=
  algebraMap ℚ R (-6 * (a - 1) * (2 * a - 1)) -
    algebraMap ℚ R (-24 * a ^ 2 + 48 * a - 21) * u +
    algebraMap ℚ R (-6 * (a - 2) * (2 * a - 1)) * u ^ 2

/-- Derivative `T'_a(u)`. -/
def T_deriv_eval {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℚ) (u : R) : R :=
  -algebraMap ℚ R (-24 * a ^ 2 + 48 * a - 21) +
    algebraMap ℚ R (-12 * (a - 2) * (2 * a - 1)) * u

/-- **Reciprocal of Identity (4)** (line 146) in `Polynomial ℚ`, transferred via `aeval`. -/
lemma identity_4_recip {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℚ) (u : R) :
    algebraMap ℚ R (-1 / 2) *
        (∑ k : Fin 5, algebraMap ℚ R ((-1 : ℚ) ^ (k : ℕ) * B_coeff a k) * u ^ (4 - (k : ℕ))) =
      algebraMap ℚ R (a - 2) * ((1 - u) * (1 - algebraMap ℚ R 4 * u)) * T_eval a u +
        u * ((1 - u) * (1 - algebraMap ℚ R 4 * u)) * T_deriv_eval a u +
        (algebraMap ℚ R (-1 / 2) * u - algebraMap ℚ R 4 * u ^ 2) * T_eval a u := by
  have hpoly :
      Polynomial.C (-1 / 2) *
          (∑ k : Fin 5, Polynomial.C ((-1 : ℚ) ^ (k : ℕ) * B_coeff a k) * Polynomial.X ^ (4 - (k : ℕ))) =
        Polynomial.C (a - 2) * ((1 - Polynomial.X) * (1 - Polynomial.C 4 * Polynomial.X)) *
          (Polynomial.C (-6 * (a - 1) * (2 * a - 1)) -
            Polynomial.C (-24 * a ^ 2 + 48 * a - 21) * Polynomial.X +
            Polynomial.C (-6 * (a - 2) * (2 * a - 1)) * Polynomial.X ^ 2) +
        Polynomial.X * ((1 - Polynomial.X) * (1 - Polynomial.C 4 * Polynomial.X)) *
          (-Polynomial.C (-24 * a ^ 2 + 48 * a - 21) +
            Polynomial.C (-12 * (a - 2) * (2 * a - 1)) * Polynomial.X) +
        (Polynomial.C (-1 / 2) * Polynomial.X - Polynomial.C 4 * Polynomial.X ^ 2) *
          (Polynomial.C (-6 * (a - 1) * (2 * a - 1)) -
            Polynomial.C (-24 * a ^ 2 + 48 * a - 21) * Polynomial.X +
            Polynomial.C (-6 * (a - 2) * (2 * a - 1)) * Polynomial.X ^ 2) := by
    apply Polynomial.funext; intro x
    simp only [Fin.sum_univ_five, Fin.sum_univ_four, B_coeff, B_row_coeff, xCoeff,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_3, fin5_val_4,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    ring
  have h := congrArg (Polynomial.aeval u) hpoly
  simpa only [map_sum, map_add, map_sub, map_neg, map_mul, map_pow, map_one, Polynomial.aeval_C,
    Polynomial.aeval_X, T_eval, T_deriv_eval] using h

/-! ### Pure rational identities (eq. 10) -/

private lemma identity_10_half (t : ℚ) (h1 : t - 1 / 2 ≠ 0) (h3 : t - 3 / 2 ≠ 0) :
    (1 / 3 : ℚ) *
      (L_coeff (t + 1 / 2) 0 * ((4 / 3 : ℚ) * (t + 1 / 2) * (t + 3 / 2)) +
        L_coeff (t + 1 / 2) 1 * (-(4 / 3 : ℚ) * t * (t + 1 / 2)) +
        L_coeff (t + 1 / 2) 2 * ((4 / 3 : ℚ) * t * (t - 1)) +
        L_coeff (t + 1 / 2) 3 * (-(4 / 3 : ℚ) * t * (t - 1) * (t - 2) / (t - 1 / 2)) +
        L_coeff (t + 1 / 2) 4 *
          ((4 / 3 : ℚ) * t * (t - 1) * (t - 2) * (t - 3) / ((t - 1 / 2) * (t - 3 / 2)))) =
      -12 * t * (2 * t + 1) := by
  have hprod : (t - 1 / 2) * (t - 3 / 2) ≠ 0 := mul_ne_zero h1 h3
  apply mul_left_cancel₀ hprod
  have hclear :
      ((t - 1 / 2) * (t - 3 / 2)) *
        ((1 / 3 : ℚ) *
          (L_coeff (t + 1 / 2) 0 * ((4 / 3 : ℚ) * (t + 1 / 2) * (t + 3 / 2)) +
            L_coeff (t + 1 / 2) 1 * (-(4 / 3 : ℚ) * t * (t + 1 / 2)) +
            L_coeff (t + 1 / 2) 2 * ((4 / 3 : ℚ) * t * (t - 1)) +
            L_coeff (t + 1 / 2) 3 * (-(4 / 3 : ℚ) * t * (t - 1) * (t - 2) / (t - 1 / 2)) +
            L_coeff (t + 1 / 2) 4 *
              ((4 / 3 : ℚ) * t * (t - 1) * (t - 2) * (t - 3) / ((t - 1 / 2) * (t - 3 / 2))))) =
      (1 / 3 : ℚ) *
        (L_coeff (t + 1 / 2) 0 * ((4 / 3 : ℚ) * (t + 1 / 2) * (t + 3 / 2) * (t - 1 / 2) * (t - 3 / 2)) +
          L_coeff (t + 1 / 2) 1 * (-(4 / 3 : ℚ) * t * (t + 1 / 2) * (t - 1 / 2) * (t - 3 / 2)) +
          L_coeff (t + 1 / 2) 2 * ((4 / 3 : ℚ) * t * (t - 1) * (t - 1 / 2) * (t - 3 / 2)) +
          L_coeff (t + 1 / 2) 3 * (-(4 / 3 : ℚ) * t * (t - 1) * (t - 2) * (t - 3 / 2)) +
          L_coeff (t + 1 / 2) 4 * ((4 / 3 : ℚ) * t * (t - 1) * (t - 2) * (t - 3))) := by
    have ht3 : ((t - 1 / 2) * (t - 3 / 2)) *
        (-(4 / 3 : ℚ) * t * (t - 1) * (t - 2) / (t - 1 / 2)) =
        -(4 / 3 : ℚ) * t * (t - 1) * (t - 2) * (t - 3 / 2) := by
      rw [mul_comm (t - 1 / 2), mul_assoc, mul_div_cancel₀ _ h1]; ring
    have ht4 : ((t - 1 / 2) * (t - 3 / 2)) *
        ((4 / 3 : ℚ) * t * (t - 1) * (t - 2) * (t - 3) / ((t - 1 / 2) * (t - 3 / 2))) =
        (4 / 3 : ℚ) * t * (t - 1) * (t - 2) * (t - 3) := mul_div_cancel₀ _ hprod
    calc _ = (1 / 3 : ℚ) *
          (L_coeff (t + 1 / 2) 0 * ((4 / 3 : ℚ) * (t + 1 / 2) * (t + 3 / 2) * (t - 1 / 2) * (t - 3 / 2)) +
            L_coeff (t + 1 / 2) 1 * (-(4 / 3 : ℚ) * t * (t + 1 / 2) * (t - 1 / 2) * (t - 3 / 2)) +
            L_coeff (t + 1 / 2) 2 * ((4 / 3 : ℚ) * t * (t - 1) * (t - 1 / 2) * (t - 3 / 2)) +
            L_coeff (t + 1 / 2) 3 * (((t - 1 / 2) * (t - 3 / 2)) *
              (-(4 / 3 : ℚ) * t * (t - 1) * (t - 2) / (t - 1 / 2))) +
            L_coeff (t + 1 / 2) 4 * (((t - 1 / 2) * (t - 3 / 2)) *
              ((4 / 3 : ℚ) * t * (t - 1) * (t - 2) * (t - 3) / ((t - 1 / 2) * (t - 3 / 2))))) := by ring
      _ = _ := by rw [ht3, ht4]
  rw [hclear]
  simp only [L_coeff, Fin.sum_univ_four, L_row_coeff, xCoeff]
  ring

private lemma identity_10_neg (s : ℚ) (h1 : s + 1 ≠ 0) (h2 : s + 2 ≠ 0) :
    (1 / 6 : ℚ) *
      (L_coeff (-s) 0 * ((4 / 3 : ℚ) * s * (s - 1)) +
        L_coeff (-s) 1 * (-(4 / 3 : ℚ) * s * (s + 1 / 2)) +
        L_coeff (-s) 2 * ((4 / 3 : ℚ) * (s + 1 / 2) * (s + 3 / 2)) +
        L_coeff (-s) 3 * (-(4 / 3 : ℚ) * (s + 1 / 2) * (s + 3 / 2) * (s + 5 / 2) / (s + 1)) +
        L_coeff (-s) 4 *
          ((4 / 3 : ℚ) * (s + 1 / 2) * (s + 3 / 2) * (s + 5 / 2) * (s + 7 / 2) /
            ((s + 1) * (s + 2)))) =
      -6 * s * (2 * s + 1) := by
  have hprod : (s + 1) * (s + 2) ≠ 0 := mul_ne_zero h1 h2
  apply mul_left_cancel₀ hprod
  have hclear :
      ((s + 1) * (s + 2)) *
        ((1 / 6 : ℚ) *
          (L_coeff (-s) 0 * ((4 / 3 : ℚ) * s * (s - 1)) +
            L_coeff (-s) 1 * (-(4 / 3 : ℚ) * s * (s + 1 / 2)) +
            L_coeff (-s) 2 * ((4 / 3 : ℚ) * (s + 1 / 2) * (s + 3 / 2)) +
            L_coeff (-s) 3 * (-(4 / 3 : ℚ) * (s + 1 / 2) * (s + 3 / 2) * (s + 5 / 2) / (s + 1)) +
            L_coeff (-s) 4 *
              ((4 / 3 : ℚ) * (s + 1 / 2) * (s + 3 / 2) * (s + 5 / 2) * (s + 7 / 2) /
                ((s + 1) * (s + 2))))) =
      (1 / 6 : ℚ) *
        (L_coeff (-s) 0 * ((4 / 3 : ℚ) * s * (s - 1) * (s + 1) * (s + 2)) +
          L_coeff (-s) 1 * (-(4 / 3 : ℚ) * s * (s + 1 / 2) * (s + 1) * (s + 2)) +
          L_coeff (-s) 2 * ((4 / 3 : ℚ) * (s + 1 / 2) * (s + 3 / 2) * (s + 1) * (s + 2)) +
          L_coeff (-s) 3 * (-(4 / 3 : ℚ) * (s + 1 / 2) * (s + 3 / 2) * (s + 5 / 2) * (s + 2)) +
          L_coeff (-s) 4 * ((4 / 3 : ℚ) * (s + 1 / 2) * (s + 3 / 2) * (s + 5 / 2) * (s + 7 / 2))) := by
    field_simp [h1, h2]
  rw [hclear]
  simp only [L_coeff, Fin.sum_univ_four, L_row_coeff, xCoeff]
  ring

/-! ### Power series helpers for `binomialSeries` substitutions -/

private lemma C_ofNat' (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : ℚ⟦X⟧) = C (OfNat.ofNat n : ℚ) :=
  (map_ofNat (C (R := ℚ)) n).symm

private lemma subst_one' {g : ℚ⟦X⟧} (hg : HasSubst g) : (1 : ℚ⟦X⟧).subst g = 1 := by
  rw [← PowerSeries.coe_substAlgHom hg, map_one]

private lemma subst_C' (r : ℚ) (g : ℚ⟦X⟧) : (C r).subst g = C r :=
  PowerSeries.subst_C r

private lemma subst_binomialSeries_half_sq {g : ℚ⟦X⟧} (hg : HasSubst g) :
    ((binomialSeries ℚ (1 / 2 : ℚ)).subst g) ^ 2 = 1 + g := by
  rw [← PowerSeries.subst_pow hg, binomialSeries_half_sq, PowerSeries.subst_add hg,
    subst_one' hg, PowerSeries.subst_X hg]

private lemma constantCoeff_subst_zero (f : ℚ⟦X⟧) {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) :
    constantCoeff (f.subst g) = constantCoeff f := by
  have hhas : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  have hsplit : f = C (constantCoeff f) +
      PowerSeries.X * PowerSeries.mk (fun k => PowerSeries.coeff (k + 1) f) := by
    ext n
    cases n with
    | zero => simp
    | succ k => simp
  conv_lhs => rw [hsplit]
  rw [PowerSeries.subst_add hhas, subst_C', PowerSeries.subst_mul hhas, PowerSeries.subst_X hhas,
    map_add, map_mul, constantCoeff_C, hg, zero_mul, add_zero]

private lemma constantCoeff_subst_binomialSeries {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) (r : ℚ) :
    constantCoeff ((binomialSeries ℚ r).subst g) = 1 := by
  rw [constantCoeff_subst_zero _ hg, binomialSeries_constantCoeff]

private lemma derivative_subst_binomialSeries_half {g : ℚ⟦X⟧} (hg : HasSubst g)
    (hcc : constantCoeff g = 0) :
    d⁄dX ((binomialSeries ℚ (1 / 2 : ℚ)).subst g) =
      C (1 / 2 : ℚ) * ((binomialSeries ℚ (1 / 2 : ℚ)).subst g)⁻¹ * d⁄dX g := by
  rw [PowerSeries.derivative_subst hg, derivative_binomialSeries,
    PowerSeries.subst_mul hg, subst_C']
  have hneg : (1 / 2 : ℚ) - 1 = -1 / 2 := by norm_num
  rw [hneg, binomialSeries_neg_half]
  have hinv : (binomialSeries ℚ (1 / 2 : ℚ))⁻¹.subst g =
      ((binomialSeries ℚ (1 / 2 : ℚ)).subst g)⁻¹ := by
    have hmul : (binomialSeries ℚ (1 / 2 : ℚ))⁻¹.subst g *
        (binomialSeries ℚ (1 / 2 : ℚ)).subst g = 1 := by
      rw [← PowerSeries.subst_mul hg, PowerSeries.inv_mul_cancel _ (by simp), subst_one' hg]
    have hcc' : constantCoeff ((binomialSeries ℚ (1 / 2 : ℚ)).subst g) ≠ 0 := by
      rw [constantCoeff_subst_binomialSeries hcc]; norm_num
    calc
      (binomialSeries ℚ (1 / 2 : ℚ))⁻¹.subst g
          = (binomialSeries ℚ (1 / 2 : ℚ))⁻¹.subst g * 1 := (mul_one _).symm
      _ = (binomialSeries ℚ (1 / 2 : ℚ))⁻¹.subst g *
            ((binomialSeries ℚ (1 / 2 : ℚ)).subst g *
              ((binomialSeries ℚ (1 / 2 : ℚ)).subst g)⁻¹) := by
            rw [PowerSeries.mul_inv_cancel _ hcc']
      _ = ((binomialSeries ℚ (1 / 2 : ℚ))⁻¹.subst g * (binomialSeries ℚ (1 / 2 : ℚ)).subst g) *
            ((binomialSeries ℚ (1 / 2 : ℚ)).subst g)⁻¹ := by ring
      _ = ((binomialSeries ℚ (1 / 2 : ℚ)).subst g)⁻¹ := by rw [hmul, one_mul]
  rw [hinv]

/-- Odd/even coefficient extraction for `f(X^2)`. -/
private lemma coeff_subst_X_sq (f : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧)) =
      if Even n then PowerSeries.coeff (n / 2) f else 0 := by
  have hhas : HasSubst (PowerSeries.X ^ 2 : ℚ⟦X⟧) := HasSubst.X_pow (by norm_num)
  set p : Polynomial ℚ := PowerSeries.trunc (n + 1) f
  set rest : ℚ⟦X⟧ := PowerSeries.mk (fun k => PowerSeries.coeff (k + (n + 1)) f)
  have hf_eq : f = (p : ℚ⟦X⟧) + PowerSeries.X ^ (n + 1) * rest := by
    ext k
    rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hk
    · rw [coeff_X_pow_mul_eq_zero_of_lt hk, add_zero]
    · rw [coeff_X_pow_mul_of_le (by omega), PowerSeries.coeff_mk, zero_add]
      rw [Nat.sub_add_cancel (by omega)]
  have hsub : f.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧) =
      (p : ℚ⟦X⟧).subst (PowerSeries.X ^ 2 : ℚ⟦X⟧) +
        (PowerSeries.X ^ 2 : ℚ⟦X⟧) ^ (n + 1) * rest.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧) := by
    conv_lhs => rw [hf_eq]
    rw [PowerSeries.subst_add hhas, PowerSeries.subst_mul hhas, PowerSeries.subst_pow hhas,
      PowerSeries.subst_X hhas]
  rw [hsub, map_add, ← pow_mul]
  rw [coeff_X_pow_mul_eq_zero_of_lt (by omega : n < 2 * (n + 1)), add_zero]
  have hp_eq : (p : ℚ⟦X⟧) = ∑ k ∈ Finset.range (n + 1),
      C (PowerSeries.coeff k f) * PowerSeries.X ^ k := by
    ext m
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, map_sum]
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow (R := ℚ), mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range (n + 1)) m]
    simp [Finset.mem_range]
  rw [hp_eq, ← PowerSeries.coe_substAlgHom hhas, map_sum]
  simp only [PowerSeries.coe_substAlgHom hhas, PowerSeries.subst_mul hhas, subst_C',
    PowerSeries.subst_pow hhas, PowerSeries.subst_X hhas]
  change PowerSeries.coeff n (∑ x ∈ Finset.range (n + 1),
    C (PowerSeries.coeff x f) * (PowerSeries.X ^ 2) ^ x) = _
  rw [map_sum]
  have hterm : ∀ x ∈ Finset.range (n + 1),
      PowerSeries.coeff n (C (PowerSeries.coeff x f) * (PowerSeries.X ^ 2) ^ x) =
        if 2 * x = n then PowerSeries.coeff x f else 0 := by
    intro x _
    rw [← pow_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow (R := ℚ)]
    by_cases h : n = 2 * x
    · rw [ite_eq_left h, ite_eq_left h.symm, mul_one]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hev
  · obtain ⟨m, rfl⟩ := hev
    rw [show (m + m) / 2 = m by omega]
    have huniq : ∑ x ∈ Finset.range (m + m + 1),
        (if 2 * x = m + m then PowerSeries.coeff x f else 0) =
        ∑ x ∈ Finset.range (m + m + 1),
          (if x = m then PowerSeries.coeff x f else 0) := by
      refine Finset.sum_congr rfl fun x _ => by
        by_cases hx : x = m
        · subst hx; simp [show 2 * x = x + x by omega]
        · simp [hx, show 2 * x ≠ m + m by omega]
    rw [huniq, Finset.sum_ite_eq']
    simp [show m < m + m + 1 by omega]
  · refine Finset.sum_eq_zero fun x _ => ?_
    rw [ite_eq_right]
    intro h2
    exact hev ⟨x, by omega⟩

private lemma coeff_subst_X_sq_even (f : ℚ⟦X⟧) (m : ℕ) :
    PowerSeries.coeff (2 * m) (f.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧)) = PowerSeries.coeff m f := by
  rw [coeff_subst_X_sq, ite_eq_left (even_two_mul m)]
  simp

private lemma coeff_subst_X_sq_odd (f : ℚ⟦X⟧) (m : ℕ) :
    PowerSeries.coeff (2 * m + 1) (f.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧)) = 0 := by
  rw [coeff_subst_X_sq, ite_eq_right (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]

/-! ### Master Substitution 1 Reduction Theorem (powers BOTH (5) and (6)) -/

private theorem subst1_master (a : ℚ) (N : ℕ) (haN : 2 * a = (N : ℚ) + 1) :
    PowerSeries.coeff N
      (binomialSeries ℚ (a - 3) *
        (C (1 / 3 : ℚ) * (P_star a : ℚ⟦X⟧) * binomialSeries ℚ (-5 / 2 : ℚ)).subst
          (PowerSeries.X * (1 + PowerSeries.X))) =
      PowerSeries.coeff N
        (C (1 / 6 : ℚ) * PowerSeries.X *
            ((binomialSeries ℚ (-5 / 2 : ℚ)).subst (PowerSeries.X ^ 2)) *
            ((binomialSeries ℚ (-1 / 2 : ℚ)).subst (C (1 / 4 : ℚ) * PowerSeries.X ^ 2)) *
            (∑ k : Fin 5, C (B_coeff a k) * (PowerSeries.X ^ 2) ^ (k : ℕ)) +
          C (1 / 3 : ℚ) *
            ((binomialSeries ℚ (-5 / 2 : ℚ)).subst (PowerSeries.X ^ 2)) *
            (∑ k : Fin 5, C (L_coeff a k) * (PowerSeries.X ^ 2) ^ (k : ℕ))) := by
  set u : ℚ⟦X⟧ := PowerSeries.X
  set h1 : ℚ⟦X⟧ := (binomialSeries ℚ (1 / 2 : ℚ)).subst (u ^ 2)
  set h4 : ℚ⟦X⟧ := (binomialSeries ℚ (1 / 2 : ℚ)).subst (C (1 / 4 : ℚ) * u ^ 2)
  set z : ℚ⟦X⟧ := C (1 / 2 : ℚ) * u + h4
  have hhas_u2 : HasSubst (u ^ 2) := HasSubst.X_pow (by norm_num)
  have hhas_u24 : HasSubst (C (1 / 4 : ℚ) * u ^ 2) :=
    HasSubst.of_constantCoeff_zero' (by simp [u])
  have hcc_h1 : constantCoeff h1 = 1 := constantCoeff_subst_binomialSeries (by simp [u]) _
  have hcc_h4 : constantCoeff h4 = 1 := constantCoeff_subst_binomialSeries (by simp [u]) _
  have hcc_z : constantCoeff z = 1 := by simp [z, u, hcc_h4]
  have hcc_z_ne : constantCoeff z ≠ 0 := by rw [hcc_z]; norm_num
  have hcc_h4_ne : constantCoeff h4 ≠ 0 := by rw [hcc_h4]; norm_num
  have hh1_sq : h1 ^ 2 = 1 + u ^ 2 := subst_binomialSeries_half_sq hhas_u2
  have hh4_sq : h4 ^ 2 = 1 + C (1 / 4 : ℚ) * u ^ 2 := subst_binomialSeries_half_sq hhas_u24
  have hz2 : z ^ 2 = 1 + u * z := by
    have hhalf : C (1 / 2 : ℚ) * C (1 / 2 : ℚ) = C (1 / 4 : ℚ) := by rw [← map_mul]; norm_num
    have h2half : (2 : ℚ⟦X⟧) * C (1 / 2 : ℚ) = 1 := by
      rw [C_ofNat' 2, ← map_mul]; norm_num
    have hhalf2 : C (1 / 4 : ℚ) + C (1 / 4 : ℚ) = C (1 / 2 : ℚ) := by rw [← map_add]; norm_num
    calc
      z ^ 2 = (C (1 / 2 : ℚ) * C (1 / 2 : ℚ)) * u ^ 2 +
            ((2 : ℚ⟦X⟧) * C (1 / 2 : ℚ)) * u * h4 + h4 ^ 2 := by dsimp only [z]; ring
      _ = C (1 / 4 : ℚ) * u ^ 2 + u * h4 + (1 + C (1 / 4 : ℚ) * u ^ 2) := by
            rw [hhalf, h2half, one_mul, hh4_sq]
      _ = 1 + (C (1 / 4 : ℚ) + C (1 / 4 : ℚ)) * u ^ 2 + u * h4 := by ring
      _ = 1 + u * (C (1 / 2 : ℚ) * u + h4) := by rw [hhalf2]; ring
  rw [coeff_subst_change_of_var N _ hcc_z_ne]
  congr 1
  have hhas_w : HasSubst (u * z) := HasSubst.of_constantCoeff_zero' (by simp [u])
  have hhas_v : HasSubst (PowerSeries.X * (1 + PowerSeries.X) : ℚ⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hw_one : 1 + u * z = z ^ 2 := hz2.symm
  have hv_subst : (PowerSeries.X * (1 + PowerSeries.X) : ℚ⟦X⟧).subst (u * z) = z ^ 4 - z ^ 2 := by
    rw [PowerSeries.subst_mul hhas_w, PowerSeries.subst_add hhas_w, subst_one' hhas_w,
      PowerSeries.subst_X hhas_w, hw_one]
    calc u * z * z ^ 2 = (z ^ 2 - 1) * z ^ 2 := by rw [← hw_one]; ring
      _ = z ^ 4 - z ^ 2 := by ring
  have hhas_vu : HasSubst (z ^ 4 - z ^ 2) :=
    HasSubst.of_constantCoeff_zero' (by rw [map_sub, map_pow, map_pow, hcc_z]; norm_num)
  have hsqrt_w : (binomialSeries ℚ (1 / 2 : ℚ)).subst (u * z) = z := by
    apply eq_of_sq_eq_of_constantCoeff_eq_one
    · rw [subst_binomialSeries_half_sq hhas_w, hw_one]
    · exact constantCoeff_subst_binomialSeries (by simp [u]) _
    · exact hcc_z
  have hsqrt_v : (binomialSeries ℚ (1 / 2 : ℚ)).subst (z ^ 4 - z ^ 2) = z * h1 := by
    apply eq_of_sq_eq_of_constantCoeff_eq_one
    · rw [subst_binomialSeries_half_sq hhas_vu, mul_pow, hh1_sq]
      calc 1 + (z ^ 4 - z ^ 2) = (z ^ 2) ^ 2 - z ^ 2 + 1 := by ring
        _ = (1 + u * z) ^ 2 - (1 + u * z) + 1 := by rw [hz2]
        _ = 1 + u * z + u ^ 2 * z ^ 2 := by ring
        _ = z ^ 2 * (1 + u ^ 2) := by rw [← hz2]; ring
    · exact constantCoeff_subst_binomialSeries (by
        rw [map_sub, map_pow, map_pow, hcc_z]; norm_num) _
    · rw [map_mul, hcc_z, hcc_h1, mul_one]
  have hbinom_a : (binomialSeries ℚ (a - 3)).subst (u * z) * z⁻¹ ^ (N + 1) = z⁻¹ ^ 6 := by
    have hadd : (a - 3) + ((6 : ℕ) : ℚ) * (1 / 2 : ℚ) = ((N + 1 : ℕ) : ℚ) * (1 / 2 : ℚ) := by
      push_cast; linarith
    have hmul_b : binomialSeries ℚ (a - 3) * binomialSeries ℚ (1 / 2 : ℚ) ^ 6 =
        binomialSeries ℚ (1 / 2 : ℚ) ^ (N + 1) := by
      rw [← binomialSeries_nsmul 6, ← binomialSeries_nsmul (N + 1), ← binomialSeries_add, hadd]
    have hmul_s : (binomialSeries ℚ (a - 3)).subst (u * z) * z ^ 6 = z ^ (N + 1) := by
      have := congrArg (PowerSeries.subst (u * z)) hmul_b
      rw [PowerSeries.subst_mul hhas_w, PowerSeries.subst_pow hhas_w,
        PowerSeries.subst_pow hhas_w, hsqrt_w] at this
      exact this
    have hzz : z * z⁻¹ = 1 := PowerSeries.mul_inv_cancel z hcc_z_ne
    have hzz6 : z ^ 6 * z⁻¹ ^ 6 = 1 := by rw [← mul_pow, hzz, one_pow]
    have hzzN : z ^ (N + 1) * z⁻¹ ^ (N + 1) = 1 := by rw [← mul_pow, hzz, one_pow]
    calc
      (binomialSeries ℚ (a - 3)).subst (u * z) * z⁻¹ ^ (N + 1)
          = (binomialSeries ℚ (a - 3)).subst (u * z) * z⁻¹ ^ (N + 1) * (z ^ 6 * z⁻¹ ^ 6) := by
            rw [hzz6, mul_one]
      _ = ((binomialSeries ℚ (a - 3)).subst (u * z) * z ^ 6) * z⁻¹ ^ (N + 1) * z⁻¹ ^ 6 := by ring
      _ = (z ^ (N + 1) * z⁻¹ ^ (N + 1)) * z⁻¹ ^ 6 := by rw [hmul_s]
      _ = z⁻¹ ^ 6 := by rw [hzzN, one_mul]
  have hbinom_v : (binomialSeries ℚ (-5 / 2 : ℚ)).subst (z ^ 4 - z ^ 2) =
      z⁻¹ ^ 5 * (binomialSeries ℚ (-5 / 2 : ℚ)).subst (u ^ 2) := by
    have h5_v : (binomialSeries ℚ (-5 / 2 : ℚ)).subst (z ^ 4 - z ^ 2) * (z * h1) ^ 5 = 1 := by
      rw [← hsqrt_v, ← PowerSeries.subst_pow hhas_vu, ← PowerSeries.subst_mul hhas_vu,
        ← binomialSeries_nsmul 5, ← binomialSeries_add]
      have h0 : (-5 / 2 : ℚ) + ((5 : ℕ) : ℚ) * (1 / 2 : ℚ) = 0 := by norm_num
      rw [h0, binomialSeries_zero, subst_one' hhas_vu]
    have h5_u : (binomialSeries ℚ (-5 / 2 : ℚ)).subst (u ^ 2) * h1 ^ 5 = 1 := by
      rw [← PowerSeries.subst_pow hhas_u2, ← PowerSeries.subst_mul hhas_u2,
        ← binomialSeries_nsmul 5, ← binomialSeries_add]
      have h0 : (-5 / 2 : ℚ) + ((5 : ℕ) : ℚ) * (1 / 2 : ℚ) = 0 := by norm_num
      rw [h0, binomialSeries_zero, subst_one' hhas_u2]
    have hzz5 : z ^ 5 * z⁻¹ ^ 5 = 1 := by
      rw [← mul_pow, PowerSeries.mul_inv_cancel z hcc_z_ne, one_pow]
    have hhh5 : h1 ^ 5 * (binomialSeries ℚ (-5 / 2 : ℚ)).subst (u ^ 2) = 1 := by
      rw [mul_comm]; exact h5_u
    have h1' : (z * h1) ^ 5 * (z⁻¹ ^ 5 * (binomialSeries ℚ (-5 / 2 : ℚ)).subst (u ^ 2)) = 1 := by
      rw [mul_pow]
      calc z ^ 5 * h1 ^ 5 * (z⁻¹ ^ 5 * (binomialSeries ℚ (-5 / 2 : ℚ)).subst (u ^ 2))
          = (z ^ 5 * z⁻¹ ^ 5) * (h1 ^ 5 * (binomialSeries ℚ (-5 / 2 : ℚ)).subst (u ^ 2)) := by ring
        _ = 1 := by rw [hzz5, hhh5, mul_one]
    calc
      (binomialSeries ℚ (-5 / 2 : ℚ)).subst (z ^ 4 - z ^ 2)
          = (binomialSeries ℚ (-5 / 2 : ℚ)).subst (z ^ 4 - z ^ 2) *
              ((z * h1) ^ 5 * (z⁻¹ ^ 5 * (binomialSeries ℚ (-5 / 2 : ℚ)).subst (u ^ 2))) := by
            rw [h1', mul_one]
      _ = ((binomialSeries ℚ (-5 / 2 : ℚ)).subst (z ^ 4 - z ^ 2) * (z * h1) ^ 5) *
            (z⁻¹ ^ 5 * (binomialSeries ℚ (-5 / 2 : ℚ)).subst (u ^ 2)) := by ring
      _ = z⁻¹ ^ 5 * (binomialSeries ℚ (-5 / 2 : ℚ)).subst (u ^ 2) := by rw [h5_v, one_mul]
  have hderiv_w : d⁄dX (u * z) =
      z ^ 2 * (binomialSeries ℚ (-1 / 2 : ℚ)).subst (C (1 / 4 : ℚ) * u ^ 2) := by
    have hh4_inv : (binomialSeries ℚ (-1 / 2 : ℚ)).subst (C (1 / 4 : ℚ) * u ^ 2) = h4⁻¹ := by
      have hmul : (binomialSeries ℚ (-1 / 2 : ℚ)).subst (C (1 / 4 : ℚ) * u ^ 2) * h4 = 1 := by
        dsimp only [h4]
        rw [← PowerSeries.subst_mul hhas_u24, ← binomialSeries_add]
        have h0 : (-1 / 2 : ℚ) + (1 / 2 : ℚ) = 0 := by norm_num
        rw [h0, binomialSeries_zero, subst_one' hhas_u24]
      calc
        (binomialSeries ℚ (-1 / 2 : ℚ)).subst (C (1 / 4 : ℚ) * u ^ 2)
            = (binomialSeries ℚ (-1 / 2 : ℚ)).subst (C (1 / 4 : ℚ) * u ^ 2) * (h4 * h4⁻¹) := by
              rw [PowerSeries.mul_inv_cancel h4 hcc_h4_ne, mul_one]
        _ = ((binomialSeries ℚ (-1 / 2 : ℚ)).subst (C (1 / 4 : ℚ) * u ^ 2) * h4) * h4⁻¹ := by ring
        _ = h4⁻¹ := by rw [hmul, one_mul]
    rw [hh4_inv]
    have hdh4 : d⁄dX h4 = C (1 / 4 : ℚ) * u * h4⁻¹ := by
      dsimp only [h4]
      rw [derivative_subst_binomialSeries_half hhas_u24 (by simp [u])]
      have hdg : d⁄dX (C (1 / 4 : ℚ) * u ^ 2) = C (1 / 2 : ℚ) * u := by
        rw [(PowerSeries.derivative (R := ℚ)).leibniz, PowerSeries.derivative_C, PowerSeries.derivative_pow,
          PowerSeries.derivative_X]
        simp only [smul_eq_mul, mul_zero, add_zero, mul_one, Nat.cast_ofNat]
        rw [pow_one, C_ofNat' 2, ← mul_assoc, ← map_mul]; norm_num
      rw [hdg]
      have hmul14 : C (1 / 2 : ℚ) * C (1 / 2 : ℚ) = C (1 / 4 : ℚ) := by
        rw [← map_mul]; norm_num
      calc C (1 / 2 : ℚ) * h4⁻¹ * (C (1 / 2 : ℚ) * u)
          = (C (1 / 2 : ℚ) * C (1 / 2 : ℚ)) * u * h4⁻¹ := by ring
        _ = C (1 / 4 : ℚ) * u * h4⁻¹ := by rw [hmul14]
    have hdz : d⁄dX z = C (1 / 2 : ℚ) * z * h4⁻¹ := by
      dsimp only [z]
      rw [map_add, (PowerSeries.derivative (R := ℚ)).leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X, hdh4]
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
      have hhalf2 : C (1 / 2 : ℚ) * C (1 / 2 : ℚ) = C (1 / 4 : ℚ) := by
        rw [← map_mul]; norm_num
      have hhh : h4 * h4⁻¹ = 1 := PowerSeries.mul_inv_cancel h4 hcc_h4_ne
      calc
        C (1 / 2 : ℚ) + C (1 / 4 : ℚ) * u * h4⁻¹
            = C (1 / 2 : ℚ) * (h4 * h4⁻¹) + (C (1 / 2 : ℚ) * C (1 / 2 : ℚ)) * u * h4⁻¹ := by
              rw [hhh, mul_one, hhalf2]
        _ = C (1 / 2 : ℚ) * (C (1 / 2 : ℚ) * u + h4) * h4⁻¹ := by ring
    rw [show u * z = z ^ 2 - 1 by rw [hz2]; ring]
    rw [map_sub, PowerSeries.derivative_pow, PowerSeries.derivative_one, sub_zero, pow_one, hdz]
    rw [Nat.cast_ofNat, C_ofNat' 2]
    have h2h : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by rw [← map_mul]; norm_num
    calc
      C 2 * z * (C (1 / 2 : ℚ) * z * h4⁻¹)
          = (C 2 * C (1 / 2 : ℚ)) * z ^ 2 * h4⁻¹ := by ring
      _ = z ^ 2 * h4⁻¹ := by rw [h2h, one_mul]
  rw [PowerSeries.subst_mul hhas_w, PowerSeries.subst_comp_subst_apply hhas_v hhas_w, hv_subst,
    PowerSeries.subst_mul hhas_vu, PowerSeries.subst_mul hhas_vu, subst_C',
    PowerSeries.subst_coe hhas_vu, hbinom_v, hderiv_w]
  rw [P_star_subst1 a hz2]
  have h2z : 2 * z - u = C (2 : ℚ) * h4 := by
    dsimp only [z]
    rw [C_ofNat' 2]
    have h2h : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by rw [← map_mul]; norm_num
    calc
      C 2 * (C (1 / 2 : ℚ) * u + h4) - u = (C 2 * C (1 / 2 : ℚ)) * u + C 2 * h4 - u := by ring
      _ = C 2 * h4 := by rw [h2h, one_mul]; ring
  have h4_cancel : (binomialSeries ℚ (-1 / 2 : ℚ)).subst (C (1 / 4 : ℚ) * u ^ 2) * h4 = 1 := by
    dsimp only [h4]
    rw [← PowerSeries.subst_mul hhas_u24, ← binomialSeries_add]
    have h0 : (-1 / 2 : ℚ) + (1 / 2 : ℚ) = 0 := by norm_num
    rw [h0, binomialSeries_zero, subst_one' hhas_u24]
  have hzz : z * z⁻¹ = 1 := PowerSeries.mul_inv_cancel z hcc_z_ne
  have hz_all : z ^ 9 * z ^ 2 * (z⁻¹ ^ 6 * z⁻¹ ^ 5) = 1 := by
    rw [← pow_add, ← pow_add, ← mul_pow, hzz, one_pow]
  have halg : ∀ q : ℚ, algebraMap ℚ ℚ⟦X⟧ q = C q := fun _ => rfl
  simp only [halg, h2z]
  have h16 : C (1 / 3 : ℚ) * C (1 / 2 : ℚ) = C (1 / 6 : ℚ) := by rw [← map_mul]; norm_num
  have h13 : C (1 / 3 : ℚ) * (C (1 / 2 : ℚ) * C 2) = C (1 / 3 : ℚ) := by
    rw [← map_mul, ← map_mul]; norm_num
  set H1 := (binomialSeries ℚ (-5 / 2 : ℚ)).subst (u ^ 2)
  set H4 := (binomialSeries ℚ (-1 / 2 : ℚ)).subst (C (1 / 4 : ℚ) * u ^ 2)
  set Bsum := ∑ k : Fin 5, C (B_coeff a k) * (u ^ 2) ^ (k : ℕ)
  set Lsum := ∑ k : Fin 5, C (L_coeff a k) * (u ^ 2) ^ (k : ℕ)
  calc
    (binomialSeries ℚ (a - 3)).subst (u * z) *
        (C (1 / 3) * (z ^ 9 * (C (1 / 2) * u * Bsum + C (1 / 2) * (C 2 * h4) * Lsum)) *
          (z⁻¹ ^ 5 * H1)) *
        z⁻¹ ^ (N + 1) * (z ^ 2 * H4)
        = ((binomialSeries ℚ (a - 3)).subst (u * z) * z⁻¹ ^ (N + 1)) *
          (z ^ 9 * z ^ 2 * z⁻¹ ^ 5) *
          (C (1 / 3) * H1 * H4 * (C (1 / 2) * u * Bsum + C (1 / 2) * (C 2 * h4) * Lsum)) := by ring
    _ = (z ^ 9 * z ^ 2 * (z⁻¹ ^ 6 * z⁻¹ ^ 5)) *
          (C (1 / 3) * H1 * H4 * (C (1 / 2) * u * Bsum + C (1 / 2) * (C 2 * h4) * Lsum)) := by
          rw [hbinom_a]; ring
    _ = C (1 / 3) * H1 * H4 * (C (1 / 2) * u * Bsum + C (1 / 2) * (C 2 * h4) * Lsum) := by
          rw [hz_all, one_mul]
    _ = (C (1 / 3) * C (1 / 2)) * u * H1 * H4 * Bsum +
          (C (1 / 3) * (C (1 / 2) * C 2)) * H1 * (H4 * h4) * Lsum := by ring
    _ = C (1 / 6) * u * H1 * H4 * Bsum + C (1 / 3) * H1 * Lsum := by
          rw [h16, h13, h4_cancel, mul_one]

/-! ### Proof of Lemma 3 (5): Positive integer vanishing -/

/-- **Lemma 3 (eq. 5)**: For every integer `r ≥ 2`,
`∑_{j = 1}^{2r - 2} (-1)^j * j * C_j * X_r(j) / (4^j * (2j - 1)) * choose (r + j - 2) (2r - 2 - j) = 0`. -/
theorem lemma3_pos_int (r : ℕ) (hr : 2 ≤ r) :
    ∑ j ∈ Finset.Icc 1 (2 * r - 2),
      (-1 : ℚ) ^ j * (j : ℚ) * (catalan j : ℚ) * X1 r j /
        ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1)) *
        Ring.choose (((r + j - 2 : ℕ) : ℚ)) (2 * r - 2 - j) = 0 := by
  have h1 := coeff_subst_w_one_add_w (r : ℚ) ((r : ℚ) - 3) (2 * r - 1) (by omega)
  have hrat : (2 / 3 : ℚ) * X1 (r : ℚ) (-1) * Ring.choose ((r : ℚ) - 3) (2 * r - 1) = 0 := by
    by_cases hr2 : r = 2
    · subst hr2; rw [X1_neg_one]; norm_num
    · have hr3 : 3 ≤ r := by omega
      have hcast : ((r : ℚ) - 3) = ((r - 3 : ℕ) : ℚ) := by
        rw [Nat.cast_sub hr3]; norm_num
      rw [hcast, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have hsum_eq :
      ∑ j ∈ Finset.Icc 1 (2 * r - 1 - 1),
        (-1 : ℚ) ^ j * (j : ℚ) * (catalan j : ℚ) * X1 (r : ℚ) j /
          ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1)) *
          Ring.choose (((r : ℚ) - 3) + (j : ℚ) + 1) (2 * r - 1 - 1 - j) =
      ∑ j ∈ Finset.Icc 1 (2 * r - 2),
        (-1 : ℚ) ^ j * (j : ℚ) * (catalan j : ℚ) * X1 r j /
          ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1)) *
          Ring.choose (((r + j - 2 : ℕ) : ℚ)) (2 * r - 2 - j) := by
    have hsub : 2 * r - 1 - 1 = 2 * r - 2 := by omega
    rw [hsub]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    congr 2
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hrat, add_zero, hsum_eq] at h1
  rw [← h1]
  have h2 := subst1_master (r : ℚ) (2 * r - 1) (by
    rw [Nat.cast_sub (by omega)]; push_cast; ring)
  rw [h2, map_add]
  have heven_zero : PowerSeries.coeff (2 * r - 1)
      (C (1 / 3 : ℚ) *
        ((binomialSeries ℚ (-5 / 2 : ℚ)).subst (PowerSeries.X ^ 2)) *
        (∑ k : Fin 5, C (L_coeff (r : ℚ) k) * (PowerSeries.X ^ 2) ^ (k : ℕ))) = 0 := by
    have hhas : HasSubst (PowerSeries.X ^ 2 : ℚ⟦X⟧) := HasSubst.X_pow (by norm_num)
    set Lser : ℚ⟦X⟧ := ∑ k : Fin 5, C (L_coeff (r : ℚ) k) * PowerSeries.X ^ (k : ℕ)
    have hLsub : (∑ k : Fin 5, C (L_coeff (r : ℚ) k) * (PowerSeries.X ^ 2) ^ (k : ℕ)) =
        Lser.subst (PowerSeries.X ^ 2) := by
      dsimp only [Lser]
      rw [← PowerSeries.coe_substAlgHom hhas, map_sum]
      simp only [PowerSeries.coe_substAlgHom hhas, PowerSeries.subst_mul hhas, subst_C',
        PowerSeries.subst_pow hhas, PowerSeries.subst_X hhas]
    rw [hLsub, mul_assoc, ← PowerSeries.subst_mul hhas, PowerSeries.coeff_C_mul]
    rw [show 2 * r - 1 = 2 * (r - 1) + 1 by omega, coeff_subst_X_sq_odd, mul_zero]
  rw [heven_zero, add_zero]
  set u : ℚ⟦X⟧ := PowerSeries.X
  set h1s : ℚ⟦X⟧ := (binomialSeries ℚ (1 / 2 : ℚ)).subst (u ^ 2)
  set h4s : ℚ⟦X⟧ := (binomialSeries ℚ (1 / 2 : ℚ)).subst (C (1 / 4 : ℚ) * u ^ 2)
  have hhas_u2 : HasSubst (u ^ 2) := HasSubst.X_pow (by norm_num)
  have hhas_u24 : HasSubst (C (1 / 4 : ℚ) * u ^ 2) :=
    HasSubst.of_constantCoeff_zero' (by simp [u])
  have hcc_h1 : constantCoeff h1s = 1 := constantCoeff_subst_binomialSeries (by simp [u]) _
  have hcc_h4 : constantCoeff h4s = 1 := constantCoeff_subst_binomialSeries (by simp [u]) _
  have hh1_sq : h1s ^ 2 = 1 + u ^ 2 := subst_binomialSeries_half_sq hhas_u2
  have hh4_sq : h4s ^ 2 = 1 + C (1 / 4 : ℚ) * u ^ 2 := subst_binomialSeries_half_sq hhas_u24
  have hh1_inv : h1s * h1s⁻¹ = 1 := PowerSeries.mul_inv_cancel h1s (by rw [hcc_h1]; norm_num)
  have hh4_inv : h4s * h4s⁻¹ = 1 := PowerSeries.mul_inv_cancel h4s (by rw [hcc_h4]; norm_num)
  have hH1_eq : (binomialSeries ℚ (-5 / 2 : ℚ)).subst (u ^ 2) = h1s⁻¹ ^ 5 := by
    have hmul : (binomialSeries ℚ (-5 / 2 : ℚ)).subst (u ^ 2) * h1s ^ 5 = 1 := by
      dsimp only [h1s]
      rw [← PowerSeries.subst_pow hhas_u2, ← PowerSeries.subst_mul hhas_u2,
        ← binomialSeries_nsmul 5, ← binomialSeries_add]
      have h0 : (-5 / 2 : ℚ) + ((5 : ℕ) : ℚ) * (1 / 2 : ℚ) = 0 := by norm_num
      rw [h0, binomialSeries_zero, subst_one' hhas_u2]
    have hinv5 : h1s ^ 5 * h1s⁻¹ ^ 5 = 1 := by rw [← mul_pow, hh1_inv, one_pow]
    calc (binomialSeries ℚ (-5 / 2 : ℚ)).subst (u ^ 2)
        = (binomialSeries ℚ (-5 / 2 : ℚ)).subst (u ^ 2) * (h1s ^ 5 * h1s⁻¹ ^ 5) := by
          rw [hinv5, mul_one]
      _ = ((binomialSeries ℚ (-5 / 2 : ℚ)).subst (u ^ 2) * h1s ^ 5) * h1s⁻¹ ^ 5 := by ring
      _ = h1s⁻¹ ^ 5 := by rw [hmul, one_mul]
  have hH4_eq : (binomialSeries ℚ (-1 / 2 : ℚ)).subst (C (1 / 4 : ℚ) * u ^ 2) = h4s⁻¹ := by
    have hmul : (binomialSeries ℚ (-1 / 2 : ℚ)).subst (C (1 / 4 : ℚ) * u ^ 2) * h4s = 1 := by
      dsimp only [h4s]
      rw [← PowerSeries.subst_mul hhas_u24, ← binomialSeries_add]
      have h0 : (-1 / 2 : ℚ) + (1 / 2 : ℚ) = 0 := by norm_num
      rw [h0, binomialSeries_zero, subst_one' hhas_u24]
    calc (binomialSeries ℚ (-1 / 2 : ℚ)).subst (C (1 / 4 : ℚ) * u ^ 2)
        = (binomialSeries ℚ (-1 / 2 : ℚ)).subst (C (1 / 4 : ℚ) * u ^ 2) * (h4s * h4s⁻¹) := by
          rw [hh4_inv, mul_one]
      _ = ((binomialSeries ℚ (-1 / 2 : ℚ)).subst (C (1 / 4 : ℚ) * u ^ 2) * h4s) * h4s⁻¹ := by ring
      _ = h4s⁻¹ := by rw [hmul, one_mul]
  have hdh1 : d⁄dX h1s = u * h1s⁻¹ := by
    dsimp only [h1s]
    rw [derivative_subst_binomialSeries_half hhas_u2 (by simp [u]), PowerSeries.derivative_pow,
      PowerSeries.derivative_X]
    simp only [mul_one, Nat.cast_ofNat]
    rw [pow_one, C_ofNat' 2]
    have h2 : C (1 / 2 : ℚ) * C 2 = 1 := by rw [← map_mul]; norm_num
    calc C (1 / 2) * h1s⁻¹ * (C 2 * u) = (C (1 / 2) * C 2) * (u * h1s⁻¹) := by ring
      _ = u * h1s⁻¹ := by rw [h2, one_mul]
  have hdh4 : d⁄dX h4s = C (1 / 4 : ℚ) * u * h4s⁻¹ := by
    dsimp only [h4s]
    rw [derivative_subst_binomialSeries_half hhas_u24 (by simp [u]), (PowerSeries.derivative (R := ℚ)).leibniz,
      PowerSeries.derivative_C, PowerSeries.derivative_pow, PowerSeries.derivative_X]
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one, Nat.cast_ofNat]
    rw [pow_one, C_ofNat' 2]
    have h4 : C (1 / 2 : ℚ) * (C (1 / 4 : ℚ) * C 2) = C (1 / 4 : ℚ) := by
      rw [← map_mul, ← map_mul]; norm_num
    calc C (1 / 2) * h4s⁻¹ * (C (1 / 4) * (C 2 * u))
        = (C (1 / 2) * (C (1 / 4) * C 2)) * u * h4s⁻¹ := by ring
      _ = C (1 / 4) * u * h4s⁻¹ := by rw [h4]
  have hdS : d⁄dX (S_eval (r : ℚ) (u ^ 2)) = C 2 * u * S_deriv_eval (r : ℚ) (u ^ 2) := by
    unfold S_eval S_deriv_eval
    have halg : ∀ q : ℚ, algebraMap ℚ ℚ⟦X⟧ q = C q := fun _ => rfl
    simp only [halg, map_add, (PowerSeries.derivative (R := ℚ)).leibniz, PowerSeries.derivative_C,
      PowerSeries.derivative_pow, smul_eq_mul, mul_zero, add_zero, zero_add, Nat.cast_ofNat]
    have hdu : d⁄dX u = 1 := PowerSeries.derivative_X
    rw [hdu, pow_one, mul_one]
    have h2 : C ((-12 : ℚ) * ((r : ℚ) - 1) * (2 * (r : ℚ) - 1)) =
        C 2 * C ((-6 : ℚ) * ((r : ℚ) - 1) * (2 * (r : ℚ) - 1)) := by
      rw [← map_mul]; congr 1; ring
    rw [h2, C_ofNat' 2]; ring
  set G1 : ℚ⟦X⟧ := C (2 / 3 : ℚ) * h1s⁻¹ ^ 3 * h4s * S_eval (r : ℚ) (u ^ 2)
  have hG1_deriv : u * d⁄dX G1 - C ((2 * r - 2 : ℕ) : ℚ) * G1 =
      C (1 / 6 : ℚ) * h1s⁻¹ ^ 5 * h4s⁻¹ *
        (∑ k : Fin 5, C (B_coeff (r : ℚ) k) * (u ^ 2) ^ (k : ℕ)) := by
    have hcast2 : ((2 * r - 2 : ℕ) : ℚ) = 2 * (r : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast2]
    have hid4 := identity_4 (R := ℚ⟦X⟧) (r : ℚ) (u ^ 2)
    have halg : ∀ q : ℚ, algebraMap ℚ ℚ⟦X⟧ q = C q := fun _ => rfl
    simp only [halg] at hid4
    rw [hid4]
    dsimp only [G1]
    rw [(PowerSeries.derivative (R := ℚ)).leibniz, (PowerSeries.derivative (R := ℚ)).leibniz, (PowerSeries.derivative (R := ℚ)).leibniz, PowerSeries.derivative_C,
      derivative_inv_pow h1s 3, hdh1, hdh4, hdS]
    simp only [smul_eq_mul, mul_zero, add_zero, Nat.cast_ofNat]
    have h12 : h1s⁻¹ ^ 3 = h1s⁻¹ ^ 5 * (1 + u ^ 2) := by
      calc h1s⁻¹ ^ 3 = h1s⁻¹ ^ 3 * (h1s * h1s⁻¹) ^ 2 := by rw [hh1_inv, one_pow, mul_one]
        _ = h1s⁻¹ ^ 5 * h1s ^ 2 := by ring
        _ = h1s⁻¹ ^ 5 * (1 + u ^ 2) := by rw [hh1_sq]
    have h42 : h4s = h4s⁻¹ * (1 + C (1 / 4 : ℚ) * u ^ 2) := by
      calc h4s = h4s * (h4s * h4s⁻¹) := by rw [hh4_inv, mul_one]
        _ = h4s⁻¹ * h4s ^ 2 := by ring
        _ = h4s⁻¹ * (1 + C (1 / 4 : ℚ) * u ^ 2) := by rw [hh4_sq]
    rw [h12]
    generalize h4s⁻¹ = H4i at h42 ⊢
    rw [h42]
    have h23 : (C (2 / 3 : ℚ) : ℚ⟦X⟧) = 4 * C (1 / 6 : ℚ) := by
      rw [C_ofNat' 4, ← map_mul]; norm_num
    have hneg : C (2 - 2 * (r : ℚ)) = -C (2 * (r : ℚ) - 2) := by
      rw [← map_neg]; congr 1; ring
    have h4_14 : (4 : ℚ⟦X⟧) * C (1 / 4 : ℚ) = 1 := by
      rw [C_ofNat' 4, ← map_mul]; norm_num
    rw [h23, hneg, ← C_ofNat' 4, ← C_ofNat' 3, ← C_ofNat' 2, ← C_ofNat' 11]
    generalize S_eval (r : ℚ) (u ^ 2) = Sval
    generalize S_deriv_eval (r : ℚ) (u ^ 2) = Sder
    generalize h1s⁻¹ = H1i
    generalize C (1 / 6 : ℚ) = c16
    generalize C (2 * (r : ℚ) - 2) = c2r
    generalize C (1 / 4 : ℚ) = c14 at h4_14 ⊢
    generalize u = U
    trans (c16 * H1i ^ 5 * H4i *
      (-c2r * ((1 + U ^ 2) * (4 + (4 * c14) * U ^ 2)) * Sval +
        2 * U ^ 2 * ((1 + U ^ 2) * (4 + (4 * c14) * U ^ 2)) * Sder +
        U ^ 2 * ((4 * c14) * (1 + U ^ 2) - 3 * (4 + (4 * c14) * U ^ 2)) * Sval))
    · ring
    · rw [h4_14]; ring
  rw [hH1_eq, hH4_eq]
  have hgoal_eq :
      C (1 / 6 : ℚ) * u * h1s⁻¹ ^ 5 * h4s⁻¹ *
          (∑ k : Fin 5, C (B_coeff (r : ℚ) k) * (u ^ 2) ^ (k : ℕ)) =
      u * (u * d⁄dX G1 - C ((2 * r - 2 : ℕ) : ℚ) * G1) := by
    rw [hG1_deriv]; ring
  rw [hgoal_eq, show 2 * r - 1 = (2 * r - 2) + 1 by omega, PowerSeries.coeff_succ_X_mul]
  exact coeff_X_mul_deriv_sub_nsmul (2 * r - 2) G1

/-! ### Binomial ratio helpers for eq. (10) -/

private lemma choose_neg_five_halves_eq (m : ℕ) :
    Ring.choose (-5 / 2 : ℚ) m =
      (4 / 3 : ℚ) * ((m : ℚ) + 1 / 2) * ((m : ℚ) + 3 / 2) * Ring.choose (-1 / 2 : ℚ) m := by
  induction m with
  | zero =>
    rw [Ring.choose_zero_right, Ring.choose_zero_right]
    norm_num
  | succ m ih =>
    have hstep1 : Ring.choose (-5 / 2 : ℚ) (m + 1) =
        Ring.choose (-5 / 2 : ℚ) m * ((-5 / 2 : ℚ) - (m : ℚ)) / ((m + 1 : ℕ) : ℚ) := by
      rw [Ring_choose_eq_descFact_div, Ring_choose_eq_descFact_div, descFact_succ,
        Nat.factorial_succ m]
      have h1 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h2 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast; field_simp [h1, h2]
    have hstep2 : Ring.choose (-1 / 2 : ℚ) (m + 1) =
        Ring.choose (-1 / 2 : ℚ) m * ((-1 / 2 : ℚ) - (m : ℚ)) / ((m + 1 : ℕ) : ℚ) := by
      rw [Ring_choose_eq_descFact_div, Ring_choose_eq_descFact_div, descFact_succ,
        Nat.factorial_succ m]
      have h1 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h2 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast; field_simp [h1, h2]
    rw [hstep1, hstep2, ih]
    have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
    ring

private lemma choose_neg_half_step (m : ℕ) :
    Ring.choose (-1 / 2 : ℚ) (m + 1) =
      ((-1 / 2 : ℚ) - (m : ℚ)) / ((m + 1 : ℕ) : ℚ) * Ring.choose (-1 / 2 : ℚ) m := by
  rw [Ring_choose_eq_descFact_div, Ring_choose_eq_descFact_div, descFact_succ, Nat.factorial_succ m]
  have h1 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast; field_simp [h1, h2]

private lemma choose_neg_half_pred (n : ℕ) (hn : 1 ≤ n) :
    Ring.choose (-1 / 2 : ℚ) (n - 1) =
      -(n : ℚ) / ((n : ℚ) - 1 / 2) * Ring.choose (-1 / 2 : ℚ) n := by
  have hst := choose_neg_half_step (n - 1)
  rw [show n - 1 + 1 = n by omega] at hst
  have hc : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub hn]; norm_num
  rw [hc] at hst
  have hnq : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h2 : (n : ℚ) - 1 / 2 ≠ 0 := by linarith
  have h1 : (n : ℚ) ≠ 0 := by linarith
  have hcoef : (-(n : ℚ) / ((n : ℚ) - 1 / 2)) * ((-1 / 2 - ((n : ℚ) - 1)) / (n : ℚ)) = 1 := by
    have hnum : -1 / 2 - ((n : ℚ) - 1) = -((n : ℚ) - 1 / 2) := by ring
    rw [hnum, div_mul_div_comm, mul_comm (-(n : ℚ))]
    have hnum2 : -((n : ℚ) - 1 / 2) * -(n : ℚ) = ((n : ℚ) - 1 / 2) * (n : ℚ) := by ring
    rw [hnum2, div_self (mul_ne_zero h2 h1)]
  rw [hst, ← mul_assoc, hcoef, one_mul]

private lemma choose_neg_half_pred_mul (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℚ) - 1 / 2) * Ring.choose (-1 / 2 : ℚ) (n - 1) =
      -(n : ℚ) * Ring.choose (-1 / 2 : ℚ) n := by
  have hne : (n : ℚ) - 1 / 2 ≠ 0 := by
    have : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  rw [choose_neg_half_pred n hn, ← mul_assoc, mul_div_cancel₀ _ hne]

private lemma choose_neg_five_halves_sub_one (t : ℕ) (ht : 1 ≤ t) :
    Ring.choose (-5 / 2 : ℚ) (t - 1) =
      -(4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) + 1 / 2) * Ring.choose (-1 / 2 : ℚ) t := by
  rw [choose_neg_five_halves_eq, Nat.cast_sub ht, Nat.cast_one]
  calc
    (4 / 3 : ℚ) * ((t : ℚ) - 1 + 1 / 2) * ((t : ℚ) - 1 + 3 / 2) *
        Ring.choose (-1 / 2 : ℚ) (t - 1)
        = (4 / 3 : ℚ) * ((t : ℚ) + 1 / 2) *
          (((t : ℚ) - 1 / 2) * Ring.choose (-1 / 2 : ℚ) (t - 1)) := by ring
    _ = _ := by rw [choose_neg_half_pred_mul t ht]; ring

private lemma choose_neg_five_halves_sub_two (t : ℕ) (ht : 2 ≤ t) :
    Ring.choose (-5 / 2 : ℚ) (t - 2) =
      (4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) - 1) * Ring.choose (-1 / 2 : ℚ) t := by
  rw [choose_neg_five_halves_eq, Nat.cast_sub ht]; push_cast
  have h1 := choose_neg_half_pred_mul (t - 1) (by omega)
  rw [show t - 1 - 1 = t - 2 by omega, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at h1
  have h2 := choose_neg_half_pred_mul t (by omega)
  calc
    (4 / 3 : ℚ) * ((t : ℚ) - 2 + 1 / 2) * ((t : ℚ) - 2 + 3 / 2) *
        Ring.choose (-1 / 2 : ℚ) (t - 2)
        = (4 / 3 : ℚ) * ((t : ℚ) - 1 / 2) *
          (((t : ℚ) - 1 - 1 / 2) * Ring.choose (-1 / 2 : ℚ) (t - 2)) := by ring
    _ = -(4 / 3 : ℚ) * ((t : ℚ) - 1) *
          (((t : ℚ) - 1 / 2) * Ring.choose (-1 / 2 : ℚ) (t - 1)) := by rw [h1]; ring
    _ = _ := by rw [h2]; ring

private lemma choose_neg_five_halves_sub_three (t : ℕ) (ht : 3 ≤ t) :
    Ring.choose (-5 / 2 : ℚ) (t - 3) =
      -(4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) / ((t : ℚ) - 1 / 2) *
        Ring.choose (-1 / 2 : ℚ) t := by
  have htq : (3 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
  have hne1 : (t : ℚ) - 1 / 2 ≠ 0 := by linarith
  apply mul_left_cancel₀ hne1
  rw [choose_neg_five_halves_eq, Nat.cast_sub ht]; push_cast
  have h1 := choose_neg_half_pred_mul (t - 2) (by omega)
  rw [show t - 2 - 1 = t - 3 by omega, Nat.cast_sub (by omega : 2 ≤ t)] at h1; push_cast at h1
  have h2 := choose_neg_half_pred_mul (t - 1) (by omega)
  rw [show t - 1 - 1 = t - 2 by omega, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at h2
  have h3 := choose_neg_half_pred_mul t (by omega)
  have hdiv : ((t : ℚ) - 1 / 2) *
      (-(4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) / ((t : ℚ) - 1 / 2) *
        Ring.choose (-1 / 2 : ℚ) t) =
      -(4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) * Ring.choose (-1 / 2 : ℚ) t := by
    rw [← mul_assoc, mul_div_cancel₀ _ hne1]
  rw [hdiv]
  calc
    ((t : ℚ) - 1 / 2) * ((4 / 3 : ℚ) * ((t : ℚ) - 3 + 1 / 2) * ((t : ℚ) - 3 + 3 / 2) *
        Ring.choose (-1 / 2 : ℚ) (t - 3))
        = (4 / 3 : ℚ) * ((t : ℚ) - 1 / 2) * ((t : ℚ) - 1 - 1 / 2) *
          (((t : ℚ) - 2 - 1 / 2) * Ring.choose (-1 / 2 : ℚ) (t - 3)) := by ring
    _ = -(4 / 3 : ℚ) * ((t : ℚ) - 2) * ((t : ℚ) - 1 / 2) *
          (((t : ℚ) - 1 - 1 / 2) * Ring.choose (-1 / 2 : ℚ) (t - 2)) := by rw [h1]; ring
    _ = (4 / 3 : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) *
          (((t : ℚ) - 1 / 2) * Ring.choose (-1 / 2 : ℚ) (t - 1)) := by rw [h2]; ring
    _ = _ := by rw [h3]; ring

private lemma choose_neg_five_halves_sub_four (t : ℕ) (ht : 4 ≤ t) :
    Ring.choose (-5 / 2 : ℚ) (t - 4) =
      (4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) * ((t : ℚ) - 3) /
        (((t : ℚ) - 1 / 2) * ((t : ℚ) - 3 / 2)) * Ring.choose (-1 / 2 : ℚ) t := by
  have htq : (4 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
  have hne1 : (t : ℚ) - 1 / 2 ≠ 0 := by linarith
  have hne3 : (t : ℚ) - 3 / 2 ≠ 0 := by linarith
  have hne13 : ((t : ℚ) - 1 / 2) * ((t : ℚ) - 3 / 2) ≠ 0 := mul_ne_zero hne1 hne3
  apply mul_left_cancel₀ hne13
  rw [choose_neg_five_halves_eq, Nat.cast_sub ht]; push_cast
  have h1 := choose_neg_half_pred_mul (t - 3) (by omega)
  rw [show t - 3 - 1 = t - 4 by omega, Nat.cast_sub (by omega : 3 ≤ t)] at h1; push_cast at h1
  have h2 := choose_neg_half_pred_mul (t - 2) (by omega)
  rw [show t - 2 - 1 = t - 3 by omega, Nat.cast_sub (by omega : 2 ≤ t)] at h2; push_cast at h2
  have h3 := choose_neg_half_pred_mul (t - 1) (by omega)
  rw [show t - 1 - 1 = t - 2 by omega, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at h3
  have h4 := choose_neg_half_pred_mul t (by omega)
  have hdiv : (((t : ℚ) - 1 / 2) * ((t : ℚ) - 3 / 2)) *
      ((4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) * ((t : ℚ) - 3) /
        (((t : ℚ) - 1 / 2) * ((t : ℚ) - 3 / 2)) * Ring.choose (-1 / 2 : ℚ) t) =
      (4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) * ((t : ℚ) - 3) *
        Ring.choose (-1 / 2 : ℚ) t := by
    rw [← mul_assoc, mul_div_cancel₀ _ hne13]
  rw [hdiv]
  calc
    (((t : ℚ) - 1 / 2) * ((t : ℚ) - 3 / 2)) *
        ((4 / 3 : ℚ) * ((t : ℚ) - 4 + 1 / 2) * ((t : ℚ) - 4 + 3 / 2) *
          Ring.choose (-1 / 2 : ℚ) (t - 4))
        = (4 / 3 : ℚ) * ((t : ℚ) - 1 / 2) * ((t : ℚ) - 1 - 1 / 2) * ((t : ℚ) - 2 - 1 / 2) *
          (((t : ℚ) - 3 - 1 / 2) * Ring.choose (-1 / 2 : ℚ) (t - 4)) := by ring
    _ = -(4 / 3 : ℚ) * ((t : ℚ) - 3) * ((t : ℚ) - 1 / 2) * ((t : ℚ) - 1 - 1 / 2) *
          (((t : ℚ) - 2 - 1 / 2) * Ring.choose (-1 / 2 : ℚ) (t - 3)) := by rw [h1]; ring
    _ = (4 / 3 : ℚ) * ((t : ℚ) - 2) * ((t : ℚ) - 3) * ((t : ℚ) - 1 / 2) *
          (((t : ℚ) - 1 - 1 / 2) * Ring.choose (-1 / 2 : ℚ) (t - 2)) := by rw [h2]; ring
    _ = -(4 / 3 : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) * ((t : ℚ) - 3) *
          (((t : ℚ) - 1 / 2) * Ring.choose (-1 / 2 : ℚ) (t - 1)) := by rw [h3]; ring
    _ = _ := by rw [h4]; ring

/-! ### Proof of Lemma 3 (6): Positive half-integer evaluation -/

/-- **Lemma 3 (eq. 6)**: For every integer `t ≥ 1`, with `a = t + 1/2`,
`∑_{j=1}^{2t-1} (-1)^j j C_j X_a(j)/(4^j(2j-1)) * choose (a + j - 2) (2t - 1 - j)
  + (2/3) X_a(-1) * choose (a - 3) (2t) = -12 t (2t + 1) * choose (-1/2) t`. -/
theorem lemma3_half_int (t : ℕ) (ht : 1 ≤ t) :
    (∑ j ∈ Finset.Icc 1 (2 * t - 1),
        (-1 : ℚ) ^ j * (j : ℚ) * (catalan j : ℚ) * X1 ((t : ℚ) + 1 / 2) j /
          ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1)) *
          Ring.choose ((t : ℚ) + (j : ℚ) - 3 / 2) (2 * t - 1 - j)) +
      (2 / 3 : ℚ) * X1 ((t : ℚ) + 1 / 2) (-1) * Ring.choose ((t : ℚ) - 5 / 2) (2 * t) =
      -12 * (t : ℚ) * (2 * (t : ℚ) + 1) * Ring.choose (-1 / 2 : ℚ) t := by
  set a : ℚ := (t : ℚ) + 1 / 2
  have h1 := coeff_subst_w_one_add_w a (a - 3) (2 * t) (by omega)
  have h2 := subst1_master a (2 * t) (by dsimp only [a]; push_cast; ring)
  rw [h2] at h1
  have hlhs_eq :
      (∑ j ∈ Finset.Icc 1 (2 * t - 1),
          (-1 : ℚ) ^ j * (j : ℚ) * (catalan j : ℚ) * X1 a j /
            ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1)) *
            Ring.choose (a - 3 + (j : ℚ) + 1) (2 * t - 1 - j)) +
        (2 / 3 : ℚ) * X1 a (-1) * Ring.choose (a - 3) (2 * t) =
      (∑ j ∈ Finset.Icc 1 (2 * t - 1),
          (-1 : ℚ) ^ j * (j : ℚ) * (catalan j : ℚ) * X1 a j /
            ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1)) *
            Ring.choose ((t : ℚ) + (j : ℚ) - 3 / 2) (2 * t - 1 - j)) +
        (2 / 3 : ℚ) * X1 a (-1) * Ring.choose ((t : ℚ) - 5 / 2) (2 * t) := by
    have he1 : a - 3 = (t : ℚ) - 5 / 2 := by dsimp only [a]; ring
    rw [he1]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2; ring
  rw [← hlhs_eq, ← h1, map_add]
  have hodd_zero : PowerSeries.coeff (2 * t)
      (C (1 / 6 : ℚ) * PowerSeries.X *
        ((binomialSeries ℚ (-5 / 2 : ℚ)).subst (PowerSeries.X ^ 2)) *
        ((binomialSeries ℚ (-1 / 2 : ℚ)).subst (C (1 / 4 : ℚ) * PowerSeries.X ^ 2)) *
        (∑ k : Fin 5, C (B_coeff a k) * (PowerSeries.X ^ 2) ^ (k : ℕ))) = 0 := by
    have hhas : HasSubst (PowerSeries.X ^ 2 : ℚ⟦X⟧) := HasSubst.X_pow (by norm_num)
    have hhas4 : HasSubst (C (1 / 4 : ℚ) * PowerSeries.X : ℚ⟦X⟧) :=
      HasSubst.of_constantCoeff_zero' (by simp)
    set H4U : ℚ⟦X⟧ := (binomialSeries ℚ (-1 / 2 : ℚ)).subst (C (1 / 4 : ℚ) * PowerSeries.X)
    set BU : ℚ⟦X⟧ := ∑ k : Fin 5, C (B_coeff a k) * PowerSeries.X ^ (k : ℕ)
    have hH4sub : (binomialSeries ℚ (-1 / 2 : ℚ)).subst (C (1 / 4 : ℚ) * PowerSeries.X ^ 2) =
        H4U.subst (PowerSeries.X ^ 2) := by
      dsimp only [H4U]
      rw [PowerSeries.subst_comp_subst_apply hhas4 hhas, PowerSeries.subst_mul hhas,
        subst_C', PowerSeries.subst_X hhas]
    have hBsub : (∑ k : Fin 5, C (B_coeff a k) * (PowerSeries.X ^ 2) ^ (k : ℕ)) =
        BU.subst (PowerSeries.X ^ 2) := by
      dsimp only [BU]
      rw [← PowerSeries.coe_substAlgHom hhas, map_sum]
      simp only [PowerSeries.coe_substAlgHom hhas, PowerSeries.subst_mul hhas, subst_C',
        PowerSeries.subst_pow hhas, PowerSeries.subst_X hhas]
    have hre : C (1 / 6 : ℚ) * PowerSeries.X *
          ((binomialSeries ℚ (-5 / 2 : ℚ)).subst (PowerSeries.X ^ 2)) *
          H4U.subst (PowerSeries.X ^ 2) * BU.subst (PowerSeries.X ^ 2) =
        C (1 / 6 : ℚ) * (PowerSeries.X *
          ((binomialSeries ℚ (-5 / 2 : ℚ) * H4U * BU).subst (PowerSeries.X ^ 2))) := by
      rw [PowerSeries.subst_mul hhas, PowerSeries.subst_mul hhas]; ring
    rw [hH4sub, hBsub, hre, PowerSeries.coeff_C_mul, show 2 * t = (2 * (t - 1) + 1) + 1 by omega,
      PowerSeries.coeff_succ_X_mul, coeff_subst_X_sq_odd, mul_zero]
  rw [hodd_zero, zero_add]
  have hhas : HasSubst (PowerSeries.X ^ 2 : ℚ⟦X⟧) := HasSubst.X_pow (by norm_num)
  set LU : ℚ⟦X⟧ := ∑ k : Fin 5, C (L_coeff a k) * PowerSeries.X ^ (k : ℕ)
  have hLsub : (∑ k : Fin 5, C (L_coeff a k) * (PowerSeries.X ^ 2) ^ (k : ℕ)) =
      LU.subst (PowerSeries.X ^ 2) := by
    dsimp only [LU]
    rw [← PowerSeries.coe_substAlgHom hhas, map_sum]
    simp only [PowerSeries.coe_substAlgHom hhas, PowerSeries.subst_mul hhas, subst_C',
      PowerSeries.subst_pow hhas, PowerSeries.subst_X hhas]
  rw [hLsub, mul_assoc, ← PowerSeries.subst_mul hhas, PowerSeries.coeff_C_mul,
    coeff_subst_X_sq_even]
  dsimp only [LU]
  rw [Finset.mul_sum, map_sum]
  have hterm : ∀ k : Fin 5,
      PowerSeries.coeff t (binomialSeries ℚ (-5 / 2 : ℚ) * (C (L_coeff a k) * PowerSeries.X ^ (k : ℕ))) =
        L_coeff a k * (if (k : ℕ) ≤ t then Ring.choose (-5 / 2 : ℚ) (t - (k : ℕ)) else 0) := by
    intro k
    rw [show binomialSeries ℚ (-5 / 2 : ℚ) * (C (L_coeff a k) * PowerSeries.X ^ (k : ℕ)) =
        C (L_coeff a k) * (PowerSeries.X ^ (k : ℕ) * binomialSeries ℚ (-5 / 2 : ℚ)) by ring]
    rw [PowerSeries.coeff_C_mul]
    split_ifs with hle
    · rw [coeff_X_pow_mul_of_le hle, binomialSeries_coeff]; simp [smul_eq_mul]
    · rw [coeff_X_pow_mul_eq_zero_of_lt (by omega), mul_zero]
  simp_rw [hterm]
  have hne_half1 : (t : ℚ) - 1 / 2 ≠ 0 := by
    have : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
    linarith
  have hne_half3 : (t : ℚ) - 3 / 2 ≠ 0 := by
    intro h
    have h2t : 2 * (t : ℚ) = 3 := by linarith
    have h2t_nat : 2 * t = 3 := by exact_mod_cast h2t
    omega
  have h_k0 : Ring.choose (-5 / 2 : ℚ) t =
      (4 / 3 : ℚ) * ((t : ℚ) + 1 / 2) * ((t : ℚ) + 3 / 2) * Ring.choose (-1 / 2 : ℚ) t :=
    choose_neg_five_halves_eq t
  have h_k1 : (if 1 ≤ t then Ring.choose (-5 / 2 : ℚ) (t - 1) else 0) =
      -(4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) + 1 / 2) * Ring.choose (-1 / 2 : ℚ) t := by
    rw [ite_eq_left ht, choose_neg_five_halves_sub_one t ht]
  have h_k2 : (if 2 ≤ t then Ring.choose (-5 / 2 : ℚ) (t - 2) else 0) =
      (4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) - 1) * Ring.choose (-1 / 2 : ℚ) t := by
    by_cases ht2 : 2 ≤ t
    · rw [ite_eq_left ht2, choose_neg_five_halves_sub_two t ht2]
    · have ht1 : t = 1 := by omega
      subst ht1; simp
  have h_k3 : (if 3 ≤ t then Ring.choose (-5 / 2 : ℚ) (t - 3) else 0) =
      -(4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) / ((t : ℚ) - 1 / 2) *
        Ring.choose (-1 / 2 : ℚ) t := by
    by_cases ht3 : 3 ≤ t
    · rw [ite_eq_left ht3, choose_neg_five_halves_sub_three t ht3]
    · rw [ite_eq_right ht3]
      have hcases : t = 1 ∨ t = 2 := by omega
      rcases hcases with rfl | rfl <;> norm_num
  have h_k4 : (if 4 ≤ t then Ring.choose (-5 / 2 : ℚ) (t - 4) else 0) =
      (4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) * ((t : ℚ) - 3) /
        (((t : ℚ) - 1 / 2) * ((t : ℚ) - 3 / 2)) * Ring.choose (-1 / 2 : ℚ) t := by
    by_cases ht4 : 4 ≤ t
    · rw [ite_eq_left ht4, choose_neg_five_halves_sub_four t ht4]
    · rw [ite_eq_right ht4]
      have hcases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases hcases with rfl | rfl | rfl <;> norm_num
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_3, fin5_val_4,
    Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  rw [h_k0, h_k1, h_k2, h_k3, h_k4]
  have hfac := identity_10_half (t : ℚ) hne_half1 hne_half3
  have hfactor_out :
      (1 / 3 : ℚ) *
        (L_coeff a 0 * ((4 / 3 : ℚ) * ((t : ℚ) + 1 / 2) * ((t : ℚ) + 3 / 2) * Ring.choose (-1 / 2 : ℚ) t) +
          L_coeff a 1 * (-(4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) + 1 / 2) * Ring.choose (-1 / 2 : ℚ) t) +
          L_coeff a 2 * ((4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) - 1) * Ring.choose (-1 / 2 : ℚ) t) +
          L_coeff a 3 * (-(4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) / ((t : ℚ) - 1 / 2) *
            Ring.choose (-1 / 2 : ℚ) t) +
          L_coeff a 4 * ((4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) * ((t : ℚ) - 3) /
            (((t : ℚ) - 1 / 2) * ((t : ℚ) - 3 / 2)) * Ring.choose (-1 / 2 : ℚ) t)) =
      ((1 / 3 : ℚ) *
        (L_coeff ((t : ℚ) + 1 / 2) 0 * ((4 / 3 : ℚ) * ((t : ℚ) + 1 / 2) * ((t : ℚ) + 3 / 2)) +
          L_coeff ((t : ℚ) + 1 / 2) 1 * (-(4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) + 1 / 2)) +
          L_coeff ((t : ℚ) + 1 / 2) 2 * ((4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) - 1)) +
          L_coeff ((t : ℚ) + 1 / 2) 3 * (-(4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) /
            ((t : ℚ) - 1 / 2)) +
          L_coeff ((t : ℚ) + 1 / 2) 4 * ((4 / 3 : ℚ) * (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) *
            ((t : ℚ) - 3) / (((t : ℚ) - 1 / 2) * ((t : ℚ) - 3 / 2))))) *
        Ring.choose (-1 / 2 : ℚ) t := by dsimp only [a]; ring
  rw [hfactor_out, hfac]

/-! ### Proof of Lemma 3 (7): Negative integer evaluation -/

/-- **Lemma 3 (eq. 7)**: For every integer `s ≥ 1`,
`∑_{j=1}^{s+1} (-1)^j j C_j X_{-s}(j)/(4^j(2j-1)) * choose (2s + j + 1) (s + 1 - j)
  + (2/3) X_{-s}(-1) * choose (2s) (s + 2) = -6 s (2s + 1) * (2s choose s) / 4^s`. -/
theorem lemma3_neg_int (s : ℕ) (hs : 1 ≤ s) :
    (∑ j ∈ Finset.Icc 1 (s + 1),
        (-1 : ℚ) ^ j * (j : ℚ) * (catalan j : ℚ) * X1 (-(s : ℚ)) j /
          ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1)) *
          Ring.choose (((2 * s + j + 1 : ℕ) : ℚ)) (s + 1 - j)) +
      (2 / 3 : ℚ) * X1 (-(s : ℚ)) (-1) * Ring.choose (((2 * s : ℕ) : ℚ)) (s + 2) =
      -6 * (s : ℚ) * (2 * (s : ℚ) + 1) * ((Nat.centralBinom s : ℕ) : ℚ) / (4 : ℚ) ^ s := by
  have h1 := coeff_subst_w_one_add_w (-(s : ℚ)) ((2 * s : ℕ) : ℚ) (s + 2) (by omega)
  have hlhs_eq :
      (∑ j ∈ Finset.Icc 1 (s + 2 - 1),
          (-1 : ℚ) ^ j * (j : ℚ) * (catalan j : ℚ) * X1 (-(s : ℚ)) j /
            ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1)) *
            Ring.choose (((2 * s : ℕ) : ℚ) + (j : ℚ) + 1) (s + 2 - 1 - j)) +
        (2 / 3 : ℚ) * X1 (-(s : ℚ)) (-1) * Ring.choose (((2 * s : ℕ) : ℚ)) (s + 2) =
      (∑ j ∈ Finset.Icc 1 (s + 1),
          (-1 : ℚ) ^ j * (j : ℚ) * (catalan j : ℚ) * X1 (-(s : ℚ)) j /
            ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1)) *
            Ring.choose (((2 * s + j + 1 : ℕ) : ℚ)) (s + 1 - j)) +
        (2 / 3 : ℚ) * X1 (-(s : ℚ)) (-1) * Ring.choose (((2 * s : ℕ) : ℚ)) (s + 2) := by
    have hsub : s + 2 - 1 = s + 1 := by omega
    rw [hsub]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2; push_cast; ring
  rw [← hlhs_eq, ← h1]
  set u : ℚ⟦X⟧ := PowerSeries.X
  set k1 : ℚ⟦X⟧ := (binomialSeries ℚ (1 / 2 : ℚ)).subst (-u)
  set k4 : ℚ⟦X⟧ := (binomialSeries ℚ (1 / 2 : ℚ)).subst (C (-4 : ℚ) * u)
  set z : ℚ⟦X⟧ := C (1 / 2 : ℚ) * (1 + k4)
  have hhas_nu : HasSubst (-u) := HasSubst.of_constantCoeff_zero' (by simp [u])
  have hhas_n4u : HasSubst (C (-4 : ℚ) * u) := HasSubst.of_constantCoeff_zero' (by simp [u])
  have hcc_k1 : constantCoeff k1 = 1 := constantCoeff_subst_binomialSeries (by simp [u]) _
  have hcc_k4 : constantCoeff k4 = 1 := constantCoeff_subst_binomialSeries (by simp [u]) _
  have hcc_z : constantCoeff z = 1 := by
    simp only [z, map_mul, map_add, map_one, constantCoeff_C, hcc_k4]; norm_num
  have hcc_z_ne : constantCoeff z ≠ 0 := by rw [hcc_z]; norm_num
  have hcc_k1_ne : constantCoeff k1 ≠ 0 := by rw [hcc_k1]; norm_num
  have hcc_k4_ne : constantCoeff k4 ≠ 0 := by rw [hcc_k4]; norm_num
  have hcc_zinv2_ne : constantCoeff (z⁻¹ ^ 2) ≠ 0 := by
    rw [map_pow, PowerSeries.constantCoeff_inv, hcc_z]; norm_num
  have hk1_sq : k1 ^ 2 = 1 - u := by
    dsimp only [k1]
    rw [subst_binomialSeries_half_sq hhas_nu]; ring
  have hk4_sq : k4 ^ 2 = 1 - C (4 : ℚ) * u := by
    dsimp only [k4]
    rw [subst_binomialSeries_half_sq hhas_n4u, map_neg]; ring
  have hz2 : z ^ 2 = z - u := by
    dsimp only [z]
    have h14 : C (1 / 2 : ℚ) * C (1 / 2 : ℚ) = C (1 / 4 : ℚ) := by rw [← map_mul]; norm_num
    have h44 : C (1 / 4 : ℚ) * C (4 : ℚ) = 1 := by rw [← map_mul]; norm_num
    have h24 : C (1 / 4 : ℚ) * (2 : ℚ⟦X⟧) = C (1 / 2 : ℚ) := by
      rw [C_ofNat' 2, ← map_mul]; norm_num
    calc
      (C (1 / 2) * (1 + k4)) ^ 2 = (C (1 / 2) * C (1 / 2)) * (1 + 2 * k4 + k4 ^ 2) := by ring
      _ = C (1 / 4) * (1 + 2 * k4 + (1 - C 4 * u)) := by rw [h14, hk4_sq]
      _ = (C (1 / 4) * 2) * (1 + k4) - (C (1 / 4) * C 4) * u := by ring
      _ = C (1 / 2) * (1 + k4) - u := by rw [h24, h44, one_mul]
  have hzz : z * z⁻¹ = 1 := PowerSeries.mul_inv_cancel z hcc_z_ne
  have hk1_inv : k1 * k1⁻¹ = 1 := PowerSeries.mul_inv_cancel k1 hcc_k1_ne
  have hk4_inv : k4 * k4⁻¹ = 1 := PowerSeries.mul_inv_cancel k4 hcc_k4_ne
  rw [coeff_subst_change_of_var (s + 2) _ hcc_zinv2_ne]
  have hhas_w : HasSubst (u * z⁻¹ ^ 2) := HasSubst.of_constantCoeff_zero' (by simp [u])
  have hhas_v : HasSubst (PowerSeries.X * (1 + PowerSeries.X) : ℚ⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hw_one : 1 + u * z⁻¹ ^ 2 = z⁻¹ := by
    have hu_eq : u = z - z ^ 2 := by rw [hz2]; ring
    calc
      1 + u * z⁻¹ ^ 2 = 1 + (z - z ^ 2) * z⁻¹ ^ 2 := by rw [hu_eq]
      _ = 1 + (z * z⁻¹) * z⁻¹ - (z * z⁻¹) ^ 2 := by ring
      _ = z⁻¹ := by rw [hzz]; ring
  have hv_subst : (PowerSeries.X * (1 + PowerSeries.X) : ℚ⟦X⟧).subst (u * z⁻¹ ^ 2) =
      (1 - z) * z⁻¹ ^ 2 := by
    rw [PowerSeries.subst_mul hhas_w, PowerSeries.subst_add hhas_w, subst_one' hhas_w,
      PowerSeries.subst_X hhas_w, hw_one]
    have hu_eq : u = z * (1 - z) := by
      calc u = z - z ^ 2 := by rw [hz2]; ring
        _ = z * (1 - z) := by ring
    calc
      u * z⁻¹ ^ 2 * z⁻¹ = z * (1 - z) * z⁻¹ ^ 3 := by rw [hu_eq]; ring
      _ = (z * z⁻¹) * ((1 - z) * z⁻¹ ^ 2) := by ring
      _ = (1 - z) * z⁻¹ ^ 2 := by rw [hzz, one_mul]
  have hhas_vu : HasSubst ((1 - z) * z⁻¹ ^ 2) :=
    HasSubst.of_constantCoeff_zero' (by rw [map_mul, map_sub, map_one, hcc_z]; norm_num)
  have hsqrt_v : (binomialSeries ℚ (1 / 2 : ℚ)).subst ((1 - z) * z⁻¹ ^ 2) = z⁻¹ * k1 := by
    apply eq_of_sq_eq_of_constantCoeff_eq_one
    · rw [subst_binomialSeries_half_sq hhas_vu, mul_pow, hk1_sq]
      calc
        1 + (1 - z) * z⁻¹ ^ 2 = (z * z⁻¹) ^ 2 + (1 - z) * z⁻¹ ^ 2 := by rw [hzz, one_pow]
        _ = (z ^ 2 - z + 1) * z⁻¹ ^ 2 := by ring
        _ = (1 - u) * z⁻¹ ^ 2 := by rw [hz2]; ring
        _ = z⁻¹ ^ 2 * (1 - u) := by ring
    · exact constantCoeff_subst_binomialSeries (by
        rw [map_mul, map_sub, map_one, hcc_z]; norm_num) _
    · rw [map_mul, PowerSeries.constantCoeff_inv, hcc_z, hcc_k1]; norm_num
  have hbinom_v : (binomialSeries ℚ (-5 / 2 : ℚ)).subst ((1 - z) * z⁻¹ ^ 2) =
      z ^ 5 * k1⁻¹ ^ 5 := by
    have h5_v : (binomialSeries ℚ (-5 / 2 : ℚ)).subst ((1 - z) * z⁻¹ ^ 2) * (z⁻¹ * k1) ^ 5 = 1 := by
      rw [← hsqrt_v, ← PowerSeries.subst_pow hhas_vu, ← PowerSeries.subst_mul hhas_vu,
        ← binomialSeries_nsmul 5, ← binomialSeries_add]
      have h0 : (-5 / 2 : ℚ) + ((5 : ℕ) : ℚ) * (1 / 2 : ℚ) = 0 := by norm_num
      rw [h0, binomialSeries_zero, subst_one' hhas_vu]
    have hinv5 : (z⁻¹ * k1) ^ 5 * (z ^ 5 * k1⁻¹ ^ 5) = 1 := by
      rw [mul_pow]
      calc z⁻¹ ^ 5 * k1 ^ 5 * (z ^ 5 * k1⁻¹ ^ 5)
          = (z * z⁻¹) ^ 5 * (k1 * k1⁻¹) ^ 5 := by ring
        _ = 1 := by rw [hzz, hk1_inv]; norm_num
    calc
      (binomialSeries ℚ (-5 / 2 : ℚ)).subst ((1 - z) * z⁻¹ ^ 2)
          = (binomialSeries ℚ (-5 / 2 : ℚ)).subst ((1 - z) * z⁻¹ ^ 2) *
              ((z⁻¹ * k1) ^ 5 * (z ^ 5 * k1⁻¹ ^ 5)) := by rw [hinv5, mul_one]
      _ = ((binomialSeries ℚ (-5 / 2 : ℚ)).subst ((1 - z) * z⁻¹ ^ 2) * (z⁻¹ * k1) ^ 5) *
            (z ^ 5 * k1⁻¹ ^ 5) := by ring
      _ = z ^ 5 * k1⁻¹ ^ 5 := by rw [h5_v, one_mul]
  have hzinv2_inv : (z⁻¹ ^ 2)⁻¹ = z ^ 2 := by
    have hmul : z⁻¹ ^ 2 * z ^ 2 = 1 := by
      calc z⁻¹ ^ 2 * z ^ 2 = (z * z⁻¹) ^ 2 := by ring
        _ = 1 := by rw [hzz, one_pow]
    calc
      (z⁻¹ ^ 2)⁻¹ = (z⁻¹ ^ 2)⁻¹ * (z⁻¹ ^ 2 * z ^ 2) := by rw [hmul, mul_one]
      _ = (z⁻¹ ^ 2 * (z⁻¹ ^ 2)⁻¹) * z ^ 2 := by ring
      _ = z ^ 2 := by rw [PowerSeries.mul_inv_cancel _ hcc_zinv2_ne, one_mul]
  have hdk1 : d⁄dX k1 = C (-1 / 2 : ℚ) * k1⁻¹ := by
    dsimp only [k1]
    rw [derivative_subst_binomialSeries_half hhas_nu (by simp [u]), map_neg,
      PowerSeries.derivative_X]
    have hneg : C (-1 / 2 : ℚ) = -C (1 / 2 : ℚ) := by rw [← map_neg]; norm_num
    rw [hneg]; ring
  have hdk4 : d⁄dX k4 = C (-2 : ℚ) * k4⁻¹ := by
    dsimp only [k4]
    rw [derivative_subst_binomialSeries_half hhas_n4u (by simp [u]), (PowerSeries.derivative (R := ℚ)).leibniz,
      PowerSeries.derivative_C, PowerSeries.derivative_X]
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
    have h12 : C (1 / 2 : ℚ) * C (-4 : ℚ) = C (-2 : ℚ) := by rw [← map_mul]; norm_num
    calc C (1 / 2) * k4⁻¹ * C (-4) = (C (1 / 2) * C (-4)) * k4⁻¹ := by ring
      _ = C (-2) * k4⁻¹ := by rw [h12]
  have hderiv_w : d⁄dX (u * z⁻¹ ^ 2) = z⁻¹ ^ 2 * k4⁻¹ := by
    have hw_sub : u * z⁻¹ ^ 2 = z⁻¹ - 1 := eq_sub_of_add_eq' hw_one
    rw [hw_sub, map_sub, PowerSeries.derivative_one, sub_zero, PowerSeries.derivative_inv']
    have hdz : d⁄dX z = -k4⁻¹ := by
      dsimp only [z]
      rw [(PowerSeries.derivative (R := ℚ)).leibniz, PowerSeries.derivative_C, map_add, PowerSeries.derivative_one,
        zero_add, hdk4]
      simp only [smul_eq_mul, mul_zero, add_zero]
      have h1 : C (1 / 2 : ℚ) * C (-2 : ℚ) = -1 := by rw [← map_mul]; norm_num
      calc C (1 / 2) * (C (-2) * k4⁻¹) = (C (1 / 2) * C (-2)) * k4⁻¹ := by ring
        _ = -k4⁻¹ := by rw [h1]; ring
    rw [hdz]; ring
  have hbinom_2s : (binomialSeries ℚ ((2 * s : ℕ) : ℚ)).subst (u * z⁻¹ ^ 2) = z⁻¹ ^ (2 * s) := by
    rw [binomialSeries_nat, PowerSeries.subst_pow hhas_w, PowerSeries.subst_add hhas_w,
      subst_one' hhas_w, PowerSeries.subst_X hhas_w, hw_one]
  rw [PowerSeries.subst_mul hhas_w, hbinom_2s, PowerSeries.subst_comp_subst_apply hhas_v hhas_w,
    hv_subst, PowerSeries.subst_mul hhas_vu, PowerSeries.subst_mul hhas_vu, subst_C',
    PowerSeries.subst_coe hhas_vu, hbinom_v, hzinv2_inv, hderiv_w]
  have hpow_z : z⁻¹ ^ (2 * s) * z ^ 5 * (z ^ 2) ^ (s + 2 + 1) * z⁻¹ ^ 2 = z ^ 9 := by
    rw [← pow_mul]
    have h1' : 2 * (s + 2 + 1) + 5 = (2 * s + 2) + 9 := by omega
    have hzz_pow : z⁻¹ ^ (2 * s + 2) * z ^ (2 * s + 2) = 1 := by
      rw [mul_comm, ← mul_pow, hzz, one_pow]
    calc
      z⁻¹ ^ (2 * s) * z ^ 5 * z ^ (2 * (s + 2 + 1)) * z⁻¹ ^ 2
          = (z⁻¹ ^ (2 * s) * z⁻¹ ^ 2) * (z ^ (2 * (s + 2 + 1)) * z ^ 5) := by ring
      _ = z⁻¹ ^ (2 * s + 2) * z ^ (2 * (s + 2 + 1) + 5) := by rw [← pow_add, ← pow_add]
      _ = z⁻¹ ^ (2 * s + 2) * (z ^ (2 * s + 2) * z ^ 9) := by rw [h1', pow_add z (2 * s + 2) 9]
      _ = (z⁻¹ ^ (2 * s + 2) * z ^ (2 * s + 2)) * z ^ 9 := by ring
      _ = z ^ 9 := by rw [hzz_pow, one_mul]
  have hint_eq :
      z⁻¹ ^ (2 * s) *
          (C (1 / 3) * Polynomial.aeval ((1 - z) * z⁻¹ ^ 2) (P_star (-(s : ℚ))) *
            (z ^ 5 * k1⁻¹ ^ 5)) *
          (z ^ 2) ^ (s + 2 + 1) * (z⁻¹ ^ 2 * k4⁻¹) =
      C (1 / 3) * k1⁻¹ ^ 5 * k4⁻¹ *
        (z ^ 9 * Polynomial.aeval ((1 - z) * z⁻¹ ^ 2) (P_star (-(s : ℚ)))) := by
    calc _ = (z⁻¹ ^ (2 * s) * z ^ 5 * (z ^ 2) ^ (s + 2 + 1) * z⁻¹ ^ 2) *
          (C (1 / 3) * k1⁻¹ ^ 5 * k4⁻¹ *
            Polynomial.aeval ((1 - z) * z⁻¹ ^ 2) (P_star (-(s : ℚ)))) := by ring
      _ = _ := by rw [hpow_z]; ring
  rw [hint_eq, P_star_subst2 (-(s : ℚ)) hz2 hzz]
  have h2z : 2 * z - 1 = k4 := by
    dsimp only [z]
    rw [C_ofNat' 2]
    have h2h : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by rw [← map_mul]; norm_num
    calc C 2 * (C (1 / 2) * (1 + k4)) - 1 = (C 2 * C (1 / 2)) * (1 + k4) - 1 := by ring
      _ = k4 := by rw [h2h, one_mul]; ring
  have halg : ∀ q : ℚ, algebraMap ℚ ℚ⟦X⟧ q = C q := fun _ => rfl
  simp only [halg, h2z, mul_add, map_add]
  have hB_zero : PowerSeries.coeff (s + 2)
      (C (1 / 3 : ℚ) * k1⁻¹ ^ 5 * k4⁻¹ *
        (C (-1 / 2 : ℚ) * ∑ k : Fin 5,
          C ((-1 : ℚ) ^ (k : ℕ) * B_coeff (-(s : ℚ)) k) * u ^ (4 - (k : ℕ)))) = 0 := by
    set G2 : ℚ⟦X⟧ := C (1 / 3 : ℚ) * k1⁻¹ ^ 3 * k4 * T_eval (-(s : ℚ)) u
    have hdT : d⁄dX (T_eval (-(s : ℚ)) u) = T_deriv_eval (-(s : ℚ)) u := by
      unfold T_eval T_deriv_eval
      simp only [halg, map_add, map_sub, (PowerSeries.derivative (R := ℚ)).leibniz, PowerSeries.derivative_C,
        PowerSeries.derivative_pow, smul_eq_mul, mul_zero, add_zero, zero_sub, Nat.cast_ofNat]
      have hdu : d⁄dX u = 1 := PowerSeries.derivative_X
      rw [hdu, pow_one, mul_one]
      have h2 : C (-12 * (-(s : ℚ) - 2) * (2 * -(s : ℚ) - 1)) =
          C (-6 * (-(s : ℚ) - 2) * (2 * -(s : ℚ) - 1)) * 2 := by
        rw [C_ofNat' 2, ← map_mul]; congr 1; ring
      rw [h2]; ring
    have hG2_eq : u * d⁄dX G2 - C ((s + 2 : ℕ) : ℚ) * G2 =
        C (1 / 3 : ℚ) * k1⁻¹ ^ 5 * k4⁻¹ *
          (C (-1 / 2 : ℚ) * ∑ k : Fin 5,
            C ((-1 : ℚ) ^ (k : ℕ) * B_coeff (-(s : ℚ)) k) * u ^ (4 - (k : ℕ))) := by
      have hid := identity_4_recip (R := ℚ⟦X⟧) (-(s : ℚ)) u
      simp only [halg] at hid
      rw [hid]
      dsimp only [G2]
      rw [(PowerSeries.derivative (R := ℚ)).leibniz, (PowerSeries.derivative (R := ℚ)).leibniz, (PowerSeries.derivative (R := ℚ)).leibniz, PowerSeries.derivative_C,
        derivative_inv_pow k1 3, hdk1, hdk4, hdT]
      simp only [smul_eq_mul, mul_zero, add_zero, Nat.cast_ofNat]
      have hk1_red : k1⁻¹ ^ 3 = k1⁻¹ ^ 5 * (1 - u) := by
        calc k1⁻¹ ^ 3 = k1⁻¹ ^ 3 * (k1 * k1⁻¹) ^ 2 := by rw [hk1_inv, one_pow, mul_one]
          _ = k1⁻¹ ^ 5 * k1 ^ 2 := by ring
          _ = k1⁻¹ ^ 5 * (1 - u) := by rw [hk1_sq]
      have hk4_red : k4 = k4⁻¹ * (1 - C 4 * u) := by
        calc k4 = k4 * (k4 * k4⁻¹) := by rw [hk4_inv, mul_one]
          _ = k4⁻¹ * k4 ^ 2 := by ring
          _ = k4⁻¹ * (1 - C 4 * u) := by rw [hk4_sq]
      rw [hk1_red]
      generalize k4⁻¹ = K4i at hk4_red ⊢
      rw [hk4_red]
      have hcast_s : C (((s + 2 : ℕ) : ℚ)) = -C (-(s : ℚ) - 2) := by
        rw [← map_neg]; congr 1; push_cast; ring
      rw [hcast_s]
      have hCneg2 : (C (-2 : ℚ) : ℚ⟦X⟧) = -2 := by rw [map_neg, ← C_ofNat' 2]
      have hhalf_neg : (C (-1 / 2 : ℚ) : ℚ⟦X⟧) = -C (1 / 2 : ℚ) := by
        rw [← map_neg]; norm_num
      have h2_12 : (2 : ℚ⟦X⟧) * C (1 / 2 : ℚ) = 1 := by
        rw [C_ofNat' 2, ← map_mul]; norm_num
      rw [hCneg2, ← C_ofNat' 4, ← C_ofNat' 3, hhalf_neg]
      generalize T_eval (-(s : ℚ)) u = Tval
      generalize T_deriv_eval (-(s : ℚ)) u = Tder
      generalize k1⁻¹ = K1i
      generalize C (1 / 3 : ℚ) = c13
      generalize C (-(s : ℚ) - 2) = csm
      generalize C (1 / 2 : ℚ) = c12 at h2_12 ⊢
      generalize u = U
      trans (c13 * K1i ^ 5 * K4i *
        (csm * ((1 - U) * (1 - 4 * U)) * Tval +
          U * ((1 - U) * (1 - 4 * U)) * Tder +
          ((-c12 * U - 4 * U ^ 2) + (2 * c12 - 1) * (2 * U - 6 * U ^ 2)) * Tval))
      · ring
      · rw [h2_12]; ring
    rw [← hG2_eq]
    exact coeff_X_mul_deriv_sub_nsmul (s + 2) G2
  rw [hB_zero, zero_add]
  have hk1_neg5 : k1⁻¹ ^ 5 = (binomialSeries ℚ (-5 / 2 : ℚ)).subst (-u) := by
    have hmul : (binomialSeries ℚ (-5 / 2 : ℚ)).subst (-u) * k1 ^ 5 = 1 := by
      dsimp only [k1]
      rw [← PowerSeries.subst_pow hhas_nu, ← PowerSeries.subst_mul hhas_nu,
        ← binomialSeries_nsmul 5, ← binomialSeries_add]
      have h0 : (-5 / 2 : ℚ) + ((5 : ℕ) : ℚ) * (1 / 2 : ℚ) = 0 := by norm_num
      rw [h0, binomialSeries_zero, subst_one' hhas_nu]
    have hinv5 : k1 ^ 5 * k1⁻¹ ^ 5 = 1 := by rw [← mul_pow, hk1_inv, one_pow]
    calc k1⁻¹ ^ 5 = ((binomialSeries ℚ (-5 / 2 : ℚ)).subst (-u) * k1 ^ 5) * k1⁻¹ ^ 5 := by
          rw [hmul, one_mul]
      _ = (binomialSeries ℚ (-5 / 2 : ℚ)).subst (-u) * (k1 ^ 5 * k1⁻¹ ^ 5) := by ring
      _ = (binomialSeries ℚ (-5 / 2 : ℚ)).subst (-u) := by rw [hinv5, mul_one]
  have h16 : C (1 / 3 : ℚ) * C (1 / 2 : ℚ) = C (1 / 6 : ℚ) := by rw [← map_mul]; norm_num
  have hL_simp :
      C (1 / 3 : ℚ) * k1⁻¹ ^ 5 * k4⁻¹ *
          (C (1 / 2 : ℚ) * k4 *
            ∑ k : Fin 5, C ((-1 : ℚ) ^ (k : ℕ) * L_coeff (-(s : ℚ)) k) * u ^ (4 - (k : ℕ))) =
      C (1 / 6 : ℚ) *
        ∑ k : Fin 5, C ((-1 : ℚ) ^ (k : ℕ) * L_coeff (-(s : ℚ)) k) *
          (u ^ (4 - (k : ℕ)) * (binomialSeries ℚ (-5 / 2 : ℚ)).subst (-u)) := by
    rw [← hk1_neg5]
    calc
      C (1 / 3) * k1⁻¹ ^ 5 * k4⁻¹ *
          (C (1 / 2) * k4 *
            ∑ k : Fin 5, C ((-1 : ℚ) ^ (k : ℕ) * L_coeff (-(s : ℚ)) k) * u ^ (4 - (k : ℕ)))
          = (C (1 / 3) * C (1 / 2)) * (k4 * k4⁻¹) *
            (k1⁻¹ ^ 5 *
              ∑ k : Fin 5, C ((-1 : ℚ) ^ (k : ℕ) * L_coeff (-(s : ℚ)) k) * u ^ (4 - (k : ℕ))) := by
            ring
      _ = C (1 / 6) *
            (k1⁻¹ ^ 5 *
              ∑ k : Fin 5, C ((-1 : ℚ) ^ (k : ℕ) * L_coeff (-(s : ℚ)) k) * u ^ (4 - (k : ℕ))) := by
            rw [h16, hk4_inv, mul_one]
      _ = C (1 / 6) *
            ∑ k : Fin 5, C ((-1 : ℚ) ^ (k : ℕ) * L_coeff (-(s : ℚ)) k) *
              (u ^ (4 - (k : ℕ)) * k1⁻¹ ^ 5) := by
            rw [Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun k _ => by ring
  rw [hL_simp, PowerSeries.coeff_C_mul, map_sum]
  have hcoeff_neg : ∀ m : ℕ,
      PowerSeries.coeff m ((binomialSeries ℚ (-5 / 2 : ℚ)).subst (-u)) =
        (-1 : ℚ) ^ m * Ring.choose (-5 / 2 : ℚ) m := by
    intro m
    have hresc : (binomialSeries ℚ (-5 / 2 : ℚ)).subst (-u) =
        PowerSeries.rescale (-1 : ℚ) (binomialSeries ℚ (-5 / 2 : ℚ)) := by
      rw [PowerSeries.rescale_eq_subst]
      congr 1; simp [u]
    rw [hresc, PowerSeries.coeff_rescale, binomialSeries_coeff]
    simp [smul_eq_mul]
  have hterm : ∀ k : Fin 5,
      PowerSeries.coeff (s + 2)
        (C ((-1 : ℚ) ^ (k : ℕ) * L_coeff (-(s : ℚ)) k) *
          (u ^ (4 - (k : ℕ)) * (binomialSeries ℚ (-5 / 2 : ℚ)).subst (-u))) =
      L_coeff (-(s : ℚ)) k *
        (if 4 - (k : ℕ) ≤ s + 2 then
          (-1 : ℚ) ^ s * Ring.choose (-5 / 2 : ℚ) (s + 2 - (4 - (k : ℕ)))
        else 0) := by
    intro k
    rw [PowerSeries.coeff_C_mul]
    split_ifs with hle
    · rw [coeff_X_pow_mul_of_le hle, hcoeff_neg]
      have hsign : (-1 : ℚ) ^ (k : ℕ) * (-1 : ℚ) ^ (s + 2 - (4 - (k : ℕ))) = (-1 : ℚ) ^ s := by
        rw [← pow_add]
        have hpar : (k : ℕ) + (s + 2 - (4 - (k : ℕ))) = s + 2 * ((k : ℕ) - 1) ∨
            ((k : ℕ) = 0 ∧ (k : ℕ) + (s + 2 - (4 - (k : ℕ))) + 2 = s) := by
          have hk : (k : ℕ) ≤ 4 := Nat.lt_succ_iff.mp k.isLt
          omega
        rcases hpar with heq | ⟨_, heq⟩
        · rw [heq, pow_add, pow_mul]; norm_num
        · rw [show (-1 : ℚ) ^ s = (-1 : ℚ) ^ ((k : ℕ) + (s + 2 - (4 - (k : ℕ)))) * (-1 : ℚ) ^ 2
            by rw [← pow_add, heq]]
          norm_num
      calc
        (-1 : ℚ) ^ (k : ℕ) * L_coeff (-(s : ℚ)) k *
            ((-1 : ℚ) ^ (s + 2 - (4 - (k : ℕ))) * Ring.choose (-5 / 2 : ℚ) (s + 2 - (4 - (k : ℕ))))
            = L_coeff (-(s : ℚ)) k *
              (((-1 : ℚ) ^ (k : ℕ) * (-1 : ℚ) ^ (s + 2 - (4 - (k : ℕ)))) *
                Ring.choose (-5 / 2 : ℚ) (s + 2 - (4 - (k : ℕ)))) := by ring
        _ = _ := by rw [hsign]
    · rw [coeff_X_pow_mul_eq_zero_of_lt (by omega), mul_zero, mul_zero]
  simp_rw [hterm]
  have hcb_eq : (-1 : ℚ) ^ s * Ring.choose (-1 / 2 : ℚ) s =
      ((Nat.centralBinom s : ℕ) : ℚ) / (4 : ℚ) ^ s := by
    rw [choose_neg_half s]
    have hsq : (-1 : ℚ) ^ s * (-1 : ℚ) ^ s = 1 := by rw [← mul_pow]; norm_num
    calc
      (-1 : ℚ) ^ s * ((-1 : ℚ) ^ s * ↑s.centralBinom / 4 ^ s)
          = ((-1 : ℚ) ^ s * (-1 : ℚ) ^ s) * ↑s.centralBinom / 4 ^ s := by ring
      _ = ↑s.centralBinom / 4 ^ s := by rw [hsq, one_mul]
  have hs1 : (s : ℚ) + 1 ≠ 0 := by positivity
  have hs2 : (s : ℚ) + 2 ≠ 0 := by positivity
  have h_k0 : (if 4 ≤ s + 2 then (-1 : ℚ) ^ s * Ring.choose (-5 / 2 : ℚ) (s + 2 - 4) else 0) =
      (4 / 3 : ℚ) * (s : ℚ) * ((s : ℚ) - 1) * ((-1 : ℚ) ^ s * Ring.choose (-1 / 2 : ℚ) s) := by
    by_cases hs2' : 2 ≤ s
    · rw [ite_eq_left (by omega), show s + 2 - 4 = s - 2 by omega, choose_neg_five_halves_sub_two s hs2']
      ring
    · have hs_eq : s = 1 := by omega
      subst hs_eq; simp
  have h_k1 : (-1 : ℚ) ^ s * Ring.choose (-5 / 2 : ℚ) (s + 2 - 3) =
      -(4 / 3 : ℚ) * (s : ℚ) * ((s : ℚ) + 1 / 2) * ((-1 : ℚ) ^ s * Ring.choose (-1 / 2 : ℚ) s) := by
    rw [show s + 2 - 3 = s - 1 by omega, choose_neg_five_halves_sub_one s hs]; ring
  have h_k2 : (-1 : ℚ) ^ s * Ring.choose (-5 / 2 : ℚ) s =
      (4 / 3 : ℚ) * ((s : ℚ) + 1 / 2) * ((s : ℚ) + 3 / 2) *
        ((-1 : ℚ) ^ s * Ring.choose (-1 / 2 : ℚ) s) := by
    rw [choose_neg_five_halves_eq]; ring
  have h_k3 : (-1 : ℚ) ^ s * Ring.choose (-5 / 2 : ℚ) (s + 1) =
      -(4 / 3 : ℚ) * ((s : ℚ) + 1 / 2) * ((s : ℚ) + 3 / 2) * ((s : ℚ) + 5 / 2) / ((s : ℚ) + 1) *
        ((-1 : ℚ) ^ s * Ring.choose (-1 / 2 : ℚ) s) := by
    rw [choose_neg_five_halves_eq, choose_neg_half_step]
    push_cast; field_simp [hs1]; ring
  have h_k4 : (-1 : ℚ) ^ s * Ring.choose (-5 / 2 : ℚ) (s + 2) =
      (4 / 3 : ℚ) * ((s : ℚ) + 1 / 2) * ((s : ℚ) + 3 / 2) * ((s : ℚ) + 5 / 2) * ((s : ℚ) + 7 / 2) /
        (((s : ℚ) + 1) * ((s : ℚ) + 2)) * ((-1 : ℚ) ^ s * Ring.choose (-1 / 2 : ℚ) s) := by
    rw [choose_neg_five_halves_eq, choose_neg_half_step (s + 1), choose_neg_half_step s]
    push_cast; field_simp [hs1, hs2]; ring
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_3, fin5_val_4]
  simp only [show 4 - 0 = 4 by rfl, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl,
    show 4 - 3 = 1 by rfl, show 4 - 4 = 0 by rfl,
    show 3 ≤ s + 2 by omega, show 2 ≤ s + 2 by omega, show 1 ≤ s + 2 by omega,
    show 0 ≤ s + 2 by omega, ↓reduceIte,
    show s + 2 - 2 = s by omega, show s + 2 - 1 = s + 1 by omega, Nat.sub_zero]
  rw [h_k0, h_k1, h_k2, h_k3, h_k4]
  have hfac := identity_10_neg (s : ℚ) hs1 hs2
  have hfactor_out :
      (1 / 6 : ℚ) *
        (L_coeff (-(s : ℚ)) 0 * ((4 / 3 : ℚ) * (s : ℚ) * ((s : ℚ) - 1) * ((-1 : ℚ) ^ s * Ring.choose (-1 / 2 : ℚ) s)) +
          L_coeff (-(s : ℚ)) 1 * (-(4 / 3 : ℚ) * (s : ℚ) * ((s : ℚ) + 1 / 2) * ((-1 : ℚ) ^ s * Ring.choose (-1 / 2 : ℚ) s)) +
          L_coeff (-(s : ℚ)) 2 * ((4 / 3 : ℚ) * ((s : ℚ) + 1 / 2) * ((s : ℚ) + 3 / 2) * ((-1 : ℚ) ^ s * Ring.choose (-1 / 2 : ℚ) s)) +
          L_coeff (-(s : ℚ)) 3 * (-(4 / 3 : ℚ) * ((s : ℚ) + 1 / 2) * ((s : ℚ) + 3 / 2) * ((s : ℚ) + 5 / 2) /
            ((s : ℚ) + 1) * ((-1 : ℚ) ^ s * Ring.choose (-1 / 2 : ℚ) s)) +
          L_coeff (-(s : ℚ)) 4 * ((4 / 3 : ℚ) * ((s : ℚ) + 1 / 2) * ((s : ℚ) + 3 / 2) * ((s : ℚ) + 5 / 2) *
            ((s : ℚ) + 7 / 2) / (((s : ℚ) + 1) * ((s : ℚ) + 2)) * ((-1 : ℚ) ^ s * Ring.choose (-1 / 2 : ℚ) s))) =
      ((1 / 6 : ℚ) *
        (L_coeff (-(s : ℚ)) 0 * ((4 / 3 : ℚ) * (s : ℚ) * ((s : ℚ) - 1)) +
          L_coeff (-(s : ℚ)) 1 * (-(4 / 3 : ℚ) * (s : ℚ) * ((s : ℚ) + 1 / 2)) +
          L_coeff (-(s : ℚ)) 2 * ((4 / 3 : ℚ) * ((s : ℚ) + 1 / 2) * ((s : ℚ) + 3 / 2)) +
          L_coeff (-(s : ℚ)) 3 * (-(4 / 3 : ℚ) * ((s : ℚ) + 1 / 2) * ((s : ℚ) + 3 / 2) * ((s : ℚ) + 5 / 2) /
            ((s : ℚ) + 1)) +
          L_coeff (-(s : ℚ)) 4 * ((4 / 3 : ℚ) * ((s : ℚ) + 1 / 2) * ((s : ℚ) + 3 / 2) * ((s : ℚ) + 5 / 2) *
            ((s : ℚ) + 7 / 2) / (((s : ℚ) + 1) * ((s : ℚ) + 2))))) *
        ((-1 : ℚ) ^ s * Ring.choose (-1 / 2 : ℚ) s) := by ring
  rw [hfactor_out, hfac, hcb_eq]
  ring

end

end BerestyckiRomik
