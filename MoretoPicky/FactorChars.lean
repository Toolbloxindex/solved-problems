module

public import MoretoPicky.Defs
public import MoretoPicky.Groups
public import MoretoPicky.LinearHelpers

/-!
# Complete Irreducible Character Tables of `Q_8`, `B = C_3 × Q_8`, and `T_m = E_m ⋊ Q_8`

This module constructs explicit complete orthonormal families of complex matrix representations for:
1. `Q8` (5 irreducibles: 4 of degree 1, 1 of degree 2; `4*1^2 + 2^2 = 8`).
2. `FactorB = C3 × Q8` (15 irreducibles: `ZMod 3 × Fin 5`; `12*1^2 + 3*2^2 = 24`).
3. `FactorT m = Heisenberg m ⋊ Q8` for EVERY `m : ℕ`:
   - 5 inflations from `Q8` (`4*1^2 + 2^2 = 8`),
   - 5 twists of the `m`-fold Kronecker Weil representation `weilPlus m` (`8 * 3^(2m)`),
   - 5 twists of its complex conjugate `weilMinus m` (`8 * 3^(2m)`),
   - `(3^(2m) - 1) / 8` induced degree-8 representations from `Q8`-orbits of nontrivial
     linear characters of `Heisenberg m` (`8 * 3^(2m) - 8`),
   summing to `8 + 16 * 3^(2m) + (8 * 3^(2m) - 8) = 8 * 3^(2m+1) = |FactorT m|`.

For every odd `m`, we prove the exact integer character values at `(z, i, j, k)`:
- All induced degree-8 characters vanish identically on `{z, i, j, k}`.
- The 15 active characters of `FactorT m` and `FactorB` match the exact sign-triple
  distributions in Section 3 of `RESULT.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Classical

namespace MoretoPicky

/-! ### 1. Generic Quaternion Group Homomorphism Constructor and `Irr(Q_8)` -/

section Q8Chars

private theorem zmod4_cases (r : ZMod 4) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
  revert r; decide

private theorem pow_mod_four {M : Type*} [Monoid M] (I : M) (hI4 : I ^ 4 = 1) (n : ℕ) :
    I ^ (n % 4) = I ^ n := by
  have hdiv : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, hI4, one_pow, one_mul]

/-- Construct a monoid homomorphism `Q_8 →* M` from generators `I, J, Z` satisfying the
quaternion relations. -/
def q8HomOfGens {M : Type*} [Monoid M] (I J Z : M)
    (hI2 : I * I = Z) (hJ2 : J * J = Z) (hZ2 : Z * Z = 1)
    (hIJ : I * J = Z * J * I) (hZI : Z * I = I * Z) (hZJ : Z * J = J * Z) :
    Q8 →* M where
  toFun
    | QuaternionGroup.a r => I ^ r.val
    | QuaternionGroup.xa r => J * I ^ r.val
  map_one' := by
    change I ^ (0 : ZMod 4).val = 1
    simp
  map_mul' u v := by
    have hI2' : I ^ 2 = Z := by rw [sq, hI2]
    have hI4 : I ^ 4 = 1 := by
      calc I ^ 4 = I ^ 2 * I ^ 2 := by rw [← pow_add]
        _ = Z * Z := by rw [hI2']
        _ = 1 := hZ2
    have hpow_add : ∀ r s : ZMod 4, I ^ (r + s).val = I ^ r.val * I ^ s.val := by
      intro r s
      rw [← pow_add, ZMod.val_add, pow_mod_four I hI4]
    have hI3 : I ^ 3 = Z * I := by
      calc I ^ 3 = I ^ 2 * I := by rw [pow_succ]
        _ = Z * I := by rw [hI2']
    have hIJ' : I * J = J * I ^ 3 := by
      rw [hIJ, hZJ, hI3, mul_assoc, hZI]
    have hcomm : ∀ r : ZMod 4, I ^ r.val * J = J * I ^ (-r).val := by
      intro r
      rcases zmod4_cases r with rfl | rfl | rfl | rfl
      · simp
      · change I ^ 1 * J = J * I ^ (-(1 : ZMod 4)).val
        rw [show -(1 : ZMod 4) = 3 by decide, pow_one]
        exact hIJ'
      · change I ^ 2 * J = J * I ^ (-(2 : ZMod 4)).val
        rw [show -(2 : ZMod 4) = 2 by decide]
        change I ^ 2 * J = J * I ^ 2
        rw [hI2', hZJ]
      · change I ^ 3 * J = J * I ^ (-(3 : ZMod 4)).val
        rw [show -(3 : ZMod 4) = 1 by decide]
        change I ^ 3 * J = J * I ^ 1
        rw [pow_one, hI3]
        calc Z * I * J = Z * (I * J) := by rw [mul_assoc]
          _ = Z * (Z * J * I) := by rw [hIJ]
          _ = (Z * Z) * (J * I) := by simp only [mul_assoc]
          _ = J * I := by rw [hZ2, one_mul]
    cases u with
    | a r =>
      cases v with
      | a s => exact hpow_add r s
      | xa s =>
        change J * I ^ (s - r).val = I ^ r.val * (J * I ^ s.val)
        rw [← mul_assoc, hcomm r, mul_assoc, ← hpow_add (-r) s, neg_add_eq_sub]
    | xa r =>
      cases v with
      | a s =>
        change J * I ^ (r + s).val = (J * I ^ r.val) * I ^ s.val
        rw [mul_assoc, hpow_add r s]
      | xa s =>
        change I ^ (2 + s - r).val = (J * I ^ r.val) * (J * I ^ s.val)
        rw [mul_assoc, ← mul_assoc (I ^ r.val) J, hcomm r, mul_assoc J (I ^ (-r).val),
          ← mul_assoc J J, hJ2, ← hI2', ← hpow_add (-r) s]
        have h2 : I ^ (2 : ZMod 4).val = I ^ 2 := rfl
        rw [← h2, ← hpow_add 2 (-r + s)]
        congr 2
        ring

/-- Integer values of the 4 linear characters of `Q_8`. -/
def q8LinInt (c : Fin 4) : Q8 → ℤ
  | QuaternionGroup.a r =>
      let sI : ℤ := if c = 0 ∨ c = 1 then 1 else -1
      sI ^ r.val
  | QuaternionGroup.xa r =>
      let sI : ℤ := if c = 0 ∨ c = 1 then 1 else -1
      let sJ : ℤ := if c = 0 ∨ c = 2 then 1 else -1
      sJ * sI ^ r.val

theorem q8LinInt_one (c : Fin 4) : q8LinInt c 1 = 1 := by
  fin_cases c <;> decide

theorem q8LinInt_mul (c : Fin 4) (u v : Q8) :
    q8LinInt c (u * v) = q8LinInt c u * q8LinInt c v := by
  revert c u v; decide

/-- The 4 linear (`1 × 1`) complex matrix representations of `Q_8`. -/
def q8LinMatHom (c : Fin 4) : Q8 →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun u := fun _ _ => (q8LinInt c u : ℂ)
  map_one' := by
    ext i j
    fin_cases i; fin_cases j
    simp [q8LinInt_one]
  map_mul' u v := by
    ext i j
    fin_cases i; fin_cases j
    change (q8LinInt c (u * v) : ℂ) = ∑ _k : Fin 1, (q8LinInt c u : ℂ) * (q8LinInt c v : ℂ)
    simp [q8LinInt_mul]

/-- The faithful 2-dimensional complex representation of `Q_8`. -/
def mat2I : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
def mat2J : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
def mat2Z : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 0; 0, -1]

theorem mat2I_mul_mat2I : mat2I * mat2I = mat2Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2I, mat2Z, Matrix.mul_apply, Fin.sum_univ_two]

theorem mat2J_mul_mat2J : mat2J * mat2J = mat2Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2J, mat2Z, Matrix.mul_apply, Fin.sum_univ_two]

theorem mat2Z_mul_mat2Z : mat2Z * mat2Z = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2Z, Matrix.mul_apply, Fin.sum_univ_two]

theorem mat2I_mul_mat2J : mat2I * mat2J = mat2Z * mat2J * mat2I := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mat2I, mat2J, mat2Z, Matrix.mul_apply, Fin.sum_univ_two]

theorem mat2Z_mul_mat2I : mat2Z * mat2I = mat2I * mat2Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2I, mat2Z, Matrix.mul_apply, Fin.sum_univ_two]

theorem mat2Z_mul_mat2J : mat2Z * mat2J = mat2J * mat2Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2J, mat2Z, Matrix.mul_apply, Fin.sum_univ_two]

def q8Rep2MatHom : Q8 →* Matrix (Fin 2) (Fin 2) ℂ :=
  q8HomOfGens mat2I mat2J mat2Z
    mat2I_mul_mat2I mat2J_mul_mat2J mat2Z_mul_mat2Z
    mat2I_mul_mat2J mat2Z_mul_mat2I mat2Z_mul_mat2J

/-- Integer character values of all 5 irreducibles of `Q_8`. -/
def q8CharInt : Fin 5 → Q8 → ℤ
  | ⟨0, _⟩ => q8LinInt 0
  | ⟨1, _⟩ => q8LinInt 1
  | ⟨2, _⟩ => q8LinInt 2
  | ⟨3, _⟩ => q8LinInt 3
  | ⟨4, _⟩ => fun u => if u = 1 then 2 else if u = qz then -2 else 0

/-- Basis type for the `c`-th irreducible representation of `Q_8` (`c : Fin 5`). -/
abbrev Q8Basis (c : Fin 5) : Type := Fin (if c = 4 then 2 else 1)

/-- The complete family of 5 irreducible matrix representations of `Q_8`. -/
def q8MatHom : ∀ c : Fin 5, Q8 →* Matrix (Q8Basis c) (Q8Basis c) ℂ
  | ⟨0, _⟩ => q8LinMatHom 0
  | ⟨1, _⟩ => q8LinMatHom 1
  | ⟨2, _⟩ => q8LinMatHom 2
  | ⟨3, _⟩ => q8LinMatHom 3
  | ⟨4, _⟩ => q8Rep2MatHom

theorem trace_q8Rep2MatHom (u : Q8) :
    Matrix.trace (q8Rep2MatHom u) = (q8CharInt 4 u : ℂ) := by
  have h0 : Matrix.trace (mat2I ^ 0) = 2 := by
    simp [Matrix.trace]
  have h1 : Matrix.trace (mat2I ^ 1) = 0 := by
    simp [Matrix.trace, mat2I, Fin.sum_univ_two]
  have h2 : Matrix.trace (mat2I ^ 2) = -2 := by
    rw [sq, mat2I_mul_mat2I]
    simp [Matrix.trace, mat2Z, Fin.sum_univ_two]; norm_num
  have h3 : Matrix.trace (mat2I ^ 3) = 0 := by
    rw [pow_succ, sq, mat2I_mul_mat2I]
    simp [Matrix.trace, mat2I, mat2Z, Fin.sum_univ_two]
  have hx0 : Matrix.trace (mat2J * mat2I ^ 0) = 0 := by
    simp [Matrix.trace, mat2J, Fin.sum_univ_two]
  have hx1 : Matrix.trace (mat2J * mat2I ^ 1) = 0 := by
    simp [Matrix.trace, mat2J, mat2I, Fin.sum_univ_two]
  have hx2 : Matrix.trace (mat2J * mat2I ^ 2) = 0 := by
    rw [sq, mat2I_mul_mat2I]
    simp [Matrix.trace, mat2J, mat2Z, Fin.sum_univ_two]
  have hx3 : Matrix.trace (mat2J * mat2I ^ 3) = 0 := by
    rw [pow_succ, sq, mat2I_mul_mat2I]
    simp [Matrix.trace, mat2J, mat2Z, mat2I, Fin.sum_univ_two]
  cases u with
  | a r =>
    rcases zmod4_cases r with rfl | rfl | rfl | rfl
    · have heq1 : (QuaternionGroup.a (0 : ZMod 4) : Q8) = 1 := rfl
      change Matrix.trace (mat2I ^ 0) =
        ((if (QuaternionGroup.a (0 : ZMod 4) : Q8) = 1 then 2
          else if (QuaternionGroup.a (0 : ZMod 4) : Q8) = qz then -2 else 0 : ℤ) : ℂ)
      rw [ite_eq_left heq1, h0]; norm_num
    · have hne1 : (QuaternionGroup.a (1 : ZMod 4) : Q8) ≠ 1 := by decide
      have hnez : (QuaternionGroup.a (1 : ZMod 4) : Q8) ≠ qz := by decide
      change Matrix.trace (mat2I ^ 1) =
        ((if (QuaternionGroup.a (1 : ZMod 4) : Q8) = 1 then 2
          else if (QuaternionGroup.a (1 : ZMod 4) : Q8) = qz then -2 else 0 : ℤ) : ℂ)
      rw [ite_eq_right hne1, ite_eq_right hnez, Int.cast_zero]; exact h1
    · have hne1 : (QuaternionGroup.a (2 : ZMod 4) : Q8) ≠ 1 := by decide
      have heqz : (QuaternionGroup.a (2 : ZMod 4) : Q8) = qz := rfl
      change Matrix.trace (mat2I ^ 2) =
        ((if (QuaternionGroup.a (2 : ZMod 4) : Q8) = 1 then 2
          else if (QuaternionGroup.a (2 : ZMod 4) : Q8) = qz then -2 else 0 : ℤ) : ℂ)
      rw [ite_eq_right hne1, ite_eq_left heqz]; norm_num; exact h2
    · have hne1 : (QuaternionGroup.a (3 : ZMod 4) : Q8) ≠ 1 := by decide
      have hnez : (QuaternionGroup.a (3 : ZMod 4) : Q8) ≠ qz := by decide
      change Matrix.trace (mat2I ^ 3) =
        ((if (QuaternionGroup.a (3 : ZMod 4) : Q8) = 1 then 2
          else if (QuaternionGroup.a (3 : ZMod 4) : Q8) = qz then -2 else 0 : ℤ) : ℂ)
      rw [ite_eq_right hne1, ite_eq_right hnez, Int.cast_zero]; exact h3
  | xa r =>
    rcases zmod4_cases r with rfl | rfl | rfl | rfl
    · have hne1 : (QuaternionGroup.xa (0 : ZMod 4) : Q8) ≠ 1 := by decide
      have hnez : (QuaternionGroup.xa (0 : ZMod 4) : Q8) ≠ qz := by decide
      change Matrix.trace (mat2J * mat2I ^ 0) =
        ((if (QuaternionGroup.xa (0 : ZMod 4) : Q8) = 1 then 2
          else if (QuaternionGroup.xa (0 : ZMod 4) : Q8) = qz then -2 else 0 : ℤ) : ℂ)
      rw [ite_eq_right hne1, ite_eq_right hnez, Int.cast_zero]; exact hx0
    · have hne1 : (QuaternionGroup.xa (1 : ZMod 4) : Q8) ≠ 1 := by decide
      have hnez : (QuaternionGroup.xa (1 : ZMod 4) : Q8) ≠ qz := by decide
      change Matrix.trace (mat2J * mat2I ^ 1) =
        ((if (QuaternionGroup.xa (1 : ZMod 4) : Q8) = 1 then 2
          else if (QuaternionGroup.xa (1 : ZMod 4) : Q8) = qz then -2 else 0 : ℤ) : ℂ)
      rw [ite_eq_right hne1, ite_eq_right hnez, Int.cast_zero]; exact hx1
    · have hne1 : (QuaternionGroup.xa (2 : ZMod 4) : Q8) ≠ 1 := by decide
      have hnez : (QuaternionGroup.xa (2 : ZMod 4) : Q8) ≠ qz := by decide
      change Matrix.trace (mat2J * mat2I ^ 2) =
        ((if (QuaternionGroup.xa (2 : ZMod 4) : Q8) = 1 then 2
          else if (QuaternionGroup.xa (2 : ZMod 4) : Q8) = qz then -2 else 0 : ℤ) : ℂ)
      rw [ite_eq_right hne1, ite_eq_right hnez, Int.cast_zero]; exact hx2
    · have hne1 : (QuaternionGroup.xa (3 : ZMod 4) : Q8) ≠ 1 := by decide
      have hnez : (QuaternionGroup.xa (3 : ZMod 4) : Q8) ≠ qz := by decide
      change Matrix.trace (mat2J * mat2I ^ 3) =
        ((if (QuaternionGroup.xa (3 : ZMod 4) : Q8) = 1 then 2
          else if (QuaternionGroup.xa (3 : ZMod 4) : Q8) = qz then -2 else 0 : ℤ) : ℂ)
      rw [ite_eq_right hne1, ite_eq_right hnez, Int.cast_zero]; exact hx3

theorem trace_q8MatHom (c : Fin 5) (u : Q8) :
    Matrix.trace (q8MatHom c u) = (q8CharInt c u : ℂ) := by
  match c with
  | ⟨0, _⟩ => change ∑ _ : Fin 1, (q8LinInt 0 u : ℂ) = (q8LinInt 0 u : ℂ); simp
  | ⟨1, _⟩ => change ∑ _ : Fin 1, (q8LinInt 1 u : ℂ) = (q8LinInt 1 u : ℂ); simp
  | ⟨2, _⟩ => change ∑ _ : Fin 1, (q8LinInt 2 u : ℂ) = (q8LinInt 2 u : ℂ); simp
  | ⟨3, _⟩ => change ∑ _ : Fin 1, (q8LinInt 3 u : ℂ) = (q8LinInt 3 u : ℂ); simp
  | ⟨4, _⟩ => exact trace_q8Rep2MatHom u

theorem sum_q8CharInt_mul_inv (c₁ c₂ : Fin 5) :
    ∑ u : Q8, q8CharInt c₁ u * q8CharInt c₂ u⁻¹ = if c₁ = c₂ then 8 else 0 := by
  revert c₁ c₂; decide

theorem q8MatHom_orthonormal (c₁ c₂ : Fin 5) :
    charInner (fun u => Matrix.trace (q8MatHom c₁ u))
      (fun u => Matrix.trace (q8MatHom c₂ u)) = if c₁ = c₂ then 1 else 0 := by
  simp only [charInner, Nat.card_eq_fintype_card, card_Q8, trace_q8MatHom]
  have hsum : (∑ u : Q8, (q8CharInt c₁ u : ℂ) * (q8CharInt c₂ u⁻¹ : ℂ)) =
      ((∑ u : Q8, q8CharInt c₁ u * q8CharInt c₂ u⁻¹ : ℤ) : ℂ) := by
    push_cast; rfl
  rw [hsum, sum_q8CharInt_mul_inv]
  by_cases h : c₁ = c₂ <;> simp [h]

theorem sum_sq_card_q8Basis :
    ∑ c : Fin 5, (Fintype.card (Q8Basis c)) ^ 2 = Fintype.card Q8 := by
  rw [card_Q8, Fin.sum_univ_five]
  simp [Q8Basis]

end Q8Chars

/-! ### 2. Complete Irreducible Characters of `FactorB = C_3 × Q_8` -/

section FactorBChars

/-- Index type for `Irr(B)`: 15 irreducibles indexed by `ZMod 3 × Fin 5`. -/
abbrev FactorBIdx := ZMod 3 × Fin 5

/-- Basis type for the `p`-th irreducible representation of `B = C_3 × Q_8`. -/
abbrev FactorBBasis (p : FactorBIdx) : Type := Q8Basis p.2

/-- Complete family of 15 irreducible matrix representations of `B = C_3 × Q_8`. -/
def factorBMatHom (p : FactorBIdx) :
    FactorB →* Matrix (FactorBBasis p) (FactorBBasis p) ℂ where
  toFun b := ω3Pow (p.1 * Multiplicative.toAdd b.1) • q8MatHom p.2 b.2
  map_one' := by simp
  map_mul' b₁ b₂ := by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, mul_add, ω3Pow_add, map_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

theorem trace_factorBMatHom (p : FactorBIdx) (b : FactorB) :
    Matrix.trace (factorBMatHom p b) =
      ω3Pow (p.1 * Multiplicative.toAdd b.1) * (q8CharInt p.2 b.2 : ℂ) := by
  simp [factorBMatHom, Matrix.trace_smul, trace_q8MatHom]

theorem factorBMatHom_orthonormal (p₁ p₂ : FactorBIdx) :
    charInner (fun b => Matrix.trace (factorBMatHom p₁ b))
      (fun b => Matrix.trace (factorBMatHom p₂ b)) = if p₁ = p₂ then 1 else 0 := by
  simp only [charInner, Nat.card_eq_fintype_card, card_factorB, trace_factorBMatHom,
    Fintype.sum_prod_type, Prod.fst_inv, Prod.snd_inv]
  have hsplit : ∑ t : C3, ∑ u : Q8,
        (ω3Pow (p₁.1 * Multiplicative.toAdd t) * (q8CharInt p₁.2 u : ℂ)) *
        (ω3Pow (p₂.1 * Multiplicative.toAdd t⁻¹) * (q8CharInt p₂.2 u⁻¹ : ℂ)) =
      (∑ k : ZMod 3, ω3Pow ((p₁.1 - p₂.1) * k)) *
      (∑ u : Q8, (q8CharInt p₁.2 u : ℂ) * (q8CharInt p₂.2 u⁻¹ : ℂ)) := by
    rw [Fintype.sum_equiv Multiplicative.toAdd _
      (fun k : ZMod 3 => ∑ u : Q8,
        (ω3Pow (p₁.1 * k) * (q8CharInt p₁.2 u : ℂ)) *
        (ω3Pow (p₂.1 * (-k)) * (q8CharInt p₂.2 u⁻¹ : ℂ)))
      (fun t => by simp)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hω : ω3Pow (p₁.1 * k) * ω3Pow (p₂.1 * (-k)) = ω3Pow ((p₁.1 - p₂.1) * k) := by
      rw [← ω3Pow_add]; congr 1; ring
    linear_combination ((q8CharInt p₁.2 u : ℂ) * (q8CharInt p₂.2 u⁻¹ : ℂ)) * hω
  rw [hsplit, sum_ω3Pow]
  have hQ8 : (∑ u : Q8, (q8CharInt p₁.2 u : ℂ) * (q8CharInt p₂.2 u⁻¹ : ℂ)) =
      if p₁.2 = p₂.2 then 8 else 0 := by
    have h1 : (∑ u : Q8, (q8CharInt p₁.2 u : ℂ) * (q8CharInt p₂.2 u⁻¹ : ℂ)) =
        ((∑ u : Q8, q8CharInt p₁.2 u * q8CharInt p₂.2 u⁻¹ : ℤ) : ℂ) := by
      push_cast; rfl
    rw [h1, sum_q8CharInt_mul_inv]
    by_cases h : p₁.2 = p₂.2 <;> simp [h]
  rw [hQ8]
  rcases p₁ with ⟨ζ₁, c₁⟩
  rcases p₂ with ⟨ζ₂, c₂⟩
  simp only [Prod.mk.injEq, sub_eq_zero]
  by_cases hζ : ζ₁ = ζ₂ <;> by_cases hc : c₁ = c₂
  · simp [hζ, hc]; norm_num
  · simp [hζ, hc]
  · simp [hζ, hc]
  · simp [hζ, hc]

theorem sum_sq_card_factorBBasis :
    ∑ p : FactorBIdx, (Fintype.card (FactorBBasis p)) ^ 2 = Fintype.card FactorB := by
  rw [Fintype.sum_prod_type, card_factorB]
  simp_rw [sum_sq_card_q8Basis, card_Q8]
  simp [ZMod.card]

end FactorBChars

/-! ### 3. Explicit 3×3 Schrödinger–Weil Representation of `T_1 = E_1 ⋊ Q_8` -/

section Weil1

/-- Scaling constant `cW = (ω - ω^2)⁻¹` for the discrete Fourier transform over `𝔽_3`. -/
def cW : ℂ := (ω3 - ω3 ^ 2)⁻¹

theorem cW_sq : cW ^ 2 = -(1 / 3 : ℂ) := by
  have h1 : (ω3 - ω3 ^ 2) ^ 2 = -3 := ω3_sub_sq_sq
  have hne : ω3 - ω3 ^ 2 ≠ 0 := ω3_sub_sq_ne_zero
  rw [cW, inv_pow, h1]
  ring

theorem cW_mul_gauss_plus : cW * (1 + 2 * ω3) = 1 := by
  have h : (1 : ℂ) + 2 * ω3 = ω3 - ω3 ^ 2 := by linear_combination ω3_sq_add
  rw [h, cW, inv_mul_cancel₀ ω3_sub_sq_ne_zero]

theorem cW_mul_gauss_minus : cW * (1 + 2 * ω3 ^ 2) = -1 := by
  have h : (1 : ℂ) + 2 * ω3 ^ 2 = -(ω3 - ω3 ^ 2) := by linear_combination ω3_sq_add
  rw [h, mul_neg, cW, inv_mul_cancel₀ ω3_sub_sq_ne_zero]

private theorem sum_zmod3_eq (f : ZMod 3 → ℂ) : ∑ x : ZMod 3, f x = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

/-- Schrödinger representation of `E_1` on `ZMod 3 → ℂ`:
`heis1Mat a b t` sends `e_x ↦ ω^(t + a*b - b*x) e_{x + a}`. -/
def heis1Mat (a b t : ZMod 3) : Matrix (ZMod 3) (ZMod 3) ℂ :=
  fun y x => if y = x + a then ω3Pow (t + a * b - b * x) else 0

theorem heis1Mat_zero : heis1Mat 0 0 0 = 1 := by
  ext y x
  simp [heis1Mat, Matrix.one_apply]

theorem heis1Mat_mul (a₁ b₁ t₁ a₂ b₂ t₂ : ZMod 3) :
    heis1Mat a₁ b₁ t₁ * heis1Mat a₂ b₂ t₂ =
      heis1Mat (a₁ + a₂) (b₁ + b₂) (t₁ + t₂ + 2 * (a₁ * b₂ - b₁ * a₂)) := by
  ext y x
  simp only [heis1Mat, Matrix.mul_apply]
  rw [Finset.sum_eq_single (x + a₂)]
  · by_cases hy : y = x + (a₁ + a₂)
    · have hy' : y = x + a₂ + a₁ := by rw [hy]; ring
      rw [ite_eq_left hy', ite_eq_left rfl, ite_eq_left hy, ← ω3Pow_add]
      congr 1
      have h3 : (3 : ZMod 3) = 0 := by decide
      linear_combination -(a₁ * b₂) * h3
    · have hy' : y ≠ x + a₂ + a₁ := fun h => hy (by rw [h]; ring)
      simp [hy, hy']
  · intro z _ hz
    simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Homomorphism `E_1 →* Matrix (ZMod 3) (ZMod 3) ℂ`. -/
def heis1Hom : Heisenberg 1 →* Matrix (ZMod 3) (ZMod 3) ℂ where
  toFun e := heis1Mat (e.v 0).1 (e.v 0).2 e.t
  map_one' := heis1Mat_zero
  map_mul' e₁ e₂ := by
    have hom : omega 1 e₁.v e₂.v = (e₁.v 0).1 * (e₂.v 0).2 - (e₁.v 0).2 * (e₂.v 0).1 := by
      simp [omega, omega1]
    simp only [Heisenberg.mul_v, Pi.add_apply, Prod.fst_add, Prod.snd_add, Heisenberg.mul_t, hom]
    exact (heis1Mat_mul _ _ _ _ _ _).symm

/-- Explicit 3×3 Weil intertwiners `D_z, D_i, D_j` for `Q_8` acting on `E_1`. -/
def matDz : Matrix (ZMod 3) (ZMod 3) ℂ := fun y x => if y = -x then -1 else 0
def matDi : Matrix (ZMod 3) (ZMod 3) ℂ := fun y x => cW * ω3Pow (-(x * y))
def matDj : Matrix (ZMod 3) (ZMod 3) ℂ := fun y x => -cW * ω3Pow (-y * y + x * y + x * x)

/-- Helper: quadratic Gauss sum `∑ z : ZMod 3, ω^(z^2 + d*z)`. -/
private theorem gauss_sum_plus (d : ZMod 3) :
    ∑ z : ZMod 3, ω3Pow (z * z + d * z) = (ω3 - ω3 ^ 2) * ω3Pow (-(d * d)) := by
  rw [sum_zmod3_eq]
  rcases zmod3_cases d with rfl | rfl | rfl
  · rw [show (0 : ZMod 3) * 0 + 0 * 0 = 0 by decide,
        show (1 : ZMod 3) * 1 + 0 * 1 = 1 by decide,
        show (2 : ZMod 3) * 2 + 0 * 2 = 1 by decide,
        show -((0 : ZMod 3) * 0) = 0 by decide,
        ω3Pow_zero, ω3Pow_one]
    linear_combination ω3_sq_add
  · rw [show (0 : ZMod 3) * 0 + 1 * 0 = 0 by decide,
        show (1 : ZMod 3) * 1 + 1 * 1 = 2 by decide,
        show (2 : ZMod 3) * 2 + 1 * 2 = 0 by decide,
        show -((1 : ZMod 3) * 1) = 2 by decide,
        ω3Pow_zero, ω3Pow_two]
    linear_combination ω3_sq_add + (ω3 - 1) * ω3_cube
  · rw [show (0 : ZMod 3) * 0 + 2 * 0 = 0 by decide,
        show (1 : ZMod 3) * 1 + 2 * 1 = 0 by decide,
        show (2 : ZMod 3) * 2 + 2 * 2 = 2 by decide,
        show -((2 : ZMod 3) * 2) = 2 by decide,
        ω3Pow_zero, ω3Pow_two]
    linear_combination ω3_sq_add + (ω3 - 1) * ω3_cube

/-- Helper: quadratic Gauss sum `∑ z : ZMod 3, ω^(-z^2 + d*z)`. -/
private theorem gauss_sum_minus (d : ZMod 3) :
    ∑ z : ZMod 3, ω3Pow (-(z * z) + d * z) = -(ω3 - ω3 ^ 2) * ω3Pow (d * d) := by
  rw [sum_zmod3_eq]
  rcases zmod3_cases d with rfl | rfl | rfl
  · rw [show -((0 : ZMod 3) * 0) + 0 * 0 = 0 by decide,
        show -((1 : ZMod 3) * 1) + 0 * 1 = 2 by decide,
        show -((2 : ZMod 3) * 2) + 0 * 2 = 2 by decide,
        show (0 : ZMod 3) * 0 = 0 by decide,
        ω3Pow_zero, ω3Pow_two]
    linear_combination ω3_sq_add
  · rw [show -((0 : ZMod 3) * 0) + 1 * 0 = 0 by decide,
        show -((1 : ZMod 3) * 1) + 1 * 1 = 0 by decide,
        show -((2 : ZMod 3) * 2) + 1 * 2 = 1 by decide,
        show (1 : ZMod 3) * 1 = 1 by decide,
        ω3Pow_zero, ω3Pow_one]
    linear_combination ω3_sq_add - ω3_cube
  · rw [show -((0 : ZMod 3) * 0) + 2 * 0 = 0 by decide,
        show -((1 : ZMod 3) * 1) + 2 * 1 = 1 by decide,
        show -((2 : ZMod 3) * 2) + 2 * 2 = 0 by decide,
        show (2 : ZMod 3) * 2 = 1 by decide,
        ω3Pow_zero, ω3Pow_one]
    linear_combination ω3_sq_add - ω3_cube

theorem matDi_mul_matDi : matDi * matDi = matDz := by
  ext y x
  simp only [matDi, matDz, Matrix.mul_apply]
  have hpull : ∀ z : ZMod 3,
      cW * ω3Pow (-(z * y)) * (cW * ω3Pow (-(x * z))) = cW ^ 2 * ω3Pow (-(y + x) * z) := by
    intro z
    have hω : ω3Pow (-(z * y)) * ω3Pow (-(x * z)) = ω3Pow (-(y + x) * z) := by
      rw [← ω3Pow_add]; congr 1; ring
    linear_combination cW ^ 2 * hω
  simp_rw [hpull, ← Finset.mul_sum, sum_ω3Pow, cW_sq]
  have hiff : (-(y + x) = 0) ↔ (y = -x) := by
    constructor
    · intro h; rw [neg_eq_zero] at h; exact eq_neg_of_add_eq_zero_left h
    · intro h; rw [h, neg_add_cancel, neg_zero]
  by_cases h : y = -x
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; norm_num
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]; norm_num

theorem matDz_mul_matDz : matDz * matDz = 1 := by
  ext y x
  simp only [matDz, Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (-y)]
  · by_cases hy : y = x
    · subst hy; simp
    · have hne : -y ≠ -x := fun h => hy (neg_injective h)
      simp [hy, hne]
  · intro z _ hz
    have hne : y ≠ -z := fun h => hz (by rw [h, neg_neg])
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem matDz_mul_matDi : matDz * matDi = matDi * matDz := by
  ext y x
  simp only [matDz, matDi, Matrix.mul_apply]
  rw [Finset.sum_eq_single (-y) (fun z _ hz => by
        have : y ≠ -z := fun h => hz (by rw [h, neg_neg])
        simp [this]) (fun h => (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single (-x) (fun z _ hz => by simp [hz]) (fun h => (h (Finset.mem_univ _)).elim)]
  simp only [neg_neg, ↓reduceIte]
  have heq : -(x * -y) = -(-x * y) := by ring
  rw [heq]
  ring

theorem matDz_mul_matDj : matDz * matDj = matDj * matDz := by
  ext y x
  simp only [matDz, matDj, Matrix.mul_apply]
  rw [Finset.sum_eq_single (-y) (fun z _ hz => by
        have : y ≠ -z := fun h => hz (by rw [h, neg_neg])
        simp [this]) (fun h => (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single (-x) (fun z _ hz => by simp [hz]) (fun h => (h (Finset.mem_univ _)).elim)]
  simp only [neg_neg, ↓reduceIte]
  have heq : y * -y + x * -y + x * x = -y * y + -x * y + -x * -x := by ring
  rw [heq]
  ring

theorem matDj_mul_matDj : matDj * matDj = matDz := by
  ext y x
  simp only [matDj, matDz, Matrix.mul_apply]
  have hpull : ∀ z : ZMod 3,
      -cW * ω3Pow (-y * y + z * y + z * z) * (-cW * ω3Pow (-z * z + x * z + x * x)) =
      cW ^ 2 * ω3Pow (-y * y + x * x) * ω3Pow ((y + x) * z) := by
    intro z
    have hω : ω3Pow (-y * y + z * y + z * z) * ω3Pow (-z * z + x * z + x * x) =
        ω3Pow (-y * y + x * x) * ω3Pow ((y + x) * z) := by
      rw [← ω3Pow_add, ← ω3Pow_add]; congr 1; ring
    linear_combination cW ^ 2 * hω
  simp_rw [hpull, ← Finset.mul_sum, sum_ω3Pow, cW_sq]
  have hiff : (y + x = 0) ↔ (y = -x) := ⟨eq_neg_of_add_eq_zero_left, fun h => by rw [h, neg_add_cancel]⟩
  by_cases h : y = -x
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    subst h
    have h0 : -(-x) * (-x) + x * x = 0 := by ring
    rw [h0, ω3Pow_zero]
    norm_num
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
    ring

theorem matDi_mul_matDj_entry (y x : ZMod 3) :
    (matDi * matDj) y x = cW * ω3Pow (-(x * x) + x * y + y * y) := by
  simp only [matDi, matDj, Matrix.mul_apply]
  have hpull : ∀ z : ZMod 3,
      cW * ω3Pow (-(z * y)) * (-cW * ω3Pow (-z * z + x * z + x * x)) =
      -(cW ^ 2) * ω3Pow (x * x) * ω3Pow (-(z * z) + (x - y) * z) := by
    intro z
    have hω : ω3Pow (-(z * y)) * ω3Pow (-z * z + x * z + x * x) =
        ω3Pow (x * x) * ω3Pow (-(z * z) + (x - y) * z) := by
      rw [← ω3Pow_add, ← ω3Pow_add]; congr 1; ring
    linear_combination -(cW ^ 2) * hω
  simp_rw [hpull, ← Finset.mul_sum, gauss_sum_minus]
  have hcoef : -(cW ^ 2) * -(ω3 - ω3 ^ 2) = cW := by
    rw [cW_sq]
    have h3 : (ω3 - ω3 ^ 2) * cW = 1 := mul_inv_cancel₀ ω3_sub_sq_ne_zero
    have hsq := ω3_sub_sq_sq
    have hne := ω3_sub_sq_ne_zero
    -- `(1/3) * (ω - ω^2) = cW` because `(1/3) * (ω - ω^2)^2 = -1`? Wait:
    -- `-( -1/3 ) * -(ω - ω^2) = -(1/3) * (ω - ω^2) = cW` because `(ω - ω^2)^2 = -3`!
    apply mul_left_cancel₀ hne
    calc (ω3 - ω3 ^ 2) * (-( -(1 / 3 : ℂ) ) * -(ω3 - ω3 ^ 2))
        = -(1 / 3 : ℂ) * (ω3 - ω3 ^ 2) ^ 2 := by ring
      _ = -(1 / 3 : ℂ) * (-3) := by rw [hsq]
      _ = 1 := by norm_num
      _ = (ω3 - ω3 ^ 2) * cW := h3.symm
  have hω : ω3Pow (x * x) * ω3Pow ((x - y) * (x - y)) = ω3Pow (-(x * x) + x * y + y * y) := by
    rw [← ω3Pow_add]
    congr 1
    have h3 : (3 : ZMod 3) = 0 := by decide
    linear_combination (x * x - x * y) * h3
  calc -(cW ^ 2) * ω3Pow (x * x) * (-(ω3 - ω3 ^ 2) * ω3Pow ((x - y) * (x - y)))
      = (-(cW ^ 2) * -(ω3 - ω3 ^ 2)) * (ω3Pow (x * x) * ω3Pow ((x - y) * (x - y))) := by ring
    _ = cW * ω3Pow (-(x * x) + x * y + y * y) := by rw [hcoef, hω]

theorem matDj_mul_matDi_entry (y x : ZMod 3) :
    (matDj * matDi) y x = -cW * ω3Pow (y * y - x * y - x * x) := by
  simp only [matDj, matDi, Matrix.mul_apply]
  have hpull : ∀ z : ZMod 3,
      -cW * ω3Pow (-y * y + z * y + z * z) * (cW * ω3Pow (-(x * z))) =
      -(cW ^ 2) * ω3Pow (-(y * y)) * ω3Pow (z * z + (y - x) * z) := by
    intro z
    have hω : ω3Pow (-y * y + z * y + z * z) * ω3Pow (-(x * z)) =
        ω3Pow (-(y * y)) * ω3Pow (z * z + (y - x) * z) := by
      rw [← ω3Pow_add, ← ω3Pow_add]; congr 1; ring
    linear_combination -(cW ^ 2) * hω
  simp_rw [hpull, ← Finset.mul_sum, gauss_sum_plus]
  have hcoef : -(cW ^ 2) * (ω3 - ω3 ^ 2) = -cW := by
    rw [cW_sq]
    have h3 : (ω3 - ω3 ^ 2) * cW = 1 := mul_inv_cancel₀ ω3_sub_sq_ne_zero
    have hsq := ω3_sub_sq_sq
    apply mul_left_cancel₀ ω3_sub_sq_ne_zero
    calc (ω3 - ω3 ^ 2) * (-( -(1 / 3 : ℂ) ) * (ω3 - ω3 ^ 2))
        = (1 / 3 : ℂ) * (ω3 - ω3 ^ 2) ^ 2 := by ring
      _ = (1 / 3 : ℂ) * (-3) := by rw [hsq]
      _ = -1 := by norm_num
      _ = (ω3 - ω3 ^ 2) * -cW := by linear_combination h3
  have hω : ω3Pow (-(y * y)) * ω3Pow (-((y - x) * (y - x))) =
      ω3Pow (y * y - x * y - x * x) := by
    rw [← ω3Pow_add]
    congr 1
    have h3 : (3 : ZMod 3) = 0 := by decide
    linear_combination (-(y * y) + x * y) * h3
  calc -(cW ^ 2) * ω3Pow (-(y * y)) * ((ω3 - ω3 ^ 2) * ω3Pow (-((y - x) * (y - x))))
      = (-(cW ^ 2) * (ω3 - ω3 ^ 2)) * (ω3Pow (-(y * y)) * ω3Pow (-((y - x) * (y - x)))) := by ring
    _ = -cW * ω3Pow (y * y - x * y - x * x) := by rw [hcoef, hω]

theorem matDi_mul_matDj : matDi * matDj = matDz * matDj * matDi := by
  ext y x
  rw [Matrix.mul_assoc, matDi_mul_matDj_entry, Matrix.mul_apply]
  simp only [matDz]
  rw [Finset.sum_eq_single (-y) (fun z _ hz => by
        have : y ≠ -z := fun h => hz (by rw [h, neg_neg])
        simp [this]) (fun h => (h (Finset.mem_univ _)).elim)]
  simp only [neg_neg, ↓reduceIte, matDj_mul_matDi_entry]
  have heq : -y * -y - x * -y - x * x = -(x * x) + x * y + y * y := by ring
  rw [heq]
  ring

/-- The 3-dimensional Weil representation of `Q_8` on `ZMod 3 → ℂ`. -/
def q8WeilHom : Q8 →* Matrix (ZMod 3) (ZMod 3) ℂ :=
  q8HomOfGens matDi matDj matDz
    matDi_mul_matDi matDj_mul_matDj matDz_mul_matDz
    matDi_mul_matDj matDz_mul_matDi matDz_mul_matDj

/-- Intertwining compatibility for generator `i`: `D_i * ρ(a,b,t) = ρ(-b,a,t) * D_i`. -/
theorem matDi_intertwine (a b t : ZMod 3) :
    matDi * heis1Mat a b t = heis1Mat (-b) a t * matDi := by
  ext y x
  simp only [matDi, heis1Mat, Matrix.mul_apply]
  rw [Finset.sum_eq_single (x + a) (fun z _ hz => by simp [hz]) (fun h => (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single (y + b) (fun z _ hz => by
        have hne : y ≠ z + -b := fun h => hz (by rw [h]; ring)
        simp [hne]) (fun h => (h (Finset.mem_univ _)).elim)]
  have hy : y = y + b + -b := by ring
  rw [ite_eq_left rfl, ite_eq_left hy]
  have hω : ω3Pow (-((x + a) * y)) * ω3Pow (t + a * b - b * x) =
      ω3Pow (t + -b * a - a * (y + b)) * ω3Pow (-(x * (y + b))) := by
    rw [← ω3Pow_add, ← ω3Pow_add]
    congr 1
    have h3 : (3 : ZMod 3) = 0 := by decide
    linear_combination (a * b) * h3
  linear_combination cW * hω

/-- Intertwining compatibility for generator `j`: `D_j * ρ(a,b,t) = ρ(a+b,a-b,t) * D_j`. -/
theorem matDj_intertwine (a b t : ZMod 3) :
    matDj * heis1Mat a b t = heis1Mat (a + b) (a - b) t * matDj := by
  ext y x
  simp only [matDj, heis1Mat, Matrix.mul_apply]
  rw [Finset.sum_eq_single (x + a) (fun z _ hz => by simp [hz]) (fun h => (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single (y - a - b) (fun z _ hz => by
        have hne : y ≠ z + (a + b) := fun h => hz (by rw [h]; ring)
        simp [hne]) (fun h => (h (Finset.mem_univ _)).elim)]
  have hy : y = y - a - b + (a + b) := by ring
  rw [ite_eq_left rfl, ite_eq_left hy]
  have hω : ω3Pow (-y * y + (x + a) * y + (x + a) * (x + a)) * ω3Pow (t + a * b - b * x) =
      ω3Pow (t + (a + b) * (a - b) - (a - b) * (y - a - b)) *
        ω3Pow (-(y - a - b) * (y - a - b) + x * (y - a - b) + x * x) := by
    rw [← ω3Pow_add, ← ω3Pow_add]
    congr 1
    have h3 : (3 : ZMod 3) = 0 := by decide
    linear_combination (a * x + a * b + b * b - b * y) * h3
  linear_combination -cW * hω

/-- Full `Q_8`-intertwining compatibility for `q8WeilHom` and `heis1Hom`. -/
theorem q8WeilHom_intertwine (u : Q8) (e : Heisenberg 1) :
    q8WeilHom u * heis1Hom e = heis1Hom (heisAct 1 u e) * q8WeilHom u := by
  have hgenI : ∀ e : Heisenberg 1,
      matDi * heis1Hom e = heis1Hom (heisAct 1 qi e) * matDi := by
    intro e
    have hact : q8Act1 qi (e.v 0) = (-(e.v 0).2, (e.v 0).1) := by
      generalize e.v 0 = v; revert v; decide
    simp only [heis1Hom, MonoidHom.coe_mk, OneHom.coe_mk, heisAct_v, heisAct_t, hact]
    exact matDi_intertwine (e.v 0).1 (e.v 0).2 e.t
  have hgenJ : ∀ e : Heisenberg 1,
      matDj * heis1Hom e = heis1Hom (heisAct 1 qj e) * matDj := by
    intro e
    have hact : q8Act1 qj (e.v 0) = ((e.v 0).1 + (e.v 0).2, (e.v 0).1 - (e.v 0).2) := by
      generalize e.v 0 = v; revert v; decide
    simp only [heis1Hom, MonoidHom.coe_mk, OneHom.coe_mk, heisAct_v, heisAct_t, hact]
    exact matDj_intertwine (e.v 0).1 (e.v 0).2 e.t
  have hpowI : ∀ (n : ℕ) (e : Heisenberg 1),
      matDi ^ n * heis1Hom e = heis1Hom (heisAct 1 (qi ^ n) e) * matDi ^ n := by
    intro n
    induction n with
    | zero => intro e; simp
    | succ n ih =>
      intro e
      rw [pow_succ', pow_succ', mul_assoc, ih e, ← mul_assoc, hgenI, mul_assoc,
        ← MulAut.mul_apply, ← map_mul]
  cases u with
  | a r =>
    have hqi : QuaternionGroup.a r = qi ^ r.val := by
      rcases zmod4_cases r with rfl | rfl | rfl | rfl <;> decide
    change matDi ^ r.val * heis1Hom e = heis1Hom (heisAct 1 (QuaternionGroup.a r) e) * matDi ^ r.val
    rw [hqi]
    exact hpowI r.val e
  | xa r =>
    have hqj : QuaternionGroup.xa r = qj * qi ^ r.val := by
      rcases zmod4_cases r with rfl | rfl | rfl | rfl <;> decide
    change (matDj * matDi ^ r.val) * heis1Hom e =
      heis1Hom (heisAct 1 (QuaternionGroup.xa r) e) * (matDj * matDi ^ r.val)
    rw [hqj, mul_assoc, hpowI r.val e, ← mul_assoc, hgenJ, mul_assoc, ← MulAut.mul_apply, ← map_mul]

/-- The explicit 3×3 Weil representation `T_1 = E_1 ⋊ Q_8 →* Matrix (ZMod 3) (ZMod 3) ℂ`. -/
def weil1Plus : FactorT 1 →* Matrix (ZMod 3) (ZMod 3) ℂ where
  toFun g := heis1Hom g.left * q8WeilHom g.right
  map_one' := by simp
  map_mul' g₁ g₂ := by
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul]
    calc heis1Hom g₁.left * heis1Hom ((heisAct 1 g₁.right) g₂.left) *
          (q8WeilHom g₁.right * q8WeilHom g₂.right)
        = heis1Hom g₁.left * (heis1Hom ((heisAct 1 g₁.right) g₂.left) * q8WeilHom g₁.right) *
          q8WeilHom g₂.right := by simp only [mul_assoc]
      _ = heis1Hom g₁.left * (q8WeilHom g₁.right * heis1Hom g₂.left) *
          q8WeilHom g₂.right := by rw [← q8WeilHom_intertwine]
      _ = (heis1Hom g₁.left * q8WeilHom g₁.right) *
          (heis1Hom g₂.left * q8WeilHom g₂.right) := by simp only [mul_assoc]

/-- Exact traces of `q8WeilHom` on all 8 elements of `Q_8`. -/
theorem trace_matDz : Matrix.trace matDz = -1 := by
  simp only [Matrix.trace, Matrix.diag_apply, matDz, sum_zmod3_eq]
  have h1 : (1 : ZMod 3) ≠ -(1 : ZMod 3) := by decide
  have h2 : (2 : ZMod 3) ≠ -(2 : ZMod 3) := by decide
  simp [h1, h2]

theorem trace_matDi : Matrix.trace matDi = -1 := by
  simp only [Matrix.trace, Matrix.diag_apply, matDi, sum_zmod3_eq,
    show -((0 : ZMod 3) * 0) = 0 by decide,
    show -((1 : ZMod 3) * 1) = 2 by decide,
    show -((2 : ZMod 3) * 2) = 2 by decide,
    ω3Pow_zero, ω3Pow_two]
  linear_combination cW_mul_gauss_minus

theorem trace_matDj : Matrix.trace matDj = -1 := by
  simp only [Matrix.trace, Matrix.diag_apply, matDj, sum_zmod3_eq]
  rw [show -(0 : ZMod 3) * 0 + 0 * 0 + 0 * 0 = 0 by decide,
      show -(1 : ZMod 3) * 1 + 1 * 1 + 1 * 1 = 1 by decide,
      show -(2 : ZMod 3) * 2 + 2 * 2 + 2 * 2 = 1 by decide,
      ω3Pow_zero, ω3Pow_one]
  linear_combination -cW_mul_gauss_plus

theorem trace_matDi_mul_matDj : Matrix.trace (matDi * matDj) = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, matDi_mul_matDj_entry, sum_zmod3_eq,
    show -((0 : ZMod 3) * 0) + 0 * 0 + 0 * 0 = 0 by decide,
    show -((1 : ZMod 3) * 1) + 1 * 1 + 1 * 1 = 1 by decide,
    show -((2 : ZMod 3) * 2) + 2 * 2 + 2 * 2 = 1 by decide,
    ω3Pow_zero, ω3Pow_one]
  linear_combination cW_mul_gauss_plus

theorem trace_q8WeilHom_qz : Matrix.trace (q8WeilHom qz) = -1 := by
  change Matrix.trace (matDi ^ 2) = -1
  rw [sq, matDi_mul_matDi, trace_matDz]

theorem trace_q8WeilHom_qi : Matrix.trace (q8WeilHom qi) = -1 := by
  change Matrix.trace (matDi ^ 1) = -1
  rw [pow_one, trace_matDi]

theorem trace_q8WeilHom_qj : Matrix.trace (q8WeilHom qj) = -1 := by
  change Matrix.trace (matDj * matDi ^ 0) = -1
  rw [pow_zero, mul_one, trace_matDj]

theorem trace_q8WeilHom_qk : Matrix.trace (q8WeilHom qk) = 1 := by
  rw [← qi_mul_qj, map_mul]
  change Matrix.trace (matDi ^ 1 * (matDj * matDi ^ 0)) = 1
  rw [pow_one, pow_zero, mul_one, trace_matDi_mul_matDj]

theorem trace_q8WeilHom_mul_inv {u : Q8} (hu : u ≠ 1) :
    Matrix.trace (q8WeilHom u) * Matrix.trace (q8WeilHom u⁻¹) = 1 := by
  -- Every `u ≠ 1` in `Q_8` is conjugate to `u⁻¹` (or equals `u⁻¹` for `qz`),
  -- and has real trace `±1`!
  have hdz_mul : ∀ (M : Matrix (ZMod 3) (ZMod 3) ℂ) (x : ZMod 3),
      (matDz * M) x x = - M (-x) x := by
    intro M x
    rw [Matrix.mul_apply, Finset.sum_eq_single (-x)]
    · simp [matDz]
    · intro z _ hz
      have hne : x ≠ -z := fun h => hz (by rw [h, neg_neg])
      simp [matDz, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have htr_negI : Matrix.trace (matDz * matDi) = -1 := by
    simp only [Matrix.trace, Matrix.diag_apply, hdz_mul, matDi, sum_zmod3_eq]
    rw [show -((0 : ZMod 3) * -0) = 0 by decide,
        show -((1 : ZMod 3) * -1) = 1 by decide,
        show -((2 : ZMod 3) * -2) = 1 by decide, ω3Pow_zero, ω3Pow_one]
    linear_combination -cW_mul_gauss_plus
  have htr_negJ : Matrix.trace (matDz * matDj) = -1 := by
    simp only [Matrix.trace, Matrix.diag_apply, hdz_mul, matDj, sum_zmod3_eq]
    rw [show -(-(0 : ZMod 3)) * -0 + 0 * -0 + 0 * 0 = 0 by decide,
        show -(-(1 : ZMod 3)) * -1 + 1 * -1 + 1 * 1 = 2 by decide,
        show -(-(2 : ZMod 3)) * -2 + 2 * -2 + 2 * 2 = 2 by decide, ω3Pow_zero, ω3Pow_two]
    linear_combination cW_mul_gauss_minus
  have htr_negK : Matrix.trace (matDj * matDi) = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, matDj_mul_matDi_entry, sum_zmod3_eq,
      show (0 : ZMod 3) * 0 - 0 * 0 - 0 * 0 = 0 by decide,
      show (1 : ZMod 3) * 1 - 1 * 1 - 1 * 1 = 2 by decide,
      show (2 : ZMod 3) * 2 - 2 * 2 - 2 * 2 = 2 by decide,
      ω3Pow_zero, ω3Pow_two]
    linear_combination -cW_mul_gauss_minus
  have hall : ∀ u : Q8, u ≠ 1 → Matrix.trace (q8WeilHom u) = 1 ∨ Matrix.trace (q8WeilHom u) = -1 := by
    intro u hu
    cases u with
    | a r =>
      rcases zmod4_cases r with rfl | rfl | rfl | rfl
      · exact (hu rfl).elim
      · right; exact trace_q8WeilHom_qi
      · right; exact trace_q8WeilHom_qz
      · right
        change Matrix.trace (matDi ^ 3) = -1
        rw [pow_succ', sq, matDi_mul_matDi, ← matDz_mul_matDi]
        exact htr_negI
    | xa r =>
      rcases zmod4_cases r with rfl | rfl | rfl | rfl
      · right; exact trace_q8WeilHom_qj
      · left
        have heq : (QuaternionGroup.xa (1 : ZMod 4) : Q8) = qj * qi := by decide
        rw [heq, map_mul]
        change Matrix.trace ((matDj * matDi ^ 0) * matDi ^ 1) = 1
        rw [pow_zero, mul_one, pow_one]
        exact htr_negK
      · right
        have heq : (QuaternionGroup.xa (2 : ZMod 4) : Q8) = qz * qj := by decide
        rw [heq, map_mul]
        change Matrix.trace (matDi ^ 2 * (matDj * matDi ^ 0)) = -1
        rw [sq, matDi_mul_matDi, pow_zero, mul_one]
        exact htr_negJ
      · left; exact trace_q8WeilHom_qk
  -- Notice `trace (q8WeilHom u) = trace (q8WeilHom u⁻¹)` for every `u : Q8`!
  have hinv_eq : ∀ u : Q8, Matrix.trace (q8WeilHom u⁻¹) = Matrix.trace (q8WeilHom u) := by
    intro u
    cases u with
    | a r =>
      rcases zmod4_cases r with rfl | rfl | rfl | rfl
      · rfl
      · rw [show (QuaternionGroup.a (1 : ZMod 4) : Q8)⁻¹ = QuaternionGroup.a 3 by decide]
        change Matrix.trace (matDi ^ 3) = Matrix.trace (matDi ^ 1)
        rw [pow_succ', sq, matDi_mul_matDi, ← matDz_mul_matDi, pow_one, htr_negI, trace_matDi]
      · rw [show (QuaternionGroup.a (2 : ZMod 4) : Q8)⁻¹ = QuaternionGroup.a 2 by decide]
      · rw [show (QuaternionGroup.a (3 : ZMod 4) : Q8)⁻¹ = QuaternionGroup.a 1 by decide]
        change Matrix.trace (matDi ^ 1) = Matrix.trace (matDi ^ 3)
        rw [pow_one, pow_succ', sq, matDi_mul_matDi, ← matDz_mul_matDi, htr_negI, trace_matDi]
    | xa r =>
      rcases zmod4_cases r with rfl | rfl | rfl | rfl
      · rw [show (QuaternionGroup.xa (0 : ZMod 4) : Q8)⁻¹ = qz * qj by decide, map_mul]
        change Matrix.trace (matDi ^ 2 * (matDj * matDi ^ 0)) = Matrix.trace (matDj * matDi ^ 0)
        rw [sq, matDi_mul_matDi, pow_zero, mul_one, htr_negJ, trace_matDj]
      · rw [show (QuaternionGroup.xa (1 : ZMod 4) : Q8)⁻¹ = qk by decide,
          show (QuaternionGroup.xa (1 : ZMod 4) : Q8) = qj * qi by decide, trace_q8WeilHom_qk, map_mul]
        change (1 : ℂ) = Matrix.trace ((matDj * matDi ^ 0) * matDi ^ 1)
        rw [pow_zero, mul_one, pow_one, htr_negK]
      · rw [show (QuaternionGroup.xa (2 : ZMod 4) : Q8)⁻¹ = qj by decide,
          show (QuaternionGroup.xa (2 : ZMod 4) : Q8) = qz * qj by decide, trace_q8WeilHom_qj, map_mul]
        change (-1 : ℂ) = Matrix.trace (matDi ^ 2 * (matDj * matDi ^ 0))
        rw [sq, matDi_mul_matDi, pow_zero, mul_one, htr_negJ]
      · rw [show (QuaternionGroup.xa (3 : ZMod 4) : Q8)⁻¹ = qj * qi by decide, map_mul]
        change Matrix.trace ((matDj * matDi ^ 0) * matDi ^ 1) = Matrix.trace (q8WeilHom qk)
        rw [pow_zero, mul_one, pow_one, htr_negK, trace_q8WeilHom_qk]
  rw [hinv_eq]
  rcases hall u hu with h | h <;> rw [h] <;> norm_num

private theorem heisAct_symm_eq (m : ℕ) (u : Q8) (e : Heisenberg m) :
    (heisAct m u).symm e = heisAct m u⁻¹ e := by
  change ((heisAct m u)⁻¹ : MulAut (Heisenberg m)) e = heisAct m u⁻¹ e
  rw [← map_inv]

private theorem heisAct_symm_v (m : ℕ) (u : Q8) (e : Heisenberg m) (r : Fin m) :
    ((heisAct m u).symm e).v r = q8Act1 u⁻¹ (e.v r) := by
  rw [heisAct_symm_eq, heisAct_v]

private theorem heisAct_symm_t (m : ℕ) (u : Q8) (e : Heisenberg m) :
    ((heisAct m u).symm e).t = e.t := by
  rw [heisAct_symm_eq, heisAct_t]

/-- Key single-plane norm identity for `weil1Plus`: for EVERY `u : Q_8`,
`∑ v : 𝔽_3^2, χ₁(⟨(v, 0), u⟩) * χ₁(⟨(v, 0), u⟩⁻¹) = 9`. -/
theorem sum_weil1Plus_plane (u : Q8) :
    ∑ v : ZMod 3 × ZMod 3,
      Matrix.trace (weil1Plus ⟨⟨fun _ => v, 0⟩, u⟩) *
      Matrix.trace (weil1Plus ⟨⟨fun _ => v, 0⟩, u⟩⁻¹) = 9 := by
  by_cases hu : u = 1
  · subst hu
    have htr1 : ∀ v : ZMod 3 × ZMod 3,
        Matrix.trace (weil1Plus ⟨⟨fun _ => v, 0⟩, 1⟩) = if v = 0 then 3 else 0 := by
      intro v
      simp only [weil1Plus, MonoidHom.coe_mk, OneHom.coe_mk, map_one, mul_one, heis1Hom,
        heis1Mat, Matrix.trace, Matrix.diag_apply, zero_add]
      by_cases hv1 : v.1 = 0
      · simp only [hv1, add_zero, ↓reduceIte, zero_mul, zero_sub]
        have hneg : ∑ x : ZMod 3, ω3Pow (-(v.2 * x)) = ∑ x : ZMod 3, ω3Pow ((-v.2) * x) :=
          Finset.sum_congr rfl fun x _ => by ring_nf
        rw [hneg, sum_ω3Pow]
        by_cases hv2 : v.2 = 0
        · have hv0 : v = 0 := Prod.ext hv1 hv2
          simp [hv0]
        · have hne0 : v ≠ 0 := fun h => hv2 (congrArg Prod.snd h)
          simp [hv2, hne0]
      · have hne : ∀ x : ZMod 3, x ≠ x + v.1 := fun x h =>
          hv1 (by have := eq_sub_of_add_eq' h.symm; simpa using this)
        have hne0 : v ≠ 0 := fun h => hv1 (congrArg Prod.fst h)
        simp [hne, hne0]
    have hinv1 : ∀ v : ZMod 3 × ZMod 3,
        (⟨⟨fun _ => v, 0⟩, 1⟩ : FactorT 1)⁻¹ = ⟨⟨fun _ => -v, 0⟩, 1⟩ := by
      intro v
      apply SemidirectProduct.ext
      · apply Heisenberg.ext
        · funext r; simp
        · simp
      · simp
    rw [Finset.sum_eq_single (0 : ZMod 3 × ZMod 3)]
    · rw [hinv1 0, neg_zero, htr1 0]; norm_num
    · intro v _ hv; rw [htr1 v]; simp [hv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · -- For `u ≠ 1`, every `⟨(v, 0), u⟩` is conjugate in `T_1` to `⟨(0, t'), u⟩`.
    have hsurj : ∀ (u : Q8), u ≠ 1 → ∀ v : ZMod 3 × ZMod 3,
        ∃ w : ZMod 3 × ZMod 3, w - q8Act1 u w = v := by
      decide
    have hterm : ∀ v : ZMod 3 × ZMod 3,
        Matrix.trace (weil1Plus ⟨⟨fun _ => v, 0⟩, u⟩) *
        Matrix.trace (weil1Plus ⟨⟨fun _ => v, 0⟩, u⟩⁻¹) = 1 := by
      intro v
      obtain ⟨w, hw⟩ := hsurj u hu v
      let g : FactorT 1 := ⟨⟨fun _ => v, 0⟩, u⟩
      let a : FactorT 1 := ⟨⟨fun _ => w, 0⟩, 1⟩
      let g' : FactorT 1 := a⁻¹ * g * a
      have hg'v : g'.left.v = 0 := by
        funext r
        have hcalc : g'.left.v r = -w + v + q8Act1 u w := by
          simp only [g', a, g, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
            SemidirectProduct.inv_left, SemidirectProduct.inv_right, inv_one, one_mul, map_one,
            MulAut.one_apply, Heisenberg.mul_v, Heisenberg.inv_v, Pi.add_apply, Pi.neg_apply,
            heisAct_v]
        rw [hcalc, ← hw]
        abel
      have hg'r : g'.right = u := by simp [g', a, g]
      have hg'eq : g' = ⟨⟨0, g'.left.t⟩, u⟩ :=
        SemidirectProduct.ext (Heisenberg.ext hg'v rfl) hg'r
      have htr_conj : ∀ h : FactorT 1,
          Matrix.trace (weil1Plus (a⁻¹ * h * a)) = Matrix.trace (weil1Plus h) := by
        intro h
        rw [map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, mul_inv_cancel, map_one, one_mul]
      have htr_cent : ∀ (t : ZMod 3) (q : Q8),
          Matrix.trace (weil1Plus ⟨⟨0, t⟩, q⟩) = ω3Pow t * Matrix.trace (q8WeilHom q) := by
        intro t q
        have hheis : heis1Hom ⟨0, t⟩ = ω3Pow t • (1 : Matrix (ZMod 3) (ZMod 3) ℂ) := by
          ext y x
          simp only [heis1Hom, MonoidHom.coe_mk, OneHom.coe_mk, heis1Mat, Pi.zero_apply,
            Prod.fst_zero, Prod.snd_zero, add_zero, zero_mul, sub_zero, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul]
          split_ifs <;> simp
        simp only [weil1Plus, MonoidHom.coe_mk, OneHom.coe_mk, hheis, Matrix.smul_mul, one_mul,
          Matrix.trace_smul, smul_eq_mul]
      have hg'_inv : g'⁻¹ = ⟨⟨0, -g'.left.t⟩, u⁻¹⟩ := by
        rw [hg'eq]
        apply SemidirectProduct.ext
        · apply Heisenberg.ext
          · funext r
            simp [heisAct_symm_v, q8Act1_zero]
          · simp [heisAct_symm_t]
        · simp
      have h1 : Matrix.trace (weil1Plus g) = ω3Pow g'.left.t * Matrix.trace (q8WeilHom u) := by
        rw [← htr_conj g]
        change Matrix.trace (weil1Plus g') = _
        rw [hg'eq, htr_cent]
      have h2 : Matrix.trace (weil1Plus g⁻¹) = ω3Pow (-g'.left.t) * Matrix.trace (q8WeilHom u⁻¹) := by
        have hconj_inv : a⁻¹ * g⁻¹ * a = g'⁻¹ := by simp [g', mul_assoc]
        rw [← htr_conj g⁻¹, hconj_inv, hg'_inv, htr_cent]
      rw [h1, h2]
      calc (ω3Pow g'.left.t * Matrix.trace (q8WeilHom u)) *
            (ω3Pow (-g'.left.t) * Matrix.trace (q8WeilHom u⁻¹))
          = (ω3Pow g'.left.t * ω3Pow (-g'.left.t)) *
            (Matrix.trace (q8WeilHom u) * Matrix.trace (q8WeilHom u⁻¹)) := by ring
        _ = 1 * 1 := by rw [ω3Pow_mul_neg, trace_q8WeilHom_mul_inv hu]
        _ = 1 := one_mul 1
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card]
    norm_num

end Weil1

/-! ### 4. The `m`-Fold Kronecker Weil Representations `weilPlus m` and `weilMinus m` -/

section WeilM

/-- Helper extracting the `t`-factor of `weil1Plus ⟨⟨v, t⟩, u⟩`. -/
private theorem weil1Plus_t_factor (v : Fin 1 → ZMod 3 × ZMod 3) (t : ZMod 3) (u : Q8) :
    weil1Plus ⟨⟨v, t⟩, u⟩ = ω3Pow t • weil1Plus ⟨⟨v, 0⟩, u⟩ := by
  have h1 : (⟨⟨v, t⟩, u⟩ : FactorT 1) = ⟨⟨0, t⟩, 1⟩ * ⟨⟨v, 0⟩, u⟩ := by
    apply SemidirectProduct.ext
    · apply Heisenberg.ext
      · funext r; simp
      · simp [omega_zero_left]
    · simp
  rw [h1, map_mul]
  have hcent : weil1Plus ⟨⟨0, t⟩, 1⟩ = ω3Pow t • (1 : Matrix (ZMod 3) (ZMod 3) ℂ) := by
    ext y x
    simp only [weil1Plus, MonoidHom.coe_mk, OneHom.coe_mk, map_one, mul_one, heis1Hom,
      heis1Mat, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero, zero_mul, sub_zero,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hcent, Matrix.smul_mul, one_mul]

private theorem ω3Pow_sum {α : Type*} [Fintype α] (f : α → ZMod 3) :
    ω3Pow (∑ r : α, f r) = ∏ r : α, ω3Pow (f r) := by
  classical
  have h : ∀ s : Finset α, ω3Pow (∑ r ∈ s, f r) = ∏ r ∈ s, ω3Pow (f r) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.prod_insert has, ω3Pow_add, ih]
  exact h Finset.univ

/-- The `m`-fold Kronecker-power Weil representation of `T_m = E_m ⋊ Q_8` on `(Fin m → ZMod 3) → ℂ`,
of degree `3^m` and central character `t ↦ ω^t`. -/
def weilPlus (m : ℕ) :
    FactorT m →* Matrix (Fin m → ZMod 3) (Fin m → ZMod 3) ℂ where
  toFun g := fun y x =>
    ω3Pow g.left.t * ∏ r : Fin m, weil1Plus ⟨⟨fun _ => g.left.v r, 0⟩, g.right⟩ (y r) (x r)
  map_one' := by
    ext y x
    simp only [SemidirectProduct.one_left, SemidirectProduct.one_right, Heisenberg.one_t,
      ω3Pow_zero, one_mul, Heisenberg.one_v, Pi.zero_apply, Matrix.one_apply]
    have h1 : weil1Plus ⟨⟨fun _ => 0, 0⟩, 1⟩ = 1 := map_one weil1Plus
    simp_rw [h1, Matrix.one_apply]
    by_cases h : y = x
    · subst h; simp
    · have hex : ∃ r : Fin m, y r ≠ x r := by
        by_contra hall; push Not at hall; exact h (funext hall)
      rcases hex with ⟨r, hr⟩
      simp only [h, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
  map_mul' g₁ g₂ := by
    ext y x
    change ω3Pow (g₁.left.t + g₂.left.t + 2 * omega m g₁.left.v (heisAct m g₁.right g₂.left).v) *
        ∏ r : Fin m, weil1Plus ⟨⟨fun _ => g₁.left.v r + q8Act1 g₁.right (g₂.left.v r), 0⟩,
          g₁.right * g₂.right⟩ (y r) (x r) =
      ∑ z : Fin m → ZMod 3,
        (ω3Pow g₁.left.t * ∏ r : Fin m, weil1Plus ⟨⟨fun _ => g₁.left.v r, 0⟩, g₁.right⟩ (y r) (z r)) *
        (ω3Pow g₂.left.t * ∏ r : Fin m, weil1Plus ⟨⟨fun _ => g₂.left.v r, 0⟩, g₂.right⟩ (z r) (x r))
    have hpull : ∀ z : Fin m → ZMod 3,
        (ω3Pow g₁.left.t * ∏ r : Fin m, weil1Plus ⟨⟨fun _ => g₁.left.v r, 0⟩, g₁.right⟩ (y r) (z r)) *
        (ω3Pow g₂.left.t * ∏ r : Fin m, weil1Plus ⟨⟨fun _ => g₂.left.v r, 0⟩, g₂.right⟩ (z r) (x r)) =
        (ω3Pow g₁.left.t * ω3Pow g₂.left.t) *
        ∏ r : Fin m,
          weil1Plus ⟨⟨fun _ => g₁.left.v r, 0⟩, g₁.right⟩ (y r) (z r) *
          weil1Plus ⟨⟨fun _ => g₂.left.v r, 0⟩, g₂.right⟩ (z r) (x r) := fun z => by
      rw [Finset.prod_mul_distrib]; ring
    simp_rw [hpull, ← Finset.mul_sum]
    have hps : ∏ r : Fin m, ∑ z_r : ZMod 3,
          weil1Plus ⟨⟨fun _ => g₁.left.v r, 0⟩, g₁.right⟩ (y r) z_r *
          weil1Plus ⟨⟨fun _ => g₂.left.v r, 0⟩, g₂.right⟩ z_r (x r) =
        ∑ z : Fin m → ZMod 3, ∏ r : Fin m,
          weil1Plus ⟨⟨fun _ => g₁.left.v r, 0⟩, g₁.right⟩ (y r) (z r) *
          weil1Plus ⟨⟨fun _ => g₂.left.v r, 0⟩, g₂.right⟩ (z r) (x r) :=
      Fintype.prod_sum (fun r z_r =>
        weil1Plus ⟨⟨fun _ => g₁.left.v r, 0⟩, g₁.right⟩ (y r) z_r *
        weil1Plus ⟨⟨fun _ => g₂.left.v r, 0⟩, g₂.right⟩ z_r (x r))
    rw [← hps]
    have hcoord : ∀ r : Fin m,
        ∑ z_r : ZMod 3,
          weil1Plus ⟨⟨fun _ => g₁.left.v r, 0⟩, g₁.right⟩ (y r) z_r *
          weil1Plus ⟨⟨fun _ => g₂.left.v r, 0⟩, g₂.right⟩ z_r (x r) =
        ω3Pow (2 * omega1 (g₁.left.v r) (q8Act1 g₁.right (g₂.left.v r))) *
          weil1Plus ⟨⟨fun _ => g₁.left.v r + q8Act1 g₁.right (g₂.left.v r), 0⟩,
            g₁.right * g₂.right⟩ (y r) (x r) := by
      intro r
      change (weil1Plus ⟨⟨fun _ => g₁.left.v r, 0⟩, g₁.right⟩ *
        weil1Plus ⟨⟨fun _ => g₂.left.v r, 0⟩, g₂.right⟩) (y r) (x r) = _
      rw [← map_mul]
      have hprod1 : (⟨⟨fun _ => g₁.left.v r, 0⟩, g₁.right⟩ : FactorT 1) *
          ⟨⟨fun _ => g₂.left.v r, 0⟩, g₂.right⟩ =
          ⟨⟨fun _ => g₁.left.v r + q8Act1 g₁.right (g₂.left.v r),
            2 * omega1 (g₁.left.v r) (q8Act1 g₁.right (g₂.left.v r))⟩,
            g₁.right * g₂.right⟩ := by
        apply SemidirectProduct.ext
        · apply Heisenberg.ext
          · funext _; rfl
          · simp [omega]
        · rfl
      rw [hprod1, weil1Plus_t_factor]
      rfl
    simp_rw [hcoord, Finset.prod_mul_distrib]
    have hω : ω3Pow (g₁.left.t + g₂.left.t + 2 * omega m g₁.left.v (heisAct m g₁.right g₂.left).v) =
        ω3Pow g₁.left.t * ω3Pow g₂.left.t *
          ∏ r : Fin m, ω3Pow (2 * omega1 (g₁.left.v r) (q8Act1 g₁.right (g₂.left.v r))) := by
      rw [ω3Pow_add, ω3Pow_add, omega, Finset.mul_sum, ω3Pow_sum]
      rfl
    rw [hω, mul_assoc]

/-- Complex conjugate Weil representation `weilMinus m` of degree `3^m` and central character
`t ↦ ω^(-t)`. -/
def weilMinus (m : ℕ) :
    FactorT m →* Matrix (Fin m → ZMod 3) (Fin m → ZMod 3) ℂ :=
  conjMatHom (weilPlus m)

theorem trace_weilPlus (m : ℕ) (g : FactorT m) :
    Matrix.trace (weilPlus m g) =
      ω3Pow g.left.t * ∏ r : Fin m, Matrix.trace (weil1Plus ⟨⟨fun _ => g.left.v r, 0⟩, g.right⟩) := by
  change ∑ x : Fin m → ZMod 3,
      ω3Pow g.left.t * ∏ r : Fin m, weil1Plus ⟨⟨fun _ => g.left.v r, 0⟩, g.right⟩ (x r) (x r) = _
  rw [← Finset.mul_sum]
  have hps : ∏ r : Fin m, ∑ x_r : ZMod 3,
        weil1Plus ⟨⟨fun _ => g.left.v r, 0⟩, g.right⟩ x_r x_r =
      ∑ x : Fin m → ZMod 3, ∏ r : Fin m,
        weil1Plus ⟨⟨fun _ => g.left.v r, 0⟩, g.right⟩ (x r) (x r) :=
    Fintype.prod_sum (fun r x_r => weil1Plus ⟨⟨fun _ => g.left.v r, 0⟩, g.right⟩ x_r x_r)
  rw [← hps]
  rfl

theorem trace_weilMinus (m : ℕ) (g : FactorT m) :
    Matrix.trace (weilMinus m g) = starRingEnd ℂ (Matrix.trace (weilPlus m g)) :=
  trace_conjMatHom (weilPlus m) g

theorem trace_weilPlus_inr (m : ℕ) (u : Q8) :
    Matrix.trace (weilPlus m (SemidirectProduct.inr u)) = (Matrix.trace (q8WeilHom u)) ^ m := by
  rw [trace_weilPlus]
  have h1 : weil1Plus ⟨⟨fun _ => 0, 0⟩, u⟩ = q8WeilHom u := by
    simp only [weil1Plus, MonoidHom.coe_mk, OneHom.coe_mk]
    have h0 : heis1Hom ⟨fun _ => 0, 0⟩ = 1 := heis1Mat_zero
    rw [h0, one_mul]
  change ω3Pow 0 * ∏ _r : Fin m, Matrix.trace (weil1Plus ⟨⟨fun _ => 0, 0⟩, u⟩) = _
  rw [ω3Pow_zero, one_mul, h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem trace_weilPlus_qz (m : ℕ) (hm : Odd m) :
    Matrix.trace (weilPlus m (SemidirectProduct.inr qz)) = -1 := by
  rw [trace_weilPlus_inr, trace_q8WeilHom_qz, hm.neg_one_pow]

theorem trace_weilPlus_qi (m : ℕ) (hm : Odd m) :
    Matrix.trace (weilPlus m (SemidirectProduct.inr qi)) = -1 := by
  rw [trace_weilPlus_inr, trace_q8WeilHom_qi, hm.neg_one_pow]

theorem trace_weilPlus_qj (m : ℕ) (hm : Odd m) :
    Matrix.trace (weilPlus m (SemidirectProduct.inr qj)) = -1 := by
  rw [trace_weilPlus_inr, trace_q8WeilHom_qj, hm.neg_one_pow]

theorem trace_weilPlus_qk (m : ℕ) :
    Matrix.trace (weilPlus m (SemidirectProduct.inr qk)) = 1 := by
  rw [trace_weilPlus_inr, trace_q8WeilHom_qk, one_pow]

private theorem sum_heisenberg (m : ℕ) (F : (Fin m → ZMod 3 × ZMod 3) → ZMod 3 → ℂ) :
    ∑ e : Heisenberg m, F e.v e.t =
      ∑ v : Fin m → ZMod 3 × ZMod 3, ∑ t : ZMod 3, F v t := by
  let eHeis : Heisenberg m ≃ (Fin m → (ZMod 3 × ZMod 3)) × ZMod 3 :=
    { toFun := fun e => (e.v, e.t)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv eHeis (fun e => F e.v e.t) (fun p => F p.1 p.2) (fun _ => rfl),
    Fintype.sum_prod_type]

/-- Key fiberwise orthogonality sum for `weilPlus m` over `E_m` at any fixed `u : Q_8`. -/
theorem sum_weilPlus_heis (m : ℕ) (u : Q8) :
    ∑ e : Heisenberg m,
      Matrix.trace (weilPlus m ⟨e, u⟩) * Matrix.trace (weilPlus m ⟨e, u⟩⁻¹) =
      (3 : ℂ) ^ (2 * m + 1) := by
  have hsplit := sum_heisenberg m (fun v t =>
    Matrix.trace (weilPlus m ⟨⟨v, t⟩, u⟩) * Matrix.trace (weilPlus m ⟨⟨v, t⟩, u⟩⁻¹))
  change ∑ e : Heisenberg m,
      Matrix.trace (weilPlus m ⟨⟨e.v, e.t⟩, u⟩) * Matrix.trace (weilPlus m ⟨⟨e.v, e.t⟩, u⟩⁻¹) = _
  rw [hsplit]
  have hinv : ∀ (v : Fin m → ZMod 3 × ZMod 3) (t : ZMod 3),
      (⟨⟨v, t⟩, u⟩ : FactorT m)⁻¹ = ⟨⟨fun r => -(q8Act1 u⁻¹ (v r)), -t⟩, u⁻¹⟩ := by
    intro v t
    apply SemidirectProduct.ext
    · apply Heisenberg.ext
      · funext r; simp [heisAct_symm_v]
      · simp [heisAct_symm_t]
    · simp
  have hinv1 : ∀ (v₀ : ZMod 3 × ZMod 3),
      (⟨⟨fun _ => v₀, 0⟩, u⟩ : FactorT 1)⁻¹ = ⟨⟨fun _ => -(q8Act1 u⁻¹ v₀), 0⟩, u⁻¹⟩ := by
    intro v₀
    apply SemidirectProduct.ext
    · apply Heisenberg.ext
      · funext _; simp [heisAct_symm_v]
      · simp [heisAct_symm_t]
    · simp
  have hterm : ∀ (v : Fin m → ZMod 3 × ZMod 3) (t : ZMod 3),
      Matrix.trace (weilPlus m ⟨⟨v, t⟩, u⟩) * Matrix.trace (weilPlus m ⟨⟨v, t⟩, u⟩⁻¹) =
      ∏ r : Fin m,
        Matrix.trace (weil1Plus ⟨⟨fun _ => v r, 0⟩, u⟩) *
        Matrix.trace (weil1Plus ⟨⟨fun _ => v r, 0⟩, u⟩⁻¹) := by
    intro v t
    rw [hinv, trace_weilPlus, trace_weilPlus]
    simp_rw [hinv1]
    rw [Finset.prod_mul_distrib]
    calc (ω3Pow t * ∏ r : Fin m, Matrix.trace (weil1Plus ⟨⟨fun _ => v r, 0⟩, u⟩)) *
          (ω3Pow (-t) * ∏ r : Fin m, Matrix.trace (weil1Plus ⟨⟨fun _ => -q8Act1 u⁻¹ (v r), 0⟩, u⁻¹⟩))
        = (ω3Pow t * ω3Pow (-t)) *
          ((∏ r : Fin m, Matrix.trace (weil1Plus ⟨⟨fun _ => v r, 0⟩, u⟩)) *
           (∏ r : Fin m, Matrix.trace (weil1Plus ⟨⟨fun _ => -q8Act1 u⁻¹ (v r), 0⟩, u⁻¹⟩))) := by ring
      _ = _ := by rw [ω3Pow_mul_neg, one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
  have hps : ∏ r : Fin m, ∑ v₀ : ZMod 3 × ZMod 3,
        Matrix.trace (weil1Plus ⟨⟨fun _ => v₀, 0⟩, u⟩) *
        Matrix.trace (weil1Plus ⟨⟨fun _ => v₀, 0⟩, u⟩⁻¹) =
      ∑ v : Fin m → ZMod 3 × ZMod 3, ∏ r : Fin m,
        Matrix.trace (weil1Plus ⟨⟨fun _ => v r, 0⟩, u⟩) *
        Matrix.trace (weil1Plus ⟨⟨fun _ => v r, 0⟩, u⟩⁻¹) :=
    Fintype.prod_sum (fun _ v₀ =>
      Matrix.trace (weil1Plus ⟨⟨fun _ => v₀, 0⟩, u⟩) *
      Matrix.trace (weil1Plus ⟨⟨fun _ => v₀, 0⟩, u⟩⁻¹))
  rw [← hps]
  simp_rw [sum_weil1Plus_plane, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h9 : (9 : ℂ) = 3 ^ 2 := by norm_num
  rw [h9, ← pow_mul, pow_succ']
  norm_num

theorem sum_weilMinus_heis (m : ℕ) (u : Q8) :
    ∑ e : Heisenberg m,
      Matrix.trace (weilMinus m ⟨e, u⟩) * Matrix.trace (weilMinus m ⟨e, u⟩⁻¹) =
      (3 : ℂ) ^ (2 * m + 1) := by
  have h := congrArg (starRingEnd ℂ) (sum_weilPlus_heis m u)
  simp only [map_sum, map_mul, map_pow, map_ofNat] at h
  simpa only [trace_weilMinus] using h

/-- Central-character orthogonality: summing over `t : ZMod 3` kills any pair with distinct
central characters `ε₁ ≠ ε₂` (`0, 1, 2 : ZMod 3`). -/
theorem sum_t_central_ortho (m : ℕ) (ε : ZMod 3) (hε : ε ≠ 0)
    (F : (Fin m → ZMod 3 × ZMod 3) → ℂ) :
    ∑ e : Heisenberg m, ω3Pow (ε * e.t) * F e.v = 0 := by
  rw [sum_heisenberg m (fun v t => ω3Pow (ε * t) * F v)]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [← Finset.sum_mul, sum_ω3Pow, ite_eq_right hε, zero_mul]

end WeilM

/-! ### 5. Induced Degree-8 Representations of `T_m` from Nontrivial Linear Characters of `E_m` -/

section InducedLin

/-- Nonzero vectors in `V_m = (𝔽_3^2)^m`. -/
abbrev NonZeroV (m : ℕ) := {v : Fin m → (ZMod 3 × ZMod 3) // v ≠ 0}

instance (m : ℕ) : MulAction Q8 (NonZeroV m) where
  smul u v :=
    ⟨fun r => q8Act1 u (v.1 r), by
      intro h
      apply v.2
      funext r
      have hr : q8Act1 u (v.1 r) = 0 := congrFun h r
      have h2 := congrArg (q8Act1 u⁻¹) hr
      rw [← q8Act1_mul, inv_mul_cancel, q8Act1_one, q8Act1_zero] at h2
      exact h2⟩
  one_smul v := by apply Subtype.ext; funext r; exact q8Act1_one (v.1 r)
  mul_smul u₁ u₂ v := by apply Subtype.ext; funext r; exact q8Act1_mul u₁ u₂ (v.1 r)

@[simp]
theorem smul_nonZeroV_val {m : ℕ} (u : Q8) (v : NonZeroV m) (r : Fin m) :
    (u • v).1 r = q8Act1 u (v.1 r) := rfl

/-- `Q_8` acts freely on `V_m \ {0}`. -/
theorem q8_smul_nonZeroV_eq_self_iff {m : ℕ} (u : Q8) (v : NonZeroV m) :
    u • v = v ↔ u = 1 := by
  constructor
  · intro h
    by_contra hu
    apply v.2
    funext r
    have hr : q8Act1 u (v.1 r) = v.1 r := congrArg (fun x : NonZeroV m => x.1 r) h
    exact q8Act1_fixed_eq_zero hu hr
  · rintro rfl; exact one_smul _ _

/-- `Q_8`-orbits on `V_m \ {0}`. -/
abbrev NonZeroVOrbit (m : ℕ) := Quotient (MulAction.orbitRel Q8 (NonZeroV m))

/-- Explicit bijection `Q_8 × NonZeroVOrbit m ≃ NonZeroV m`. -/
def q8ProdOrbitEquiv (m : ℕ) : Q8 × NonZeroVOrbit m ≃ NonZeroV m :=
  Equiv.ofBijective (fun p => p.1 • Quotient.out p.2)
    ⟨by
      rintro ⟨u₁, o₁⟩ ⟨u₂, o₂⟩ h
      dsimp only at h
      have hrel : (MulAction.orbitRel Q8 (NonZeroV m)).r (Quotient.out o₁) (Quotient.out o₂) := by
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
        refine ⟨u₁⁻¹ * u₂, ?_⟩
        rw [mul_smul, ← h, inv_smul_smul]
      have ho : o₁ = o₂ := by
        rw [← Quotient.out_eq o₁, ← Quotient.out_eq o₂]
        exact Quotient.sound hrel
      subst ho
      have hu : (u₂⁻¹ * u₁) • Quotient.out o₁ = Quotient.out o₁ := by
        rw [mul_smul, h, inv_smul_smul]
      rw [q8_smul_nonZeroV_eq_self_iff] at hu
      exact Prod.ext (inv_mul_eq_one.mp hu).symm rfl,
     by
      intro v
      let o : NonZeroVOrbit m := Quotient.mk _ v
      have hrel : (MulAction.orbitRel Q8 (NonZeroV m)).r v (Quotient.out o) :=
        Quotient.exact (Quotient.out_eq o).symm
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hrel
      rcases hrel with ⟨u, hu⟩
      exact ⟨(u, o), hu⟩⟩

theorem eight_mul_card_nonZeroVOrbit (m : ℕ) [Fintype (NonZeroVOrbit m)] :
    8 * Fintype.card (NonZeroVOrbit m) + 1 = 3 ^ (2 * m) := by
  have h1 : 8 * Fintype.card (NonZeroVOrbit m) = Fintype.card (NonZeroV m) := by
    rw [← card_Q8, ← Fintype.card_prod, Fintype.card_congr (q8ProdOrbitEquiv m)]
  have h2 : Fintype.card (NonZeroV m) + 1 = Fintype.card (Fin m → ZMod 3 × ZMod 3) := by
    have hcard := Fintype.card_subtype_compl (fun v : Fin m → ZMod 3 × ZMod 3 => v = 0)
    have hzero : Fintype.card {v : Fin m → ZMod 3 × ZMod 3 // v = 0} = 1 :=
      Fintype.card_unique
    have hpos : 0 < Fintype.card (Fin m → ZMod 3 × ZMod 3) := Fintype.card_pos
    have hsub : Fintype.card (NonZeroV m) =
        Fintype.card {v : Fin m → ZMod 3 × ZMod 3 // ¬ v = 0} :=
      Fintype.card_congr (Equiv.refl _)
    omega
  have h3 : Fintype.card (Fin m → ZMod 3 × ZMod 3) = 3 ^ (2 * m) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    have h9 : (3 * 3 : ℕ) = 3 ^ 2 := by norm_num
    rw [h9, ← pow_mul]
  omega

/-- Symplectic orthogonality on `V_m`: `∑ v : V_m, ω^(omega m l v) = if l = 0 then 3^(2m) else 0`. -/
theorem sum_ω3Pow_omega (m : ℕ) (l : Fin m → ZMod 3 × ZMod 3) :
    ∑ v : Fin m → ZMod 3 × ZMod 3, ω3Pow (omega m l v) =
      if l = 0 then (3 : ℂ) ^ (2 * m) else 0 := by
  have hprod : ∀ v : Fin m → ZMod 3 × ZMod 3,
      ω3Pow (omega m l v) = ∏ r : Fin m, ω3Pow (omega1 (l r) (v r)) := by
    intro v; exact ω3Pow_sum _
  simp_rw [hprod]
  have hps : ∏ r : Fin m, ∑ w : ZMod 3 × ZMod 3, ω3Pow (omega1 (l r) w) =
      ∑ v : Fin m → ZMod 3 × ZMod 3, ∏ r : Fin m, ω3Pow (omega1 (l r) (v r)) :=
    Fintype.prod_sum (fun r w => ω3Pow (omega1 (l r) w))
  rw [← hps]
  have hplane : ∀ l₀ : ZMod 3 × ZMod 3,
      ∑ w : ZMod 3 × ZMod 3, ω3Pow (omega1 l₀ w) = if l₀ = 0 then 9 else 0 := by
    intro l₀
    rw [Fintype.sum_prod_type]
    have hfac : ∀ w₁ w₂ : ZMod 3,
        ω3Pow (omega1 l₀ (w₁, w₂)) = ω3Pow ((-l₀.2) * w₁) * ω3Pow (l₀.1 * w₂) := by
      intro w₁ w₂
      rw [← ω3Pow_add]; congr 1; simp [omega1]; ring
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, sum_ω3Pow]
    by_cases h1 : l₀.1 = 0 <;> by_cases h2 : l₀.2 = 0
    · have hl0 : l₀ = 0 := Prod.ext h1 h2
      simp [hl0]; norm_num
    · have hl0 : l₀ ≠ 0 := fun h => h2 (congrArg Prod.snd h)
      simp [h2, hl0]
    · have hl0 : l₀ ≠ 0 := fun h => h1 (congrArg Prod.fst h)
      simp [h1, hl0]
    · have hl0 : l₀ ≠ 0 := fun h => h1 (congrArg Prod.fst h)
      simp [h1, hl0]
  simp_rw [hplane]
  by_cases hl : l = 0
  · subst hl
    simp only [Pi.zero_apply, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h9 : (9 : ℂ) = 3 ^ 2 := by norm_num
    rw [h9, ← pow_mul]
  · simp only [hl, ↓reduceIte]
    have hex : ∃ r : Fin m, l r ≠ 0 := by
      by_contra hall; push Not at hall; exact hl (funext hall)
    rcases hex with ⟨r, hr⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

/-- Induced degree-8 representation of `T_m = E_m ⋊ Q_8` from the linear character
`e ↦ ω^(omega m l e.v)` of `E_m`. -/
def indLinMatHom (m : ℕ) (l : Fin m → ZMod 3 × ZMod 3) :
    FactorT m →* Matrix Q8 Q8 ℂ where
  toFun g := fun q₁ q₂ =>
    if q₁ = g.right * q₂ then ω3Pow (omega m l (heisAct m q₁⁻¹ g.left).v) else 0
  map_one' := by
    ext q₁ q₂
    simp [Matrix.one_apply, omega_zero_right]
  map_mul' g₁ g₂ := by
    ext q₁ q₂
    change (if q₁ = g₁.right * g₂.right * q₂ then
        ω3Pow (omega m l (heisAct m q₁⁻¹ (g₁.left * heisAct m g₁.right g₂.left)).v)
      else 0) =
      ∑ q : Q8,
        (if q₁ = g₁.right * q then ω3Pow (omega m l (heisAct m q₁⁻¹ g₁.left).v) else 0) *
        (if q = g₂.right * q₂ then ω3Pow (omega m l (heisAct m q⁻¹ g₂.left).v) else 0)
    rw [Finset.sum_eq_single (g₁.right⁻¹ * q₁)]
    · have h1 : g₁.right * (g₁.right⁻¹ * q₁) = q₁ := mul_inv_cancel_left g₁.right q₁
      have hiff : (g₁.right⁻¹ * q₁ = g₂.right * q₂) ↔ (q₁ = g₁.right * g₂.right * q₂) := by
        constructor
        · intro h; rw [← mul_inv_cancel_left g₁.right q₁, h, mul_assoc]
        · intro h; rw [h, ← mul_assoc, inv_mul_cancel_left]
      by_cases hc : q₁ = g₁.right * g₂.right * q₂
      · have hc' : g₁.right⁻¹ * q₁ = g₂.right * q₂ := hiff.mpr hc
        rw [ite_eq_left hc, ite_eq_left h1.symm, ite_eq_left hc', ← ω3Pow_add]
        congr 1
        have hact : (heisAct m q₁⁻¹ (g₁.left * heisAct m g₁.right g₂.left)).v =
            (heisAct m q₁⁻¹ g₁.left).v + (heisAct m (g₁.right⁻¹ * q₁)⁻¹ g₂.left).v := by
          funext r
          simp only [map_mul, Heisenberg.mul_v, Pi.add_apply, MulAut.mul_apply, heisAct_v,
            mul_inv_rev, inv_inv, ← q8Act1_mul]
        rw [hact, omega_add_right]
      · have hc' : g₁.right⁻¹ * q₁ ≠ g₂.right * q₂ := fun h => hc (hiff.mp h)
        simp [hc, hc']
    · intro q _ hq
      have hne : q₁ ≠ g₁.right * q := fun h => hq (by rw [h, inv_mul_cancel_left])
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

theorem trace_indLinMatHom (m : ℕ) (l : Fin m → ZMod 3 × ZMod 3) (g : FactorT m) :
    Matrix.trace (indLinMatHom m l g) =
      if g.right = 1 then
        ∑ q : Q8, ω3Pow (omega m (fun r => q8Act1 q (l r)) g.left.v)
      else 0 := by
  change ∑ q : Q8,
      (if q = g.right * q then ω3Pow (omega m l (heisAct m q⁻¹ g.left).v) else 0) = _
  by_cases hg : g.right = 1
  · simp only [hg, one_mul, ↓reduceIte]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    simp only [omega, heisAct_v]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hinv := omega1_q8Act1 q (l r) (q8Act1 q⁻¹ (g.left.v r))
    rw [← q8Act1_mul, mul_inv_cancel, q8Act1_one] at hinv
    exact hinv.symm
  · simp only [hg, ↓reduceIte]
    have hne : ∀ q : Q8, q ≠ g.right * q := fun q h =>
      hg (mul_right_cancel (b := q) (by simpa using h.symm))
    simp [hne]

/-- Crucial vanishing property: every induced degree-8 character vanishes on `z, i, j, k`! -/
theorem trace_indLinMatHom_inr_of_ne_one (m : ℕ) (l : Fin m → ZMod 3 × ZMod 3)
    {u : Q8} (hu : u ≠ 1) :
    Matrix.trace (indLinMatHom m l (SemidirectProduct.inr u)) = 0 := by
  rw [trace_indLinMatHom]
  simp [hu]

end InducedLin

/-! ### 6. Complete Orthonormal Family for `FactorT m` (All `m : ℕ`) -/

section FactorTComplete

/-- Index type for `Irr(T_m)`: 15 active irreducibles (`ZMod 3 × Fin 5`) plus the
`(3^(2m) - 1) / 8` induced degree-8 irreducibles (`NonZeroVOrbit m`). -/
abbrev FactorTIdx (m : ℕ) := (ZMod 3 × Fin 5) ⊕ NonZeroVOrbit m

/-- Basis type for the `idx`-th irreducible representation of `T_m`. -/
abbrev FactorTBasis (m : ℕ) : FactorTIdx m → Type
  | Sum.inl (⟨0, _⟩, c) => Q8Basis c
  | Sum.inl (⟨1, _⟩, c) => (Fin m → ZMod 3) × Q8Basis c
  | Sum.inl (⟨2, _⟩, c) => (Fin m → ZMod 3) × Q8Basis c
  | Sum.inr _ => Q8

instance instFintypeFactorTBasis (m : ℕ) : ∀ idx : FactorTIdx m, Fintype (FactorTBasis m idx)
  | Sum.inl (⟨0, _⟩, c) => inferInstanceAs (Fintype (Q8Basis c))
  | Sum.inl (⟨1, _⟩, c) => inferInstanceAs (Fintype ((Fin m → ZMod 3) × Q8Basis c))
  | Sum.inl (⟨2, _⟩, c) => inferInstanceAs (Fintype ((Fin m → ZMod 3) × Q8Basis c))
  | Sum.inr _ => inferInstanceAs (Fintype Q8)

instance instDecidableEqFactorTBasis (m : ℕ) : ∀ idx : FactorTIdx m, DecidableEq (FactorTBasis m idx)
  | Sum.inl (⟨0, _⟩, c) => inferInstanceAs (DecidableEq (Q8Basis c))
  | Sum.inl (⟨1, _⟩, c) => inferInstanceAs (DecidableEq ((Fin m → ZMod 3) × Q8Basis c))
  | Sum.inl (⟨2, _⟩, c) => inferInstanceAs (DecidableEq ((Fin m → ZMod 3) × Q8Basis c))
  | Sum.inr _ => inferInstanceAs (DecidableEq Q8)

/-- Inflation of `q8MatHom c` along `SemidirectProduct.rightHom : T_m →* Q_8`. -/
def q8InflateHom (m : ℕ) (c : Fin 5) : FactorT m →* Matrix (Q8Basis c) (Q8Basis c) ℂ :=
  (q8MatHom c).comp SemidirectProduct.rightHom

/-- Complete family of irreducible matrix representations of `T_m = E_m ⋊ Q_8`. -/
def factorTMatHom (m : ℕ) :
    ∀ idx : FactorTIdx m, FactorT m →* Matrix (FactorTBasis m idx) (FactorTBasis m idx) ℂ
  | Sum.inl (⟨0, _⟩, c) => q8InflateHom m c
  | Sum.inl (⟨1, _⟩, c) => kronHom (weilPlus m) (q8InflateHom m c)
  | Sum.inl (⟨2, _⟩, c) => kronHom (weilMinus m) (q8InflateHom m c)
  | Sum.inr o => indLinMatHom m (Quotient.out o).1

/-- Clean trace formula for every `idx : FactorTIdx m`. -/
theorem trace_factorTMatHom_inl_zero (m : ℕ) (c : Fin 5) (g : FactorT m) :
    Matrix.trace (factorTMatHom m (Sum.inl (0, c)) g) = (q8CharInt c g.right : ℂ) := by
  exact trace_q8MatHom c g.right

theorem trace_factorTMatHom_inl_one (m : ℕ) (c : Fin 5) (g : FactorT m) :
    Matrix.trace (factorTMatHom m (Sum.inl (1, c)) g) =
      Matrix.trace (weilPlus m g) * (q8CharInt c g.right : ℂ) := by
  change Matrix.trace (kronHom (weilPlus m) (q8InflateHom m c) g) = _
  rw [trace_kronHom]
  exact congrArg (Matrix.trace (weilPlus m g) * ·) (trace_q8MatHom c g.right)

theorem trace_factorTMatHom_inl_two (m : ℕ) (c : Fin 5) (g : FactorT m) :
    Matrix.trace (factorTMatHom m (Sum.inl (2, c)) g) =
      Matrix.trace (weilMinus m g) * (q8CharInt c g.right : ℂ) := by
  change Matrix.trace (kronHom (weilMinus m) (q8InflateHom m c) g) = _
  rw [trace_kronHom]
  exact congrArg (Matrix.trace (weilMinus m g) * ·) (trace_q8MatHom c g.right)

theorem trace_factorTMatHom_inr (m : ℕ) (o : NonZeroVOrbit m) (g : FactorT m) :
    Matrix.trace (factorTMatHom m (Sum.inr o) g) =
      Matrix.trace (indLinMatHom m (Quotient.out o).1 g) := rfl

/-- Split a sum over `FactorT m` into `u : Q_8` and `e : Heisenberg m`. -/
private theorem sum_factorT (m : ℕ) (F : FactorT m → ℂ) :
    ∑ g : FactorT m, F g = ∑ u : Q8, ∑ e : Heisenberg m, F ⟨e, u⟩ := by
  let eT : FactorT m ≃ Q8 × Heisenberg m :=
    { toFun := fun g => (g.right, g.left)
      invFun := fun p => ⟨p.2, p.1⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.sum_equiv eT _ (fun p => F ⟨p.2, p.1⟩) (fun ⟨_, _⟩ => rfl), Fintype.sum_prod_type]

/-- Central-character phase extraction for `weilPlus` and `weilMinus`. -/
private theorem trace_weilPlus_t_split (m : ℕ) (e : Heisenberg m) (u : Q8) :
    Matrix.trace (weilPlus m ⟨e, u⟩) =
      ω3Pow e.t * Matrix.trace (weilPlus m ⟨⟨e.v, 0⟩, u⟩) := by
  rw [trace_weilPlus, trace_weilPlus, ω3Pow_zero, one_mul]

private theorem trace_weilMinus_t_split (m : ℕ) (e : Heisenberg m) (u : Q8) :
    Matrix.trace (weilMinus m ⟨e, u⟩) =
      ω3Pow (-e.t) * Matrix.trace (weilMinus m ⟨⟨e.v, 0⟩, u⟩) := by
  rw [trace_weilMinus, trace_weilPlus_t_split, map_mul, ω3Pow_conj, ← trace_weilMinus]

/-- Helper: `(⟨e, u⟩ : FactorT m)⁻¹` has `t`-coordinate `-e.t` and `right = u⁻¹`. -/
private theorem factorT_inv_t (m : ℕ) (e : Heisenberg m) (u : Q8) :
    (⟨e, u⟩ : FactorT m)⁻¹.left.t = -e.t := by simp [heisAct_symm_t]

private theorem factorT_inv_v (m : ℕ) (e : Heisenberg m) (u : Q8) :
    (⟨e, u⟩ : FactorT m)⁻¹.left.v = fun r => -(q8Act1 u⁻¹ (e.v r)) := by
  funext r; simp [heisAct_symm_v]

/-- Orthonormality of all pairs in `factorTMatHom m`. -/
theorem factorTMatHom_orthonormal (m : ℕ) (idx₁ idx₂ : FactorTIdx m) :
    charInner (fun g => Matrix.trace (factorTMatHom m idx₁ g))
      (fun g => Matrix.trace (factorTMatHom m idx₂ g)) =
      if idx₁ = idx₂ then 1 else 0 := by
  have hcard : (Nat.card (FactorT m) : ℂ) = 8 * (3 : ℂ) ^ (2 * m + 1) := by
    rw [Nat.card_eq_fintype_card, card_factorT]; push_cast; rfl
  have hQ8sum : ∀ c₁ c₂ : Fin 5,
      ∑ u : Q8, (q8CharInt c₁ u : ℂ) * (q8CharInt c₂ u⁻¹ : ℂ) =
        if c₁ = c₂ then 8 else 0 := by
    intro c₁ c₂
    have h1 : (∑ u : Q8, (q8CharInt c₁ u : ℂ) * (q8CharInt c₂ u⁻¹ : ℂ)) =
        ((∑ u : Q8, q8CharInt c₁ u * q8CharInt c₂ u⁻¹ : ℤ) : ℂ) := by
      push_cast; rfl
    rw [h1, sum_q8CharInt_mul_inv]
    by_cases h : c₁ = c₂ <;> simp [h]
  -- Helper: any pair with `inl (k₁, c₁)` and `inl (k₂, c₂)` where `k₁ ≠ k₂` is orthogonal by `t`-sum!
  have h_inl_diff : ∀ (k₁ k₂ : ZMod 3) (c₁ c₂ : Fin 5), k₁ ≠ k₂ →
      charInner (fun g => Matrix.trace (factorTMatHom m (Sum.inl (k₁, c₁)) g))
        (fun g => Matrix.trace (factorTMatHom m (Sum.inl (k₂, c₂)) g)) = 0 := by
    intro k₁ k₂ c₁ c₂ hk
    simp only [charInner, sum_factorT]
    suffices h0 : ∀ u : Q8, ∑ e : Heisenberg m,
        Matrix.trace (factorTMatHom m (Sum.inl (k₁, c₁)) ⟨e, u⟩) *
        Matrix.trace (factorTMatHom m (Sum.inl (k₂, c₂)) ⟨e, u⟩⁻¹) = 0 by
      simp_rw [h0]
      simp
    intro u
    -- Factor out `ω3Pow ((k₁ - k₂) * e.t)`!
    have hkill : ∀ (ε : ZMod 3), ε ≠ 0 → ∀ (F : (Fin m → ZMod 3 × ZMod 3) → ℂ),
        ∑ e : Heisenberg m, ω3Pow (ε * e.t) * F e.v = 0 :=
      fun ε hε F => sum_t_central_ortho m ε hε F
    rcases zmod3_cases k₁ with rfl | rfl | rfl <;> rcases zmod3_cases k₂ with rfl | rfl | rfl
    · exact (hk rfl).elim
    · -- `0` vs `1`: phase `ω^(-e.t)` (`ε = 2`)
      have hrewrite : ∀ e : Heisenberg m,
          Matrix.trace (factorTMatHom m (Sum.inl (0, c₁)) ⟨e, u⟩) *
          Matrix.trace (factorTMatHom m (Sum.inl (1, c₂)) ⟨e, u⟩⁻¹) =
          ω3Pow (2 * e.t) *
            ((q8CharInt c₁ u : ℂ) *
             (Matrix.trace (weilPlus m ⟨⟨fun r => -(q8Act1 u⁻¹ (e.v r)), 0⟩, u⁻¹⟩) *
              (q8CharInt c₂ u⁻¹ : ℂ))) := by
        intro e
        rw [trace_factorTMatHom_inl_zero, trace_factorTMatHom_inl_one]
        have heq : (⟨e, u⟩ : FactorT m)⁻¹ = ⟨(⟨e, u⟩ : FactorT m)⁻¹.left, u⁻¹⟩ := rfl
        conv_lhs => rw [heq, trace_weilPlus_t_split, factorT_inv_t, factorT_inv_v]
        have h2 : (-e.t : ZMod 3) = 2 * e.t := by
          have : -(1 : ZMod 3) = 2 := by decide
          linear_combination e.t * this
        rw [h2]; ring
      simp_rw [hrewrite]
      exact hkill 2 (by decide) (fun v => (q8CharInt c₁ u : ℂ) *
        (Matrix.trace (weilPlus m ⟨⟨fun r => -(q8Act1 u⁻¹ (v r)), 0⟩, u⁻¹⟩) *
          (q8CharInt c₂ u⁻¹ : ℂ)))
    · -- `0` vs `2`: phase `ω^(e.t)` (`ε = 1`)
      have hrewrite : ∀ e : Heisenberg m,
          Matrix.trace (factorTMatHom m (Sum.inl (0, c₁)) ⟨e, u⟩) *
          Matrix.trace (factorTMatHom m (Sum.inl (2, c₂)) ⟨e, u⟩⁻¹) =
          ω3Pow (1 * e.t) *
            ((q8CharInt c₁ u : ℂ) *
             (Matrix.trace (weilMinus m ⟨⟨fun r => -(q8Act1 u⁻¹ (e.v r)), 0⟩, u⁻¹⟩) *
              (q8CharInt c₂ u⁻¹ : ℂ))) := by
        intro e
        rw [trace_factorTMatHom_inl_zero, trace_factorTMatHom_inl_two]
        have heq : (⟨e, u⟩ : FactorT m)⁻¹ = ⟨(⟨e, u⟩ : FactorT m)⁻¹.left, u⁻¹⟩ := rfl
        conv_lhs => rw [heq, trace_weilMinus_t_split, factorT_inv_t, factorT_inv_v]
        simp only [neg_neg, one_mul]; ring
      simp_rw [hrewrite]
      exact hkill 1 (by decide) (fun v => (q8CharInt c₁ u : ℂ) *
        (Matrix.trace (weilMinus m ⟨⟨fun r => -(q8Act1 u⁻¹ (v r)), 0⟩, u⁻¹⟩) *
          (q8CharInt c₂ u⁻¹ : ℂ)))
    · -- `1` vs `0`: phase `ω^(e.t)` (`ε = 1`)
      have hrewrite : ∀ e : Heisenberg m,
          Matrix.trace (factorTMatHom m (Sum.inl (1, c₁)) ⟨e, u⟩) *
          Matrix.trace (factorTMatHom m (Sum.inl (0, c₂)) ⟨e, u⟩⁻¹) =
          ω3Pow (1 * e.t) *
            (Matrix.trace (weilPlus m ⟨⟨e.v, 0⟩, u⟩) * (q8CharInt c₁ u : ℂ) *
              (q8CharInt c₂ u⁻¹ : ℂ)) := by
        intro e
        rw [trace_factorTMatHom_inl_one, trace_factorTMatHom_inl_zero, trace_weilPlus_t_split]
        simp only [SemidirectProduct.inv_right, one_mul]; ring
      simp_rw [hrewrite]
      exact hkill 1 (by decide) (fun v => Matrix.trace (weilPlus m ⟨⟨v, 0⟩, u⟩) *
        (q8CharInt c₁ u : ℂ) * (q8CharInt c₂ u⁻¹ : ℂ))
    · exact (hk rfl).elim
    · -- `1` vs `2`: phase `ω^(e.t) * ω^(e.t) = ω^(2 * e.t)` (`ε = 2`)
      have hrewrite : ∀ e : Heisenberg m,
          Matrix.trace (factorTMatHom m (Sum.inl (1, c₁)) ⟨e, u⟩) *
          Matrix.trace (factorTMatHom m (Sum.inl (2, c₂)) ⟨e, u⟩⁻¹) =
          ω3Pow (2 * e.t) *
            ((Matrix.trace (weilPlus m ⟨⟨e.v, 0⟩, u⟩) * (q8CharInt c₁ u : ℂ)) *
             (Matrix.trace (weilMinus m ⟨⟨fun r => -(q8Act1 u⁻¹ (e.v r)), 0⟩, u⁻¹⟩) *
              (q8CharInt c₂ u⁻¹ : ℂ))) := by
        intro e
        rw [trace_factorTMatHom_inl_one, trace_factorTMatHom_inl_two, trace_weilPlus_t_split]
        have heq : (⟨e, u⟩ : FactorT m)⁻¹ = ⟨(⟨e, u⟩ : FactorT m)⁻¹.left, u⁻¹⟩ := rfl
        conv_lhs => rw [heq, trace_weilMinus_t_split, factorT_inv_t, factorT_inv_v]
        simp only [neg_neg]
        have hω : ω3Pow e.t * ω3Pow e.t = ω3Pow (2 * e.t) := by
          rw [← ω3Pow_add]; congr 1; ring
        linear_combination ((Matrix.trace (weilPlus m ⟨⟨e.v, 0⟩, u⟩) * (q8CharInt c₁ u : ℂ)) *
          (Matrix.trace (weilMinus m ⟨⟨fun r => -(q8Act1 u⁻¹ (e.v r)), 0⟩, u⁻¹⟩) *
            (q8CharInt c₂ u⁻¹ : ℂ))) * hω
      simp_rw [hrewrite]
      exact hkill 2 (by decide) (fun v =>
        (Matrix.trace (weilPlus m ⟨⟨v, 0⟩, u⟩) * (q8CharInt c₁ u : ℂ)) *
        (Matrix.trace (weilMinus m ⟨⟨fun r => -(q8Act1 u⁻¹ (v r)), 0⟩, u⁻¹⟩) *
          (q8CharInt c₂ u⁻¹ : ℂ)))
    · -- `2` vs `0`: phase `ω^(-e.t) = ω^(2 * e.t)` (`ε = 2`)
      have hrewrite : ∀ e : Heisenberg m,
          Matrix.trace (factorTMatHom m (Sum.inl (2, c₁)) ⟨e, u⟩) *
          Matrix.trace (factorTMatHom m (Sum.inl (0, c₂)) ⟨e, u⟩⁻¹) =
          ω3Pow (2 * e.t) *
            (Matrix.trace (weilMinus m ⟨⟨e.v, 0⟩, u⟩) * (q8CharInt c₁ u : ℂ) *
              (q8CharInt c₂ u⁻¹ : ℂ)) := by
        intro e
        rw [trace_factorTMatHom_inl_two, trace_factorTMatHom_inl_zero, trace_weilMinus_t_split]
        have h2 : (-e.t : ZMod 3) = 2 * e.t := by
          have : -(1 : ZMod 3) = 2 := by decide
          linear_combination e.t * this
        simp only [SemidirectProduct.inv_right, h2]; ring
      simp_rw [hrewrite]
      exact hkill 2 (by decide) (fun v => Matrix.trace (weilMinus m ⟨⟨v, 0⟩, u⟩) *
        (q8CharInt c₁ u : ℂ) * (q8CharInt c₂ u⁻¹ : ℂ))
    · -- `2` vs `1`: phase `ω^(-e.t) * ω^(-e.t) = ω^(e.t)` (`ε = 1`)
      have hrewrite : ∀ e : Heisenberg m,
          Matrix.trace (factorTMatHom m (Sum.inl (2, c₁)) ⟨e, u⟩) *
          Matrix.trace (factorTMatHom m (Sum.inl (1, c₂)) ⟨e, u⟩⁻¹) =
          ω3Pow (1 * e.t) *
            ((Matrix.trace (weilMinus m ⟨⟨e.v, 0⟩, u⟩) * (q8CharInt c₁ u : ℂ)) *
             (Matrix.trace (weilPlus m ⟨⟨fun r => -(q8Act1 u⁻¹ (e.v r)), 0⟩, u⁻¹⟩) *
              (q8CharInt c₂ u⁻¹ : ℂ))) := by
        intro e
        rw [trace_factorTMatHom_inl_two, trace_factorTMatHom_inl_one, trace_weilMinus_t_split]
        have heq : (⟨e, u⟩ : FactorT m)⁻¹ = ⟨(⟨e, u⟩ : FactorT m)⁻¹.left, u⁻¹⟩ := rfl
        conv_lhs => rw [heq, trace_weilPlus_t_split, factorT_inv_t, factorT_inv_v]
        have hω : ω3Pow (-e.t) * ω3Pow (-e.t) = ω3Pow (1 * e.t) := by
          rw [← ω3Pow_add]; congr 1
          have : (3 : ZMod 3) = 0 := by decide
          linear_combination -e.t * this
        linear_combination ((Matrix.trace (weilMinus m ⟨⟨e.v, 0⟩, u⟩) * (q8CharInt c₁ u : ℂ)) *
          (Matrix.trace (weilPlus m ⟨⟨fun r => -(q8Act1 u⁻¹ (e.v r)), 0⟩, u⁻¹⟩) *
            (q8CharInt c₂ u⁻¹ : ℂ))) * hω
      simp_rw [hrewrite]
      exact hkill 1 (by decide) (fun v =>
        (Matrix.trace (weilMinus m ⟨⟨v, 0⟩, u⟩) * (q8CharInt c₁ u : ℂ)) *
        (Matrix.trace (weilPlus m ⟨⟨fun r => -(q8Act1 u⁻¹ (v r)), 0⟩, u⁻¹⟩) *
          (q8CharInt c₂ u⁻¹ : ℂ)))
    · exact (hk rfl).elim
  -- Helper: `inl (k, c)` vs `inr o` is ALWAYS orthogonal!
  have h_inl_inr : ∀ (k : ZMod 3) (c : Fin 5) (o : NonZeroVOrbit m),
      charInner (fun g => Matrix.trace (factorTMatHom m (Sum.inl (k, c)) g))
        (fun g => Matrix.trace (factorTMatHom m (Sum.inr o) g)) = 0 := by
    intro k c o
    simp only [charInner, sum_factorT]
    have hne1 : ∀ u : Q8, u ≠ 1 →
        ∑ e : Heisenberg m,
          Matrix.trace (factorTMatHom m (Sum.inl (k, c)) ⟨e, u⟩) *
          Matrix.trace (factorTMatHom m (Sum.inr o) ⟨e, u⟩⁻¹) = 0 := by
      intro u hu
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [trace_factorTMatHom_inr, trace_indLinMatHom]
      have huinv : (⟨e, u⟩ : FactorT m)⁻¹.right ≠ 1 := by
        simp [hu]
      rw [ite_eq_right huinv, mul_zero]
    rw [Finset.sum_eq_single (1 : Q8) (fun u _ hu => hne1 u hu) (fun h => (h (Finset.mem_univ _)).elim)]
    have hinv1 : ∀ e : Heisenberg m, (⟨e, 1⟩ : FactorT m)⁻¹ = ⟨e⁻¹, 1⟩ := by
      intro e
      apply SemidirectProduct.ext
      · simp
      · simp
    rcases zmod3_cases k with rfl | rfl | rfl
    · -- `k = 0` vs `inr o`: sum over `v : V_m` of nontrivial linear character is 0!
      have hzero : ∑ e : Heisenberg m,
          Matrix.trace (factorTMatHom m (Sum.inl (0, c)) ⟨e, 1⟩) *
          Matrix.trace (factorTMatHom m (Sum.inr o) ⟨e, 1⟩⁻¹) = 0 := by
        have htr : ∀ e : Heisenberg m,
            Matrix.trace (factorTMatHom m (Sum.inl (0, c)) ⟨e, 1⟩) *
            Matrix.trace (factorTMatHom m (Sum.inr o) ⟨e, 1⟩⁻¹) =
            (q8CharInt c 1 : ℂ) *
              ∑ q : Q8, ω3Pow (omega m (fun r => q8Act1 q ((Quotient.out o).1 r)) (-e.v)) := by
          intro e
          rw [hinv1, trace_factorTMatHom_inl_zero, trace_factorTMatHom_inr, trace_indLinMatHom]
          simp
        simp_rw [htr, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner : ∀ q : Q8,
            ∑ e : Heisenberg m,
              ω3Pow (omega m (fun r => q8Act1 q ((Quotient.out o).1 r)) (-e.v)) = 0 := by
          intro q
          rw [sum_heisenberg m (fun v _ =>
            ω3Pow (omega m (fun r => q8Act1 q ((Quotient.out o).1 r)) (-v)))]
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
          have hneg : ∑ v : Fin m → ZMod 3 × ZMod 3,
                ω3Pow (omega m (fun r => q8Act1 q ((Quotient.out o).1 r)) (-v)) =
              ∑ v : Fin m → ZMod 3 × ZMod 3,
                ω3Pow (omega m (fun r => q8Act1 q ((Quotient.out o).1 r)) v) :=
            Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
          rw [hneg, sum_ω3Pow_omega]
          have hne0 : (fun r => q8Act1 q ((Quotient.out o).1 r)) ≠ 0 := (q • Quotient.out o).2
          simp [hne0]
        simp [hinner]
      rw [hzero, mul_zero]
    · -- `k = 1` vs `inr o`: `t`-sum kills it!
      have hzero : ∑ e : Heisenberg m,
          Matrix.trace (factorTMatHom m (Sum.inl (1, c)) ⟨e, 1⟩) *
          Matrix.trace (factorTMatHom m (Sum.inr o) ⟨e, 1⟩⁻¹) = 0 := by
        have hrewrite : ∀ e : Heisenberg m,
            Matrix.trace (factorTMatHom m (Sum.inl (1, c)) ⟨e, 1⟩) *
            Matrix.trace (factorTMatHom m (Sum.inr o) ⟨e, 1⟩⁻¹) =
            ω3Pow (1 * e.t) *
              (Matrix.trace (weilPlus m ⟨⟨e.v, 0⟩, 1⟩) * (q8CharInt c 1 : ℂ) *
                ∑ q : Q8, ω3Pow (omega m (fun r => q8Act1 q ((Quotient.out o).1 r)) (-e.v))) := by
          intro e
          rw [hinv1, trace_factorTMatHom_inl_one, trace_weilPlus_t_split,
            trace_factorTMatHom_inr, trace_indLinMatHom]
          simp only [↓reduceIte, Heisenberg.inv_v, one_mul]; ring
        simp_rw [hrewrite]
        exact sum_t_central_ortho m 1 (by decide) (fun v =>
          Matrix.trace (weilPlus m ⟨⟨v, 0⟩, 1⟩) * (q8CharInt c 1 : ℂ) *
            ∑ q : Q8, ω3Pow (omega m (fun r => q8Act1 q ((Quotient.out o).1 r)) (-v)))
      rw [hzero, mul_zero]
    · -- `k = 2` vs `inr o`: `t`-sum kills it!
      have hzero : ∑ e : Heisenberg m,
          Matrix.trace (factorTMatHom m (Sum.inl (2, c)) ⟨e, 1⟩) *
          Matrix.trace (factorTMatHom m (Sum.inr o) ⟨e, 1⟩⁻¹) = 0 := by
        have hrewrite : ∀ e : Heisenberg m,
            Matrix.trace (factorTMatHom m (Sum.inl (2, c)) ⟨e, 1⟩) *
            Matrix.trace (factorTMatHom m (Sum.inr o) ⟨e, 1⟩⁻¹) =
            ω3Pow (2 * e.t) *
              (Matrix.trace (weilMinus m ⟨⟨e.v, 0⟩, 1⟩) * (q8CharInt c 1 : ℂ) *
                ∑ q : Q8, ω3Pow (omega m (fun r => q8Act1 q ((Quotient.out o).1 r)) (-e.v))) := by
          intro e
          rw [hinv1, trace_factorTMatHom_inl_two, trace_weilMinus_t_split,
            trace_factorTMatHom_inr, trace_indLinMatHom]
          have h2 : (-e.t : ZMod 3) = 2 * e.t := by
            have : -(1 : ZMod 3) = 2 := by decide
            linear_combination e.t * this
          simp only [↓reduceIte, Heisenberg.inv_v, h2]; ring
        simp_rw [hrewrite]
        exact sum_t_central_ortho m 2 (by decide) (fun v =>
          Matrix.trace (weilMinus m ⟨⟨v, 0⟩, 1⟩) * (q8CharInt c 1 : ℂ) *
            ∑ q : Q8, ω3Pow (omega m (fun r => q8Act1 q ((Quotient.out o).1 r)) (-v)))
      rw [hzero, mul_zero]
  -- Now dispatch all 4 blocks!
  cases idx₁ with
  | inl p₁ =>
    cases idx₂ with
    | inl p₂ =>
      rcases p₁ with ⟨k₁, c₁⟩
      rcases p₂ with ⟨k₂, c₂⟩
      by_cases hk : k₁ = k₂
      · subst hk
        simp only [Sum.inl.injEq, Prod.mk.injEq, true_and]
        simp only [charInner, hcard, sum_factorT]
        rcases zmod3_cases k₁ with rfl | rfl | rfl
        · -- `k = 0` vs `k = 0`:
          have hinner : ∀ u : Q8,
              ∑ e : Heisenberg m,
                Matrix.trace (factorTMatHom m (Sum.inl (0, c₁)) ⟨e, u⟩) *
                Matrix.trace (factorTMatHom m (Sum.inl (0, c₂)) ⟨e, u⟩⁻¹) =
              (3 : ℂ) ^ (2 * m + 1) * ((q8CharInt c₁ u : ℂ) * (q8CharInt c₂ u⁻¹ : ℂ)) := by
            intro u
            simp only [trace_factorTMatHom_inl_zero, SemidirectProduct.inv_right,
              Finset.sum_const, Finset.card_univ, Heisenberg.card, nsmul_eq_mul]
            push_cast; rfl
          simp_rw [hinner, ← Finset.mul_sum, hQ8sum]
          by_cases hc : c₁ = c₂
          · subst hc; simp only [↓reduceIte]
            have hne : (8 : ℂ) * (3 : ℂ) ^ (2 * m + 1) ≠ 0 :=
              mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
            rw [mul_comm ((3 : ℂ) ^ (2 * m + 1)) 8]
            exact inv_mul_cancel₀ hne
          · simp [hc]
        · -- `k = 1` vs `k = 1`:
          have hinner : ∀ u : Q8,
              ∑ e : Heisenberg m,
                Matrix.trace (factorTMatHom m (Sum.inl (1, c₁)) ⟨e, u⟩) *
                Matrix.trace (factorTMatHom m (Sum.inl (1, c₂)) ⟨e, u⟩⁻¹) =
              (3 : ℂ) ^ (2 * m + 1) * ((q8CharInt c₁ u : ℂ) * (q8CharInt c₂ u⁻¹ : ℂ)) := by
            intro u
            have hfac : ∀ e : Heisenberg m,
                Matrix.trace (factorTMatHom m (Sum.inl (1, c₁)) ⟨e, u⟩) *
                Matrix.trace (factorTMatHom m (Sum.inl (1, c₂)) ⟨e, u⟩⁻¹) =
                (Matrix.trace (weilPlus m ⟨e, u⟩) * Matrix.trace (weilPlus m ⟨e, u⟩⁻¹)) *
                  ((q8CharInt c₁ u : ℂ) * (q8CharInt c₂ u⁻¹ : ℂ)) := by
              intro e
              rw [trace_factorTMatHom_inl_one, trace_factorTMatHom_inl_one]
              simp only [SemidirectProduct.inv_right]; ring
            simp_rw [hfac, ← Finset.sum_mul, sum_weilPlus_heis]
          simp_rw [hinner, ← Finset.mul_sum, hQ8sum]
          by_cases hc : c₁ = c₂
          · subst hc; simp only [↓reduceIte]
            have hne : (8 : ℂ) * (3 : ℂ) ^ (2 * m + 1) ≠ 0 :=
              mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
            rw [mul_comm ((3 : ℂ) ^ (2 * m + 1)) 8]
            exact inv_mul_cancel₀ hne
          · simp [hc]
        · -- `k = 2` vs `k = 2`:
          have hinner : ∀ u : Q8,
              ∑ e : Heisenberg m,
                Matrix.trace (factorTMatHom m (Sum.inl (2, c₁)) ⟨e, u⟩) *
                Matrix.trace (factorTMatHom m (Sum.inl (2, c₂)) ⟨e, u⟩⁻¹) =
              (3 : ℂ) ^ (2 * m + 1) * ((q8CharInt c₁ u : ℂ) * (q8CharInt c₂ u⁻¹ : ℂ)) := by
            intro u
            have hfac : ∀ e : Heisenberg m,
                Matrix.trace (factorTMatHom m (Sum.inl (2, c₁)) ⟨e, u⟩) *
                Matrix.trace (factorTMatHom m (Sum.inl (2, c₂)) ⟨e, u⟩⁻¹) =
                (Matrix.trace (weilMinus m ⟨e, u⟩) * Matrix.trace (weilMinus m ⟨e, u⟩⁻¹)) *
                  ((q8CharInt c₁ u : ℂ) * (q8CharInt c₂ u⁻¹ : ℂ)) := by
              intro e
              rw [trace_factorTMatHom_inl_two, trace_factorTMatHom_inl_two]
              simp only [SemidirectProduct.inv_right]; ring
            simp_rw [hfac, ← Finset.sum_mul, sum_weilMinus_heis]
          simp_rw [hinner, ← Finset.mul_sum, hQ8sum]
          by_cases hc : c₁ = c₂
          · subst hc; simp only [↓reduceIte]
            have hne : (8 : ℂ) * (3 : ℂ) ^ (2 * m + 1) ≠ 0 :=
              mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
            rw [mul_comm ((3 : ℂ) ^ (2 * m + 1)) 8]
            exact inv_mul_cancel₀ hne
          · simp [hc]
      · simp only [Sum.inl.injEq, Prod.mk.injEq, hk, false_and, ↓reduceIte]
        exact h_inl_diff k₁ k₂ c₁ c₂ hk
    | inr o₂ =>
      rcases p₁ with ⟨k₁, c₁⟩
      simp only [reduceCtorEq, ↓reduceIte]
      exact h_inl_inr k₁ c₁ o₂
  | inr o₁ =>
    cases idx₂ with
    | inl p₂ =>
      rcases p₂ with ⟨k₂, c₂⟩
      rw [charInner_symm]
      simp only [reduceCtorEq, ↓reduceIte]
      exact h_inl_inr k₂ c₂ o₁
    | inr o₂ =>
      simp only [Sum.inr.injEq, charInner, hcard, sum_factorT]
      have hne1 : ∀ u : Q8, u ≠ 1 →
          ∑ e : Heisenberg m,
            Matrix.trace (factorTMatHom m (Sum.inr o₁) ⟨e, u⟩) *
            Matrix.trace (factorTMatHom m (Sum.inr o₂) ⟨e, u⟩⁻¹) = 0 := by
        intro u hu
        refine Finset.sum_eq_zero fun e _ => ?_
        rw [trace_factorTMatHom_inr, trace_indLinMatHom]
        simp [hu]
      rw [Finset.sum_eq_single (1 : Q8) (fun u _ hu => hne1 u hu) (fun h => (h (Finset.mem_univ _)).elim)]
      have hinv1 : ∀ e : Heisenberg m, (⟨e, 1⟩ : FactorT m)⁻¹ = ⟨e⁻¹, 1⟩ := fun e => by
        apply SemidirectProduct.ext <;> simp
      have htr : ∀ e : Heisenberg m,
          Matrix.trace (factorTMatHom m (Sum.inr o₁) ⟨e, 1⟩) *
          Matrix.trace (factorTMatHom m (Sum.inr o₂) ⟨e, 1⟩⁻¹) =
          ∑ q₁ : Q8, ∑ q₂ : Q8,
            ω3Pow (omega m ((q₁ • Quotient.out o₁).1 - (q₂ • Quotient.out o₂).1) e.v) := by
        intro e
        rw [hinv1, trace_factorTMatHom_inr, trace_factorTMatHom_inr, trace_indLinMatHom,
          trace_indLinMatHom]
        simp only [↓reduceIte]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        rw [← ω3Pow_add]
        congr 1
        simp only [Heisenberg.inv_v, omega_neg_right, sub_eq_add_neg, omega_add_left,
          omega_neg_left]
        rfl
      simp_rw [htr]
      rw [Finset.sum_comm]
      have hswap : ∀ q₁ : Q8,
          (∑ e : Heisenberg m, ∑ q₂ : Q8,
            ω3Pow (omega m ((q₁ • Quotient.out o₁).1 - (q₂ • Quotient.out o₂).1) e.v)) =
          ∑ q₂ : Q8,
            if q₁ • Quotient.out o₁ = q₂ • Quotient.out o₂ then (3 : ℂ) ^ (2 * m + 1) else 0 := by
        intro q₁
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        rw [sum_heisenberg m (fun v _ =>
          ω3Pow (omega m ((q₁ • Quotient.out o₁).1 - (q₂ • Quotient.out o₂).1) v))]
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum,
          sum_ω3Pow_omega]
        have hiff : ((q₁ • Quotient.out o₁).1 - (q₂ • Quotient.out o₂).1 = 0) ↔
            (q₁ • Quotient.out o₁ = q₂ • Quotient.out o₂) := by
          rw [sub_eq_zero, Subtype.ext_iff]
        by_cases h : q₁ • Quotient.out o₁ = q₂ • Quotient.out o₂
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, pow_succ']; norm_num
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero]
      simp_rw [hswap]
      by_cases ho : o₁ = o₂
      · subst ho
        simp only [↓reduceIte]
        have hdiag : ∀ q₁ q₂ : Q8,
            (q₁ • Quotient.out o₁ = q₂ • Quotient.out o₁) ↔ q₁ = q₂ := by
          intro q₁ q₂
          constructor
          · intro h
            have h1 : (q₂⁻¹ * q₁) • Quotient.out o₁ = Quotient.out o₁ := by
              rw [mul_smul, h, inv_smul_smul]
            rw [q8_smul_nonZeroV_eq_self_iff] at h1
            exact (inv_mul_eq_one.mp h1).symm
          · rintro rfl; rfl
        simp_rw [hdiag]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, card_Q8, nsmul_eq_mul]
        have hne : (8 : ℂ) * (3 : ℂ) ^ (2 * m + 1) ≠ 0 :=
          mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
        exact inv_mul_cancel₀ hne
      · simp only [ho, ↓reduceIte]
        have hnone : ∀ q₁ q₂ : Q8, q₁ • Quotient.out o₁ ≠ q₂ • Quotient.out o₂ := by
          intro q₁ q₂ h
          apply ho
          have hrel : (MulAction.orbitRel Q8 (NonZeroV m)).r (Quotient.out o₁) (Quotient.out o₂) := by
            rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
            refine ⟨q₁⁻¹ * q₂, ?_⟩
            rw [mul_smul, ← h, inv_smul_smul]
          rw [← Quotient.out_eq o₁, ← Quotient.out_eq o₂]
          exact Quotient.sound hrel
        simp [hnone]

/-- Sum of squares of degrees for `FactorT m` equals `|FactorT m| = 8 * 3^(2m+1)`. -/
theorem sum_sq_card_factorTBasis (m : ℕ) [Fintype (NonZeroVOrbit m)] :
    ∑ idx : FactorTIdx m, (Fintype.card (FactorTBasis m idx)) ^ 2 = Fintype.card (FactorT m) := by
  rw [Fintype.sum_sum_type, card_factorT]
  -- Left sum over `ZMod 3 × Fin 5`: `8 + 8 * 3^(2m) + 8 * 3^(2m)`.
  have hleft : ∑ p : ZMod 3 × Fin 5, (Fintype.card (FactorTBasis m (Sum.inl p))) ^ 2 =
      8 + 16 * 3 ^ (2 * m) := by
    rw [Fintype.sum_prod_type]
    have h3 : ∀ F : ZMod 3 → ℕ, ∑ k : ZMod 3, F k = F 0 + F 1 + F 2 := fun F =>
      Fin.sum_univ_three F
    rw [h3]
    have h0 : ∑ c : Fin 5, (Fintype.card (FactorTBasis m (Sum.inl (0, c)))) ^ 2 = 8 := by
      have hcard : ∀ c : Fin 5,
          Fintype.card (FactorTBasis m (Sum.inl (0, c))) = Fintype.card (Q8Basis c) := fun c =>
        Fintype.card_congr (Equiv.refl _)
      simp_rw [hcard, sum_sq_card_q8Basis, card_Q8]
    have h1 : ∑ c : Fin 5, (Fintype.card (FactorTBasis m (Sum.inl (1, c)))) ^ 2 = 8 * 3 ^ (2 * m) := by
      have hcard : ∀ c : Fin 5,
          (Fintype.card (FactorTBasis m (Sum.inl (1, c)))) ^ 2 =
            3 ^ (2 * m) * (Fintype.card (Q8Basis c)) ^ 2 := by
        intro c
        rw [Fintype.card_congr (Equiv.refl ((Fin m → ZMod 3) × Q8Basis c)), Fintype.card_prod,
          Fintype.card_fun, Fintype.card_fin, ZMod.card, mul_pow, ← pow_mul, mul_comm m 2]
      simp_rw [hcard, ← Finset.mul_sum, sum_sq_card_q8Basis, card_Q8]
      ring
    rw [h0, h1]
    ring
  -- Right sum over `NonZeroVOrbit m`: `64 * card (NonZeroVOrbit m) = 8 * (3^(2m) - 1)`.
  have hright : ∑ o : NonZeroVOrbit m, (Fintype.card (FactorTBasis m (Sum.inr o))) ^ 2 =
      64 * Fintype.card (NonZeroVOrbit m) := by
    have hcard : ∀ o : NonZeroVOrbit m, Fintype.card (FactorTBasis m (Sum.inr o)) = 8 := fun o => by
      rw [Fintype.card_congr (Equiv.refl Q8), card_Q8]
    simp_rw [hcard, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  have horb := eight_mul_card_nonZeroVOrbit m
  rw [hleft, hright]
  have hpow : 8 * 3 ^ (2 * m + 1) = 24 * 3 ^ (2 * m) := by
    rw [pow_succ]; ring
  omega

/-- Integer character value of the `p`-th irreducible of `B = C_3 × Q_8` on `(1, u)`. -/
def valHInt (p : ZMod 3 × Fin 5) (u : Q8) : ℤ := q8CharInt p.2 u

/-- Integer character value of the `p`-th active irreducible of `T_m = E_m ⋊ Q_8` (odd `m`)
on `SemidirectProduct.inr u` for `u ∈ {qz, qi, qj, qk}`. -/
def valGInt (p : ZMod 3 × Fin 5) (u : Q8) : ℤ :=
  if p.1 = 0 then q8CharInt p.2 u
  else (if u = qk then 1 else -1) * q8CharInt p.2 u

theorem trace_factorBMatHom_one (p : FactorBIdx) (u : Q8) :
    Matrix.trace (factorBMatHom p (1, u)) = (valHInt p u : ℂ) := by
  rw [trace_factorBMatHom]
  simp [valHInt]

theorem trace_weilMinus_inr_of_mem {m : ℕ} (hm : Odd m) {u : Q8}
    (hu : u = qz ∨ u = qi ∨ u = qj ∨ u = qk) :
    Matrix.trace (weilMinus m (SemidirectProduct.inr u)) =
      ((if u = qk then (1 : ℤ) else -1) : ℂ) := by
  rw [trace_weilMinus]
  rcases hu with rfl | rfl | rfl | rfl
  · rw [trace_weilPlus_qz m hm]
    have hne : qz ≠ qk := by decide
    simp [hne]
  · rw [trace_weilPlus_qi m hm]
    have hne : qi ≠ qk := by decide
    simp [hne]
  · rw [trace_weilPlus_qj m hm]
    have hne : qj ≠ qk := by decide
    simp [hne]
  · rw [trace_weilPlus_qk m]
    simp

theorem trace_weilPlus_inr_of_mem {m : ℕ} (hm : Odd m) {u : Q8}
    (hu : u = qz ∨ u = qi ∨ u = qj ∨ u = qk) :
    Matrix.trace (weilPlus m (SemidirectProduct.inr u)) =
      ((if u = qk then (1 : ℤ) else -1) : ℂ) := by
  rcases hu with rfl | rfl | rfl | rfl
  · rw [trace_weilPlus_qz m hm]
    have hne : qz ≠ qk := by decide
    simp [hne]
  · rw [trace_weilPlus_qi m hm]
    have hne : qi ≠ qk := by decide
    simp [hne]
  · rw [trace_weilPlus_qj m hm]
    have hne : qj ≠ qk := by decide
    simp [hne]
  · rw [trace_weilPlus_qk m]
    simp

theorem trace_factorTMatHom_inl_witness {m : ℕ} (hm : Odd m) (p : ZMod 3 × Fin 5) {u : Q8}
    (hu : u = qz ∨ u = qi ∨ u = qj ∨ u = qk) :
    Matrix.trace (factorTMatHom m (Sum.inl p) (SemidirectProduct.inr u)) = (valGInt p u : ℂ) := by
  rcases p with ⟨k, c⟩
  rcases zmod3_cases k with rfl | rfl | rfl
  · rw [trace_factorTMatHom_inl_zero]
    simp [valGInt]
  · rw [trace_factorTMatHom_inl_one]
    have h10 : (1 : ZMod 3) ≠ 0 := by decide
    change Matrix.trace (weilPlus m (SemidirectProduct.inr u)) * (q8CharInt c u : ℂ) = _
    rw [trace_weilPlus_inr_of_mem hm hu]
    simp only [valGInt, h10, ↓reduceIte, Int.cast_mul]
    split_ifs <;> simp
  · rw [trace_factorTMatHom_inl_two]
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    change Matrix.trace (weilMinus m (SemidirectProduct.inr u)) * (q8CharInt c u : ℂ) = _
    rw [trace_weilMinus_inr_of_mem hm hu]
    simp only [valGInt, h20, ↓reduceIte, Int.cast_mul]
    split_ifs <;> simp

theorem trace_factorTMatHom_inr_witness (m : ℕ) (o : NonZeroVOrbit m) {u : Q8} (hu : u ≠ 1) :
    Matrix.trace (factorTMatHom m (Sum.inr o) (SemidirectProduct.inr u)) = 0 := by
  rw [trace_factorTMatHom_inr, trace_indLinMatHom_inr_of_ne_one m _ hu]

end FactorTComplete

end MoretoPicky
