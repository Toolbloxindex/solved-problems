module

public import CrampeFrappatVinet.AlgebraCore
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Spectra: Concrete `osp(1|2)` Representations, Threefold Decomposition, and Centralizer `C_n`

This module constructs and analyzes the concrete bosonic irreducible representation `V_n`
of `osp(1|2)` of dimension `q = 2n + 1` and its threefold tensor centralizer
`C_n = End_{osp(1|2)}(V_n^{⊗ 3})`:

1. **Spectral arithmetic & Bratteli edge set:** exact eigenvalues `x_r`, `t_s`, intervals
   `L(s) = |s - n| ≤ r ≤ U(s) = min(s + n, 2n)`, spacing `|t_{s₁} - t_{s₂}| ≥ 4n + 2`,
   Bratteli edge uniqueness, and centralizer dimension identity
   `∑_{s=0}^{3n} (U(s) - L(s) + 1)^2 = (n + 1)^4 - n^4`.
2. **Concrete `osp(1|2)` matrix representations:** `Osp12MatRep`, universal Casimir `8Q`,
   irreducible representations `V_c^ε` via explicit `(2c+1) × (2c+1)` matrices `P, N, R, H2`,
   Schur's lemma, and the super-coproduct `tensorRep`.
3. **Twofold & threefold tensor-product decomposition:** highest-weight string lemma,
   twofold decomposition `V_a^{ε₁} ⊗ V_b^{ε₂} ≅ ⨁_{h=0}^{2 min(a,b)} V_{a+b-h}^{ε₁ ε₂ (-1)^h}`,
   threefold decomposition into `0 ≤ s ≤ 3n` with multiplicity `U(s) - L(s) + 1`, and the
   exact centralizer isomorphism
   `C_n ≃ₐ[ℂ] ∀ s : Fin (3n + 1), Matrix (Fin (U s - L s + 1)) (Fin (U s - L s + 1)) ℂ`.
4. **Tensor Bannai-Ito generators `X, Y, Z, ω` in `C_n`:** graded transpositions `τ₁₂, τ₂₃`,
   anticommutator relations `{X, Y} = X + Y + Z + ω` (and cyclic permutations), centrality
   of `ω`, and all three families of spectral polynomials (52)-(54).
-/

namespace CrampeFrappatVinet

open Matrix Polynomial
open scoped Kronecker

private theorem kronecker_mul_kronecker {l m n l' m' n' : Type*}
    [Fintype m] [Fintype m'] (A : Matrix l m ℂ) (B : Matrix m n ℂ)
    (A' : Matrix l' m' ℂ) (B' : Matrix m' n' ℂ) :
    (A ⊗ₖ A') * (B ⊗ₖ B') = (A * B) ⊗ₖ (A' * B') :=
  (Matrix.mul_kronecker_mul A B A' B').symm

private theorem neg_kronecker {l m n p : Type*} (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [neg_mul]

private theorem kronecker_neg {l m n p : Type*} (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_neg]

private theorem sub_kronecker {l m n p : Type*} (A₁ A₂ : Matrix l m ℂ) (B : Matrix n p ℂ) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [sub_mul]

private theorem kronecker_sub {l m n p : Type*} (A : Matrix l m ℂ) (B₁ B₂ : Matrix n p ℂ) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_sub]

/-! ## 1. Spectral Arithmetic, Bratteli Edges, and Dimension Sum -/

section SpectralArithmetic

/-- Dimension `q = 2n + 1` of the bosonic irreducible `V_n`. -/
def qVal (n : ℕ) : ℕ := 2 * n + 1

/-- Lower intermediate doubled-spin bound `L(s) = |s - n|`. -/
def LIdx (n s : ℕ) : ℕ := if s ≤ n then n - s else s - n

/-- Upper intermediate doubled-spin bound `U(s) = min(s + n, 2n)`. -/
def UIdx (n s : ℕ) : ℕ := min (s + n) (2 * n)

/-- Multiplicity space dimension `U(s) - L(s) + 1` for final doubled spin `s`. -/
def blockDim (n s : ℕ) : ℕ := UIdx n s - LIdx n s + 1

theorem LIdx_le_UIdx {n s : ℕ} (hs : s ≤ 3 * n) : LIdx n s ≤ UIdx n s := by
  unfold LIdx UIdx
  split_ifs <;> omega

theorem UIdx_le_two_mul (n s : ℕ) : UIdx n s ≤ 2 * n := Nat.min_le_right _ _

theorem blockDim_pos (n s : ℕ) : 0 < blockDim n s := Nat.succ_pos _

/-- Integer intermediate Casimir eigenvalue `x_r = (1 - (-1)^r (2r + 1)) / 2`. -/
def xInt (r : ℕ) : ℤ := if Even r then -(r : ℤ) else (r : ℤ) + 1

/-- Complex intermediate Casimir eigenvalue `x_r`. -/
def xVal (r : ℕ) : ℂ := (xInt r : ℂ)

theorem xVal_formula (r : ℕ) :
    xVal r = (1 - (-1 : ℂ) ^ r * (2 * (r : ℂ) + 1)) / 2 := by
  unfold xVal xInt
  split_ifs with h
  · rw [Even.neg_one_pow h]
    push_cast
    ring
  · rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp h)]
    push_cast
    ring

theorem xInt_injective : Function.Injective xInt := by
  intro r₁ r₂ h
  unfold xInt at h
  split_ifs at h with h1 h2 h2 <;> omega

theorem xVal_injective : Function.Injective xVal :=
  Int.cast_injective.comp xInt_injective

theorem xInt_bounds {n r : ℕ} (hr : r ≤ 2 * n) :
    -(2 * (n : ℤ)) ≤ xInt r ∧ xInt r ≤ 2 * (n : ℤ) := by
  unfold xInt
  split_ifs with h
  · omega
  · have hodd : Odd r := Nat.not_even_iff_odd.mp h
    rcases hodd with ⟨k, rfl⟩
    omega

theorem xInt_even_multiple (r : ℕ) : ∃ k : ℤ, xInt r = 2 * k := by
  unfold xInt
  split_ifs with h
  · rcases h with ⟨k, rfl⟩
    exact ⟨-(k : ℤ), by omega⟩
  · rcases Nat.not_even_iff_odd.mp h with ⟨k, rfl⟩
    exact ⟨(k : ℤ) + 1, by omega⟩

/-- The image of `r ∈ {0, ..., 2n}` under `xVal` equals `{2k | -n ≤ k ≤ n}`. -/
theorem image_xVal_range (n : ℕ) :
    (Finset.range (2 * n + 1)).image xVal =
      (Finset.Icc (-(n : ℤ)) (n : ℤ)).image (fun k : ℤ => ((2 * k : ℤ) : ℂ)) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨k, hk⟩ := xInt_even_multiple r
    have ⟨hlo, hhi⟩ := xInt_bounds (n := n) (Nat.lt_succ_iff.mp hr)
    refine ⟨k, ⟨by omega, by omega⟩, ?_⟩
    simp only [xVal, hk]
  · rintro ⟨k, ⟨hlo, hhi⟩, rfl⟩
    by_cases hk : k ≤ 0
    · refine ⟨(-2 * k).toNat, by omega, ?_⟩
      have hev : Even (-2 * k).toNat := ⟨(-k).toNat, by omega⟩
      unfold xVal xInt
      rw [ite_eq_left hev]
      congr 1
      omega
    · refine ⟨(2 * k - 1).toNat, by omega, ?_⟩
      have hodd : ¬ Even (2 * k - 1).toNat := by
        rw [Nat.not_even_iff_odd]
        exact ⟨(k - 1).toNat, by omega⟩
      unfold xVal xInt
      rw [ite_eq_right hodd]
      congr 1
      omega

/-- The shifted spectral polynomial (52) for `X, Y, Z`: `∏_{k=-n}^{n} (T - 2k)`. -/
noncomputable def specPolyX (n : ℕ) : ℂ[X] :=
  ∏ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (X - C ((2 * k : ℤ) : ℂ))

theorem specPolyX_eq_prod_xVal (n : ℕ) :
    specPolyX n = ∏ r ∈ Finset.range (2 * n + 1), (X - C (xVal r)) := by
  have h1 : (Finset.Icc (-(n : ℤ)) (n : ℤ)).prod (fun k => X - C ((2 * k : ℤ) : ℂ)) =
      ((Finset.Icc (-(n : ℤ)) (n : ℤ)).image (fun k : ℤ => ((2 * k : ℤ) : ℂ))).prod
        (fun z => X - C z) := by
    rw [Finset.prod_image]
    intro a _ b _ hab
    have hab' : (2 * a : ℤ) = 2 * b := Int.cast_injective hab
    omega
  have h2 : (Finset.range (2 * n + 1)).prod (fun r => X - C (xVal r)) =
      ((Finset.range (2 * n + 1)).image xVal).prod (fun z => X - C z) := by
    rw [Finset.prod_image]
    intro a _ b _ hab
    exact xVal_injective hab
  rw [specPolyX, h1, h2, image_xVal_range]

/-- Signed odd multiplier `m_s` in `t_s = q * m_s`. -/
def tMult (n s : ℕ) : ℤ :=
  if Even (3 * n - s) then (n : ℤ) + (s : ℤ) + 1 else (n : ℤ) - (s : ℤ)

/-- Integer final Casimir parameter `t_s = (q/2)(q + (-1)^{3n-s}(2s+1))`. -/
def tInt (n s : ℕ) : ℤ := ((2 * n + 1 : ℕ) : ℤ) * tMult n s

/-- Complex final Casimir parameter `t_s`. -/
def tVal (n s : ℕ) : ℂ := (tInt n s : ℂ)

theorem tVal_formula (n s : ℕ) :
    tVal n s =
      ((2 * (n : ℂ) + 1) / 2) *
        ((2 * (n : ℂ) + 1) + (-1 : ℂ) ^ (3 * n - s) * (2 * (s : ℂ) + 1)) := by
  unfold tVal tInt tMult
  split_ifs with h
  · rw [Even.neg_one_pow h]
    push_cast
    ring
  · rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp h)]
    push_cast
    ring

theorem tMult_odd {n s : ℕ} (hs : s ≤ 3 * n) : Odd (tMult n s) := by
  unfold tMult
  split_ifs with h
  · rcases h with ⟨k, hk⟩
    refine ⟨(2 * n - k : ℤ), ?_⟩
    omega
  · rcases Nat.not_even_iff_odd.mp h with ⟨k, hk⟩
    refine ⟨(k - n : ℤ), ?_⟩
    omega

/-- Distinct values of `tMult n s` (`0 ≤ s ≤ 3n`) differ by at least `2`. -/
theorem tMult_spacing {n s₁ s₂ : ℕ} (h1 : s₁ ≤ 3 * n) (h2 : s₂ ≤ 3 * n) (hne : s₁ ≠ s₂) :
    2 ≤ |tMult n s₁ - tMult n s₂| := by
  have ho1 := tMult_odd h1
  have ho2 := tMult_odd h2
  have hev : Even (tMult n s₁ - tMult n s₂) := by
    rcases ho1 with ⟨a, ha⟩
    rcases ho2 with ⟨b, hb⟩
    exact ⟨a - b, by omega⟩
  have hne_m : tMult n s₁ ≠ tMult n s₂ := by
    unfold tMult
    split_ifs <;> omega
  rcases hev with ⟨d, hd⟩
  have hd0 : d ≠ 0 := by omega
  rcases lt_or_gt_of_ne hd0 with hlt | hgt
  · rw [abs_of_neg (by omega)]; omega
  · rw [abs_of_pos (by omega)]; omega

/-- Distinct values of `tInt n s` (`0 ≤ s ≤ 3n`) are spaced by at least `4n + 2 = 2q`. -/
theorem tInt_spacing {n s₁ s₂ : ℕ} (h1 : s₁ ≤ 3 * n) (h2 : s₂ ≤ 3 * n) (hne : s₁ ≠ s₂) :
    4 * (n : ℤ) + 2 ≤ |tInt n s₁ - tInt n s₂| := by
  have hm := tMult_spacing h1 h2 hne
  have hfac : tInt n s₁ - tInt n s₂ = ((2 * n + 1 : ℕ) : ℤ) * (tMult n s₁ - tMult n s₂) := by
    unfold tInt; ring
  rw [hfac, abs_mul]
  have hq : |((2 * n + 1 : ℕ) : ℤ)| = 2 * (n : ℤ) + 1 := by
    rw [abs_of_nonneg (by positivity)]
    push_cast; ring
  rw [hq]
  nlinarith

theorem tVal_injOn (n : ℕ) : Set.InjOn (tVal n) (Finset.range (3 * n + 1) : Set ℕ) := by
  intro s₁ hs₁ s₂ hs₂ h
  by_contra hne
  have h1 : s₁ ≤ 3 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
  have h2 : s₂ ≤ 3 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₂)
  have hsp := tInt_spacing h1 h2 hne
  have hint : tInt n s₁ = tInt n s₂ := Int.cast_injective h
  rw [hint, sub_self, abs_zero] at hsp
  omega

theorem tVal_sub_one_injOn (n : ℕ) :
    Set.InjOn (fun s => tVal n s - 1) (Finset.range (3 * n + 1) : Set ℕ) := by
  intro s₁ hs₁ s₂ hs₂ h
  exact tVal_injOn n hs₁ hs₂ (sub_left_injective h)

/-- Central spectral polynomial (53) for `ω`: `∏_{s=0}^{3n} (T + 1 - t_s)`. -/
noncomputable def specPolyW (n : ℕ) : ℂ[X] :=
  ∏ s ∈ Finset.range (3 * n + 1), (X - C (tVal n s - 1))

theorem specPolyW_eq_add_one (n : ℕ) :
    specPolyW n = ∏ s ∈ Finset.range (3 * n + 1), (X + 1 - C (tVal n s)) := by
  unfold specPolyW
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [map_sub, map_one]
  ring

/-- The Bratteli edge set `M_n = { x_r - (t_s - 1) | 0 ≤ s ≤ 3n, L(s) ≤ r ≤ U(s) }`. -/
noncomputable def bratteliSet (n : ℕ) : Finset ℂ :=
  (Finset.range (3 * n + 1)).biUnion fun s =>
    (Finset.Icc (LIdx n s) (UIdx n s)).image fun r => xVal r - (tVal n s - 1)

/-- Bratteli-edge polynomial (54) for `X - ω, Y - ω, Z - ω`. -/
noncomputable def bratteliPoly (n : ℕ) : ℂ[X] :=
  ∏ μ ∈ bratteliSet n, (X - C μ)

/-- Spacing isolation: no cross-block collisions occur in `x_r - (t_s - 1)`. -/
theorem bratteli_edge_unique {n s₁ s₂ r₁ r₂ : ℕ}
    (hs1 : s₁ ≤ 3 * n) (hs2 : s₂ ≤ 3 * n) (hr1 : r₁ ≤ 2 * n) (hr2 : r₂ ≤ 2 * n)
    (heq : xVal r₁ - (tVal n s₁ - 1) = xVal r₂ - (tVal n s₂ - 1)) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  have hint : xInt r₁ - (tInt n s₁ - 1) = xInt r₂ - (tInt n s₂ - 1) := by
    apply Int.cast_injective (α := ℂ)
    push_cast
    exact heq
  have hdiff : xInt r₁ - xInt r₂ = tInt n s₁ - tInt n s₂ := by omega
  have ⟨hl1, hu1⟩ := xInt_bounds hr1
  have ⟨hl2, hu2⟩ := xInt_bounds hr2
  have hs : s₁ = s₂ := by
    by_contra hne
    have hsp := tInt_spacing hs1 hs2 hne
    rw [← hdiff] at hsp
    have hbd : |xInt r₁ - xInt r₂| ≤ 4 * (n : ℤ) := by
      rw [abs_le]
      omega
    omega
  subst hs
  have hr : r₁ = r₂ := xInt_injective (by omega)
  exact ⟨rfl, hr⟩

/-- Inside block `s`, the difference `x_r - (t_s - 1)` lies in `bratteliSet n` iff
`L(s) ≤ r ≤ U(s)`. -/
theorem mem_bratteliSet_iff_of_block {n s r : ℕ} (hs : s ≤ 3 * n) (hr : r ≤ 2 * n) :
    xVal r - (tVal n s - 1) ∈ bratteliSet n ↔ LIdx n s ≤ r ∧ r ≤ UIdx n s := by
  unfold bratteliSet
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨s', hs', r', ⟨hL', hU'⟩, hEq⟩
    have hr' : r' ≤ 2 * n := le_trans hU' (UIdx_le_two_mul n s')
    obtain ⟨hsEq, hrEq⟩ := bratteli_edge_unique (Nat.lt_succ_iff.mp hs') hs hr' hr hEq
    subst hsEq; subst hrEq
    exact ⟨hL', hU'⟩
  · rintro ⟨hL, hU⟩
    exact ⟨s, Nat.lt_succ_iff.mpr hs, r, ⟨hL, hU⟩, rfl⟩

/-- Exact centralizer dimension identity: `∑_{s=0}^{3n} (U(s) - L(s) + 1)^2 = (n + 1)^4 - n^4`. -/
theorem sum_blockDim_sq (n : ℕ) :
    ∑ s : Fin (3 * n + 1), blockDim n s.val * blockDim n s.val = (n + 1) ^ 4 - n ^ 4 := by
  rw [Fin.sum_univ_eq_sum_range (fun s => blockDim n s * blockDim n s)]
  have hsplit : ∑ s ∈ Finset.range (3 * n + 1), blockDim n s * blockDim n s =
      (∑ s ∈ Finset.range (n + 1), (2 * s + 1) * (2 * s + 1)) +
      (∑ j ∈ Finset.range (2 * n), (2 * n - j) * (2 * n - j)) := by
    rw [show 3 * n + 1 = (n + 1) + 2 * n by omega, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hdim : blockDim n s = 2 * s + 1 := by
        unfold blockDim UIdx LIdx
        rw [ite_eq_left hsn]
        omega
      rw [hdim]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j < 2 * n := Finset.mem_range.mp hj
      have hdim : blockDim n (n + 1 + j) = 2 * n - j := by
        unfold blockDim UIdx LIdx
        rw [ite_eq_right (by omega)]
        omega
      rw [hdim]
  have hrev : ∑ j ∈ Finset.range (2 * n), (2 * n - j) * (2 * n - j) =
      ∑ a ∈ Finset.range (2 * n), (a + 1) * (a + 1) := by
    have h := Finset.sum_range_reflect (fun a => (a + 1) * (a + 1)) (2 * n)
    rw [← h]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < 2 * n := Finset.mem_range.mp hj
    have heq : 2 * n - 1 - j + 1 = 2 * n - j := by omega
    rw [heq]
  rw [hsplit, hrev]
  clear hsplit hrev
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : ∑ s ∈ Finset.range (k + 1 + 1), (2 * s + 1) * (2 * s + 1) =
        (∑ s ∈ Finset.range (k + 1), (2 * s + 1) * (2 * s + 1)) +
        (2 * (k + 1) + 1) * (2 * (k + 1) + 1) := Finset.sum_range_succ _ _
    have h2 : ∑ a ∈ Finset.range (2 * (k + 1)), (a + 1) * (a + 1) =
        (∑ a ∈ Finset.range (2 * k), (a + 1) * (a + 1)) +
        (2 * k + 1) * (2 * k + 1) + (2 * k + 2) * (2 * k + 2) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [h1, h2]
    have hle1 : k ^ 4 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ k) 4
    have hle2 : (k + 1) ^ 4 ≤ (k + 2) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ (k + 1)) 4
    zify [hle1, hle2] at ih ⊢
    linarith

end SpectralArithmetic

/-! ## 2. Concrete `osp(1|2)` Matrix Representations and Schur's Lemma -/

section Osp12MatrixReps

/-- A finite-dimensional matrix representation of `osp(1|2)` over `ℂ` indexed by `ι`. -/
structure Osp12MatRep (ι : Type*) [Fintype ι] [DecidableEq ι] where
  P : Matrix ι ι ℂ
  N : Matrix ι ι ℂ
  R : Matrix ι ι ℂ
  H2 : Matrix ι ι ℂ
  PN_add_NP : P * N + N * P = H2
  H2_comm_P : H2 * P - P * H2 = P
  H2_comm_N : H2 * N - N * H2 = -N
  PR_add_RP : P * R + R * P = 0
  NR_add_RN : N * R + R * N = 0
  R_sq : R * R = 1

namespace Osp12MatRep

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Osp12MatRep ι)

theorem PR_eq : ρ.P * ρ.R = -(ρ.R * ρ.P) := eq_neg_of_add_eq_zero_left ρ.PR_add_RP
theorem RP_eq : ρ.R * ρ.P = -(ρ.P * ρ.R) := eq_neg_of_add_eq_zero_right ρ.PR_add_RP
theorem NR_eq : ρ.N * ρ.R = -(ρ.R * ρ.N) := eq_neg_of_add_eq_zero_left ρ.NR_add_RN
theorem RN_eq : ρ.R * ρ.N = -(ρ.N * ρ.R) := eq_neg_of_add_eq_zero_right ρ.NR_add_RN

theorem H2_comm_R : ρ.H2 * ρ.R = ρ.R * ρ.H2 := by
  have h1 : (ρ.P * ρ.N) * ρ.R = ρ.R * (ρ.P * ρ.N) := by
    calc
      (ρ.P * ρ.N) * ρ.R = ρ.P * (ρ.N * ρ.R) := by rw [Matrix.mul_assoc]
      _ = -(ρ.P * (ρ.R * ρ.N)) := by rw [ρ.NR_eq, Matrix.mul_neg]
      _ = -((ρ.P * ρ.R) * ρ.N) := by rw [Matrix.mul_assoc]
      _ = ρ.R * (ρ.P * ρ.N) := by rw [ρ.PR_eq, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have h2 : (ρ.N * ρ.P) * ρ.R = ρ.R * (ρ.N * ρ.P) := by
    calc
      (ρ.N * ρ.P) * ρ.R = ρ.N * (ρ.P * ρ.R) := by rw [Matrix.mul_assoc]
      _ = -(ρ.N * (ρ.R * ρ.P)) := by rw [ρ.PR_eq, Matrix.mul_neg]
      _ = -((ρ.N * ρ.R) * ρ.P) := by rw [Matrix.mul_assoc]
      _ = ρ.R * (ρ.N * ρ.P) := by rw [ρ.NR_eq, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  rw [← ρ.PN_add_NP, add_mul, mul_add, h1, h2]

/-- The scaled Casimir operator `8Q = (2[P, N] + 1) R`. -/
def casimir8 : Matrix ι ι ℂ :=
  ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) * ρ.R

theorem casimir8_comm_P : ρ.casimir8 * ρ.P = ρ.P * ρ.casimir8 := by
  unfold casimir8
  have hanticomm : ρ.P * ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) +
      ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) * ρ.P = 0 := by
    have hP2 : ρ.P * (ρ.P * ρ.N) - ρ.N * ρ.P * ρ.P = -ρ.P := by
      have h1 : ρ.P * ρ.H2 - ρ.H2 * ρ.P = -ρ.P := by
        have := congrArg Neg.neg ρ.H2_comm_P
        simpa [neg_sub] using this
      rw [← ρ.PN_add_NP, mul_add, add_mul] at h1
      have h2 : ρ.P * (ρ.P * ρ.N) - ρ.N * (ρ.P * ρ.P) =
          ρ.P * (ρ.P * ρ.N) + ρ.P * (ρ.N * ρ.P) - (ρ.P * (ρ.N * ρ.P) + ρ.N * (ρ.P * ρ.P)) := by
        abel
      simp only [Matrix.mul_assoc] at h1 ⊢
      rw [h2, h1]
    calc
      ρ.P * ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) +
          ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) * ρ.P
          = (2 : ℂ) • (ρ.P * (ρ.P * ρ.N) - ρ.P * (ρ.N * ρ.P) +
              (ρ.P * ρ.N * ρ.P - ρ.N * ρ.P * ρ.P)) + (ρ.P + ρ.P) := by
            rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
              mul_one, one_mul, smul_add, smul_sub, smul_sub]
            abel
      _ = (2 : ℂ) • (ρ.P * (ρ.P * ρ.N) - ρ.N * ρ.P * ρ.P) + (ρ.P + ρ.P) := by
            congr 2
            simp only [Matrix.mul_assoc]
            abel
      _ = (2 : ℂ) • (-ρ.P) + (ρ.P + ρ.P) := by rw [hP2]
      _ = 0 := by
            rw [smul_neg, show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
            abel
  have hneg : ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) * ρ.P =
      -(ρ.P * ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1)) :=
    eq_neg_of_add_eq_zero_right hanticomm
  calc
    ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) * ρ.R * ρ.P
        = ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) * (ρ.R * ρ.P) := by rw [Matrix.mul_assoc]
    _ = -(((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) * ρ.P * ρ.R) := by
          rw [ρ.RP_eq, Matrix.mul_neg, Matrix.mul_assoc]
    _ = ρ.P * (((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) * ρ.R) := by
          rw [hneg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

theorem casimir8_comm_N : ρ.casimir8 * ρ.N = ρ.N * ρ.casimir8 := by
  unfold casimir8
  have hanticomm : ρ.N * ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) +
      ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) * ρ.N = 0 := by
    have hN2 : ρ.P * ρ.N * ρ.N - ρ.N * (ρ.N * ρ.P) = -ρ.N := by
      have h1 : ρ.H2 * ρ.N - ρ.N * ρ.H2 = -ρ.N := ρ.H2_comm_N
      rw [← ρ.PN_add_NP, mul_add, add_mul] at h1
      have h2 : ρ.P * (ρ.N * ρ.N) - ρ.N * (ρ.N * ρ.P) =
          ρ.P * (ρ.N * ρ.N) + ρ.N * (ρ.P * ρ.N) - (ρ.N * (ρ.P * ρ.N) + ρ.N * (ρ.N * ρ.P)) := by
        abel
      simp only [Matrix.mul_assoc] at h1 ⊢
      rw [h2, h1]
    calc
      ρ.N * ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) +
          ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) * ρ.N
          = (2 : ℂ) • (ρ.N * (ρ.P * ρ.N) - ρ.N * (ρ.N * ρ.P) +
              (ρ.P * ρ.N * ρ.N - ρ.N * ρ.P * ρ.N)) + (ρ.N + ρ.N) := by
            rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
              mul_one, one_mul, smul_add, smul_sub, smul_sub]
            abel
      _ = (2 : ℂ) • (ρ.P * ρ.N * ρ.N - ρ.N * (ρ.N * ρ.P)) + (ρ.N + ρ.N) := by
            congr 2
            simp only [Matrix.mul_assoc]
            abel
      _ = (2 : ℂ) • (-ρ.N) + (ρ.N + ρ.N) := by rw [hN2]
      _ = 0 := by
            rw [smul_neg, show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
            abel
  have hneg : ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) * ρ.N =
      -(ρ.N * ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1)) :=
    eq_neg_of_add_eq_zero_right hanticomm
  calc
    ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) * ρ.R * ρ.N
        = ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) * (ρ.R * ρ.N) := by rw [Matrix.mul_assoc]
    _ = -(((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) * ρ.N * ρ.R) := by
          rw [ρ.RN_eq, Matrix.mul_neg, Matrix.mul_assoc]
    _ = ρ.N * (((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) * ρ.R) := by
          rw [hneg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

theorem casimir8_comm_R : ρ.casimir8 * ρ.R = ρ.R * ρ.casimir8 := by
  unfold casimir8
  have h1 : (ρ.P * ρ.N) * ρ.R = ρ.R * (ρ.P * ρ.N) := by
    calc
      (ρ.P * ρ.N) * ρ.R = ρ.P * (ρ.N * ρ.R) := by rw [Matrix.mul_assoc]
      _ = -(ρ.P * (ρ.R * ρ.N)) := by rw [ρ.NR_eq, Matrix.mul_neg]
      _ = -((ρ.P * ρ.R) * ρ.N) := by rw [Matrix.mul_assoc]
      _ = ρ.R * (ρ.P * ρ.N) := by rw [ρ.PR_eq, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have h2 : (ρ.N * ρ.P) * ρ.R = ρ.R * (ρ.N * ρ.P) := by
    calc
      (ρ.N * ρ.P) * ρ.R = ρ.N * (ρ.P * ρ.R) := by rw [Matrix.mul_assoc]
      _ = -(ρ.N * (ρ.R * ρ.P)) := by rw [ρ.PR_eq, Matrix.mul_neg]
      _ = -((ρ.N * ρ.R) * ρ.P) := by rw [Matrix.mul_assoc]
      _ = ρ.R * (ρ.N * ρ.P) := by rw [ρ.NR_eq, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have hcomm : ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) * ρ.R =
      ρ.R * ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) := by
    rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
      h1, h2]
  conv_lhs => rw [hcomm]
  rw [Matrix.mul_assoc]

theorem casimir8_comm_H2 : ρ.casimir8 * ρ.H2 = ρ.H2 * ρ.casimir8 := by
  have h1 : ρ.casimir8 * (ρ.P * ρ.N) = (ρ.P * ρ.N) * ρ.casimir8 := by
    rw [← Matrix.mul_assoc, ρ.casimir8_comm_P, Matrix.mul_assoc, ρ.casimir8_comm_N,
      ← Matrix.mul_assoc]
  have h2 : ρ.casimir8 * (ρ.N * ρ.P) = (ρ.N * ρ.P) * ρ.casimir8 := by
    rw [← Matrix.mul_assoc, ρ.casimir8_comm_N, Matrix.mul_assoc, ρ.casimir8_comm_P,
      ← Matrix.mul_assoc]
  rw [← ρ.PN_add_NP, mul_add, add_mul, h1, h2]

/-- Super-coproduct tensor product of two matrix `osp(1|2)` representations. -/
def tensor {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (ρ₁ : Osp12MatRep ι₁) (ρ₂ : Osp12MatRep ι₂) : Osp12MatRep (ι₁ × ι₂) where
  P := ρ₁.P ⊗ₖ ρ₂.R + 1 ⊗ₖ ρ₂.P
  N := ρ₁.N ⊗ₖ ρ₂.R + 1 ⊗ₖ ρ₂.N
  R := ρ₁.R ⊗ₖ ρ₂.R
  H2 := ρ₁.H2 ⊗ₖ 1 + 1 ⊗ₖ ρ₂.H2
  PN_add_NP := by
    have h1 : (ρ₁.P ⊗ₖ ρ₂.R + 1 ⊗ₖ ρ₂.P) * (ρ₁.N ⊗ₖ ρ₂.R + 1 ⊗ₖ ρ₂.N) =
        (ρ₁.P * ρ₁.N) ⊗ₖ 1 + ρ₁.P ⊗ₖ (ρ₂.R * ρ₂.N) + ρ₁.N ⊗ₖ (ρ₂.P * ρ₂.R) +
        1 ⊗ₖ (ρ₂.P * ρ₂.N) := by
      rw [add_mul, mul_add, mul_add, kronecker_mul_kronecker, kronecker_mul_kronecker,
        kronecker_mul_kronecker, kronecker_mul_kronecker, ρ₂.R_sq, mul_one, one_mul,
        one_mul]
      abel
    have h2 : (ρ₁.N ⊗ₖ ρ₂.R + 1 ⊗ₖ ρ₂.N) * (ρ₁.P ⊗ₖ ρ₂.R + 1 ⊗ₖ ρ₂.P) =
        (ρ₁.N * ρ₁.P) ⊗ₖ 1 + ρ₁.N ⊗ₖ (ρ₂.R * ρ₂.P) + ρ₁.P ⊗ₖ (ρ₂.N * ρ₂.R) +
        1 ⊗ₖ (ρ₂.N * ρ₂.P) := by
      rw [add_mul, mul_add, mul_add, kronecker_mul_kronecker, kronecker_mul_kronecker,
        kronecker_mul_kronecker, kronecker_mul_kronecker, ρ₂.R_sq, mul_one, one_mul,
        one_mul]
      abel
    rw [h1, h2]
    have hc1 : ρ₁.P ⊗ₖ (ρ₂.R * ρ₂.N) + ρ₁.P ⊗ₖ (ρ₂.N * ρ₂.R) = 0 := by
      rw [← Matrix.kronecker_add, add_comm, ρ₂.NR_add_RN, Matrix.kronecker_zero]
    have hc2 : ρ₁.N ⊗ₖ (ρ₂.P * ρ₂.R) + ρ₁.N ⊗ₖ (ρ₂.R * ρ₂.P) = 0 := by
      rw [← Matrix.kronecker_add, ρ₂.PR_add_RP, Matrix.kronecker_zero]
    calc
      (ρ₁.P * ρ₁.N) ⊗ₖ 1 + ρ₁.P ⊗ₖ (ρ₂.R * ρ₂.N) + ρ₁.N ⊗ₖ (ρ₂.P * ρ₂.R) + 1 ⊗ₖ (ρ₂.P * ρ₂.N) +
          ((ρ₁.N * ρ₁.P) ⊗ₖ 1 + ρ₁.N ⊗ₖ (ρ₂.R * ρ₂.P) + ρ₁.P ⊗ₖ (ρ₂.N * ρ₂.R) +
            1 ⊗ₖ (ρ₂.N * ρ₂.P))
          = ((ρ₁.P * ρ₁.N) ⊗ₖ 1 + (ρ₁.N * ρ₁.P) ⊗ₖ 1) +
            (1 ⊗ₖ (ρ₂.P * ρ₂.N) + 1 ⊗ₖ (ρ₂.N * ρ₂.P)) +
            (ρ₁.P ⊗ₖ (ρ₂.R * ρ₂.N) + ρ₁.P ⊗ₖ (ρ₂.N * ρ₂.R)) +
            (ρ₁.N ⊗ₖ (ρ₂.P * ρ₂.R) + ρ₁.N ⊗ₖ (ρ₂.R * ρ₂.P)) := by abel
      _ = (ρ₁.P * ρ₁.N + ρ₁.N * ρ₁.P) ⊗ₖ 1 + 1 ⊗ₖ (ρ₂.P * ρ₂.N + ρ₂.N * ρ₂.P) := by
            rw [hc1, hc2, add_zero, add_zero, Matrix.add_kronecker, Matrix.kronecker_add]
      _ = ρ₁.H2 ⊗ₖ 1 + 1 ⊗ₖ ρ₂.H2 := by rw [ρ₁.PN_add_NP, ρ₂.PN_add_NP]
  H2_comm_P := by
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add]
    simp only [kronecker_mul_kronecker, one_mul, mul_one]
    rw [ρ₂.H2_comm_R]
    calc
      (ρ₁.H2 * ρ₁.P) ⊗ₖ ρ₂.R + ρ₁.H2 ⊗ₖ ρ₂.P + (ρ₁.P ⊗ₖ (ρ₂.R * ρ₂.H2) + 1 ⊗ₖ (ρ₂.H2 * ρ₂.P)) -
          ((ρ₁.P * ρ₁.H2) ⊗ₖ ρ₂.R + ρ₁.P ⊗ₖ (ρ₂.R * ρ₂.H2) + (ρ₁.H2 ⊗ₖ ρ₂.P + 1 ⊗ₖ (ρ₂.P * ρ₂.H2)))
          = ((ρ₁.H2 * ρ₁.P) ⊗ₖ ρ₂.R - (ρ₁.P * ρ₁.H2) ⊗ₖ ρ₂.R) +
            (1 ⊗ₖ (ρ₂.H2 * ρ₂.P) - 1 ⊗ₖ (ρ₂.P * ρ₂.H2)) := by abel
      _ = (ρ₁.H2 * ρ₁.P - ρ₁.P * ρ₁.H2) ⊗ₖ ρ₂.R + 1 ⊗ₖ (ρ₂.H2 * ρ₂.P - ρ₂.P * ρ₂.H2) := by
            rw [sub_kronecker, kronecker_sub]
      _ = ρ₁.P ⊗ₖ ρ₂.R + 1 ⊗ₖ ρ₂.P := by rw [ρ₁.H2_comm_P, ρ₂.H2_comm_P]
  H2_comm_N := by
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add]
    simp only [kronecker_mul_kronecker, one_mul, mul_one]
    rw [ρ₂.H2_comm_R]
    calc
      (ρ₁.H2 * ρ₁.N) ⊗ₖ ρ₂.R + ρ₁.H2 ⊗ₖ ρ₂.N + (ρ₁.N ⊗ₖ (ρ₂.R * ρ₂.H2) + 1 ⊗ₖ (ρ₂.H2 * ρ₂.N)) -
          ((ρ₁.N * ρ₁.H2) ⊗ₖ ρ₂.R + ρ₁.N ⊗ₖ (ρ₂.R * ρ₂.H2) + (ρ₁.H2 ⊗ₖ ρ₂.N + 1 ⊗ₖ (ρ₂.N * ρ₂.H2)))
          = ((ρ₁.H2 * ρ₁.N) ⊗ₖ ρ₂.R - (ρ₁.N * ρ₁.H2) ⊗ₖ ρ₂.R) +
            (1 ⊗ₖ (ρ₂.H2 * ρ₂.N) - 1 ⊗ₖ (ρ₂.N * ρ₂.H2)) := by abel
      _ = (ρ₁.H2 * ρ₁.N - ρ₁.N * ρ₁.H2) ⊗ₖ ρ₂.R + 1 ⊗ₖ (ρ₂.H2 * ρ₂.N - ρ₂.N * ρ₂.H2) := by
            rw [sub_kronecker, kronecker_sub]
      _ = -(ρ₁.N ⊗ₖ ρ₂.R + 1 ⊗ₖ ρ₂.N) := by
            rw [ρ₁.H2_comm_N, ρ₂.H2_comm_N, neg_kronecker, kronecker_neg, neg_add]
  PR_add_RP := by
    rw [add_mul, mul_add]
    simp only [kronecker_mul_kronecker, one_mul, mul_one, ρ₂.R_sq]
    calc
      (ρ₁.P * ρ₁.R) ⊗ₖ 1 + ρ₁.R ⊗ₖ (ρ₂.P * ρ₂.R) + ((ρ₁.R * ρ₁.P) ⊗ₖ 1 + ρ₁.R ⊗ₖ (ρ₂.R * ρ₂.P))
          = ((ρ₁.P * ρ₁.R) ⊗ₖ 1 + (ρ₁.R * ρ₁.P) ⊗ₖ 1) +
            (ρ₁.R ⊗ₖ (ρ₂.P * ρ₂.R) + ρ₁.R ⊗ₖ (ρ₂.R * ρ₂.P)) := by abel
      _ = (ρ₁.P * ρ₁.R + ρ₁.R * ρ₁.P) ⊗ₖ 1 + ρ₁.R ⊗ₖ (ρ₂.P * ρ₂.R + ρ₂.R * ρ₂.P) := by
            rw [Matrix.add_kronecker, Matrix.kronecker_add]
      _ = 0 := by rw [ρ₁.PR_add_RP, ρ₂.PR_add_RP, Matrix.zero_kronecker, Matrix.kronecker_zero,
            add_zero]
  NR_add_RN := by
    rw [add_mul, mul_add]
    simp only [kronecker_mul_kronecker, one_mul, mul_one, ρ₂.R_sq]
    calc
      (ρ₁.N * ρ₁.R) ⊗ₖ 1 + ρ₁.R ⊗ₖ (ρ₂.N * ρ₂.R) + ((ρ₁.R * ρ₁.N) ⊗ₖ 1 + ρ₁.R ⊗ₖ (ρ₂.R * ρ₂.N))
          = ((ρ₁.N * ρ₁.R) ⊗ₖ 1 + (ρ₁.R * ρ₁.N) ⊗ₖ 1) +
            (ρ₁.R ⊗ₖ (ρ₂.N * ρ₂.R) + ρ₁.R ⊗ₖ (ρ₂.R * ρ₂.N)) := by abel
      _ = (ρ₁.N * ρ₁.R + ρ₁.R * ρ₁.N) ⊗ₖ 1 + ρ₁.R ⊗ₖ (ρ₂.N * ρ₂.R + ρ₂.R * ρ₂.N) := by
            rw [Matrix.add_kronecker, Matrix.kronecker_add]
      _ = 0 := by rw [ρ₁.NR_add_RN, ρ₂.NR_add_RN, Matrix.zero_kronecker, Matrix.kronecker_zero,
            add_zero]
  R_sq := by
    rw [kronecker_mul_kronecker, ρ₁.R_sq, ρ₂.R_sq, Matrix.one_kronecker_one]

end Osp12MatRep

/-- Explicit raising coefficients `p_{2a} = -a`, `p_{2a+1} = c - a` for highest weight `c`. -/
def raiseCoeff (c k : ℕ) : ℂ :=
  if k % 2 = 0 then -((k / 2 : ℕ) : ℂ) else (c : ℂ) - (((k - 1) / 2 : ℕ) : ℂ)

theorem raiseCoeff_zero (c : ℕ) : raiseCoeff c 0 = 0 := by
  simp [raiseCoeff]

theorem raiseCoeff_even (c a : ℕ) : raiseCoeff c (2 * a) = -(a : ℂ) := by
  unfold raiseCoeff
  rw [ite_eq_left (by omega), Nat.mul_div_cancel_left a (by omega)]

theorem raiseCoeff_odd (c a : ℕ) : raiseCoeff c (2 * a + 1) = (c : ℂ) - (a : ℂ) := by
  unfold raiseCoeff
  rw [ite_eq_right (by omega), show (2 * a + 1 - 1) / 2 = a by omega]

theorem raiseCoeff_add_succ (c k : ℕ) :
    raiseCoeff c (k + 1) + raiseCoeff c k = (c : ℂ) - (k : ℂ) := by
  rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [show a + a = 2 * a by omega, raiseCoeff_odd, raiseCoeff_even]
    push_cast; ring
  · rw [show 2 * a + 1 + 1 = 2 * (a + 1) by omega, raiseCoeff_even, raiseCoeff_odd]
    push_cast; ring

theorem raiseCoeff_sub_succ (c k : ℕ) :
    raiseCoeff c (k + 1) - raiseCoeff c k =
      if k % 2 = 0 then (c : ℂ) else -((c : ℂ) + 1) := by
  rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [show a + a = 2 * a by omega, ite_eq_left (by omega), raiseCoeff_odd, raiseCoeff_even]
    ring
  · rw [show 2 * a + 1 + 1 = 2 * (a + 1) by omega, ite_eq_right (by omega),
      raiseCoeff_even, raiseCoeff_odd]
    push_cast; ring

theorem raiseCoeff_top (c : ℕ) : raiseCoeff c (2 * c + 1) = 0 := by
  rw [raiseCoeff_odd, sub_self]

theorem raiseCoeff_ne_zero {c k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * c) :
    raiseCoeff c k ≠ 0 := by
  rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [show a + a = 2 * a by omega, raiseCoeff_even]
    have ha : a ≠ 0 := by omega
    exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr ha)
  · rw [raiseCoeff_odd]
    have hlt : a < c := by omega
    exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt hlt))

/-- Explicit `(2c+1) × (2c+1)` raising matrix `P` for `V_c^ε`. -/
def irredP (c : ℕ) : Matrix (Fin (2 * c + 1)) (Fin (2 * c + 1)) ℂ :=
  Matrix.of fun i j => if i.val + 1 = j.val then raiseCoeff c j.val else 0

/-- Explicit `(2c+1) × (2c+1)` lowering matrix `N` for `V_c^ε`. -/
def irredN (c : ℕ) : Matrix (Fin (2 * c + 1)) (Fin (2 * c + 1)) ℂ :=
  Matrix.of fun i j => if i.val = j.val + 1 then 1 else 0

/-- Explicit `(2c+1) × (2c+1)` grading matrix `R` for `V_c^ε`. -/
def irredR (c : ℕ) (ε : ℂ) : Matrix (Fin (2 * c + 1)) (Fin (2 * c + 1)) ℂ :=
  Matrix.diagonal fun i => ε * (-1 : ℂ) ^ i.val

/-- Explicit `(2c+1) × (2c+1)` Cartan matrix `H2 = 2H` for `V_c^ε`. -/
def irredH2 (c : ℕ) : Matrix (Fin (2 * c + 1)) (Fin (2 * c + 1)) ℂ :=
  Matrix.diagonal fun i => (c : ℂ) - (i.val : ℂ)

private theorem irredP_mul_irredN (c : ℕ) :
    irredP c * irredN c =
      Matrix.diagonal fun i : Fin (2 * c + 1) => raiseCoeff c (i.val + 1) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hi : i.val + 1 < 2 * c + 1
  · let k0 : Fin (2 * c + 1) := ⟨i.val + 1, hi⟩
    rw [Finset.sum_eq_single k0]
    · simp only [irredP, irredN, Matrix.of_apply, k0, ↓reduceIte, mul_ite, mul_one, mul_zero]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.val + 1 ≠ j.val + 1 := fun h => hij (Fin.ext (by omega))
        rw [ite_eq_right hne, ite_eq_right hij]
    · intro k _ hk
      simp only [irredP, Matrix.of_apply]
      have hne : i.val + 1 ≠ k.val := fun h => hk (Fin.ext h.symm)
      rw [ite_eq_right hne, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hi_eq : i.val = 2 * c := by omega
    rw [Finset.sum_eq_zero]
    · split_ifs with hij
      · subst hij; rw [hi_eq, raiseCoeff_top]
      · rfl
    · intro k _
      simp only [irredP, Matrix.of_apply]
      rw [ite_eq_right (by omega), zero_mul]

private theorem irredN_mul_irredP (c : ℕ) :
    irredN c * irredP c =
      Matrix.diagonal fun i : Fin (2 * c + 1) => raiseCoeff c i.val := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hi : 0 < i.val
  · let k0 : Fin (2 * c + 1) := ⟨i.val - 1, by omega⟩
    rw [Finset.sum_eq_single k0]
    · simp only [irredN, irredP, Matrix.of_apply, k0]
      have h1 : i.val = i.val - 1 + 1 := by omega
      rw [ite_eq_left h1, one_mul]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left h1.symm, ite_eq_left rfl]
      · have hne : i.val - 1 + 1 ≠ j.val := fun h => hij (Fin.ext (by omega))
        rw [ite_eq_right hne, ite_eq_right hij]
    · intro k _ hk
      simp only [irredN, Matrix.of_apply]
      have hne : i.val ≠ k.val + 1 := fun h => hk (Fin.ext (by dsimp [k0]; omega))
      rw [ite_eq_right hne, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hi0 : i.val = 0 := by omega
    rw [Finset.sum_eq_zero]
    · split_ifs with hij
      · subst hij; rw [hi0, raiseCoeff_zero]
      · rfl
    · intro k _
      simp only [irredN, Matrix.of_apply]
      rw [ite_eq_right (by omega), zero_mul]

/-- The explicit `(2c+1)`-dimensional irreducible representation `V_c^ε` of `osp(1|2)`. -/
def irredRep (c : ℕ) (ε : ℂ) (hε : ε * ε = 1) : Osp12MatRep (Fin (2 * c + 1)) where
  P := irredP c
  N := irredN c
  R := irredR c ε
  H2 := irredH2 c
  PN_add_NP := by
    rw [irredP_mul_irredN, irredN_mul_irredP, Matrix.diagonal_add]
    congr 1; ext i
    exact raiseCoeff_add_succ c i.val
  H2_comm_P := by
    ext i j
    simp only [irredH2, irredP, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.of_apply]
    split_ifs with h
    · have : ((j.val : ℂ) - (i.val : ℂ)) = 1 := by
        rw [← h]; push_cast; ring
      calc
        ((c : ℂ) - i.val) * raiseCoeff c j.val - raiseCoeff c j.val * ((c : ℂ) - j.val)
            = ((j.val : ℂ) - (i.val : ℂ)) * raiseCoeff c j.val := by ring
        _ = raiseCoeff c j.val := by rw [this, one_mul]
    · ring
  H2_comm_N := by
    ext i j
    simp only [irredH2, irredN, Matrix.sub_apply, Matrix.neg_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.of_apply]
    split_ifs with h
    · rw [h]; push_cast; ring
    · ring
  PR_add_RP := by
    ext i j
    simp only [irredP, irredR, Matrix.add_apply, Matrix.zero_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.of_apply]
    split_ifs with h
    · rw [← h, pow_succ]; ring
    · ring
  NR_add_RN := by
    ext i j
    simp only [irredN, irredR, Matrix.add_apply, Matrix.zero_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.of_apply]
    split_ifs with h
    · rw [h, pow_succ]; ring
    · ring
  R_sq := by
    ext i j
    simp only [irredR, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · calc
        ε * (-1 : ℂ) ^ i.val * (ε * (-1 : ℂ) ^ i.val)
            = (ε * ε) * ((-1 : ℂ) * (-1 : ℂ)) ^ i.val := by rw [mul_pow]; ring
        _ = 1 := by rw [hε]; norm_num
    · rfl

/-- The `(2n + 1)`-dimensional bosonic irreducible representation `V_n = V_n^{+1}`. -/
def V_n (n : ℕ) : Osp12MatRep (Fin (2 * n + 1)) :=
  irredRep n 1 (mul_one 1)

/-- On `V_c^ε`, the Casimir `8Q` acts by the exact scalar `ε * (2c + 1)`. -/
theorem irredRep_casimir8 (c : ℕ) (ε : ℂ) (hε : ε * ε = 1) :
    (irredRep c ε hε).casimir8 = (ε * (2 * (c : ℂ) + 1)) • 1 := by
  unfold Osp12MatRep.casimir8 irredRep
  dsimp only
  rw [irredP_mul_irredN, irredN_mul_irredP, ← Matrix.diagonal_one, irredR]
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    rw [raiseCoeff_sub_succ]
    split_ifs with hev
    · have hp : Even i.val := Nat.even_iff.mpr hev
      rw [Even.neg_one_pow hp]
      ring
    · have hp : Odd i.val := Nat.odd_iff.mpr (by omega)
      rw [Odd.neg_one_pow hp]
      ring
  · simp

/-- Schur's Lemma (Part 1): any intertwiner between `V_{c₁}^{ε₁}` and `V_{c₂}^{ε₂}` with
`c₁ ≠ c₂` vanishes. -/
theorem irredRep_intertwiner_eq_zero_of_ne {c₁ c₂ : ℕ} {ε₁ ε₂ : ℂ}
    (hε₁ : ε₁ * ε₁ = 1) (hε₂ : ε₂ * ε₂ = 1) (hne : c₁ ≠ c₂)
    (M : Matrix (Fin (2 * c₁ + 1)) (Fin (2 * c₂ + 1)) ℂ)
    (hP : (irredRep c₁ ε₁ hε₁).P * M = M * (irredRep c₂ ε₂ hε₂).P)
    (hN : (irredRep c₁ ε₁ hε₁).N * M = M * (irredRep c₂ ε₂ hε₂).N)
    (hR : (irredRep c₁ ε₁ hε₁).R * M = M * (irredRep c₂ ε₂ hε₂).R) :
    M = 0 := by
  have hQ : (irredRep c₁ ε₁ hε₁).casimir8 * M = M * (irredRep c₂ ε₂ hε₂).casimir8 := by
    unfold Osp12MatRep.casimir8
    calc
      ((2 : ℂ) • ((irredRep c₁ ε₁ hε₁).P * (irredRep c₁ ε₁ hε₁).N -
          (irredRep c₁ ε₁ hε₁).N * (irredRep c₁ ε₁ hε₁).P) + 1) * (irredRep c₁ ε₁ hε₁).R * M
          = ((2 : ℂ) • ((irredRep c₁ ε₁ hε₁).P * (irredRep c₁ ε₁ hε₁).N -
              (irredRep c₁ ε₁ hε₁).N * (irredRep c₁ ε₁ hε₁).P) + 1) *
              (M * (irredRep c₂ ε₂ hε₂).R) := by rw [Matrix.mul_assoc, hR]
      _ = ((2 : ℂ) • ((irredRep c₁ ε₁ hε₁).P * (irredRep c₁ ε₁ hε₁).N * M -
              (irredRep c₁ ε₁ hε₁).N * (irredRep c₁ ε₁ hε₁).P * M) + M) *
              (irredRep c₂ ε₂ hε₂).R := by
            rw [← Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
              Matrix.sub_mul]
      _ = ((2 : ℂ) • (M * ((irredRep c₂ ε₂ hε₂).P * (irredRep c₂ ε₂ hε₂).N) -
              M * ((irredRep c₂ ε₂ hε₂).N * (irredRep c₂ ε₂ hε₂).P)) + M) *
              (irredRep c₂ ε₂ hε₂).R := by
            have t1 : (irredRep c₁ ε₁ hε₁).P * (irredRep c₁ ε₁ hε₁).N * M =
                M * ((irredRep c₂ ε₂ hε₂).P * (irredRep c₂ ε₂ hε₂).N) := by
              rw [Matrix.mul_assoc, hN, ← Matrix.mul_assoc, hP, Matrix.mul_assoc]
            have t2 : (irredRep c₁ ε₁ hε₁).N * (irredRep c₁ ε₁ hε₁).P * M =
                M * ((irredRep c₂ ε₂ hε₂).N * (irredRep c₂ ε₂ hε₂).P) := by
              rw [Matrix.mul_assoc, hP, ← Matrix.mul_assoc, hN, Matrix.mul_assoc]
            rw [t1, t2]
      _ = M * (((2 : ℂ) • ((irredRep c₂ ε₂ hε₂).P * (irredRep c₂ ε₂ hε₂).N -
              (irredRep c₂ ε₂ hε₂).N * (irredRep c₂ ε₂ hε₂).P) + 1) *
              (irredRep c₂ ε₂ hε₂).R) := by
            symm
            rw [← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
              Matrix.mul_sub]
  rw [irredRep_casimir8, irredRep_casimir8, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one] at hQ
  have hlam : ε₁ * (2 * (c₁ : ℂ) + 1) ≠ ε₂ * (2 * (c₂ : ℂ) + 1) := by
    intro heq
    have hsq : (ε₁ * (2 * (c₁ : ℂ) + 1)) ^ 2 = (ε₂ * (2 * (c₂ : ℂ) + 1)) ^ 2 :=
      congrArg (· ^ 2) heq
    have hsq' : ((2 * c₁ + 1 : ℕ) : ℂ) ^ 2 = ((2 * c₂ + 1 : ℕ) : ℂ) ^ 2 := by
      have h1 : (ε₁ * (2 * (c₁ : ℂ) + 1)) ^ 2 = ((2 * c₁ + 1 : ℕ) : ℂ) ^ 2 := by
        rw [mul_pow, sq, hε₁, one_mul]; push_cast; rfl
      have h2 : (ε₂ * (2 * (c₂ : ℂ) + 1)) ^ 2 = ((2 * c₂ + 1 : ℕ) : ℂ) ^ 2 := by
        rw [mul_pow, sq, hε₂, one_mul]; push_cast; rfl
      rw [← h1, ← h2, hsq]
    have hnat : (2 * c₁ + 1) * (2 * c₁ + 1) = (2 * c₂ + 1) * (2 * c₂ + 1) := by
      apply @Nat.cast_injective ℂ
      simpa [sq] using hsq'
    exact hne (by nlinarith)
  have hsub : (ε₁ * (2 * (c₁ : ℂ) + 1) - ε₂ * (2 * (c₂ : ℂ) + 1)) • M = 0 := by
    rw [sub_smul, hQ, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hlam)

/-- Schur's Lemma (Part 2): every self-intertwiner of `V_c^ε` is a scalar matrix `M 0 0 • 1`. -/
theorem irredRep_end_eq_smul {c : ℕ} {ε : ℂ} (hε : ε * ε = 1)
    (M : Matrix (Fin (2 * c + 1)) (Fin (2 * c + 1)) ℂ)
    (hN : (irredRep c ε hε).N * M = M * (irredRep c ε hε).N)
    (hH2 : (irredRep c ε hε).H2 * M = M * (irredRep c ε hε).H2) :
    M = M ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ • 1 := by
  let z0 : Fin (2 * c + 1) := ⟨0, Nat.succ_pos _⟩
  have hdiag : ∀ i j : Fin (2 * c + 1), i ≠ j → M i j = 0 := by
    intro i j hij
    have h := congrFun (congrFun hH2 i) j
    simp only [irredRep, irredH2, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    have hsub : (((j.val : ℂ) - (i.val : ℂ)) * M i j) = 0 := by linear_combination h
    have hne : (j.val : ℂ) - (i.val : ℂ) ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast (Fin.val_ne_of_ne hij.symm))
    exact (mul_eq_zero.mp hsub).resolve_left hne
  have hstep : ∀ k : ℕ, (hk : k + 1 < 2 * c + 1) →
      M ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ = M ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ := by
    intro k hk
    have h := congrFun (congrFun hN ⟨k + 1, hk⟩) ⟨k, Nat.lt_of_succ_lt hk⟩
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    rw [Finset.sum_eq_single ⟨k, Nat.lt_of_succ_lt hk⟩,
      Finset.sum_eq_single ⟨k + 1, hk⟩] at h
    · simp only [irredRep, irredN, Matrix.of_apply, ↓reduceIte, one_mul, mul_one] at h
      exact h.symm
    · intro l _ hl
      simp only [irredRep, irredN, Matrix.of_apply]
      rw [ite_eq_right (fun heq => hl (Fin.ext heq)), mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro l _ hl
      simp only [irredRep, irredN, Matrix.of_apply]
      rw [ite_eq_right (fun heq => hl (Fin.ext (by dsimp only; omega))), zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hconst : ∀ k : ℕ, (hk : k < 2 * c + 1) → M ⟨k, hk⟩ ⟨k, hk⟩ = M z0 z0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [hstep k hk, ih (Nat.lt_of_succ_lt hk)]
  ext i j
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    rw [mul_one]
    exact hconst i.val i.isLt
  · rw [mul_zero]
    exact hdiag i j hij

end Osp12MatrixReps

/-! ## 3. Twofold and Threefold Tensor-Product Decompositions -/

section TensorDecompositions

/-- Eigenvectors of a matrix for pairwise distinct eigenvalues are linearly independent. -/
theorem linearIndependent_of_eigenvectors {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) (v : κ → (ι → ℂ)) (lam : κ → ℂ)
    (hlam : Function.Injective lam) (hne : ∀ k, v k ≠ 0)
    (heig : ∀ k, T.mulVec (v k) = lam k • v k) :
    LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg
  induction s using Finset.induction_on generalizing g with
  | empty => intro k hk; exact (Finset.notMem_empty k hk).elim
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hg
    have hT : T.mulVec (g a • v a + ∑ k ∈ s, g k • v k) = 0 := by rw [hg, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, heig a, Matrix.mulVec_sum] at hT
    have hsumT : ∑ k ∈ s, T.mulVec (g k • v k) = ∑ k ∈ s, (g k * lam k) • v k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_smul, heig k, smul_smul]
    rw [hsumT] at hT
    have hscale : lam a • (g a • v a + ∑ k ∈ s, g k • v k) = 0 := by rw [hg, smul_zero]
    rw [smul_add, smul_smul, Finset.smul_sum] at hscale
    have hdiff : ∑ k ∈ s, (g k * (lam k - lam a)) • v k = 0 := by
      have h0 : (g a • lam a • v a + ∑ k ∈ s, (g k * lam k) • v k) -
          ((lam a * g a) • v a + ∑ k ∈ s, lam a • g k • v k) = 0 := by
        rw [hT, hscale, sub_self]
      calc
        ∑ k ∈ s, (g k * (lam k - lam a)) • v k
            = ∑ k ∈ s, ((g k * lam k) • v k - lam a • g k • v k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [smul_smul, mul_sub, sub_smul, mul_comm (lam a) (g k)]
        _ = (∑ k ∈ s, (g k * lam k) • v k) - ∑ k ∈ s, lam a • g k • v k :=
              Finset.sum_sub_distrib _ _
        _ = (g a • lam a • v a + ∑ k ∈ s, (g k * lam k) • v k) -
              ((lam a * g a) • v a + ∑ k ∈ s, lam a • g k • v k) := by
              rw [smul_smul, mul_comm (g a) (lam a)]; abel
        _ = 0 := h0
    have hs_zero : ∀ k ∈ s, g k = 0 := by
      intro k hk
      have hprod := ih (fun k => g k * (lam k - lam a)) hdiff k hk
      have hne_lam : lam k - lam a ≠ 0 :=
        sub_ne_zero.mpr (fun h => ha (hlam h ▸ hk))
      exact (mul_eq_zero.mp hprod).resolve_right hne_lam
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hks
    · have hsum0 : ∑ j ∈ s, g j • v j = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hs_zero j hj, zero_smul]
      rw [hsum0, add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right (hne k)
    · exact hs_zero k hks

/-- Negative-weight raising coefficients `q_0 = 0`, `q_{k+1} + q_k = -c - 1 - k`. -/
def negRaiseCoeff (c k : ℕ) : ℂ :=
  if k % 2 = 0 then -((k / 2 : ℕ) : ℂ) else -((c + 1 : ℕ) : ℂ) - (((k - 1) / 2 : ℕ) : ℂ)

private theorem negRaiseCoeff_add_succ (c k : ℕ) :
    negRaiseCoeff c (k + 1) + negRaiseCoeff c k = -(c : ℂ) - 1 - (k : ℂ) := by
  rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · unfold negRaiseCoeff
    rw [show a + a = 2 * a by omega, ite_eq_right (by omega), ite_eq_left (by omega),
      show (2 * a + 1 - 1) / 2 = a by omega, Nat.mul_div_cancel_left a (by omega)]
    push_cast; ring
  · unfold negRaiseCoeff
    rw [show 2 * a + 1 + 1 = 2 * (a + 1) by omega, ite_eq_left (by omega), ite_eq_right (by omega),
      Nat.mul_div_cancel_left (a + 1) (by omega), show (2 * a + 1 - 1) / 2 = a by omega]
    push_cast; ring

private theorem negRaiseCoeff_ne_zero (c : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    negRaiseCoeff c k ≠ 0 := by
  rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · unfold negRaiseCoeff
    rw [show a + a = 2 * a by omega, ite_eq_left (by omega), Nat.mul_div_cancel_left a (by omega)]
    have ha : a ≠ 0 := by omega
    exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr ha)
  · unfold negRaiseCoeff
    rw [ite_eq_right (by omega), show (2 * a + 1 - 1) / 2 = a by omega]
    have hpos : (0 : ℕ) < c + 1 + a := by omega
    have hne : ((c + 1 + a : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
    have heq : -((c + 1 : ℕ) : ℂ) - (a : ℂ) = -((c + 1 + a : ℕ) : ℂ) := by push_cast; ring
    rw [heq]
    exact neg_ne_zero.mpr hne

/-- Irreducible String Lemma: any nonzero highest-weight vector `v` of integer weight `c`
and parity `ε` in a finite-dimensional `Osp12MatRep ι` generates an injective intertwining
embedding of `V_c^ε`. -/
theorem highest_weight_string {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Osp12MatRep ι) {c : ℕ} {ε : ℂ} (hε : ε * ε = 1) (v : ι → ℂ)
    (hv0 : v ≠ 0) (hP : ρ.P.mulVec v = 0) (hH2 : ρ.H2.mulVec v = (c : ℂ) • v)
    (hR : ρ.R.mulVec v = ε • v) :
    ∃ M : Matrix ι (Fin (2 * c + 1)) ℂ,
      Function.Injective M.mulVec ∧
      ρ.P * M = M * (irredRep c ε hε).P ∧
      ρ.N * M = M * (irredRep c ε hε).N ∧
      ρ.R * M = M * (irredRep c ε hε).R ∧
      ρ.H2 * M = M * (irredRep c ε hε).H2 ∧
      ρ.casimir8 * M = (ε * (2 * (c : ℂ) + 1)) • M := by
  let u : ℕ → (ι → ℂ) := fun k => (ρ.N ^ k).mulVec v
  have hu_succ : ∀ k, u (k + 1) = ρ.N.mulVec (u k) := fun k => by
    simp only [u, pow_succ', Matrix.mulVec_mulVec]
  have hu_H2 : ∀ k, ρ.H2.mulVec (u k) = ((c : ℂ) - (k : ℂ)) • u k := by
    intro k
    induction k with
    | zero => simp [u, hH2]
    | succ k ih =>
      rw [hu_succ]
      have hcomm : ρ.H2 * ρ.N = ρ.N * ρ.H2 - ρ.N := by
        have h1 := ρ.H2_comm_N
        calc
          ρ.H2 * ρ.N = (ρ.H2 * ρ.N - ρ.N * ρ.H2) + ρ.N * ρ.H2 := by abel
          _ = -ρ.N + ρ.N * ρ.H2 := by rw [h1]
          _ = ρ.N * ρ.H2 - ρ.N := by abel
      calc
        ρ.H2.mulVec (ρ.N.mulVec (u k)) = (ρ.H2 * ρ.N).mulVec (u k) :=
          Matrix.mulVec_mulVec (u k) ρ.H2 ρ.N
        _ = (ρ.N * ρ.H2 - ρ.N).mulVec (u k) := by rw [hcomm]
        _ = ρ.N.mulVec (ρ.H2.mulVec (u k)) - ρ.N.mulVec (u k) := by
            rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec (u k) ρ.N ρ.H2]
        _ = ((c : ℂ) - (k : ℂ)) • ρ.N.mulVec (u k) - ρ.N.mulVec (u k) := by
            rw [ih, Matrix.mulVec_smul]
        _ = ((c : ℂ) - ((k + 1 : ℕ) : ℂ)) • ρ.N.mulVec (u k) := by
            calc
              ((c : ℂ) - (k : ℂ)) • ρ.N.mulVec (u k) - ρ.N.mulVec (u k)
                  = ((c : ℂ) - (k : ℂ)) • ρ.N.mulVec (u k) - (1 : ℂ) • ρ.N.mulVec (u k) := by
                    rw [one_smul]
              _ = ((c : ℂ) - ((k + 1 : ℕ) : ℂ)) • ρ.N.mulVec (u k) := by
                    rw [← sub_smul, Nat.cast_add, Nat.cast_one, sub_sub]
  have hu_R : ∀ k, ρ.R.mulVec (u k) = (ε * (-1 : ℂ) ^ k) • u k := by
    intro k
    induction k with
    | zero => simp [u, hR]
    | succ k ih =>
      rw [hu_succ]
      calc
        ρ.R.mulVec (ρ.N.mulVec (u k)) = (ρ.R * ρ.N).mulVec (u k) :=
          Matrix.mulVec_mulVec (u k) ρ.R ρ.N
        _ = (-(ρ.N * ρ.R)).mulVec (u k) := by rw [ρ.RN_eq]
        _ = -(ρ.N.mulVec (ρ.R.mulVec (u k))) := by
            rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec (u k) ρ.N ρ.R]
        _ = -((ε * (-1 : ℂ) ^ k) • ρ.N.mulVec (u k)) := by rw [ih, Matrix.mulVec_smul]
        _ = (ε * (-1 : ℂ) ^ (k + 1)) • ρ.N.mulVec (u k) := by
            rw [pow_succ, ← neg_smul]; congr 1; ring
  have hu_P : ∀ k, ρ.P.mulVec (u k) =
      if k = 0 then 0 else raiseCoeff c k • u (k - 1) := by
    intro k
    induction k with
    | zero => simp [u, hP]
    | succ k ih =>
      rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, hu_succ]
      have hPN : ρ.P * ρ.N = ρ.H2 - ρ.N * ρ.P := eq_sub_of_add_eq ρ.PN_add_NP
      calc
        ρ.P.mulVec (ρ.N.mulVec (u k)) = (ρ.P * ρ.N).mulVec (u k) :=
          Matrix.mulVec_mulVec (u k) ρ.P ρ.N
        _ = ρ.H2.mulVec (u k) - ρ.N.mulVec (ρ.P.mulVec (u k)) := by
            rw [hPN, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec (u k) ρ.N ρ.P]
        _ = ((c : ℂ) - (k : ℂ)) • u k - raiseCoeff c k • u k := by
            rw [hu_H2 k, ih]
            cases k with
            | zero => simp [raiseCoeff_zero]
            | succ k' =>
              rw [ite_eq_right (Nat.succ_ne_zero k'), Nat.add_sub_cancel, Matrix.mulVec_smul, hu_succ]
        _ = raiseCoeff c (k + 1) • u k := by
            rw [← sub_smul]
            congr 1
            have := raiseCoeff_add_succ c k
            linear_combination -this
  have hu_ne_zero : ∀ k, k ≤ 2 * c → u k ≠ 0 := by
    intro k hk
    induction k with
    | zero => simpa [u] using hv0
    | succ k ih =>
      intro hzero
      have hPk := hu_P (k + 1)
      rw [hzero, Matrix.mulVec_zero, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel] at hPk
      have hcoeff : raiseCoeff c (k + 1) ≠ 0 := raiseCoeff_ne_zero (by omega) hk
      have huk0 : u k = 0 := (smul_eq_zero.mp hPk.symm).resolve_left hcoeff
      exact ih (by omega) huk0
  have hu_top : u (2 * c + 1) = 0 := by
    by_contra hw0
    let w : ℕ → (ι → ℂ) := fun k => (ρ.N ^ k).mulVec (u (2 * c + 1))
    have hw_eq : ∀ k, w k = u (2 * c + 1 + k) := fun k => by
      simp only [w, u, Matrix.mulVec_mulVec, ← pow_add, Nat.add_comm]
    have hw_H2 : ∀ k, ρ.H2.mulVec (w k) = (-(c : ℂ) - 1 - (k : ℂ)) • w k := fun k => by
      rw [hw_eq, hu_H2]
      congr 1; push_cast; ring
    have hw_P : ∀ k, ρ.P.mulVec (w k) =
        if k = 0 then 0 else negRaiseCoeff c k • w (k - 1) := by
      intro k
      induction k with
      | zero =>
        simp only [w, pow_zero, Matrix.one_mulVec, ↓reduceIte]
        rw [hu_P (2 * c + 1), ite_eq_right (Nat.succ_ne_zero _), raiseCoeff_top, zero_smul]
      | succ k ih =>
        rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
        have hw_succ : w (k + 1) = ρ.N.mulVec (w k) := by
          simp only [w, pow_succ', Matrix.mulVec_mulVec]
        rw [hw_succ]
        have hPN : ρ.P * ρ.N = ρ.H2 - ρ.N * ρ.P := eq_sub_of_add_eq ρ.PN_add_NP
        calc
          ρ.P.mulVec (ρ.N.mulVec (w k)) = (ρ.P * ρ.N).mulVec (w k) :=
            Matrix.mulVec_mulVec (w k) ρ.P ρ.N
          _ = ρ.H2.mulVec (w k) - ρ.N.mulVec (ρ.P.mulVec (w k)) := by
              rw [hPN, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec (w k) ρ.N ρ.P]
          _ = (-(c : ℂ) - 1 - (k : ℂ)) • w k - negRaiseCoeff c k • w k := by
              rw [hw_H2 k, ih]
              cases k with
              | zero => simp [negRaiseCoeff]
              | succ k' =>
                rw [ite_eq_right (Nat.succ_ne_zero k'), Nat.add_sub_cancel, Matrix.mulVec_smul]
                have : ρ.N.mulVec (w k') = w (k' + 1) := by
                  simp only [w, pow_succ', Matrix.mulVec_mulVec]
                rw [this]
          _ = negRaiseCoeff c (k + 1) • w k := by
              rw [← sub_smul]
              congr 1
              have := negRaiseCoeff_add_succ c k
              linear_combination -this
    have hw_ne : ∀ k, w k ≠ 0 := by
      intro k
      induction k with
      | zero => simpa [w] using hw0
      | succ k ih =>
        intro hz
        have hPk := hw_P (k + 1)
        rw [hz, Matrix.mulVec_zero, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel] at hPk
        exact ih ((smul_eq_zero.mp hPk.symm).resolve_left (negRaiseCoeff_ne_zero c (by omega)))
    let K := Fintype.card ι + 1
    have hind : LinearIndependent ℂ (fun k : Fin K => w k.val) :=
      linearIndependent_of_eigenvectors ρ.H2 (fun k : Fin K => w k.val)
        (fun k : Fin K => -(c : ℂ) - 1 - (k.val : ℂ))
        (fun a b hab => Fin.ext (by
          have hsub : (a.val : ℂ) = (b.val : ℂ) := by linear_combination -hab
          exact Nat.cast_injective hsub))
        (fun k => hw_ne k.val)
        (fun k => hw_H2 k.val)
    have hcard : Fintype.card (Fin K) ≤ Module.finrank ℂ (ι → ℂ) :=
      hind.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_pi] at hcard
    omega
  let M : Matrix ι (Fin (2 * c + 1)) ℂ := Matrix.of fun i k => u k.val i
  have hM_col : ∀ k : Fin (2 * c + 1), M.mulVec (Pi.single k 1) = u k.val := fun k => by
    ext i
    simp [M, Matrix.mulVec_single]
  have hM_inj : Function.Injective M.mulVec := by
    have hind : LinearIndependent ℂ (fun k : Fin (2 * c + 1) => u k.val) :=
      linearIndependent_of_eigenvectors ρ.H2 (fun k : Fin (2 * c + 1) => u k.val)
        (fun k : Fin (2 * c + 1) => (c : ℂ) - (k.val : ℂ))
        (fun a b hab => Fin.ext (by
          have hsub : (a.val : ℂ) = (b.val : ℂ) := by linear_combination -hab
          exact Nat.cast_injective hsub))
        (fun k => hu_ne_zero k.val (Nat.lt_succ_iff.mp k.isLt))
        (fun k => hu_H2 k.val)
    intro x y hxy
    have hsub : M.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have hsum : ∑ k : Fin (2 * c + 1), (x k - y k) • u k.val = 0 := by
      ext i
      have hi := congrFun hsub i
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.zero_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, M, Matrix.of_apply] at hi ⊢
      simpa [mul_comm] using hi
    have hzero := (linearIndependent_iff'.mp hind) Finset.univ (fun k => x k - y k) hsum
    ext k
    exact sub_eq_zero.mp (hzero k (Finset.mem_univ k))
  have hPM : ρ.P * M = M * (irredRep c ε hε).P := by
    apply Matrix.ext_col
    intro k
    rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_single_one]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hM_col, hu_P k.val]
    have hcol : (irredRep c ε hε).P.mulVec (Pi.single k 1) =
        if hk : k.val = 0 then 0 else raiseCoeff c k.val • Pi.single ⟨k.val - 1, by omega⟩ 1 := by
      ext j
      simp only [Matrix.mulVec_single_one, Matrix.col_apply, irredRep, irredP, Matrix.of_apply]
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceDIte, Pi.zero_apply]
        rw [ite_eq_right (by omega)]
      · simp only [hk, ↓reduceDIte, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        by_cases hj : j.val + 1 = k.val
        · rw [ite_eq_left hj, ite_eq_left (Fin.ext (by dsimp; omega)), mul_one]
        · rw [ite_eq_right hj,
            ite_eq_right (fun h => hj (by have := congrArg Fin.val h; dsimp at this; omega)), mul_zero]
    rw [hcol]
    split_ifs with hk
    · simp [Matrix.mulVec_zero]
    · rw [Matrix.mulVec_smul, hM_col]
  have hNM : ρ.N * M = M * (irredRep c ε hε).N := by
    apply Matrix.ext_col
    intro k
    rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_single_one]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hM_col, ← hu_succ]
    have hcol : (irredRep c ε hε).N.mulVec (Pi.single k 1) =
        if hk : k.val + 1 < 2 * c + 1 then Pi.single ⟨k.val + 1, hk⟩ 1 else 0 := by
      ext j
      simp only [Matrix.mulVec_single_one, Matrix.col_apply, irredRep, irredN, Matrix.of_apply]
      by_cases hk : k.val + 1 < 2 * c + 1
      · simp only [hk, ↓reduceDIte, Pi.single_apply]
        by_cases hj : j.val = k.val + 1
        · rw [ite_eq_left hj, ite_eq_left (Fin.ext hj)]
        · rw [ite_eq_right hj, ite_eq_right (fun h => hj (by simpa using congrArg Fin.val h))]
      · simp only [hk, ↓reduceDIte, Pi.zero_apply]
        rw [ite_eq_right (by omega)]
    rw [hcol]
    split_ifs with hk
    · rw [hM_col]
    · rw [Matrix.mulVec_zero, show k.val + 1 = 2 * c + 1 by omega, hu_top]
  have hRM : ρ.R * M = M * (irredRep c ε hε).R := by
    apply Matrix.ext_col
    intro k
    rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_single_one]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hM_col, hu_R k.val]
    have hcol : (irredRep c ε hε).R.mulVec (Pi.single k 1) =
        (ε * (-1 : ℂ) ^ k.val) • Pi.single k 1 := by
      ext j
      simp [irredRep, irredR, Matrix.mulVec_diagonal, Pi.single_apply]
      split_ifs with h <;> [subst h; skip] <;> ring
    rw [hcol, Matrix.mulVec_smul, hM_col]
  have hPNM : ρ.P * ρ.N * M = M * ((irredRep c ε hε).P * (irredRep c ε hε).N) := by
    rw [Matrix.mul_assoc, hNM, ← Matrix.mul_assoc, hPM, Matrix.mul_assoc]
  have hNPM : ρ.N * ρ.P * M = M * ((irredRep c ε hε).N * (irredRep c ε hε).P) := by
    rw [Matrix.mul_assoc, hPM, ← Matrix.mul_assoc, hNM, Matrix.mul_assoc]
  have hH2M : ρ.H2 * M = M * (irredRep c ε hε).H2 := by
    rw [← ρ.PN_add_NP, ← (irredRep c ε hε).PN_add_NP, Matrix.add_mul, Matrix.mul_add, hPNM, hNPM]
  have hQM : ρ.casimir8 * M = (ε * (2 * (c : ℂ) + 1)) • M := by
    have hQ : ρ.casimir8 * M = M * (irredRep c ε hε).casimir8 := by
      unfold Osp12MatRep.casimir8
      calc
        ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) * ρ.R * M
            = ((2 : ℂ) • (ρ.P * ρ.N - ρ.N * ρ.P) + 1) * (M * (irredRep c ε hε).R) := by
              rw [Matrix.mul_assoc, hRM]
        _ = ((2 : ℂ) • (ρ.P * ρ.N * M - ρ.N * ρ.P * M) + M) * (irredRep c ε hε).R := by
              rw [← Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_mul]
        _ = ((2 : ℂ) • (M * ((irredRep c ε hε).P * (irredRep c ε hε).N) -
                M * ((irredRep c ε hε).N * (irredRep c ε hε).P)) + M) * (irredRep c ε hε).R := by
              rw [hPNM, hNPM]
        _ = M * (((2 : ℂ) • ((irredRep c ε hε).P * (irredRep c ε hε).N -
                (irredRep c ε hε).N * (irredRep c ε hε).P) + 1) * (irredRep c ε hε).R) := by
              have hadd : (2 : ℂ) • (M * ((irredRep c ε hε).P * (irredRep c ε hε).N) -
                  M * ((irredRep c ε hε).N * (irredRep c ε hε).P)) + M =
                  M * ((2 : ℂ) • ((irredRep c ε hε).P * (irredRep c ε hε).N -
                    (irredRep c ε hε).N * (irredRep c ε hε).P) + 1) := by
                rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_sub]
              rw [hadd, Matrix.mul_assoc]
    rw [hQ, irredRep_casimir8, Matrix.mul_smul, Matrix.mul_one]
  exact ⟨M, hM_inj, hPM, hNM, hRM, hH2M, hQM⟩

/-- Block-diagonal matrix on a finite sigma type. -/
def blockDiagMat {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    (A : ∀ i, Matrix (α i) (α i) ℂ) : Matrix (Σ i : ι, α i) (Σ i : ι, α i) ℂ :=
  Matrix.of fun p q => if h : p.1 = q.1 then A p.1 p.2 (h ▸ q.2) else 0

private theorem blockDiagMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (A B : ∀ i, Matrix (α i) (α i) ℂ) :
    blockDiagMat A * blockDiagMat B = blockDiagMat (fun i => A i * B i) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp [blockDiagMat, Matrix.mul_apply]
    · intro r _ hri
      refine Finset.sum_eq_zero fun z _ => by simp [blockDiagMat, dite_eq_right hri.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [blockDiagMat, Matrix.of_apply, dite_eq_right hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : i = k.1
    · subst h1; simp [dite_eq_right hij]
    · simp [dite_eq_right h1]

private theorem blockDiagMat_add {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    (A B : ∀ i, Matrix (α i) (α i) ℂ) :
    blockDiagMat A + blockDiagMat B = blockDiagMat (fun i => A i + B i) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  by_cases hij : i = j
  · subst hij; simp [blockDiagMat]
  · simp [blockDiagMat, dite_eq_right hij]

private theorem blockDiagMat_sub {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    (A B : ∀ i, Matrix (α i) (α i) ℂ) :
    blockDiagMat A - blockDiagMat B = blockDiagMat (fun i => A i - B i) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  by_cases hij : i = j
  · subst hij; simp [blockDiagMat]
  · simp [blockDiagMat, dite_eq_right hij]

private theorem blockDiagMat_neg {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    (A : ∀ i, Matrix (α i) (α i) ℂ) :
    -blockDiagMat A = blockDiagMat (fun i => -A i) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  by_cases hij : i = j
  · subst hij; simp [blockDiagMat]
  · simp [blockDiagMat, dite_eq_right hij]

private theorem blockDiagMat_zero {ι : Type*} [DecidableEq ι] {α : ι → Type*} :
    blockDiagMat (fun i => (0 : Matrix (α i) (α i) ℂ)) = 0 := by
  ext ⟨i, x⟩ ⟨j, y⟩
  by_cases hij : i = j
  · subst hij; simp [blockDiagMat]
  · simp [blockDiagMat]

private theorem blockDiagMat_one {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, DecidableEq (α i)] :
    blockDiagMat (fun i => (1 : Matrix (α i) (α i) ℂ)) = 1 := by
  ext ⟨i, x⟩ ⟨j, y⟩
  by_cases hij : i = j
  · subst hij; simp [blockDiagMat, Matrix.one_apply]
  · simp [blockDiagMat, Matrix.one_apply, Sigma.mk.injEq, hij]

/-- Direct sum of a family of matrix `osp(1|2)` representations indexed by `ι`. -/
def directSumRep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ρ : ∀ i, Osp12MatRep (α i)) : Osp12MatRep (Σ i : ι, α i) where
  P := blockDiagMat (fun i => (ρ i).P)
  N := blockDiagMat (fun i => (ρ i).N)
  R := blockDiagMat (fun i => (ρ i).R)
  H2 := blockDiagMat (fun i => (ρ i).H2)
  PN_add_NP := by
    rw [blockDiagMat_mul, blockDiagMat_mul, blockDiagMat_add]
    congr 1; funext i; exact (ρ i).PN_add_NP
  H2_comm_P := by
    rw [blockDiagMat_mul, blockDiagMat_mul, blockDiagMat_sub]
    congr 1; funext i; exact (ρ i).H2_comm_P
  H2_comm_N := by
    rw [blockDiagMat_mul, blockDiagMat_mul, blockDiagMat_sub, blockDiagMat_neg]
    congr 1; funext i; exact (ρ i).H2_comm_N
  PR_add_RP := by
    rw [blockDiagMat_mul, blockDiagMat_mul, blockDiagMat_add, ← blockDiagMat_zero]
    congr 1; funext i; exact (ρ i).PR_add_RP
  NR_add_RN := by
    rw [blockDiagMat_mul, blockDiagMat_mul, blockDiagMat_add, ← blockDiagMat_zero]
    congr 1; funext i; exact (ρ i).NR_add_RN
  R_sq := by
    rw [blockDiagMat_mul, ← blockDiagMat_one]
    congr 1; funext i; exact (ρ i).R_sq

/-- Twofold tensor-product decomposition index type for `V_a^{ε₁} ⊗ V_b^{ε₂}`. -/
abbrev TwofoldIdx (a b : ℕ) :=
  Σ h : Fin (2 * min a b + 1), Fin (2 * (a + b - h.val) + 1)

theorem card_twofoldIdx (a b : ℕ) :
    Fintype.card (TwofoldIdx a b) = (2 * a + 1) * (2 * b + 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun h => 2 * (a + b - h) + 1)]
  have hsum : ∀ m M : ℕ, m ≤ M → ∑ h ∈ Finset.range (2 * m + 1), (2 * (M + m - h) + 1) =
      (2 * m + 1) * (2 * M + 1) := by
    intro m M hmM
    have hrev := Finset.sum_range_reflect (fun h => 2 * (M + m - h) + 1) (2 * m + 1)
    have hadd : 2 * ∑ h ∈ Finset.range (2 * m + 1), (2 * (M + m - h) + 1) =
        ∑ h ∈ Finset.range (2 * m + 1), (4 * M + 2) := by
      rw [two_mul]
      conv_lhs => rhs; rw [← hrev]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hlt : h ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hadd
    have hmul : (2 * m + 1) * (4 * M + 2) = 2 * ((2 * m + 1) * (2 * M + 1)) := by ring
    omega
  by_cases hab : a ≤ b
  · rw [Nat.min_eq_left hab, show a + b = b + a by omega, hsum a b hab, mul_comm]
  · have hba : b ≤ a := by omega
    rw [Nat.min_eq_right hba, hsum b a hba, mul_comm]

/-- Helper: convert any linear map `(α → ℂ) →ₗ[ℂ] (β → ℂ)` to its matrix. -/
def matOfLin {α β : Type*} [Fintype α] [DecidableEq α] (f : (α → ℂ) →ₗ[ℂ] (β → ℂ)) :
    Matrix β α ℂ :=
  Matrix.of fun b a => f (Pi.single a 1) b

theorem matOfLin_mulVec {α β : Type*} [Fintype α] [DecidableEq α]
    (f : (α → ℂ) →ₗ[ℂ] (β → ℂ)) (x : α → ℂ) :
    (matOfLin f).mulVec x = f x := by
  have hx : x = ∑ a : α, x a • Pi.single a (1 : ℂ) := by
    ext a
    simp [Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  ext b
  simp only [matOfLin, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
    map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem matOfLin_comp {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : (β → ℂ) →ₗ[ℂ] (γ → ℂ)) (g : (α → ℂ) →ₗ[ℂ] (β → ℂ)) :
    matOfLin (f.comp g) = matOfLin f * matOfLin g := by
  ext c a
  have h := congrFun (matOfLin_mulVec f (g (Pi.single a 1))) c
  have h1 : (matOfLin f).mulVec (g (Pi.single a 1)) =
      (matOfLin f * matOfLin g).mulVec (Pi.single a 1) := by
    rw [← matOfLin_mulVec g (Pi.single a 1), Matrix.mulVec_mulVec]
  rw [h1] at h
  have hcol : ((matOfLin f * matOfLin g).mulVec (Pi.single a 1)) c = (matOfLin f * matOfLin g) c a := by
    simp [Matrix.mulVec_single]
  rw [hcol] at h
  exact h.symm

theorem matOfLin_id {α : Type*} [Fintype α] [DecidableEq α] :
    matOfLin (LinearMap.id : (α → ℂ) →ₗ[ℂ] (α → ℂ)) = 1 := by
  ext a b
  simp [matOfLin, Pi.single_apply, Matrix.one_apply]

/-- Exact twofold tensor-product decomposition: for any `a, b : ℕ` and signs `ε₁, ε₂ ∈ {±1}`,
there is an invertible intertwining matrix `U` between
`⨁_{h=0}^{2 min(a,b)} V_{a+b-h}^{ε₁ ε₂ (-1)^h}` and `V_a^{ε₁} ⊗ V_b^{ε₂}`. -/
theorem twofold_decomp (a b : ℕ) (ε₁ ε₂ : ℂ) (hε₁ : ε₁ * ε₁ = 1) (hε₂ : ε₂ * ε₂ = 1) :
    let ρ12 := Osp12MatRep.tensor (irredRep a ε₁ hε₁) (irredRep b ε₂ hε₂)
    let εh : Fin (2 * min a b + 1) → ℂ := fun h => ε₁ * ε₂ * (-1 : ℂ) ^ h.val
    let hεh : ∀ h : Fin (2 * min a b + 1), εh h * εh h = 1 := fun h => by
      dsimp only [εh]
      calc
        ε₁ * ε₂ * (-1 : ℂ) ^ h.val * (ε₁ * ε₂ * (-1 : ℂ) ^ h.val)
            = (ε₁ * ε₁) * (ε₂ * ε₂) * ((-1 : ℂ) * (-1 : ℂ)) ^ h.val := by rw [mul_pow]; ring
        _ = 1 := by rw [hε₁, hε₂]; norm_num
    let ρsum := directSumRep (fun h : Fin (2 * min a b + 1) => irredRep (a + b - h.val) (εh h) (hεh h))
    ∃ (U : Matrix (Fin (2 * a + 1) × Fin (2 * b + 1)) (TwofoldIdx a b) ℂ)
      (Uinv : Matrix (TwofoldIdx a b) (Fin (2 * a + 1) × Fin (2 * b + 1)) ℂ),
      U * Uinv = 1 ∧ Uinv * U = 1 ∧
      ρ12.P * U = U * ρsum.P ∧
      ρ12.N * U = U * ρsum.N ∧
      ρ12.R * U = U * ρsum.R ∧
      ρ12.H2 * U = U * ρsum.H2 := by
  intro ρ12 εh hεh ρsum
  -- Weight subspace `W h` of vectors supported on `{ (i, j) | i + j = h }`.
  let S : ℕ → Finset (Fin (2 * a + 1) × Fin (2 * b + 1)) := fun h =>
    Finset.univ.filter fun p => p.1.val + p.2.val = h
  have hS_card : ∀ h, h ≤ 2 * min a b → (S h).card = h + 1 := by
    intro h hh
    let emb : Fin (h + 1) ↪ Fin (2 * a + 1) × Fin (2 * b + 1) :=
      ⟨fun i => (⟨i.val, by omega⟩, ⟨h - i.val, by omega⟩),
       fun i j hij => Fin.ext (congrArg (fun p => p.1.val) hij)⟩
    have himg : (Finset.univ : Finset (Fin (h + 1))).map emb = S h := by
      ext ⟨i, j⟩
      simp only [Finset.mem_map, Finset.mem_univ, true_and, S, Finset.mem_filter, emb]
      constructor
      · rintro ⟨k, hk⟩
        have h1 : k.val = i.val := congrArg (fun p => p.1.val) hk
        have h2 : h - k.val = j.val := congrArg (fun p => p.2.val) hk
        omega
      · intro hij
        refine ⟨⟨i.val, by omega⟩, Prod.ext (Fin.ext rfl) (Fin.ext ?_)⟩
        change h - i.val = j.val
        omega
    rw [← himg, Finset.card_map, Finset.card_fin]
  let W : ℕ → Submodule ℂ ((Fin (2 * a + 1) × Fin (2 * b + 1)) → ℂ) := fun h =>
    { carrier := { w | ∀ p, p ∉ S h → w p = 0 }
      add_mem' := fun hx hy p hp => by simp [hx p hp, hy p hp]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c _ hx p hp => by simp [hx p hp] }
  have hW_finrank : ∀ h, h ≤ 2 * min a b → Module.finrank ℂ (W h) = h + 1 := by
    intro h hh
    let eW : W h ≃ₗ[ℂ] ({ p // p ∈ S h } → ℂ) :=
      { toFun := fun w p => w.1 p.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨fun p => if hp : p ∈ S h then f ⟨p, hp⟩ else 0,
          fun p hp => dite_eq_right hp⟩
        left_inv := fun w => by
          ext p
          by_cases hp : p ∈ S h
          · simp [hp]
          · simp [hp, w.2 p hp]
        right_inv := fun f => by ext ⟨p, hp⟩; simp [hp] }
    rw [eW.finrank_eq, Module.finrank_pi, Fintype.card_coe, hS_card h hh]
  have hW_H2_eq : ∀ h (hh : h ≤ 2 * min a b) (w : (Fin (2 * a + 1) × Fin (2 * b + 1)) → ℂ),
      w ∈ W h → ρ12.H2.mulVec w = ((a + b - h : ℕ) : ℂ) • w := by
    intro h hh w hw
    ext ⟨i, j⟩
    dsimp only [ρ12, Osp12MatRep.tensor, irredRep, irredH2]
    rw [Matrix.add_mulVec]
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.one_apply]
    have hsum1 : ∑ i' : Fin (2 * a + 1), ∑ j' : Fin (2 * b + 1),
        ((if i = i' then (a : ℂ) - i.val else 0) * (if j = j' then 1 else 0)) * w (i', j') =
        ((a : ℂ) - i.val) * w (i, j) := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hjj'; rw [ite_eq_right hjj'.symm, mul_zero, zero_mul]
        · intro hj; exact (hj (Finset.mem_univ _)).elim
      · intro i' _ hii'; refine Finset.sum_eq_zero fun j' _ => by rw [ite_eq_right hii'.symm, zero_mul, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    have hsum2 : ∑ i' : Fin (2 * a + 1), ∑ j' : Fin (2 * b + 1),
        ((if i = i' then 1 else 0) * (if j = j' then (b : ℂ) - j.val else 0)) * w (i', j') =
        ((b : ℂ) - j.val) * w (i, j) := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hjj'; rw [ite_eq_right hjj'.symm, mul_zero, zero_mul]
        · intro hj; exact (hj (Finset.mem_univ _)).elim
      · intro i' _ hii'; refine Finset.sum_eq_zero fun j' _ => by rw [ite_eq_right hii'.symm, zero_mul, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    rw [hsum1, hsum2]
    by_cases hij : (i, j) ∈ S h
    · have hsum : i.val + j.val = h := (Finset.mem_filter.mp hij).2
      have hle : h ≤ a + b := by omega
      rw [Nat.cast_sub hle, Nat.cast_add, ← hsum, Nat.cast_add]
      ring
    · rw [hw (i, j) hij]; ring
  have hW_R_eq : ∀ h (w : (Fin (2 * a + 1) × Fin (2 * b + 1)) → ℂ),
      w ∈ W h → ρ12.R.mulVec w = (ε₁ * ε₂ * (-1 : ℂ) ^ h) • w := by
    intro h w hw
    ext ⟨i, j⟩
    dsimp only [ρ12, Osp12MatRep.tensor, irredRep, irredR]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    simp only [Matrix.kronecker_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        by_cases hij : (i, j) ∈ S h
        · have hsum : i.val + j.val = h := (Finset.mem_filter.mp hij).2
          rw [← hsum, pow_add]; ring
        · rw [hw (i, j) hij]; ring
      · intro j' _ hjj'; rw [ite_eq_right hjj'.symm, mul_zero, zero_mul]
      · intro hj; exact (hj (Finset.mem_univ _)).elim
    · intro i' _ hii'; refine Finset.sum_eq_zero fun j' _ => by rw [ite_eq_right hii'.symm, zero_mul, zero_mul]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have hW_P_maps : ∀ h (w : (Fin (2 * a + 1) × Fin (2 * b + 1)) → ℂ),
      w ∈ W (h + 1) → ρ12.P.mulVec w ∈ W h := by
    intro h w hw ⟨i, j⟩ hij
    have hne : i.val + j.val ≠ h := by
      intro heq; exact hij (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
    dsimp only [ρ12, Osp12MatRep.tensor, irredRep]
    rw [Matrix.add_mulVec]
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
    have hz1 : ∑ x : Fin (2 * a + 1) × Fin (2 * b + 1),
        (irredP a ⊗ₖ irredR b ε₂) (i, j) x * w x = 0 := by
      refine Finset.sum_eq_zero fun ⟨x1, x2⟩ _ => ?_
      simp only [Matrix.kronecker_apply, irredP, irredR, Matrix.of_apply, Matrix.diagonal_apply]
      split_ifs with h1 h2
      · have hnot : (x1, x2) ∉ S (h + 1) := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          subst h2; omega
        rw [hw (x1, x2) hnot, mul_zero]
      · simp
      · simp
      · simp
    have hz2 : ∑ x : Fin (2 * a + 1) × Fin (2 * b + 1),
        ((1 : Matrix (Fin (2 * a + 1)) (Fin (2 * a + 1)) ℂ) ⊗ₖ irredP b) (i, j) x * w x = 0 := by
      refine Finset.sum_eq_zero fun ⟨x1, x2⟩ _ => ?_
      simp only [Matrix.kronecker_apply, irredP, Matrix.of_apply, Matrix.one_apply]
      split_ifs with h1 h2
      · have hnot : (x1, x2) ∉ S (h + 1) := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          subst h1; omega
        rw [hw (x1, x2) hnot, mul_zero]
      · simp
      · simp
      · simp
    rw [hz1, hz2, add_zero]
  -- Choose a nonzero highest-weight vector `v h ∈ W h` for each `h : Fin (2 * min a b + 1)`.
  have hex_hwv : ∀ h : Fin (2 * min a b + 1),
      ∃ v : (Fin (2 * a + 1) × Fin (2 * b + 1)) → ℂ,
        v ≠ 0 ∧ ρ12.P.mulVec v = 0 ∧
        ρ12.H2.mulVec v = ((a + b - h.val : ℕ) : ℂ) • v ∧
        ρ12.R.mulVec v = εh h • v := by
    intro h
    have hh : h.val ≤ 2 * min a b := Nat.lt_succ_iff.mp h.isLt
    cases hval : h.val with
    | zero =>
      let v0 : (Fin (2 * a + 1) × Fin (2 * b + 1)) → ℂ :=
        Pi.single (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩) 1
      have hv0_mem : v0 ∈ W 0 := by
        intro ⟨i, j⟩ hij
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hij
        simp only [v0, Pi.single_apply]
        rw [ite_eq_right]
        intro heq
        have h1 : i.val = 0 := congrArg (fun p => p.1.val) heq
        have h2 : j.val = 0 := congrArg (fun p => p.2.val) heq
        omega
      have hv0_ne : v0 ≠ 0 := by
        intro hz
        have := congrFun hz (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩)
        simp [v0] at this
      have hv0_P : ρ12.P.mulVec v0 = 0 := by
        ext ⟨i, j⟩
        simp [v0, Matrix.mulVec_single, ρ12, Osp12MatRep.tensor, irredRep, irredP, irredR]
      exact ⟨v0, hv0_ne, hv0_P, by simpa [hval] using hW_H2_eq 0 (by omega) v0 hv0_mem,
        by simpa [hval, εh] using hW_R_eq 0 v0 hv0_mem⟩
    | succ h' =>
      let Pmap : W (h' + 1) →ₗ[ℂ] W h' :=
        { toFun := fun w => ⟨ρ12.P.mulVec w.1, hW_P_maps h' w.1 w.2⟩
          map_add' := fun x y => Subtype.ext (Matrix.mulVec_add _ _ _)
          map_smul' := fun c x => Subtype.ext (Matrix.mulVec_smul _ _ _) }
      have hdim_lt : Module.finrank ℂ (W h') < Module.finrank ℂ (W (h' + 1)) := by
        rw [hW_finrank h' (by omega), hW_finrank (h' + 1) (by omega)]
        omega
      have hker_ne : LinearMap.ker Pmap ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective Pmap := LinearMap.ker_eq_bot.mp hbot
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        omega
      obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hv_ne : w.1 ≠ 0 := fun hz => hw_ne (Subtype.ext hz)
      have hv_P : ρ12.P.mulVec w.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hw_mem)
      exact ⟨w.1, hv_ne, hv_P, by simpa [hval] using hW_H2_eq (h' + 1) (by omega) w.1 w.2,
        by simpa [hval, εh] using hW_R_eq (h' + 1) w.1 w.2⟩
  choose vh hvh_ne hvh_P hvh_H2 hvh_R using hex_hwv
  have hstr : ∀ h : Fin (2 * min a b + 1),
      ∃ M : Matrix (Fin (2 * a + 1) × Fin (2 * b + 1)) (Fin (2 * (a + b - h.val) + 1)) ℂ,
        Function.Injective M.mulVec ∧
        ρ12.P * M = M * (irredRep (a + b - h.val) (εh h) (hεh h)).P ∧
        ρ12.N * M = M * (irredRep (a + b - h.val) (εh h) (hεh h)).N ∧
        ρ12.R * M = M * (irredRep (a + b - h.val) (εh h) (hεh h)).R ∧
        ρ12.H2 * M = M * (irredRep (a + b - h.val) (εh h) (hεh h)).H2 ∧
        ρ12.casimir8 * M = (εh h * (2 * ((a + b - h.val : ℕ) : ℂ) + 1)) • M :=
    fun h => highest_weight_string ρ12 (hεh h) (vh h) (hvh_ne h) (hvh_P h) (hvh_H2 h) (hvh_R h)
  choose Mh hMh_inj hMh_P hMh_N hMh_R hMh_H2 hMh_Q using hstr
  let U : Matrix (Fin (2 * a + 1) × Fin (2 * b + 1)) (TwofoldIdx a b) ℂ :=
    Matrix.of fun p q => Mh q.1 p q.2
  have hU_mulVec : ∀ x : TwofoldIdx a b → ℂ,
      U.mulVec x = ∑ h : Fin (2 * min a b + 1), (Mh h).mulVec (fun k => x ⟨h, k⟩) := fun x => by
    ext p
    simp only [U, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Fintype.sum_sigma]
  have hU_inj : Function.Injective U.mulVec := by
    intro x y hxy
    have hsub : U.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    rw [hU_mulVec] at hsub
    -- Eigenvectors of `ρ12.casimir8` with distinct eigenvalues are independent.
    let w : Fin (2 * min a b + 1) → ((Fin (2 * a + 1) × Fin (2 * b + 1)) → ℂ) :=
      fun h => (Mh h).mulVec (fun k => (x - y) ⟨h, k⟩)
    let lam : Fin (2 * min a b + 1) → ℂ :=
      fun h => εh h * (2 * ((a + b - h.val : ℕ) : ℂ) + 1)
    have hlam_inj : Function.Injective lam := by
      intro h1 h2 heq
      have hsq : lam h1 ^ 2 = lam h2 ^ 2 := congrArg (· ^ 2) heq
      have hsq' : ((2 * (a + b - h1.val) + 1 : ℕ) : ℂ) ^ 2 =
          ((2 * (a + b - h2.val) + 1 : ℕ) : ℂ) ^ 2 := by
        have hp1 : lam h1 ^ 2 = ((2 * (a + b - h1.val) + 1 : ℕ) : ℂ) ^ 2 := by
          dsimp only [lam]; rw [mul_pow, sq, hεh h1, one_mul]; push_cast; rfl
        have hp2 : lam h2 ^ 2 = ((2 * (a + b - h2.val) + 1 : ℕ) : ℂ) ^ 2 := by
          dsimp only [lam]; rw [mul_pow, sq, hεh h2, one_mul]; push_cast; rfl
        rw [← hp1, ← hp2, hsq]
      have hnat : (2 * (a + b - h1.val) + 1) * (2 * (a + b - h1.val) + 1) =
          (2 * (a + b - h2.val) + 1) * (2 * (a + b - h2.val) + 1) := by
        apply @Nat.cast_injective ℂ
        simpa [sq] using hsq'
      have h1le : h1.val ≤ a + b := by omega
      have h2le : h2.val ≤ a + b := by omega
      have hlin : 2 * (a + b - h1.val) + 1 = 2 * (a + b - h2.val) + 1 := by nlinarith
      exact Fin.ext (by omega)
    have hw_eig : ∀ h, ρ12.casimir8.mulVec (w h) = lam h • w h := fun h => by
      dsimp only [w, lam]
      rw [Matrix.mulVec_mulVec, hMh_Q h, Matrix.smul_mulVec]
    -- Filter to the subset of `h` where `w h ≠ 0`.
    have hw_zero : ∀ h, w h = 0 := by
      let S_nz := Finset.univ.filter fun h => w h ≠ 0
      have hsum_nz : ∑ h ∈ S_nz, (1 : ℂ) • w h = 0 := by
        simp only [one_smul]
        rw [← hsub]
        refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun h _ hnot => ?_
        simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        exact hnot
      have hind := linearIndependent_of_eigenvectors ρ12.casimir8
        (fun h : { h // h ∈ S_nz } => w h.1) (fun h : { h // h ∈ S_nz } => lam h.1)
        (fun u v huv => Subtype.ext (hlam_inj huv))
        (fun h => (Finset.mem_filter.mp h.2).2)
        (fun h => hw_eig h.1)
      have hsum_sub : ∑ h : { h // h ∈ S_nz }, (1 : ℂ) • w h.1 = 0 := by
        rw [Finset.univ_eq_attach]
        simpa using (Finset.sum_attach S_nz (fun h => (1 : ℂ) • w h)).trans hsum_nz
      intro h
      by_contra hne
      have hmem : h ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have h10 := (linearIndependent_iff'.mp hind) Finset.univ (fun _ => (1 : ℂ)) hsum_sub
        ⟨h, hmem⟩ (Finset.mem_univ _)
      exact one_ne_zero h10
    ext ⟨h, k⟩
    have hwk := hw_zero h
    have h0 : (fun k' => (x - y) ⟨h, k'⟩) = 0 :=
      hMh_inj h (by simpa [w, Matrix.mulVec_zero] using hwk)
    exact sub_eq_zero.mp (congrFun h0 k)
  -- An injective linear map between finite-dimensional spaces of equal dimension is a bijection.
  let linU : (TwofoldIdx a b → ℂ) →ₗ[ℂ] ((Fin (2 * a + 1) × Fin (2 * b + 1)) → ℂ) :=
    Matrix.toLin' U
  have hdim_eq : Module.finrank ℂ (TwofoldIdx a b → ℂ) =
      Module.finrank ℂ ((Fin (2 * a + 1) × Fin (2 * b + 1)) → ℂ) := by
    rw [Module.finrank_pi, Module.finrank_pi, card_twofoldIdx, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hsurj : Function.Surjective linU :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hU_inj
  let eU : (TwofoldIdx a b → ℂ) ≃ₗ[ℂ] ((Fin (2 * a + 1) × Fin (2 * b + 1)) → ℂ) :=
    LinearEquiv.ofBijective linU ⟨hU_inj, hsurj⟩
  let Uinv : Matrix (TwofoldIdx a b) (Fin (2 * a + 1) × Fin (2 * b + 1)) ℂ :=
    matOfLin eU.symm.toLinearMap
  have hU_eq : matOfLin eU.toLinearMap = U := by
    ext p q
    change (U.mulVec (Pi.single q 1)) p = U p q
    simp [Matrix.mulVec_single]
  have hUUinv : U * Uinv = 1 := by
    rw [← hU_eq, ← matOfLin_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, matOfLin_id]
  have hUinvU : Uinv * U = 1 := by
    rw [← hU_eq, ← matOfLin_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, matOfLin_id]
  have hintertwine : ∀ (A : Matrix (Fin (2 * a + 1) × Fin (2 * b + 1)) (Fin (2 * a + 1) × Fin (2 * b + 1)) ℂ)
      (B : ∀ h : Fin (2 * min a b + 1), Matrix (Fin (2 * (a + b - h.val) + 1)) (Fin (2 * (a + b - h.val) + 1)) ℂ),
      (∀ h, A * Mh h = Mh h * B h) →
      A * U = U * Matrix.of (fun p q : TwofoldIdx a b => if h : p.1 = q.1 then B p.1 p.2 (h ▸ q.2) else 0) := by
    intro A B hAB
    ext p ⟨h, k⟩
    have hL : (A * U) p ⟨h, k⟩ = (A * Mh h) p k := by
      simp [U, Matrix.mul_apply]
    have hR : (U * Matrix.of (fun p q : TwofoldIdx a b =>
        if hpq : p.1 = q.1 then B p.1 p.2 (hpq ▸ q.2) else 0)) p ⟨h, k⟩ = (Mh h * B h) p k := by
      rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single h]
      · simp [U, Matrix.mul_apply]
      · intro h' _ hh'
        refine Finset.sum_eq_zero fun l _ => ?_
        simp [dite_eq_right hh']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hL, hR, hAB h]
  exact ⟨U, Uinv, hUUinv, hUinvU,
    hintertwine ρ12.P (fun h => (irredRep (a + b - h.val) (εh h) (hεh h)).P) hMh_P,
    hintertwine ρ12.N (fun h => (irredRep (a + b - h.val) (εh h) (hεh h)).N) hMh_N,
    hintertwine ρ12.R (fun h => (irredRep (a + b - h.val) (εh h) (hεh h)).R) hMh_R,
    hintertwine ρ12.H2 (fun h => (irredRep (a + b - h.val) (εh h) (hεh h)).H2) hMh_H2⟩

/-! ## 4. Threefold Tensor Product `V_n^{⊗ 3}`, Casimirs, and Centralizer `C_n` -/

/-- Basis index type of `V_n^{⊗ 3}`: `((i, j), k)` with `i, j, k ∈ Fin (2n + 1)`. -/
abbrev TensorIdx3 (n : ℕ) := (Fin (2 * n + 1) × Fin (2 * n + 1)) × Fin (2 * n + 1)

/-- The diagonal `osp(1|2)` representation on `V_n^{⊗ 3}`. -/
def rep123 (n : ℕ) : Osp12MatRep (TensorIdx3 n) :=
  Osp12MatRep.tensor (Osp12MatRep.tensor (V_n n) (V_n n)) (V_n n)

/-- Single-site operators on `V_n^{⊗ 3}` for algebraic manipulation of Casimirs. -/
def siteP1 (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ := ((V_n n).P ⊗ₖ 1) ⊗ₖ 1
def siteN1 (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ := ((V_n n).N ⊗ₖ 1) ⊗ₖ 1
def siteR1 (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ := ((V_n n).R ⊗ₖ 1) ⊗ₖ 1

def siteP2 (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ := (1 ⊗ₖ (V_n n).P) ⊗ₖ 1
def siteN2 (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ := (1 ⊗ₖ (V_n n).N) ⊗ₖ 1
def siteR2 (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ := (1 ⊗ₖ (V_n n).R) ⊗ₖ 1

def siteP3 (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ := (1 ⊗ₖ 1) ⊗ₖ (V_n n).P
def siteN3 (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ := (1 ⊗ₖ 1) ⊗ₖ (V_n n).N
def siteR3 (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ := (1 ⊗ₖ 1) ⊗ₖ (V_n n).R

/-- Intermediate two-site Casimir `8Q_{12}` on `V_n^{⊗ 3}`. -/
def casimir12 (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  (Osp12MatRep.tensor (V_n n) (V_n n)).casimir8 ⊗ₖ 1

/-- Intermediate two-site Casimir `8Q_{23}` on `V_n^{⊗ 3}`. -/
def casimir23 (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  let P23 := siteP2 n * siteR3 n + siteP3 n
  let N23 := siteN2 n * siteR3 n + siteN3 n
  let R23 := siteR2 n * siteR3 n
  ((2 : ℂ) • (P23 * N23 - N23 * P23) + 1) * R23

/-- Intermediate two-site Casimir `8Q_{13}` on `V_n^{⊗ 3}` (coproduct convention (37)/(41)). -/
def casimir13 (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  let P13 := siteP1 n * siteR2 n * siteR3 n + siteP3 n
  let N13 := siteN1 n * siteR2 n * siteR3 n + siteN3 n
  let R13 := siteR1 n * siteR3 n
  ((2 : ℂ) • (P13 * N13 - N13 * P13) + 1) * R13

/-- Total Casimir `8Q_{123}` on `V_n^{⊗ 3}`. -/
def casimir123 (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  (rep123 n).casimir8

/-- Concrete tensor Bannai-Ito generators `X, Y, Z, ω` on `V_n^{⊗ 3}` (CFV (42)-(43)). -/
noncomputable def XMat (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  (1 / 2 : ℂ) • (1 - casimir12 n)

noncomputable def YMat (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  (1 / 2 : ℂ) • (1 - casimir23 n)

noncomputable def ZMat (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  (1 / 2 : ℂ) • (1 - casimir13 n)

noncomputable def omegaMat (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  (((2 * n + 1 : ℕ) : ℂ) / 2) • ((((2 * n + 1 : ℕ) : ℂ) • 1) + casimir123 n) - 1

/-- Graded transposition of tensor factors 1 and 2 on `V_n^{⊗ 3}`. -/
def tau12 (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  Matrix.of fun a b =>
    if a.1.1 = b.1.2 ∧ a.1.2 = b.1.1 ∧ a.2 = b.2 then (-1 : ℂ) ^ (a.1.1.val * a.1.2.val) else 0

/-- Graded transposition of tensor factors 2 and 3 on `V_n^{⊗ 3}`. -/
def tau23 (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  Matrix.of fun a b =>
    if a.1.1 = b.1.1 ∧ a.1.2 = b.2 ∧ a.2 = b.1.2 then (-1 : ℂ) ^ (a.1.2.val * a.2.val) else 0

/-- Pure two-site `osp(1|2)` representation matrices on `V_n ⊗ V_n` (definitionally equal to
`(Osp12MatRep.tensor (V_n n) (V_n n))`'s fields). -/
def rep12P (n : ℕ) :
    Matrix (Fin (2 * n + 1) × Fin (2 * n + 1)) (Fin (2 * n + 1) × Fin (2 * n + 1)) ℂ :=
  irredP n ⊗ₖ irredR n 1 + 1 ⊗ₖ irredP n

def rep12N (n : ℕ) :
    Matrix (Fin (2 * n + 1) × Fin (2 * n + 1)) (Fin (2 * n + 1) × Fin (2 * n + 1)) ℂ :=
  irredN n ⊗ₖ irredR n 1 + 1 ⊗ₖ irredN n

def rep12R (n : ℕ) :
    Matrix (Fin (2 * n + 1) × Fin (2 * n + 1)) (Fin (2 * n + 1) × Fin (2 * n + 1)) ℂ :=
  irredR n 1 ⊗ₖ irredR n 1

def rep12H2 (n : ℕ) :
    Matrix (Fin (2 * n + 1) × Fin (2 * n + 1)) (Fin (2 * n + 1) × Fin (2 * n + 1)) ℂ :=
  irredH2 n ⊗ₖ 1 + 1 ⊗ₖ irredH2 n

/-- Pure threefold diagonal `osp(1|2)` representation matrices on `V_n^{⊗ 3}`
(definitionally equal to `(rep123 n)`'s fields). -/
def rep123P (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  rep12P n ⊗ₖ irredR n 1 + 1 ⊗ₖ irredP n

def rep123N (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  rep12N n ⊗ₖ irredR n 1 + 1 ⊗ₖ irredN n

def rep123R (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  rep12R n ⊗ₖ irredR n 1

def rep123H2 (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  rep12H2 n ⊗ₖ 1 + 1 ⊗ₖ irredH2 n

/-- Pure tensor Bannai-Ito generator matrices `X, Y, Z, ω` on `V_n^{⊗ 3}` (definitionally equal
to `XMat`, `YMat`, `ZMat`, `omegaMat`, without depending on representation-proof structures). -/
noncomputable def tensorXMat (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  (1 / ((2 : ℕ) : ℂ)) •
    (1 - ((((2 : ℕ) : ℂ) • (rep12P n * rep12N n - rep12N n * rep12P n) + 1) * rep12R n) ⊗ₖ 1)

noncomputable def tensorYMat (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  let sP2 := (1 ⊗ₖ irredP n) ⊗ₖ (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)
  let sN2 := (1 ⊗ₖ irredN n) ⊗ₖ (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)
  let sR2 := (1 ⊗ₖ irredR n 1) ⊗ₖ (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)
  let sP3 := ((1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) ⊗ₖ 1) ⊗ₖ irredP n
  let sN3 := ((1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) ⊗ₖ 1) ⊗ₖ irredN n
  let sR3 := ((1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) ⊗ₖ 1) ⊗ₖ irredR n 1
  let P23 := sP2 * sR3 + sP3
  let N23 := sN2 * sR3 + sN3
  let R23 := sR2 * sR3
  (1 / ((2 : ℕ) : ℂ)) • (1 - (((2 : ℕ) : ℂ) • (P23 * N23 - N23 * P23) + 1) * R23)

noncomputable def tensorZMat (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  let sP1 := (irredP n ⊗ₖ (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)) ⊗ₖ 1
  let sN1 := (irredN n ⊗ₖ (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)) ⊗ₖ 1
  let sR1 := (irredR n 1 ⊗ₖ (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)) ⊗ₖ 1
  let sR2 := (1 ⊗ₖ irredR n 1) ⊗ₖ (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)
  let sP3 := ((1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) ⊗ₖ 1) ⊗ₖ irredP n
  let sN3 := ((1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) ⊗ₖ 1) ⊗ₖ irredN n
  let sR3 := ((1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) ⊗ₖ 1) ⊗ₖ irredR n 1
  let P13 := sP1 * sR2 * sR3 + sP3
  let N13 := sN1 * sR2 * sR3 + sN3
  let R13 := sR1 * sR3
  (1 / ((2 : ℕ) : ℂ)) • (1 - (((2 : ℕ) : ℂ) • (P13 * N13 - N13 * P13) + 1) * R13)

noncomputable def tensorOmegaMat (n : ℕ) : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ :=
  let c123 := (((2 : ℕ) : ℂ) • (rep123P n * rep123N n - rep123N n * rep123P n) + 1) * rep123R n
  (((2 * n + 1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) • ((((2 * n + 1 : ℕ) : ℂ) • 1) + c123) - 1

/-- The threefold centralizer `C_n = End_{osp(1|2)}(V_n^{⊗ 3})` as the commuting subalgebra
of `Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ`. -/
def C_n (n : ℕ) : Subalgebra ℂ (Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ) where
  carrier := { T |
    T * rep123P n = rep123P n * T ∧
    T * rep123N n = rep123N n * T ∧
    T * rep123R n = rep123R n * T ∧
    T * rep123H2 n = rep123H2 n * T }
  mul_mem' := fun {A B} hA hB =>
    ⟨Eq.trans (mul_assoc A B (rep123P n)) (Eq.trans (congrArg (A * ·) hB.1)
      (Eq.trans (mul_assoc A (rep123P n) B).symm (Eq.trans (congrArg (· * B) hA.1)
        (mul_assoc (rep123P n) A B)))),
     Eq.trans (mul_assoc A B (rep123N n)) (Eq.trans (congrArg (A * ·) hB.2.1)
      (Eq.trans (mul_assoc A (rep123N n) B).symm (Eq.trans (congrArg (· * B) hA.2.1)
        (mul_assoc (rep123N n) A B)))),
     Eq.trans (mul_assoc A B (rep123R n)) (Eq.trans (congrArg (A * ·) hB.2.2.1)
      (Eq.trans (mul_assoc A (rep123R n) B).symm (Eq.trans (congrArg (· * B) hA.2.2.1)
        (mul_assoc (rep123R n) A B)))),
     Eq.trans (mul_assoc A B (rep123H2 n)) (Eq.trans (congrArg (A * ·) hB.2.2.2)
      (Eq.trans (mul_assoc A (rep123H2 n) B).symm (Eq.trans (congrArg (· * B) hA.2.2.2)
        (mul_assoc (rep123H2 n) A B))))⟩
  one_mem' :=
    ⟨Eq.trans (one_mul (rep123P n)) (mul_one (rep123P n)).symm,
     Eq.trans (one_mul (rep123N n)) (mul_one (rep123N n)).symm,
     Eq.trans (one_mul (rep123R n)) (mul_one (rep123R n)).symm,
     Eq.trans (one_mul (rep123H2 n)) (mul_one (rep123H2 n)).symm⟩
  add_mem' := fun {A B} hA hB =>
    ⟨Eq.trans (add_mul A B (rep123P n)) (Eq.trans (congrArg₂ (· + ·) hA.1 hB.1)
      (mul_add (rep123P n) A B).symm),
     Eq.trans (add_mul A B (rep123N n)) (Eq.trans (congrArg₂ (· + ·) hA.2.1 hB.2.1)
      (mul_add (rep123N n) A B).symm),
     Eq.trans (add_mul A B (rep123R n)) (Eq.trans (congrArg₂ (· + ·) hA.2.2.1 hB.2.2.1)
      (mul_add (rep123R n) A B).symm),
     Eq.trans (add_mul A B (rep123H2 n)) (Eq.trans (congrArg₂ (· + ·) hA.2.2.2 hB.2.2.2)
      (mul_add (rep123H2 n) A B).symm)⟩
  zero_mem' :=
    ⟨Eq.trans (zero_mul (rep123P n)) (mul_zero (rep123P n)).symm,
     Eq.trans (zero_mul (rep123N n)) (mul_zero (rep123N n)).symm,
     Eq.trans (zero_mul (rep123R n)) (mul_zero (rep123R n)).symm,
     Eq.trans (zero_mul (rep123H2 n)) (mul_zero (rep123H2 n)).symm⟩
  algebraMap_mem' := fun c =>
    ⟨Algebra.commutes c (rep123P n),
     Algebra.commutes c (rep123N n),
     Algebra.commutes c (rep123R n),
     Algebra.commutes c (rep123H2 n)⟩

/-! ### Algebraic Identities for Single-Site Operators, Transpositions, and Bannai-Ito Relations -/

section SiteAlgebra

variable (n : ℕ)

-- Site-to-site commutation and single-site relations (proved uniformly via `mul_kronecker_mul`)
private theorem siteR1_sq : siteR1 n * siteR1 n = 1 := by
  simp [siteR1, kronecker_mul_kronecker, (V_n n).R_sq]

private theorem siteR2_sq : siteR2 n * siteR2 n = 1 := by
  simp [siteR2, kronecker_mul_kronecker, (V_n n).R_sq]

private theorem siteR3_sq : siteR3 n * siteR3 n = 1 := by
  simp [siteR3, kronecker_mul_kronecker, (V_n n).R_sq]

private theorem siteP1_R1 : siteP1 n * siteR1 n = -(siteR1 n * siteP1 n) := by
  simp [siteP1, siteR1, kronecker_mul_kronecker, (V_n n).PR_eq, neg_kronecker]

private theorem siteN1_R1 : siteN1 n * siteR1 n = -(siteR1 n * siteN1 n) := by
  simp [siteN1, siteR1, kronecker_mul_kronecker, (V_n n).NR_eq, neg_kronecker]

private theorem siteP2_R2 : siteP2 n * siteR2 n = -(siteR2 n * siteP2 n) := by
  simp [siteP2, siteR2, kronecker_mul_kronecker, (V_n n).PR_eq, kronecker_neg,
    neg_kronecker]

private theorem siteN2_R2 : siteN2 n * siteR2 n = -(siteR2 n * siteN2 n) := by
  simp [siteN2, siteR2, kronecker_mul_kronecker, (V_n n).NR_eq, kronecker_neg,
    neg_kronecker]

private theorem siteP3_R3 : siteP3 n * siteR3 n = -(siteR3 n * siteP3 n) := by
  simp [siteP3, siteR3, kronecker_mul_kronecker, (V_n n).PR_eq, kronecker_neg]

private theorem siteN3_R3 : siteN3 n * siteR3 n = -(siteR3 n * siteN3 n) := by
  simp [siteN3, siteR3, kronecker_mul_kronecker, (V_n n).NR_eq, kronecker_neg]

private theorem single_site_comm_eq (A B : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :
    let I : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ := 1
    ((A ⊗ₖ I) ⊗ₖ I) * ((I ⊗ₖ B) ⊗ₖ I) = ((I ⊗ₖ B) ⊗ₖ I) * ((A ⊗ₖ I) ⊗ₖ I) ∧
    ((A ⊗ₖ I) ⊗ₖ I) * ((I ⊗ₖ I) ⊗ₖ B) = ((I ⊗ₖ I) ⊗ₖ B) * ((A ⊗ₖ I) ⊗ₖ I) ∧
    ((I ⊗ₖ A) ⊗ₖ I) * ((I ⊗ₖ I) ⊗ₖ B) = ((I ⊗ₖ I) ⊗ₖ B) * ((I ⊗ₖ A) ⊗ₖ I) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [kronecker_mul_kronecker]

private theorem site_casimir_rel (P N R : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ)
    (h : ((2 : ℂ) • (P * N - N * P) + 1) * R = ((2 * n + 1 : ℕ) : ℂ) • 1)
    (hR : R * R = 1) :
    (2 : ℂ) • (P * N - N * P) + 1 = ((2 * n + 1 : ℕ) : ℂ) • R := by
  have h' := congrArg (· * R) h
  rw [Matrix.mul_assoc, hR, mul_one, smul_mul_assoc, one_mul] at h'
  exact h'

private theorem site1_casimir :
    (2 : ℂ) • (siteP1 n * siteN1 n - siteN1 n * siteP1 n) + 1 =
      ((2 * n + 1 : ℕ) : ℂ) • siteR1 n := by
  have hQ : ((2 : ℂ) • ((V_n n).P * (V_n n).N - (V_n n).N * (V_n n).P) + 1) * (V_n n).R =
      ((2 * n + 1 : ℕ) : ℂ) • 1 := by
    have := irredRep_casimir8 n 1 (mul_one 1)
    simpa [V_n, Osp12MatRep.casimir8, Nat.cast_add, Nat.cast_mul] using this
  have hQ' : ((2 : ℂ) • (siteP1 n * siteN1 n - siteN1 n * siteP1 n) + 1) * siteR1 n =
      ((2 * n + 1 : ℕ) : ℂ) • 1 := by
    have hsub : ((2 : ℂ) • (siteP1 n * siteN1 n - siteN1 n * siteP1 n) + 1) * siteR1 n =
        ((((2 : ℂ) • ((V_n n).P * (V_n n).N - (V_n n).N * (V_n n).P) + 1) * (V_n n).R) ⊗ₖ 1) ⊗ₖ 1 := by
      simp only [siteP1, siteN1, siteR1, kronecker_mul_kronecker, one_mul,
        ← Matrix.one_kronecker_one, ← Matrix.smul_kronecker, ← sub_kronecker,
        ← Matrix.add_kronecker]
    rw [hsub, hQ]
    simp [Matrix.smul_kronecker]
  exact site_casimir_rel n _ _ _ hQ' (siteR1_sq n)

private theorem neg_of_eq_neg {α : Type*} [AddGroup α] {a b : α} (h : a = -b) : b = -a := by
  rw [h, neg_neg]

private theorem site2_casimir :
    (2 : ℂ) • (siteP2 n * siteN2 n - siteN2 n * siteP2 n) + 1 =
      ((2 * n + 1 : ℕ) : ℂ) • siteR2 n := by
  have hQ : ((2 : ℂ) • ((V_n n).P * (V_n n).N - (V_n n).N * (V_n n).P) + 1) * (V_n n).R =
      ((2 * n + 1 : ℕ) : ℂ) • 1 := by
    have := irredRep_casimir8 n 1 (mul_one 1)
    simpa [V_n, Osp12MatRep.casimir8, Nat.cast_add, Nat.cast_mul] using this
  have hQ' : ((2 : ℂ) • (siteP2 n * siteN2 n - siteN2 n * siteP2 n) + 1) * siteR2 n =
      ((2 * n + 1 : ℕ) : ℂ) • 1 := by
    have hsub : ((2 : ℂ) • (siteP2 n * siteN2 n - siteN2 n * siteP2 n) + 1) * siteR2 n =
        (1 ⊗ₖ (((2 : ℂ) • ((V_n n).P * (V_n n).N - (V_n n).N * (V_n n).P) + 1) * (V_n n).R)) ⊗ₖ 1 := by
      simp only [siteP2, siteN2, siteR2, kronecker_mul_kronecker, one_mul,
        ← Matrix.one_kronecker_one]
      rw [← sub_kronecker, ← kronecker_sub, ← Matrix.smul_kronecker, ← Matrix.kronecker_smul,
        ← Matrix.add_kronecker, ← Matrix.kronecker_add, kronecker_mul_kronecker,
        kronecker_mul_kronecker, one_mul]
    rw [hsub, hQ]
    simp [Matrix.kronecker_smul, Matrix.smul_kronecker]
  exact site_casimir_rel n _ _ _ hQ' (siteR2_sq n)

private theorem site3_casimir :
    (2 : ℂ) • (siteP3 n * siteN3 n - siteN3 n * siteP3 n) + 1 =
      ((2 * n + 1 : ℕ) : ℂ) • siteR3 n := by
  have hQ : ((2 : ℂ) • ((V_n n).P * (V_n n).N - (V_n n).N * (V_n n).P) + 1) * (V_n n).R =
      ((2 * n + 1 : ℕ) : ℂ) • 1 := by
    have := irredRep_casimir8 n 1 (mul_one 1)
    simpa [V_n, Osp12MatRep.casimir8, Nat.cast_add, Nat.cast_mul] using this
  have hQ' : ((2 : ℂ) • (siteP3 n * siteN3 n - siteN3 n * siteP3 n) + 1) * siteR3 n =
      ((2 * n + 1 : ℕ) : ℂ) • 1 := by
    have hsub : ((2 : ℂ) • (siteP3 n * siteN3 n - siteN3 n * siteP3 n) + 1) * siteR3 n =
        (1 ⊗ₖ 1) ⊗ₖ (((2 : ℂ) • ((V_n n).P * (V_n n).N - (V_n n).N * (V_n n).P) + 1) * (V_n n).R) := by
      simp only [siteP3, siteN3, siteR3, kronecker_mul_kronecker, one_mul,
        ← Matrix.one_kronecker_one, ← Matrix.kronecker_smul, ← kronecker_sub,
        ← Matrix.kronecker_add]
    rw [hsub, hQ]
    simp [Matrix.kronecker_smul]
  exact site_casimir_rel n _ _ _ hQ' (siteR3_sq n)

/-- Expanded form of `8Q_{12}` in terms of single-site operators. -/
private theorem casimir12_expand :
    casimir12 n =
      ((2 * n + 1 : ℕ) : ℂ) • (siteR1 n + siteR2 n) - siteR1 n * siteR2 n +
      (4 : ℂ) • (siteN1 n * siteR1 n * siteP2 n - siteP1 n * siteR1 n * siteN2 n) := by
  have hdef : casimir12 n =
      ((2 : ℂ) • ((siteP1 n * siteR2 n + siteP2 n) * (siteN1 n * siteR2 n + siteN2 n) -
        (siteN1 n * siteR2 n + siteN2 n) * (siteP1 n * siteR2 n + siteP2 n)) + 1) *
      (siteR1 n * siteR2 n) := by
    unfold casimir12 Osp12MatRep.casimir8 Osp12MatRep.tensor
    simp only [siteP1, siteN1, siteR1, siteP2, siteN2, siteR2, kronecker_mul_kronecker,
      one_mul, mul_one, ← Matrix.one_kronecker_one, ← Matrix.add_kronecker, ← sub_kronecker,
      ← Matrix.smul_kronecker]
  rw [hdef]
  have cP1P2 := (single_site_comm_eq n (V_n n).P (V_n n).P).1
  have cP1N2 := (single_site_comm_eq n (V_n n).P (V_n n).N).1
  have cP1R2 := (single_site_comm_eq n (V_n n).P (V_n n).R).1
  have cN1P2 := (single_site_comm_eq n (V_n n).N (V_n n).P).1
  have cN1N2 := (single_site_comm_eq n (V_n n).N (V_n n).N).1
  have cN1R2 := (single_site_comm_eq n (V_n n).N (V_n n).R).1
  have cR1P2 := (single_site_comm_eq n (V_n n).R (V_n n).P).1
  have cR1N2 := (single_site_comm_eq n (V_n n).R (V_n n).N).1
  have cR1R2 := (single_site_comm_eq n (V_n n).R (V_n n).R).1
  change siteP1 n * siteP2 n = siteP2 n * siteP1 n at cP1P2
  change siteP1 n * siteN2 n = siteN2 n * siteP1 n at cP1N2
  change siteP1 n * siteR2 n = siteR2 n * siteP1 n at cP1R2
  change siteN1 n * siteP2 n = siteP2 n * siteN1 n at cN1P2
  change siteN1 n * siteN2 n = siteN2 n * siteN1 n at cN1N2
  change siteN1 n * siteR2 n = siteR2 n * siteN1 n at cN1R2
  change siteR1 n * siteP2 n = siteP2 n * siteR1 n at cR1P2
  change siteR1 n * siteN2 n = siteN2 n * siteR1 n at cR1N2
  change siteR1 n * siteR2 n = siteR2 n * siteR1 n at cR1R2
  have hcomm :
      (siteP1 n * siteR2 n + siteP2 n) * (siteN1 n * siteR2 n + siteN2 n) -
      (siteN1 n * siteR2 n + siteN2 n) * (siteP1 n * siteR2 n + siteP2 n) =
      (siteP1 n * siteN1 n - siteN1 n * siteP1 n) +
      (siteP2 n * siteN2 n - siteN2 n * siteP2 n) +
      (2 : ℂ) • (siteP1 n * siteR2 n * siteN2 n - siteN1 n * siteR2 n * siteP2 n) := by
    have t1 : siteP1 n * siteR2 n * (siteN1 n * siteR2 n) = siteP1 n * siteN1 n := by
      calc
        siteP1 n * siteR2 n * (siteN1 n * siteR2 n)
            = siteP1 n * (siteR2 n * siteN1 n) * siteR2 n := by simp only [Matrix.mul_assoc]
        _ = siteP1 n * (siteN1 n * siteR2 n) * siteR2 n := by rw [← cN1R2]
        _ = siteP1 n * siteN1 n * (siteR2 n * siteR2 n) := by simp only [Matrix.mul_assoc]
        _ = siteP1 n * siteN1 n := by rw [siteR2_sq, mul_one]
    have t2 : siteN1 n * siteR2 n * (siteP1 n * siteR2 n) = siteN1 n * siteP1 n := by
      calc
        siteN1 n * siteR2 n * (siteP1 n * siteR2 n)
            = siteN1 n * (siteR2 n * siteP1 n) * siteR2 n := by simp only [Matrix.mul_assoc]
        _ = siteN1 n * (siteP1 n * siteR2 n) * siteR2 n := by rw [← cP1R2]
        _ = siteN1 n * siteP1 n * (siteR2 n * siteR2 n) := by simp only [Matrix.mul_assoc]
        _ = siteN1 n * siteP1 n := by rw [siteR2_sq, mul_one]
    have t3 : siteN2 n * (siteP1 n * siteR2 n) = -(siteP1 n * siteR2 n * siteN2 n) := by
      calc
        siteN2 n * (siteP1 n * siteR2 n)
            = (siteN2 n * siteP1 n) * siteR2 n := by simp only [Matrix.mul_assoc]
        _ = siteP1 n * (siteN2 n * siteR2 n) := by rw [← cP1N2, Matrix.mul_assoc]
        _ = -(siteP1 n * siteR2 n * siteN2 n) := by
            rw [siteN2_R2, Matrix.mul_neg, Matrix.mul_assoc]
    have t4 : siteP2 n * (siteN1 n * siteR2 n) = -(siteN1 n * siteR2 n * siteP2 n) := by
      calc
        siteP2 n * (siteN1 n * siteR2 n)
            = (siteP2 n * siteN1 n) * siteR2 n := by simp only [Matrix.mul_assoc]
        _ = siteN1 n * (siteP2 n * siteR2 n) := by rw [← cN1P2, Matrix.mul_assoc]
        _ = -(siteN1 n * siteR2 n * siteP2 n) := by
            rw [siteP2_R2, Matrix.mul_neg, Matrix.mul_assoc]
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, t1, t2, t3, t4, two_smul ℂ]
    abel
  rw [hcomm]
  have h1 := site1_casimir n
  have h2 := site2_casimir n
  have hmid :
      (2 : ℂ) • ((siteP1 n * siteN1 n - siteN1 n * siteP1 n) +
        (siteP2 n * siteN2 n - siteN2 n * siteP2 n) +
        (2 : ℂ) • (siteP1 n * siteR2 n * siteN2 n - siteN1 n * siteR2 n * siteP2 n)) + 1 =
      ((2 * n + 1 : ℕ) : ℂ) • (siteR1 n + siteR2 n) - 1 +
      (4 : ℂ) • (siteP1 n * siteR2 n * siteN2 n - siteN1 n * siteR2 n * siteP2 n) := by
    have h4 : (2 : ℂ) • (2 : ℂ) • (siteP1 n * siteR2 n * siteN2 n - siteN1 n * siteR2 n * siteP2 n) =
        (4 : ℂ) • (siteP1 n * siteR2 n * siteN2 n - siteN1 n * siteR2 n * siteP2 n) := by
      rw [smul_smul]; norm_num
    rw [smul_add, smul_add, h4]
    have hsum12 : ((2 : ℂ) • (siteP1 n * siteN1 n - siteN1 n * siteP1 n) + 1) +
        ((2 : ℂ) • (siteP2 n * siteN2 n - siteN2 n * siteP2 n) + 1) =
        ((2 * n + 1 : ℕ) : ℂ) • (siteR1 n + siteR2 n) := by
      rw [h1, h2, smul_add]
    rw [← hsum12]; abel
  rw [hmid, add_mul, sub_mul, one_mul, smul_mul_assoc, smul_mul_assoc]
  have hRR : (siteR1 n + siteR2 n) * (siteR1 n * siteR2 n) = siteR1 n + siteR2 n := by
    rw [add_mul, ← Matrix.mul_assoc, siteR1_sq, one_mul, ← Matrix.mul_assoc, ← cR1R2,
      Matrix.mul_assoc, siteR2_sq, mul_one, add_comm]
  have hcross1 : siteP1 n * siteR2 n * siteN2 n * (siteR1 n * siteR2 n) =
      -(siteP1 n * siteR1 n * siteN2 n) := by
    calc
      siteP1 n * siteR2 n * siteN2 n * (siteR1 n * siteR2 n)
          = siteP1 n * siteR2 n * (siteN2 n * siteR1 n) * siteR2 n := by simp only [Matrix.mul_assoc]
      _ = siteP1 n * (siteR2 n * siteR1 n) * (siteN2 n * siteR2 n) := by
          rw [← cR1N2]; simp only [Matrix.mul_assoc]
      _ = siteP1 n * (siteR1 n * siteR2 n) * (-(siteR2 n * siteN2 n)) := by
          rw [← cR1R2, siteN2_R2]
      _ = -(siteP1 n * siteR1 n * (siteR2 n * siteR2 n) * siteN2 n) := by
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(siteP1 n * siteR1 n * siteN2 n) := by rw [siteR2_sq, mul_one]
  have hcross2 : siteN1 n * siteR2 n * siteP2 n * (siteR1 n * siteR2 n) =
      -(siteN1 n * siteR1 n * siteP2 n) := by
    calc
      siteN1 n * siteR2 n * siteP2 n * (siteR1 n * siteR2 n)
          = siteN1 n * siteR2 n * (siteP2 n * siteR1 n) * siteR2 n := by simp only [Matrix.mul_assoc]
      _ = siteN1 n * (siteR2 n * siteR1 n) * (siteP2 n * siteR2 n) := by
          rw [← cR1P2]; simp only [Matrix.mul_assoc]
      _ = siteN1 n * (siteR1 n * siteR2 n) * (-(siteR2 n * siteP2 n)) := by
          rw [← cR1R2, siteP2_R2]
      _ = -(siteN1 n * siteR1 n * (siteR2 n * siteR2 n) * siteP2 n) := by
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(siteN1 n * siteR1 n * siteP2 n) := by rw [siteR2_sq, mul_one]
  rw [hRR, sub_mul, hcross1, hcross2]
  congr 1
  rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg]

/-- Expanded form of `8Q_{23}` in terms of single-site operators. -/
private theorem casimir23_expand :
    casimir23 n =
      ((2 * n + 1 : ℕ) : ℂ) • (siteR2 n + siteR3 n) - siteR2 n * siteR3 n +
      (4 : ℂ) • (siteN2 n * siteR2 n * siteP3 n - siteP2 n * siteR2 n * siteN3 n) := by
  unfold casimir23
  dsimp only
  have cP2N3 := (single_site_comm_eq n (V_n n).P (V_n n).N).2.2
  have cP2R3 := (single_site_comm_eq n (V_n n).P (V_n n).R).2.2
  have cN2P3 := (single_site_comm_eq n (V_n n).N (V_n n).P).2.2
  have cN2R3 := (single_site_comm_eq n (V_n n).N (V_n n).R).2.2
  have cR2P3 := (single_site_comm_eq n (V_n n).R (V_n n).P).2.2
  have cR2N3 := (single_site_comm_eq n (V_n n).R (V_n n).N).2.2
  have cR2R3 := (single_site_comm_eq n (V_n n).R (V_n n).R).2.2
  change siteP2 n * siteN3 n = siteN3 n * siteP2 n at cP2N3
  change siteP2 n * siteR3 n = siteR3 n * siteP2 n at cP2R3
  change siteN2 n * siteP3 n = siteP3 n * siteN2 n at cN2P3
  change siteN2 n * siteR3 n = siteR3 n * siteN2 n at cN2R3
  change siteR2 n * siteP3 n = siteP3 n * siteR2 n at cR2P3
  change siteR2 n * siteN3 n = siteN3 n * siteR2 n at cR2N3
  change siteR2 n * siteR3 n = siteR3 n * siteR2 n at cR2R3
  have hcomm :
      (siteP2 n * siteR3 n + siteP3 n) * (siteN2 n * siteR3 n + siteN3 n) -
      (siteN2 n * siteR3 n + siteN3 n) * (siteP2 n * siteR3 n + siteP3 n) =
      (siteP2 n * siteN2 n - siteN2 n * siteP2 n) +
      (siteP3 n * siteN3 n - siteN3 n * siteP3 n) +
      (2 : ℂ) • (siteP2 n * siteR3 n * siteN3 n - siteN2 n * siteR3 n * siteP3 n) := by
    have t1 : siteP2 n * siteR3 n * (siteN2 n * siteR3 n) = siteP2 n * siteN2 n := by
      calc
        siteP2 n * siteR3 n * (siteN2 n * siteR3 n)
            = siteP2 n * (siteR3 n * siteN2 n) * siteR3 n := by simp only [Matrix.mul_assoc]
        _ = siteP2 n * (siteN2 n * siteR3 n) * siteR3 n := by rw [← cN2R3]
        _ = siteP2 n * siteN2 n * (siteR3 n * siteR3 n) := by simp only [Matrix.mul_assoc]
        _ = siteP2 n * siteN2 n := by rw [siteR3_sq, mul_one]
    have t2 : siteN2 n * siteR3 n * (siteP2 n * siteR3 n) = siteN2 n * siteP2 n := by
      calc
        siteN2 n * siteR3 n * (siteP2 n * siteR3 n)
            = siteN2 n * (siteR3 n * siteP2 n) * siteR3 n := by simp only [Matrix.mul_assoc]
        _ = siteN2 n * (siteP2 n * siteR3 n) * siteR3 n := by rw [← cP2R3]
        _ = siteN2 n * siteP2 n * (siteR3 n * siteR3 n) := by simp only [Matrix.mul_assoc]
        _ = siteN2 n * siteP2 n := by rw [siteR3_sq, mul_one]
    have t3 : siteN3 n * (siteP2 n * siteR3 n) = -(siteP2 n * siteR3 n * siteN3 n) := by
      calc
        siteN3 n * (siteP2 n * siteR3 n)
            = (siteN3 n * siteP2 n) * siteR3 n := by simp only [Matrix.mul_assoc]
        _ = siteP2 n * (siteN3 n * siteR3 n) := by rw [← cP2N3, Matrix.mul_assoc]
        _ = -(siteP2 n * siteR3 n * siteN3 n) := by
            rw [siteN3_R3, Matrix.mul_neg, Matrix.mul_assoc]
    have t4 : siteP3 n * (siteN2 n * siteR3 n) = -(siteN2 n * siteR3 n * siteP3 n) := by
      calc
        siteP3 n * (siteN2 n * siteR3 n)
            = (siteP3 n * siteN2 n) * siteR3 n := by simp only [Matrix.mul_assoc]
        _ = siteN2 n * (siteP3 n * siteR3 n) := by rw [← cN2P3, Matrix.mul_assoc]
        _ = -(siteN2 n * siteR3 n * siteP3 n) := by
            rw [siteP3_R3, Matrix.mul_neg, Matrix.mul_assoc]
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, t1, t2, t3, t4, two_smul ℂ]
    abel
  rw [hcomm]
  have h2 := site2_casimir n
  have h3 := site3_casimir n
  have hmid :
      (2 : ℂ) • ((siteP2 n * siteN2 n - siteN2 n * siteP2 n) +
        (siteP3 n * siteN3 n - siteN3 n * siteP3 n) +
        (2 : ℂ) • (siteP2 n * siteR3 n * siteN3 n - siteN2 n * siteR3 n * siteP3 n)) + 1 =
      ((2 * n + 1 : ℕ) : ℂ) • (siteR2 n + siteR3 n) - 1 +
      (4 : ℂ) • (siteP2 n * siteR3 n * siteN3 n - siteN2 n * siteR3 n * siteP3 n) := by
    have h4 : (2 : ℂ) • (2 : ℂ) • (siteP2 n * siteR3 n * siteN3 n - siteN2 n * siteR3 n * siteP3 n) =
        (4 : ℂ) • (siteP2 n * siteR3 n * siteN3 n - siteN2 n * siteR3 n * siteP3 n) := by
      rw [smul_smul]; norm_num
    rw [smul_add, smul_add, h4]
    have hsum23 : ((2 : ℂ) • (siteP2 n * siteN2 n - siteN2 n * siteP2 n) + 1) +
        ((2 : ℂ) • (siteP3 n * siteN3 n - siteN3 n * siteP3 n) + 1) =
        ((2 * n + 1 : ℕ) : ℂ) • (siteR2 n + siteR3 n) := by
      rw [h2, h3, smul_add]
    rw [← hsum23]; abel
  rw [hmid, add_mul, sub_mul, one_mul, smul_mul_assoc, smul_mul_assoc]
  have hRR : (siteR2 n + siteR3 n) * (siteR2 n * siteR3 n) = siteR2 n + siteR3 n := by
    rw [add_mul, ← Matrix.mul_assoc, siteR2_sq, one_mul, ← Matrix.mul_assoc, ← cR2R3,
      Matrix.mul_assoc, siteR3_sq, mul_one, add_comm]
  have hcross1 : siteP2 n * siteR3 n * siteN3 n * (siteR2 n * siteR3 n) =
      -(siteP2 n * siteR2 n * siteN3 n) := by
    calc
      siteP2 n * siteR3 n * siteN3 n * (siteR2 n * siteR3 n)
          = siteP2 n * siteR3 n * (siteN3 n * siteR2 n) * siteR3 n := by simp only [Matrix.mul_assoc]
      _ = siteP2 n * (siteR3 n * siteR2 n) * (siteN3 n * siteR3 n) := by
          rw [← cR2N3]; simp only [Matrix.mul_assoc]
      _ = siteP2 n * (siteR2 n * siteR3 n) * (-(siteR3 n * siteN3 n)) := by
          rw [← cR2R3, siteN3_R3]
      _ = -(siteP2 n * siteR2 n * (siteR3 n * siteR3 n) * siteN3 n) := by
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(siteP2 n * siteR2 n * siteN3 n) := by rw [siteR3_sq, mul_one]
  have hcross2 : siteN2 n * siteR3 n * siteP3 n * (siteR2 n * siteR3 n) =
      -(siteN2 n * siteR2 n * siteP3 n) := by
    calc
      siteN2 n * siteR3 n * siteP3 n * (siteR2 n * siteR3 n)
          = siteN2 n * siteR3 n * (siteP3 n * siteR2 n) * siteR3 n := by simp only [Matrix.mul_assoc]
      _ = siteN2 n * (siteR3 n * siteR2 n) * (siteP3 n * siteR3 n) := by
          rw [← cR2P3]; simp only [Matrix.mul_assoc]
      _ = siteN2 n * (siteR2 n * siteR3 n) * (-(siteR3 n * siteP3 n)) := by
          rw [← cR2R3, siteP3_R3]
      _ = -(siteN2 n * siteR2 n * (siteR3 n * siteR3 n) * siteP3 n) := by
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(siteN2 n * siteR2 n * siteP3 n) := by rw [siteR3_sq, mul_one]
  rw [hRR, sub_mul, hcross1, hcross2]
  congr 1
  rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg]

/-- Expanded form of `8Q_{13}` in terms of single-site operators. -/
private theorem casimir13_expand :
    casimir13 n =
      ((2 * n + 1 : ℕ) : ℂ) • (siteR1 n + siteR3 n) - siteR1 n * siteR3 n +
      (4 : ℂ) • (siteN1 n * siteR1 n * siteR2 n * siteP3 n -
        siteP1 n * siteR1 n * siteR2 n * siteN3 n) := by
  unfold casimir13
  dsimp only
  have cP1R2 := (single_site_comm_eq n (V_n n).P (V_n n).R).1
  have cN1R2 := (single_site_comm_eq n (V_n n).N (V_n n).R).1
  have cR1R2 := (single_site_comm_eq n (V_n n).R (V_n n).R).1
  have cP1N3 := (single_site_comm_eq n (V_n n).P (V_n n).N).2.1
  have cP1R3 := (single_site_comm_eq n (V_n n).P (V_n n).R).2.1
  have cN1P3 := (single_site_comm_eq n (V_n n).N (V_n n).P).2.1
  have cN1R3 := (single_site_comm_eq n (V_n n).N (V_n n).R).2.1
  have cR1P3 := (single_site_comm_eq n (V_n n).R (V_n n).P).2.1
  have cR1N3 := (single_site_comm_eq n (V_n n).R (V_n n).N).2.1
  have cR1R3 := (single_site_comm_eq n (V_n n).R (V_n n).R).2.1
  have cR2P3 := (single_site_comm_eq n (V_n n).R (V_n n).P).2.2
  have cR2N3 := (single_site_comm_eq n (V_n n).R (V_n n).N).2.2
  have cR2R3 := (single_site_comm_eq n (V_n n).R (V_n n).R).2.2
  change siteP1 n * siteR2 n = siteR2 n * siteP1 n at cP1R2
  change siteN1 n * siteR2 n = siteR2 n * siteN1 n at cN1R2
  change siteR1 n * siteR2 n = siteR2 n * siteR1 n at cR1R2
  change siteP1 n * siteN3 n = siteN3 n * siteP1 n at cP1N3
  change siteP1 n * siteR3 n = siteR3 n * siteP1 n at cP1R3
  change siteN1 n * siteP3 n = siteP3 n * siteN1 n at cN1P3
  change siteN1 n * siteR3 n = siteR3 n * siteN1 n at cN1R3
  change siteR1 n * siteP3 n = siteP3 n * siteR1 n at cR1P3
  change siteR1 n * siteN3 n = siteN3 n * siteR1 n at cR1N3
  change siteR1 n * siteR3 n = siteR3 n * siteR1 n at cR1R3
  change siteR2 n * siteP3 n = siteP3 n * siteR2 n at cR2P3
  change siteR2 n * siteN3 n = siteN3 n * siteR2 n at cR2N3
  change siteR2 n * siteR3 n = siteR3 n * siteR2 n at cR2R3
  have hcomm :
      (siteP1 n * siteR2 n * siteR3 n + siteP3 n) * (siteN1 n * siteR2 n * siteR3 n + siteN3 n) -
      (siteN1 n * siteR2 n * siteR3 n + siteN3 n) * (siteP1 n * siteR2 n * siteR3 n + siteP3 n) =
      (siteP1 n * siteN1 n - siteN1 n * siteP1 n) +
      (siteP3 n * siteN3 n - siteN3 n * siteP3 n) +
      (2 : ℂ) • (siteP1 n * siteR2 n * siteR3 n * siteN3 n -
        siteN1 n * siteR2 n * siteR3 n * siteP3 n) := by
    have t1 : siteP1 n * siteR2 n * siteR3 n * (siteN1 n * siteR2 n * siteR3 n) =
        siteP1 n * siteN1 n := by
      calc
        siteP1 n * siteR2 n * siteR3 n * (siteN1 n * siteR2 n * siteR3 n)
            = siteP1 n * siteR2 n * (siteR3 n * siteN1 n) * siteR2 n * siteR3 n := by
              simp only [Matrix.mul_assoc]
        _ = siteP1 n * (siteR2 n * siteN1 n) * (siteR3 n * siteR2 n) * siteR3 n := by
              rw [← cN1R3]; simp only [Matrix.mul_assoc]
        _ = siteP1 n * (siteN1 n * siteR2 n) * (siteR2 n * siteR3 n) * siteR3 n := by
              rw [← cN1R2, ← cR2R3]
        _ = siteP1 n * siteN1 n * (siteR2 n * siteR2 n) * (siteR3 n * siteR3 n) := by
              simp only [Matrix.mul_assoc]
        _ = siteP1 n * siteN1 n := by rw [siteR2_sq, siteR3_sq, mul_one, mul_one]
    have t2 : siteN1 n * siteR2 n * siteR3 n * (siteP1 n * siteR2 n * siteR3 n) =
        siteN1 n * siteP1 n := by
      calc
        siteN1 n * siteR2 n * siteR3 n * (siteP1 n * siteR2 n * siteR3 n)
            = siteN1 n * siteR2 n * (siteR3 n * siteP1 n) * siteR2 n * siteR3 n := by
              simp only [Matrix.mul_assoc]
        _ = siteN1 n * (siteR2 n * siteP1 n) * (siteR3 n * siteR2 n) * siteR3 n := by
              rw [← cP1R3]; simp only [Matrix.mul_assoc]
        _ = siteN1 n * (siteP1 n * siteR2 n) * (siteR2 n * siteR3 n) * siteR3 n := by
              rw [← cP1R2, ← cR2R3]
        _ = siteN1 n * siteP1 n * (siteR2 n * siteR2 n) * (siteR3 n * siteR3 n) := by
              simp only [Matrix.mul_assoc]
        _ = siteN1 n * siteP1 n := by rw [siteR2_sq, siteR3_sq, mul_one, mul_one]
    have t3 : siteN3 n * (siteP1 n * siteR2 n * siteR3 n) =
        -(siteP1 n * siteR2 n * siteR3 n * siteN3 n) := by
      calc
        siteN3 n * (siteP1 n * siteR2 n * siteR3 n)
            = (siteN3 n * siteP1 n) * siteR2 n * siteR3 n := by simp only [Matrix.mul_assoc]
        _ = siteP1 n * (siteN3 n * siteR2 n) * siteR3 n := by
            rw [← cP1N3]; simp only [Matrix.mul_assoc]
        _ = siteP1 n * siteR2 n * (siteN3 n * siteR3 n) := by
            rw [← cR2N3]; simp only [Matrix.mul_assoc]
        _ = -(siteP1 n * siteR2 n * siteR3 n * siteN3 n) := by
            rw [siteN3_R3, Matrix.mul_neg, ← Matrix.mul_assoc]
    have t4 : siteP3 n * (siteN1 n * siteR2 n * siteR3 n) =
        -(siteN1 n * siteR2 n * siteR3 n * siteP3 n) := by
      calc
        siteP3 n * (siteN1 n * siteR2 n * siteR3 n)
            = (siteP3 n * siteN1 n) * siteR2 n * siteR3 n := by simp only [Matrix.mul_assoc]
        _ = siteN1 n * (siteP3 n * siteR2 n) * siteR3 n := by
            rw [← cN1P3]; simp only [Matrix.mul_assoc]
        _ = siteN1 n * siteR2 n * (siteP3 n * siteR3 n) := by
            rw [← cR2P3]; simp only [Matrix.mul_assoc]
        _ = -(siteN1 n * siteR2 n * siteR3 n * siteP3 n) := by
            rw [siteP3_R3, Matrix.mul_neg, ← Matrix.mul_assoc]
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, t1, t2, t3, t4, two_smul ℂ]
    abel
  rw [hcomm]
  have h1 := site1_casimir n
  have h3 := site3_casimir n
  have hmid :
      (2 : ℂ) • ((siteP1 n * siteN1 n - siteN1 n * siteP1 n) +
        (siteP3 n * siteN3 n - siteN3 n * siteP3 n) +
        (2 : ℂ) • (siteP1 n * siteR2 n * siteR3 n * siteN3 n -
          siteN1 n * siteR2 n * siteR3 n * siteP3 n)) + 1 =
      ((2 * n + 1 : ℕ) : ℂ) • (siteR1 n + siteR3 n) - 1 +
      (4 : ℂ) • (siteP1 n * siteR2 n * siteR3 n * siteN3 n -
        siteN1 n * siteR2 n * siteR3 n * siteP3 n) := by
    have h4 : (2 : ℂ) • (2 : ℂ) • (siteP1 n * siteR2 n * siteR3 n * siteN3 n -
          siteN1 n * siteR2 n * siteR3 n * siteP3 n) =
        (4 : ℂ) • (siteP1 n * siteR2 n * siteR3 n * siteN3 n -
          siteN1 n * siteR2 n * siteR3 n * siteP3 n) := by
      rw [smul_smul]; norm_num
    rw [smul_add, smul_add, h4]
    have hsum13 : ((2 : ℂ) • (siteP1 n * siteN1 n - siteN1 n * siteP1 n) + 1) +
        ((2 : ℂ) • (siteP3 n * siteN3 n - siteN3 n * siteP3 n) + 1) =
        ((2 * n + 1 : ℕ) : ℂ) • (siteR1 n + siteR3 n) := by
      rw [h1, h3, smul_add]
    rw [← hsum13]; abel
  rw [hmid, add_mul, sub_mul, one_mul, smul_mul_assoc, smul_mul_assoc]
  have hRR : (siteR1 n + siteR3 n) * (siteR1 n * siteR3 n) = siteR1 n + siteR3 n := by
    rw [add_mul, ← Matrix.mul_assoc, siteR1_sq, one_mul, ← Matrix.mul_assoc, ← cR1R3,
      Matrix.mul_assoc, siteR3_sq, mul_one, add_comm]
  have hcross1 : siteP1 n * siteR2 n * siteR3 n * siteN3 n * (siteR1 n * siteR3 n) =
      -(siteP1 n * siteR1 n * siteR2 n * siteN3 n) := by
    calc
      siteP1 n * siteR2 n * siteR3 n * siteN3 n * (siteR1 n * siteR3 n)
          = siteP1 n * siteR2 n * siteR3 n * (siteN3 n * siteR1 n) * siteR3 n := by
            simp only [Matrix.mul_assoc]
      _ = siteP1 n * siteR2 n * (siteR3 n * siteR1 n) * (siteN3 n * siteR3 n) := by
            rw [← cR1N3]; simp only [Matrix.mul_assoc]
      _ = siteP1 n * (siteR2 n * siteR1 n) * siteR3 n * (-(siteR3 n * siteN3 n)) := by
            rw [← cR1R3, siteN3_R3]; simp only [Matrix.mul_assoc]
      _ = -(siteP1 n * siteR1 n * siteR2 n * (siteR3 n * siteR3 n) * siteN3 n) := by
            rw [← cR1R2]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(siteP1 n * siteR1 n * siteR2 n * siteN3 n) := by rw [siteR3_sq, mul_one]
  have hcross2 : siteN1 n * siteR2 n * siteR3 n * siteP3 n * (siteR1 n * siteR3 n) =
      -(siteN1 n * siteR1 n * siteR2 n * siteP3 n) := by
    calc
      siteN1 n * siteR2 n * siteR3 n * siteP3 n * (siteR1 n * siteR3 n)
          = siteN1 n * siteR2 n * siteR3 n * (siteP3 n * siteR1 n) * siteR3 n := by
            simp only [Matrix.mul_assoc]
      _ = siteN1 n * siteR2 n * (siteR3 n * siteR1 n) * (siteP3 n * siteR3 n) := by
            rw [← cR1P3]; simp only [Matrix.mul_assoc]
      _ = siteN1 n * (siteR2 n * siteR1 n) * siteR3 n * (-(siteR3 n * siteP3 n)) := by
            rw [← cR1R3, siteP3_R3]; simp only [Matrix.mul_assoc]
      _ = -(siteN1 n * siteR1 n * siteR2 n * (siteR3 n * siteR3 n) * siteP3 n) := by
            rw [← cR1R2]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(siteN1 n * siteR1 n * siteR2 n * siteP3 n) := by rw [siteR3_sq, mul_one]
  rw [hRR, sub_mul, hcross1, hcross2]
  congr 1
  rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg]

/-- Expanded form of `8Q_{123}` in terms of single-site operators. -/
private theorem casimir123_expand :
    casimir123 n =
      ((2 * n + 1 : ℕ) : ℂ) • (siteR2 n * siteR3 n + siteR1 n * siteR3 n + siteR1 n * siteR2 n) -
      (2 : ℂ) • (siteR1 n * siteR2 n * siteR3 n) +
      (4 : ℂ) • ((siteN1 n * siteR1 n * siteP2 n - siteP1 n * siteR1 n * siteN2 n) * siteR3 n +
        (siteN1 n * siteR1 n * siteP3 n - siteP1 n * siteR1 n * siteN3 n) +
        siteR1 n * (siteN2 n * siteR2 n * siteP3 n - siteP2 n * siteR2 n * siteN3 n)) := by
  -- Express `rep123` as `P12 * R3 + P3`, `N12 * R3 + N3`, `R12 * R3`, and reuse the
  -- two-site expansion between `(12)` and `3`.
  let P12 := siteP1 n * siteR2 n + siteP2 n
  let N12 := siteN1 n * siteR2 n + siteN2 n
  let R12 := siteR1 n * siteR2 n
  have hdef : casimir123 n =
      ((2 : ℂ) • ((P12 * siteR3 n + siteP3 n) * (N12 * siteR3 n + siteN3 n) -
        (N12 * siteR3 n + siteN3 n) * (P12 * siteR3 n + siteP3 n)) + 1) *
      (R12 * siteR3 n) := by
    have hP : (rep123 n).P = P12 * siteR3 n + siteP3 n := by
      unfold rep123 Osp12MatRep.tensor
      simp only [P12, siteP1, siteR2, siteP2, siteR3, siteP3, kronecker_mul_kronecker,
        one_mul, mul_one, ← Matrix.add_kronecker, Matrix.one_kronecker_one]
    have hN : (rep123 n).N = N12 * siteR3 n + siteN3 n := by
      unfold rep123 Osp12MatRep.tensor
      simp only [N12, siteN1, siteR2, siteN2, siteR3, siteN3, kronecker_mul_kronecker,
        one_mul, mul_one, ← Matrix.add_kronecker, Matrix.one_kronecker_one]
    have hR : (rep123 n).R = R12 * siteR3 n := by
      unfold rep123 Osp12MatRep.tensor
      simp only [R12, siteR1, siteR2, siteR3, kronecker_mul_kronecker, one_mul, mul_one]
    unfold casimir123 Osp12MatRep.casimir8
    rw [hP, hN, hR]
  have h12_cas : ((2 : ℂ) • (P12 * N12 - N12 * P12) + 1) * R12 = casimir12 n := by
    unfold casimir12 Osp12MatRep.casimir8 Osp12MatRep.tensor
    simp only [P12, N12, R12, siteP1, siteN1, siteR1, siteP2, siteN2, siteR2,
      kronecker_mul_kronecker, one_mul, mul_one, ← Matrix.one_kronecker_one,
      ← Matrix.add_kronecker, ← sub_kronecker, ← Matrix.smul_kronecker]
  have cP1P3 := (single_site_comm_eq n (V_n n).P (V_n n).P).2.1
  have cP1N3 := (single_site_comm_eq n (V_n n).P (V_n n).N).2.1
  have cP1R3 := (single_site_comm_eq n (V_n n).P (V_n n).R).2.1
  have cN1P3 := (single_site_comm_eq n (V_n n).N (V_n n).P).2.1
  have cN1N3 := (single_site_comm_eq n (V_n n).N (V_n n).N).2.1
  have cN1R3 := (single_site_comm_eq n (V_n n).N (V_n n).R).2.1
  have cR1P3 := (single_site_comm_eq n (V_n n).R (V_n n).P).2.1
  have cR1N3 := (single_site_comm_eq n (V_n n).R (V_n n).N).2.1
  have cR1R3 := (single_site_comm_eq n (V_n n).R (V_n n).R).2.1
  have cP2P3 := (single_site_comm_eq n (V_n n).P (V_n n).P).2.2
  have cP2N3 := (single_site_comm_eq n (V_n n).P (V_n n).N).2.2
  have cP2R3 := (single_site_comm_eq n (V_n n).P (V_n n).R).2.2
  have cN2P3 := (single_site_comm_eq n (V_n n).N (V_n n).P).2.2
  have cN2N3 := (single_site_comm_eq n (V_n n).N (V_n n).N).2.2
  have cN2R3 := (single_site_comm_eq n (V_n n).N (V_n n).R).2.2
  have cR2P3 := (single_site_comm_eq n (V_n n).R (V_n n).P).2.2
  have cR2N3 := (single_site_comm_eq n (V_n n).R (V_n n).N).2.2
  have cR2R3 := (single_site_comm_eq n (V_n n).R (V_n n).R).2.2
  have cP1R2 := (single_site_comm_eq n (V_n n).P (V_n n).R).1
  have cN1R2 := (single_site_comm_eq n (V_n n).N (V_n n).R).1
  have cR1P2 := (single_site_comm_eq n (V_n n).R (V_n n).P).1
  have cR1N2 := (single_site_comm_eq n (V_n n).R (V_n n).N).1
  have cR1R2 := (single_site_comm_eq n (V_n n).R (V_n n).R).1
  change siteP1 n * siteP3 n = siteP3 n * siteP1 n at cP1P3
  change siteP1 n * siteN3 n = siteN3 n * siteP1 n at cP1N3
  change siteP1 n * siteR3 n = siteR3 n * siteP1 n at cP1R3
  change siteN1 n * siteP3 n = siteP3 n * siteN1 n at cN1P3
  change siteN1 n * siteN3 n = siteN3 n * siteN1 n at cN1N3
  change siteN1 n * siteR3 n = siteR3 n * siteN1 n at cN1R3
  change siteR1 n * siteP3 n = siteP3 n * siteR1 n at cR1P3
  change siteR1 n * siteN3 n = siteN3 n * siteR1 n at cR1N3
  change siteR1 n * siteR3 n = siteR3 n * siteR1 n at cR1R3
  change siteP2 n * siteP3 n = siteP3 n * siteP2 n at cP2P3
  change siteP2 n * siteN3 n = siteN3 n * siteP2 n at cP2N3
  change siteP2 n * siteR3 n = siteR3 n * siteP2 n at cP2R3
  change siteN2 n * siteP3 n = siteP3 n * siteN2 n at cN2P3
  change siteN2 n * siteN3 n = siteN3 n * siteN2 n at cN2N3
  change siteN2 n * siteR3 n = siteR3 n * siteN2 n at cN2R3
  change siteR2 n * siteP3 n = siteP3 n * siteR2 n at cR2P3
  change siteR2 n * siteN3 n = siteN3 n * siteR2 n at cR2N3
  change siteR2 n * siteR3 n = siteR3 n * siteR2 n at cR2R3
  change siteP1 n * siteR2 n = siteR2 n * siteP1 n at cP1R2
  change siteN1 n * siteR2 n = siteR2 n * siteN1 n at cN1R2
  change siteR1 n * siteP2 n = siteP2 n * siteR1 n at cR1P2
  change siteR1 n * siteN2 n = siteN2 n * siteR1 n at cR1N2
  change siteR1 n * siteR2 n = siteR2 n * siteR1 n at cR1R2
  have cP12N3 : P12 * siteN3 n = siteN3 n * P12 := by
    dsimp only [P12]; rw [add_mul, mul_add, Matrix.mul_assoc, cR2N3, ← Matrix.mul_assoc, cP1N3,
      Matrix.mul_assoc, cP2N3]
  have cP12R3 : P12 * siteR3 n = siteR3 n * P12 := by
    dsimp only [P12]; rw [add_mul, mul_add, Matrix.mul_assoc, cR2R3, ← Matrix.mul_assoc, cP1R3,
      Matrix.mul_assoc, cP2R3]
  have cN12P3 : N12 * siteP3 n = siteP3 n * N12 := by
    dsimp only [N12]; rw [add_mul, mul_add, Matrix.mul_assoc, cR2P3, ← Matrix.mul_assoc, cN1P3,
      Matrix.mul_assoc, cN2P3]
  have cN12R3 : N12 * siteR3 n = siteR3 n * N12 := by
    dsimp only [N12]; rw [add_mul, mul_add, Matrix.mul_assoc, cR2R3, ← Matrix.mul_assoc, cN1R3,
      Matrix.mul_assoc, cN2R3]
  have cR12P3 : R12 * siteP3 n = siteP3 n * R12 := by
    dsimp only [R12]; rw [Matrix.mul_assoc, cR2P3, ← Matrix.mul_assoc, cR1P3, Matrix.mul_assoc]
  have cR12N3 : R12 * siteN3 n = siteN3 n * R12 := by
    dsimp only [R12]; rw [Matrix.mul_assoc, cR2N3, ← Matrix.mul_assoc, cR1N3, Matrix.mul_assoc]
  have cR12R3 : R12 * siteR3 n = siteR3 n * R12 := by
    dsimp only [R12]; rw [Matrix.mul_assoc, cR2R3, ← Matrix.mul_assoc, cR1R3, Matrix.mul_assoc]
  have hcomm :
      (P12 * siteR3 n + siteP3 n) * (N12 * siteR3 n + siteN3 n) -
      (N12 * siteR3 n + siteN3 n) * (P12 * siteR3 n + siteP3 n) =
      (P12 * N12 - N12 * P12) + (siteP3 n * siteN3 n - siteN3 n * siteP3 n) +
      (2 : ℂ) • (P12 * siteR3 n * siteN3 n - N12 * siteR3 n * siteP3 n) := by
    have t1 : P12 * siteR3 n * (N12 * siteR3 n) = P12 * N12 := by
      calc
        P12 * siteR3 n * (N12 * siteR3 n)
            = P12 * (siteR3 n * N12) * siteR3 n := by simp only [Matrix.mul_assoc]
        _ = P12 * (N12 * siteR3 n) * siteR3 n := by rw [← cN12R3]
        _ = P12 * N12 * (siteR3 n * siteR3 n) := by simp only [Matrix.mul_assoc]
        _ = P12 * N12 := by rw [siteR3_sq, mul_one]
    have t2 : N12 * siteR3 n * (P12 * siteR3 n) = N12 * P12 := by
      calc
        N12 * siteR3 n * (P12 * siteR3 n)
            = N12 * (siteR3 n * P12) * siteR3 n := by simp only [Matrix.mul_assoc]
        _ = N12 * (P12 * siteR3 n) * siteR3 n := by rw [← cP12R3]
        _ = N12 * P12 * (siteR3 n * siteR3 n) := by simp only [Matrix.mul_assoc]
        _ = N12 * P12 := by rw [siteR3_sq, mul_one]
    have t3 : siteN3 n * (P12 * siteR3 n) = -(P12 * siteR3 n * siteN3 n) := by
      calc
        siteN3 n * (P12 * siteR3 n) = (siteN3 n * P12) * siteR3 n := by simp only [Matrix.mul_assoc]
        _ = P12 * (siteN3 n * siteR3 n) := by rw [← cP12N3, Matrix.mul_assoc]
        _ = -(P12 * siteR3 n * siteN3 n) := by rw [siteN3_R3, Matrix.mul_neg, Matrix.mul_assoc]
    have t4 : siteP3 n * (N12 * siteR3 n) = -(N12 * siteR3 n * siteP3 n) := by
      calc
        siteP3 n * (N12 * siteR3 n) = (siteP3 n * N12) * siteR3 n := by simp only [Matrix.mul_assoc]
        _ = N12 * (siteP3 n * siteR3 n) := by rw [← cN12P3, Matrix.mul_assoc]
        _ = -(N12 * siteR3 n * siteP3 n) := by rw [siteP3_R3, Matrix.mul_neg, Matrix.mul_assoc]
    rw [add_mul (P12 * siteR3 n) (siteP3 n), mul_add, mul_add,
      add_mul (N12 * siteR3 n) (siteN3 n), mul_add, mul_add, t1, t2, t3, t4, two_smul ℂ]
    abel
  have h123_mid : casimir123 n =
      casimir12 n * siteR3 n + ((2 * n + 1 : ℕ) : ℂ) • R12 - R12 * siteR3 n +
      (4 : ℂ) • (N12 * R12 * siteP3 n - P12 * R12 * siteN3 n) := by
    rw [hdef, hcomm]
    have h4 : (2 : ℂ) • (2 : ℂ) • (P12 * siteR3 n * siteN3 n - N12 * siteR3 n * siteP3 n) =
        (4 : ℂ) • (P12 * siteR3 n * siteN3 n - N12 * siteR3 n * siteP3 n) := by
      rw [smul_smul]; norm_num
    have hsum : (2 : ℂ) • ((P12 * N12 - N12 * P12) + (siteP3 n * siteN3 n - siteN3 n * siteP3 n) +
        (2 : ℂ) • (P12 * siteR3 n * siteN3 n - N12 * siteR3 n * siteP3 n)) + 1 =
        ((2 : ℂ) • (P12 * N12 - N12 * P12) + 1) + ((2 * n + 1 : ℕ) : ℂ) • siteR3 n - 1 +
        (4 : ℂ) • (P12 * siteR3 n * siteN3 n - N12 * siteR3 n * siteP3 n) := by
      rw [smul_add, smul_add, h4, ← site3_casimir n]
      abel
    rw [hsum, add_mul, sub_mul, add_mul, one_mul, ← Matrix.mul_assoc, h12_cas,
      smul_mul_assoc, smul_mul_assoc]
    have hR3R : siteR3 n * (R12 * siteR3 n) = R12 := by
      rw [← Matrix.mul_assoc, ← cR12R3, Matrix.mul_assoc, siteR3_sq, mul_one]
    have hc1 : P12 * siteR3 n * siteN3 n * (R12 * siteR3 n) = -(P12 * R12 * siteN3 n) := by
      calc
        P12 * siteR3 n * siteN3 n * (R12 * siteR3 n)
            = P12 * siteR3 n * (siteN3 n * R12) * siteR3 n := by simp only [Matrix.mul_assoc]
        _ = P12 * (siteR3 n * R12) * (siteN3 n * siteR3 n) := by
            rw [← cR12N3]; simp only [Matrix.mul_assoc]
        _ = P12 * (R12 * siteR3 n) * (-(siteR3 n * siteN3 n)) := by
            rw [← cR12R3, siteN3_R3]
        _ = -(P12 * R12 * (siteR3 n * siteR3 n) * siteN3 n) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(P12 * R12 * siteN3 n) := by rw [siteR3_sq, mul_one]
    have hc2 : N12 * siteR3 n * siteP3 n * (R12 * siteR3 n) = -(N12 * R12 * siteP3 n) := by
      calc
        N12 * siteR3 n * siteP3 n * (R12 * siteR3 n)
            = N12 * siteR3 n * (siteP3 n * R12) * siteR3 n := by simp only [Matrix.mul_assoc]
        _ = N12 * (siteR3 n * R12) * (siteP3 n * siteR3 n) := by
            rw [← cR12P3]; simp only [Matrix.mul_assoc]
        _ = N12 * (R12 * siteR3 n) * (-(siteR3 n * siteP3 n)) := by
            rw [← cR12R3, siteP3_R3]
        _ = -(N12 * R12 * (siteR3 n * siteR3 n) * siteP3 n) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(N12 * R12 * siteP3 n) := by rw [siteR3_sq, mul_one]
    rw [hR3R, sub_mul, hc1, hc2, sub_neg_eq_add, add_comm (-(P12 * R12 * siteN3 n)),
      ← sub_eq_add_neg]
  rw [h123_mid, casimir12_expand]
  have hP12R : P12 * R12 = siteP1 n * siteR1 n + siteR1 n * siteP2 n * siteR2 n := by
    have h1 : siteP1 n * siteR2 n * (siteR1 n * siteR2 n) = siteP1 n * siteR1 n := by
      calc
        siteP1 n * siteR2 n * (siteR1 n * siteR2 n)
            = siteP1 n * (siteR2 n * siteR1 n) * siteR2 n := by simp only [Matrix.mul_assoc]
        _ = siteP1 n * siteR1 n * (siteR2 n * siteR2 n) := by
            rw [← cR1R2]; simp only [Matrix.mul_assoc]
        _ = siteP1 n * siteR1 n := by rw [siteR2_sq, mul_one]
    have h2 : siteP2 n * (siteR1 n * siteR2 n) = siteR1 n * siteP2 n * siteR2 n := by
      rw [← Matrix.mul_assoc, ← cR1P2]
    dsimp only [P12, R12]
    rw [add_mul, h1, h2]
  have hN12R : N12 * R12 = siteN1 n * siteR1 n + siteR1 n * siteN2 n * siteR2 n := by
    have h1 : siteN1 n * siteR2 n * (siteR1 n * siteR2 n) = siteN1 n * siteR1 n := by
      calc
        siteN1 n * siteR2 n * (siteR1 n * siteR2 n)
            = siteN1 n * (siteR2 n * siteR1 n) * siteR2 n := by simp only [Matrix.mul_assoc]
        _ = siteN1 n * siteR1 n * (siteR2 n * siteR2 n) := by
            rw [← cR1R2]; simp only [Matrix.mul_assoc]
        _ = siteN1 n * siteR1 n := by rw [siteR2_sq, mul_one]
    have h2 : siteN2 n * (siteR1 n * siteR2 n) = siteR1 n * siteN2 n * siteR2 n := by
      rw [← Matrix.mul_assoc, ← cR1N2]
    dsimp only [N12, R12]
    rw [add_mul, h1, h2]
  rw [hP12R, hN12R]
  dsimp only [R12]
  simp only [add_mul, sub_mul, smul_mul_assoc, mul_sub, smul_add, smul_sub,
    two_smul ℂ, Matrix.mul_assoc]
  abel

/-- Universal Bannai-Ito Casimir anticommutator:
`{8Q_{12}, 8Q_{23}} = 2q (8Q_{123}) - 2 (8Q_{13}) + 2 q^2`. -/
theorem casimir12_anticomm_casimir23 :
    casimir12 n * casimir23 n + casimir23 n * casimir12 n =
      (2 * ((2 * n + 1 : ℕ) : ℂ)) • casimir123 n - (2 : ℂ) • casimir13 n +
      (2 * ((2 * n + 1 : ℕ) : ℂ) ^ 2) • 1 := by
  let q : ℂ := ((2 * n + 1 : ℕ) : ℂ)
  let A1 := q • (siteR1 n + siteR2 n) - siteR1 n * siteR2 n
  let B1 := (4 : ℂ) • (siteN1 n * siteR1 n * siteP2 n - siteP1 n * siteR1 n * siteN2 n)
  let A2 := q • (siteR2 n + siteR3 n) - siteR2 n * siteR3 n
  let B2 := (4 : ℂ) • (siteN2 n * siteR2 n * siteP3 n - siteP2 n * siteR2 n * siteN3 n)
  have h12 : casimir12 n = A1 + B1 := casimir12_expand n
  have h23 : casimir23 n = A2 + B2 := casimir23_expand n
  have cP1P2 := (single_site_comm_eq n (V_n n).P (V_n n).P).1
  have cP1N2 := (single_site_comm_eq n (V_n n).P (V_n n).N).1
  have cP1R2 := (single_site_comm_eq n (V_n n).P (V_n n).R).1
  have cN1P2 := (single_site_comm_eq n (V_n n).N (V_n n).P).1
  have cN1N2 := (single_site_comm_eq n (V_n n).N (V_n n).N).1
  have cN1R2 := (single_site_comm_eq n (V_n n).N (V_n n).R).1
  have cR1P2 := (single_site_comm_eq n (V_n n).R (V_n n).P).1
  have cR1N2 := (single_site_comm_eq n (V_n n).R (V_n n).N).1
  have cR1R2 := (single_site_comm_eq n (V_n n).R (V_n n).R).1
  have cP1P3 := (single_site_comm_eq n (V_n n).P (V_n n).P).2.1
  have cP1N3 := (single_site_comm_eq n (V_n n).P (V_n n).N).2.1
  have cP1R3 := (single_site_comm_eq n (V_n n).P (V_n n).R).2.1
  have cN1P3 := (single_site_comm_eq n (V_n n).N (V_n n).P).2.1
  have cN1N3 := (single_site_comm_eq n (V_n n).N (V_n n).N).2.1
  have cN1R3 := (single_site_comm_eq n (V_n n).N (V_n n).R).2.1
  have cR1P3 := (single_site_comm_eq n (V_n n).R (V_n n).P).2.1
  have cR1N3 := (single_site_comm_eq n (V_n n).R (V_n n).N).2.1
  have cR1R3 := (single_site_comm_eq n (V_n n).R (V_n n).R).2.1
  have cP2P3 := (single_site_comm_eq n (V_n n).P (V_n n).P).2.2
  have cP2N3 := (single_site_comm_eq n (V_n n).P (V_n n).N).2.2
  have cP2R3 := (single_site_comm_eq n (V_n n).P (V_n n).R).2.2
  have cN2P3 := (single_site_comm_eq n (V_n n).N (V_n n).P).2.2
  have cN2N3 := (single_site_comm_eq n (V_n n).N (V_n n).N).2.2
  have cN2R3 := (single_site_comm_eq n (V_n n).N (V_n n).R).2.2
  have cR2P3 := (single_site_comm_eq n (V_n n).R (V_n n).P).2.2
  have cR2N3 := (single_site_comm_eq n (V_n n).R (V_n n).N).2.2
  have cR2R3 := (single_site_comm_eq n (V_n n).R (V_n n).R).2.2
  change siteP1 n * siteP2 n = siteP2 n * siteP1 n at cP1P2
  change siteP1 n * siteN2 n = siteN2 n * siteP1 n at cP1N2
  change siteP1 n * siteR2 n = siteR2 n * siteP1 n at cP1R2
  change siteN1 n * siteP2 n = siteP2 n * siteN1 n at cN1P2
  change siteN1 n * siteN2 n = siteN2 n * siteN1 n at cN1N2
  change siteN1 n * siteR2 n = siteR2 n * siteN1 n at cN1R2
  change siteR1 n * siteP2 n = siteP2 n * siteR1 n at cR1P2
  change siteR1 n * siteN2 n = siteN2 n * siteR1 n at cR1N2
  change siteR1 n * siteR2 n = siteR2 n * siteR1 n at cR1R2
  change siteP1 n * siteP3 n = siteP3 n * siteP1 n at cP1P3
  change siteP1 n * siteN3 n = siteN3 n * siteP1 n at cP1N3
  change siteP1 n * siteR3 n = siteR3 n * siteP1 n at cP1R3
  change siteN1 n * siteP3 n = siteP3 n * siteN1 n at cN1P3
  change siteN1 n * siteN3 n = siteN3 n * siteN1 n at cN1N3
  change siteN1 n * siteR3 n = siteR3 n * siteN1 n at cN1R3
  change siteR1 n * siteP3 n = siteP3 n * siteR1 n at cR1P3
  change siteR1 n * siteN3 n = siteN3 n * siteR1 n at cR1N3
  change siteR1 n * siteR3 n = siteR3 n * siteR1 n at cR1R3
  change siteP2 n * siteP3 n = siteP3 n * siteP2 n at cP2P3
  change siteP2 n * siteN3 n = siteN3 n * siteP2 n at cP2N3
  change siteP2 n * siteR3 n = siteR3 n * siteP2 n at cP2R3
  change siteN2 n * siteP3 n = siteP3 n * siteN2 n at cN2P3
  change siteN2 n * siteN3 n = siteN3 n * siteN2 n at cN2N3
  change siteN2 n * siteR3 n = siteR3 n * siteN2 n at cN2R3
  change siteR2 n * siteP3 n = siteP3 n * siteR2 n at cR2P3
  change siteR2 n * siteN3 n = siteN3 n * siteR2 n at cR2N3
  change siteR2 n * siteR3 n = siteR3 n * siteR2 n at cR2R3
  -- Piece 1: `{A1, A2}`
  have hAA : A1 * A2 + A2 * A1 =
      (2 * q ^ 2) • 1 +
      (2 * q ^ 2) • (siteR2 n * siteR3 n + siteR1 n * siteR3 n + siteR1 n * siteR2 n) -
      (2 * q) • (siteR1 n + siteR3 n) -
      (4 * q) • (siteR1 n * siteR2 n * siteR3 n) +
      (2 : ℂ) • (siteR1 n * siteR3 n) := by
    have hA1A2_comm : A1 * A2 = A2 * A1 := by
      dsimp only [A1, A2]
      have hR12_23 : siteR1 n * siteR2 n * (siteR2 n * siteR3 n) =
          siteR2 n * siteR3 n * (siteR1 n * siteR2 n) := by
        calc
          siteR1 n * siteR2 n * (siteR2 n * siteR3 n)
              = siteR1 n * (siteR2 n * siteR2 n) * siteR3 n := by simp only [Matrix.mul_assoc]
          _ = siteR1 n * siteR3 n := by rw [siteR2_sq, mul_one]
          _ = (siteR2 n * siteR2 n) * siteR1 n * siteR3 n := by rw [siteR2_sq, one_mul]
          _ = siteR2 n * (siteR2 n * siteR1 n) * siteR3 n := by simp only [Matrix.mul_assoc]
          _ = siteR2 n * (siteR1 n * siteR2 n) * siteR3 n := by rw [← cR1R2]
          _ = siteR2 n * siteR1 n * (siteR2 n * siteR3 n) := by simp only [Matrix.mul_assoc]
          _ = siteR2 n * siteR1 n * (siteR3 n * siteR2 n) := by rw [cR2R3]
          _ = siteR2 n * (siteR1 n * siteR3 n) * siteR2 n := by simp only [Matrix.mul_assoc]
          _ = siteR2 n * (siteR3 n * siteR1 n) * siteR2 n := by rw [cR1R3]
          _ = siteR2 n * siteR3 n * (siteR1 n * siteR2 n) := by simp only [Matrix.mul_assoc]
      have s1 : siteR1 n * (siteR2 n * siteR3 n) = siteR2 n * siteR3 n * siteR1 n := by
        rw [← Matrix.mul_assoc, cR1R2, Matrix.mul_assoc, cR1R3, ← Matrix.mul_assoc]
      have s2 : siteR2 n * (siteR2 n * siteR3 n) = siteR2 n * siteR3 n * siteR2 n := by
        rw [Matrix.mul_assoc, cR2R3, ← Matrix.mul_assoc]
      have s3 : siteR1 n * siteR2 n * siteR2 n = siteR2 n * (siteR1 n * siteR2 n) := by
        rw [← Matrix.mul_assoc, ← cR1R2, Matrix.mul_assoc]
      have s4 : siteR1 n * siteR2 n * siteR3 n = siteR3 n * (siteR1 n * siteR2 n) := by
        rw [Matrix.mul_assoc, cR2R3, ← Matrix.mul_assoc, cR1R3, Matrix.mul_assoc]
      simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
        smul_sub]
      rw [hR12_23, s1, s2, s3, s4, cR1R2, cR1R3, cR2R3]
      abel
    rw [← hA1A2_comm, ← two_smul ℂ]
    have hprod : A1 * A2 =
        (q ^ 2) • 1 + (q ^ 2) • (siteR2 n * siteR3 n + siteR1 n * siteR3 n + siteR1 n * siteR2 n) -
        q • (siteR1 n + siteR3 n) - (2 * q) • (siteR1 n * siteR2 n * siteR3 n) +
        siteR1 n * siteR3 n := by
      dsimp only [A1, A2]
      have p1 : siteR2 n * siteR2 n = 1 := siteR2_sq n
      have p2 : siteR2 n * (siteR2 n * siteR3 n) = siteR3 n := by
        rw [← Matrix.mul_assoc, siteR2_sq, one_mul]
      have p3 : siteR1 n * siteR2 n * siteR2 n = siteR1 n := by
        rw [Matrix.mul_assoc, siteR2_sq, mul_one]
      have p4 : siteR1 n * siteR2 n * (siteR2 n * siteR3 n) = siteR1 n * siteR3 n := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (siteR2 n), siteR2_sq, one_mul]
      simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        p1, p2, p3, p4, Matrix.mul_assoc, smul_add, smul_sub, smul_smul, sq]
      have h2q : (2 * q) • (siteR1 n * (siteR2 n * siteR3 n)) =
          q • (siteR1 n * (siteR2 n * siteR3 n)) + q • (siteR1 n * (siteR2 n * siteR3 n)) := by
        rw [two_mul, add_smul]
      rw [h2q]
      abel
    rw [hprod]
    simp only [smul_add, smul_sub, smul_smul]
    congr 1; congr 1; congr 1
    ring_nf
  -- Piece 2: `{A1, B2}`
  have hA1B2 : A1 * B2 + B2 * A1 =
      (8 * q) • (siteR1 n * (siteN2 n * siteR2 n * siteP3 n - siteP2 n * siteR2 n * siteN3 n)) := by
    have hR2_anti : siteR2 n * B2 + B2 * siteR2 n = 0 := by
      dsimp only [B2]
      rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
      suffices siteR2 n * (siteN2 n * siteR2 n * siteP3 n - siteP2 n * siteR2 n * siteN3 n) +
          (siteN2 n * siteR2 n * siteP3 n - siteP2 n * siteR2 n * siteN3 n) * siteR2 n = 0 by
        rw [this, smul_zero]
      have a1 : siteR2 n * (siteN2 n * siteR2 n * siteP3 n) = -(siteN2 n * siteP3 n) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, neg_of_eq_neg (siteN2_R2 n),
          Matrix.neg_mul, Matrix.mul_assoc (siteN2 n), siteR2_sq, mul_one, Matrix.neg_mul]
      have a2 : siteN2 n * siteR2 n * siteP3 n * siteR2 n = siteN2 n * siteP3 n := by
        rw [Matrix.mul_assoc (siteN2 n * siteR2 n), ← cR2P3, ← Matrix.mul_assoc,
          Matrix.mul_assoc (siteN2 n), siteR2_sq, mul_one]
      have a3 : siteR2 n * (siteP2 n * siteR2 n * siteN3 n) = -(siteP2 n * siteN3 n) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, neg_of_eq_neg (siteP2_R2 n),
          Matrix.neg_mul, Matrix.mul_assoc (siteP2 n), siteR2_sq, mul_one, Matrix.neg_mul]
      have a4 : siteP2 n * siteR2 n * siteN3 n * siteR2 n = siteP2 n * siteN3 n := by
        rw [Matrix.mul_assoc (siteP2 n * siteR2 n), ← cR2N3, ← Matrix.mul_assoc,
          Matrix.mul_assoc (siteP2 n), siteR2_sq, mul_one]
      rw [mul_sub, sub_mul, a1, a2, a3, a4]
      abel
    have hR1_comm : siteR1 n * B2 = B2 * siteR1 n := by
      have h1 : siteR1 n * (siteN2 n * siteR2 n * siteP3 n) =
          siteN2 n * siteR2 n * siteP3 n * siteR1 n := by
        calc
          siteR1 n * (siteN2 n * siteR2 n * siteP3 n)
              = (siteR1 n * siteN2 n) * siteR2 n * siteP3 n := by simp only [Matrix.mul_assoc]
          _ = siteN2 n * (siteR1 n * siteR2 n) * siteP3 n := by
              rw [cR1N2]; simp only [Matrix.mul_assoc]
          _ = siteN2 n * siteR2 n * (siteR1 n * siteP3 n) := by
              rw [cR1R2]; simp only [Matrix.mul_assoc]
          _ = siteN2 n * siteR2 n * siteP3 n * siteR1 n := by
              rw [cR1P3]; simp only [Matrix.mul_assoc]
      have h2 : siteR1 n * (siteP2 n * siteR2 n * siteN3 n) =
          siteP2 n * siteR2 n * siteN3 n * siteR1 n := by
        calc
          siteR1 n * (siteP2 n * siteR2 n * siteN3 n)
              = (siteR1 n * siteP2 n) * siteR2 n * siteN3 n := by simp only [Matrix.mul_assoc]
          _ = siteP2 n * (siteR1 n * siteR2 n) * siteN3 n := by
              rw [cR1P2]; simp only [Matrix.mul_assoc]
          _ = siteP2 n * siteR2 n * (siteR1 n * siteN3 n) := by
              rw [cR1R2]; simp only [Matrix.mul_assoc]
          _ = siteP2 n * siteR2 n * siteN3 n * siteR1 n := by
              rw [cR1N3]; simp only [Matrix.mul_assoc]
      dsimp only [B2]
      rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, h1, h2]
    have hR12_anti : siteR1 n * siteR2 n * B2 + B2 * (siteR1 n * siteR2 n) = 0 := by
      calc
        siteR1 n * siteR2 n * B2 + B2 * (siteR1 n * siteR2 n)
            = siteR1 n * (siteR2 n * B2 + B2 * siteR2 n) := by
              rw [mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hR1_comm, Matrix.mul_assoc,
                Matrix.mul_assoc]
        _ = 0 := by rw [hR2_anti, mul_zero]
    dsimp only [A1]
    calc
      (q • (siteR1 n + siteR2 n) - siteR1 n * siteR2 n) * B2 +
          B2 * (q • (siteR1 n + siteR2 n) - siteR1 n * siteR2 n)
          = q • (siteR1 n * B2 + B2 * siteR1 n) +
            q • (siteR2 n * B2 + B2 * siteR2 n) -
            (siteR1 n * siteR2 n * B2 + B2 * (siteR1 n * siteR2 n)) := by
            simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
            abel
      _ = q • (siteR1 n * B2 + siteR1 n * B2) := by
            rw [hR2_anti, hR12_anti, ← hR1_comm, smul_zero, add_zero, sub_zero]
      _ = (8 * q) • (siteR1 n * (siteN2 n * siteR2 n * siteP3 n - siteP2 n * siteR2 n * siteN3 n)) := by
            dsimp only [B2]
            rw [mul_smul_comm, ← two_smul ℂ, smul_smul, smul_smul]
            congr 1; ring
  -- Piece 3: `{B1, A2}`
  have hB1A2 : B1 * A2 + A2 * B1 =
      (8 * q) • ((siteN1 n * siteR1 n * siteP2 n - siteP1 n * siteR1 n * siteN2 n) * siteR3 n) := by
    have hR2_anti : B1 * siteR2 n + siteR2 n * B1 = 0 := by
      dsimp only [B1]
      rw [smul_mul_assoc, mul_smul_comm, ← smul_add]
      suffices (siteN1 n * siteR1 n * siteP2 n - siteP1 n * siteR1 n * siteN2 n) * siteR2 n +
          siteR2 n * (siteN1 n * siteR1 n * siteP2 n - siteP1 n * siteR1 n * siteN2 n) = 0 by
        rw [this, smul_zero]
      have a1 : siteR2 n * (siteN1 n * siteR1 n * siteP2 n) =
          -(siteN1 n * siteR1 n * siteP2 n * siteR2 n) := by
        calc
          siteR2 n * (siteN1 n * siteR1 n * siteP2 n)
              = (siteR2 n * siteN1 n) * siteR1 n * siteP2 n := by simp only [Matrix.mul_assoc]
          _ = siteN1 n * (siteR2 n * siteR1 n) * siteP2 n := by
              rw [← cN1R2]; simp only [Matrix.mul_assoc]
          _ = siteN1 n * siteR1 n * (siteR2 n * siteP2 n) := by
              rw [← cR1R2]; simp only [Matrix.mul_assoc]
          _ = -(siteN1 n * siteR1 n * siteP2 n * siteR2 n) := by
              rw [neg_of_eq_neg (siteP2_R2 n), Matrix.mul_neg, ← Matrix.mul_assoc]
      have a2 : siteR2 n * (siteP1 n * siteR1 n * siteN2 n) =
          -(siteP1 n * siteR1 n * siteN2 n * siteR2 n) := by
        calc
          siteR2 n * (siteP1 n * siteR1 n * siteN2 n)
              = (siteR2 n * siteP1 n) * siteR1 n * siteN2 n := by simp only [Matrix.mul_assoc]
          _ = siteP1 n * (siteR2 n * siteR1 n) * siteN2 n := by
              rw [← cP1R2]; simp only [Matrix.mul_assoc]
          _ = siteP1 n * siteR1 n * (siteR2 n * siteN2 n) := by
              rw [← cR1R2]; simp only [Matrix.mul_assoc]
          _ = -(siteP1 n * siteR1 n * siteN2 n * siteR2 n) := by
              rw [neg_of_eq_neg (siteN2_R2 n), Matrix.mul_neg, ← Matrix.mul_assoc]
      rw [sub_mul, mul_sub, a1, a2]
      abel
    have hR3_comm : B1 * siteR3 n = siteR3 n * B1 := by
      have h1 : siteN1 n * siteR1 n * siteP2 n * siteR3 n =
          siteR3 n * (siteN1 n * siteR1 n * siteP2 n) := by
        calc
          siteN1 n * siteR1 n * siteP2 n * siteR3 n
              = siteN1 n * siteR1 n * (siteP2 n * siteR3 n) := by simp only [Matrix.mul_assoc]
          _ = siteN1 n * (siteR1 n * siteR3 n) * siteP2 n := by
              rw [cP2R3]; simp only [Matrix.mul_assoc]
          _ = (siteN1 n * siteR3 n) * siteR1 n * siteP2 n := by
              rw [cR1R3]; simp only [Matrix.mul_assoc]
          _ = siteR3 n * (siteN1 n * siteR1 n * siteP2 n) := by
              rw [cN1R3]; simp only [Matrix.mul_assoc]
      have h2 : siteP1 n * siteR1 n * siteN2 n * siteR3 n =
          siteR3 n * (siteP1 n * siteR1 n * siteN2 n) := by
        calc
          siteP1 n * siteR1 n * siteN2 n * siteR3 n
              = siteP1 n * siteR1 n * (siteN2 n * siteR3 n) := by simp only [Matrix.mul_assoc]
          _ = siteP1 n * (siteR1 n * siteR3 n) * siteN2 n := by
              rw [cN2R3]; simp only [Matrix.mul_assoc]
          _ = (siteP1 n * siteR3 n) * siteR1 n * siteN2 n := by
              rw [cR1R3]; simp only [Matrix.mul_assoc]
          _ = siteR3 n * (siteP1 n * siteR1 n * siteN2 n) := by
              rw [cP1R3]; simp only [Matrix.mul_assoc]
      dsimp only [B1]
      rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, h1, h2]
    have hR23_anti : B1 * (siteR2 n * siteR3 n) + siteR2 n * siteR3 n * B1 = 0 := by
      calc
        B1 * (siteR2 n * siteR3 n) + siteR2 n * siteR3 n * B1
            = (B1 * siteR2 n + siteR2 n * B1) * siteR3 n := by
              rw [add_mul, Matrix.mul_assoc B1, Matrix.mul_assoc (siteR2 n),
                Matrix.mul_assoc (siteR2 n), hR3_comm]
        _ = 0 := by rw [hR2_anti, zero_mul]
    dsimp only [A2]
    calc
      B1 * (q • (siteR2 n + siteR3 n) - siteR2 n * siteR3 n) +
          (q • (siteR2 n + siteR3 n) - siteR2 n * siteR3 n) * B1
          = q • (B1 * siteR3 n + siteR3 n * B1) +
            q • (B1 * siteR2 n + siteR2 n * B1) -
            (B1 * (siteR2 n * siteR3 n) + siteR2 n * siteR3 n * B1) := by
            simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
            abel
      _ = q • (B1 * siteR3 n + B1 * siteR3 n) := by
            rw [hR2_anti, hR23_anti, ← hR3_comm, smul_zero, add_zero, sub_zero]
      _ = (8 * q) • ((siteN1 n * siteR1 n * siteP2 n - siteP1 n * siteR1 n * siteN2 n) * siteR3 n) := by
            dsimp only [B1]
            rw [smul_mul_assoc, ← two_smul ℂ, smul_smul, smul_smul]
            congr 1; ring
  -- Piece 4: `{B1, B2}`
  have hB1B2 : B1 * B2 + B2 * B1 =
      (8 * q) • (siteN1 n * siteR1 n * siteP3 n - siteP1 n * siteR1 n * siteN3 n) -
      (8 : ℂ) • (siteN1 n * siteR1 n * siteR2 n * siteP3 n -
        siteP1 n * siteR1 n * siteR2 n * siteN3 n) := by
    -- Key site-2 anticommutators
    have s2_PP : siteP2 n * (siteP2 n * siteR2 n) + siteP2 n * siteR2 n * siteP2 n = 0 := by
      rw [Matrix.mul_assoc, siteP2_R2, Matrix.mul_neg, ← Matrix.mul_assoc, neg_add_cancel]
    have s2_NN : siteN2 n * (siteN2 n * siteR2 n) + siteN2 n * siteR2 n * siteN2 n = 0 := by
      rw [Matrix.mul_assoc, siteN2_R2, Matrix.mul_neg, ← Matrix.mul_assoc, neg_add_cancel]
    have s2_PN : (2 : ℂ) • (siteP2 n * (siteN2 n * siteR2 n) + siteN2 n * siteR2 n * siteP2 n) =
        q • 1 - siteR2 n := by
      have h2 := congrArg (· * siteR2 n) (site2_casimir n)
      rw [add_mul, one_mul, smul_mul_assoc, sub_mul, smul_mul_assoc, siteR2_sq] at h2
      have hsub : siteP2 n * (siteN2 n * siteR2 n) + siteN2 n * siteR2 n * siteP2 n =
          (siteP2 n * siteN2 n - siteN2 n * siteP2 n) * siteR2 n := by
        rw [sub_mul, Matrix.mul_assoc (siteN2 n), neg_of_eq_neg (siteP2_R2 n), Matrix.mul_neg,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, sub_eq_add_neg]
      rw [hsub]
      calc
        (2 : ℂ) • ((siteP2 n * siteN2 n - siteN2 n * siteP2 n) * siteR2 n)
            = ((2 : ℂ) • (siteP2 n * siteN2 n * siteR2 n - siteN2 n * siteP2 n * siteR2 n) +
                siteR2 n) - siteR2 n := by rw [sub_mul]; abel
        _ = q • 1 - siteR2 n := by rw [h2]
    have s2_NP : (2 : ℂ) • (siteN2 n * (siteP2 n * siteR2 n) + siteP2 n * siteR2 n * siteN2 n) =
        -(q • 1 - siteR2 n) := by
      have h2 := congrArg (· * siteR2 n) (site2_casimir n)
      rw [add_mul, one_mul, smul_mul_assoc, sub_mul, smul_mul_assoc, siteR2_sq] at h2
      have hsub : siteN2 n * (siteP2 n * siteR2 n) + siteP2 n * siteR2 n * siteN2 n =
          -((siteP2 n * siteN2 n - siteN2 n * siteP2 n) * siteR2 n) := by
        rw [sub_mul, neg_sub, Matrix.mul_assoc (siteP2 n), neg_of_eq_neg (siteN2_R2 n),
          Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sub_eq_add_neg]
      rw [hsub, smul_neg]
      congr 1
      calc
        (2 : ℂ) • ((siteP2 n * siteN2 n - siteN2 n * siteP2 n) * siteR2 n)
            = ((2 : ℂ) • (siteP2 n * siteN2 n * siteR2 n - siteN2 n * siteP2 n * siteR2 n) +
                siteR2 n) - siteR2 n := by rw [sub_mul]; abel
        _ = q • 1 - siteR2 n := by rw [h2]
    -- Factor out site-1 and site-3 from `{X1 * Y2, U2 * V3}`
    have hfac : ∀ (X1 : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ)
        (Y2 U2 V3 : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ),
        X1 * Y2 = Y2 * X1 → X1 * U2 = U2 * X1 → X1 * V3 = V3 * X1 →
        Y2 * V3 = V3 * Y2 → U2 * V3 = V3 * U2 →
        (X1 * Y2) * (U2 * V3) + (U2 * V3) * (X1 * Y2) = X1 * (Y2 * U2 + U2 * Y2) * V3 := by
      intro X1 Y2 U2 V3 hXY hXU hXV hYV hUV
      calc
        (X1 * Y2) * (U2 * V3) + (U2 * V3) * (X1 * Y2)
            = X1 * (Y2 * U2) * V3 + U2 * (V3 * X1) * Y2 := by simp only [Matrix.mul_assoc]
        _ = X1 * (Y2 * U2) * V3 + (U2 * X1) * (V3 * Y2) := by
            rw [← hXV]; simp only [Matrix.mul_assoc]
        _ = X1 * (Y2 * U2) * V3 + (X1 * U2) * (Y2 * V3) := by rw [← hXU, ← hYV]
        _ = X1 * (Y2 * U2 + U2 * Y2) * V3 := by
            rw [mul_add, add_mul]; simp only [Matrix.mul_assoc]
    have hcomm_NR1 : ∀ (Z : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ),
        siteN1 n * Z = Z * siteN1 n → siteR1 n * Z = Z * siteR1 n →
        (siteN1 n * siteR1 n) * Z = Z * (siteN1 n * siteR1 n) := by
      intro Z h1 h2; rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
    have hcomm_PR1 : ∀ (Z : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ),
        siteP1 n * Z = Z * siteP1 n → siteR1 n * Z = Z * siteR1 n →
        (siteP1 n * siteR1 n) * Z = Z * (siteP1 n * siteR1 n) := by
      intro Z h1 h2; rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
    have hNR1_N2R2 : (siteN1 n * siteR1 n) * (siteN2 n * siteR2 n) =
        (siteN2 n * siteR2 n) * (siteN1 n * siteR1 n) :=
      hcomm_NR1 _ (by rw [← Matrix.mul_assoc, cN1N2, Matrix.mul_assoc, cN1R2, ← Matrix.mul_assoc])
        (by rw [← Matrix.mul_assoc, cR1N2, Matrix.mul_assoc, cR1R2, ← Matrix.mul_assoc])
    have hNR1_P2R2 : (siteN1 n * siteR1 n) * (siteP2 n * siteR2 n) =
        (siteP2 n * siteR2 n) * (siteN1 n * siteR1 n) :=
      hcomm_NR1 _ (by rw [← Matrix.mul_assoc, cN1P2, Matrix.mul_assoc, cN1R2, ← Matrix.mul_assoc])
        (by rw [← Matrix.mul_assoc, cR1P2, Matrix.mul_assoc, cR1R2, ← Matrix.mul_assoc])
    have hPR1_N2R2 : (siteP1 n * siteR1 n) * (siteN2 n * siteR2 n) =
        (siteN2 n * siteR2 n) * (siteP1 n * siteR1 n) :=
      hcomm_PR1 _ (by rw [← Matrix.mul_assoc, cP1N2, Matrix.mul_assoc, cP1R2, ← Matrix.mul_assoc])
        (by rw [← Matrix.mul_assoc, cR1N2, Matrix.mul_assoc, cR1R2, ← Matrix.mul_assoc])
    have hPR1_P2R2 : (siteP1 n * siteR1 n) * (siteP2 n * siteR2 n) =
        (siteP2 n * siteR2 n) * (siteP1 n * siteR1 n) :=
      hcomm_PR1 _ (by rw [← Matrix.mul_assoc, cP1P2, Matrix.mul_assoc, cP1R2, ← Matrix.mul_assoc])
        (by rw [← Matrix.mul_assoc, cR1P2, Matrix.mul_assoc, cR1R2, ← Matrix.mul_assoc])
    have hN2R2_P3 : (siteN2 n * siteR2 n) * siteP3 n = siteP3 n * (siteN2 n * siteR2 n) := by
      rw [Matrix.mul_assoc, cR2P3, ← Matrix.mul_assoc, cN2P3, Matrix.mul_assoc]
    have hP2R2_N3 : (siteP2 n * siteR2 n) * siteN3 n = siteN3 n * (siteP2 n * siteR2 n) := by
      rw [Matrix.mul_assoc, cR2N3, ← Matrix.mul_assoc, cP2N3, Matrix.mul_assoc]
    have t1 := hfac (siteN1 n * siteR1 n) (siteP2 n) (siteN2 n * siteR2 n) (siteP3 n)
      (hcomm_NR1 _ cN1P2 cR1P2) hNR1_N2R2 (hcomm_NR1 _ cN1P3 cR1P3) cP2P3 hN2R2_P3
    have t2 := hfac (siteN1 n * siteR1 n) (siteP2 n) (siteP2 n * siteR2 n) (siteN3 n)
      (hcomm_NR1 _ cN1P2 cR1P2) hNR1_P2R2 (hcomm_NR1 _ cN1N3 cR1N3) cP2N3 hP2R2_N3
    have t3 := hfac (siteP1 n * siteR1 n) (siteN2 n) (siteN2 n * siteR2 n) (siteP3 n)
      (hcomm_PR1 _ cP1N2 cR1N2) hPR1_N2R2 (hcomm_PR1 _ cP1P3 cR1P3) cN2P3 hN2R2_P3
    have t4 := hfac (siteP1 n * siteR1 n) (siteN2 n) (siteP2 n * siteR2 n) (siteN3 n)
      (hcomm_PR1 _ cP1N2 cR1N2) hPR1_P2R2 (hcomm_PR1 _ cP1N3 cR1N3) cN2N3 hP2R2_N3
    rw [s2_PP, mul_zero, zero_mul] at t2
    rw [s2_NN, mul_zero, zero_mul] at t3
    dsimp only [B1, B2]
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
      ← smul_add]
    have h16 : (4 : ℂ) * 4 = 8 * 2 := by norm_num
    rw [h16, ← smul_smul]
    have hexp :
        (siteN1 n * siteR1 n * siteP2 n - siteP1 n * siteR1 n * siteN2 n) *
          (siteN2 n * siteR2 n * siteP3 n - siteP2 n * siteR2 n * siteN3 n) +
        (siteN2 n * siteR2 n * siteP3 n - siteP2 n * siteR2 n * siteN3 n) *
          (siteN1 n * siteR1 n * siteP2 n - siteP1 n * siteR1 n * siteN2 n) =
        siteN1 n * siteR1 n * (siteP2 n * (siteN2 n * siteR2 n) + siteN2 n * siteR2 n * siteP2 n) *
          siteP3 n +
        siteP1 n * siteR1 n * (siteN2 n * (siteP2 n * siteR2 n) + siteP2 n * siteR2 n * siteN2 n) *
          siteN3 n := by
      rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub]
      calc
        siteN1 n * siteR1 n * siteP2 n * (siteN2 n * siteR2 n * siteP3 n) -
            siteN1 n * siteR1 n * siteP2 n * (siteP2 n * siteR2 n * siteN3 n) -
            (siteP1 n * siteR1 n * siteN2 n * (siteN2 n * siteR2 n * siteP3 n) -
              siteP1 n * siteR1 n * siteN2 n * (siteP2 n * siteR2 n * siteN3 n)) +
            (siteN2 n * siteR2 n * siteP3 n * (siteN1 n * siteR1 n * siteP2 n) -
              siteN2 n * siteR2 n * siteP3 n * (siteP1 n * siteR1 n * siteN2 n) -
              (siteP2 n * siteR2 n * siteN3 n * (siteN1 n * siteR1 n * siteP2 n) -
                siteP2 n * siteR2 n * siteN3 n * (siteP1 n * siteR1 n * siteN2 n)))
            = ((siteN1 n * siteR1 n * siteP2 n) * (siteN2 n * siteR2 n * siteP3 n) +
                (siteN2 n * siteR2 n * siteP3 n) * (siteN1 n * siteR1 n * siteP2 n)) -
              ((siteN1 n * siteR1 n * siteP2 n) * (siteP2 n * siteR2 n * siteN3 n) +
                (siteP2 n * siteR2 n * siteN3 n) * (siteN1 n * siteR1 n * siteP2 n)) -
              ((siteP1 n * siteR1 n * siteN2 n) * (siteN2 n * siteR2 n * siteP3 n) +
                (siteN2 n * siteR2 n * siteP3 n) * (siteP1 n * siteR1 n * siteN2 n)) +
              ((siteP1 n * siteR1 n * siteN2 n) * (siteP2 n * siteR2 n * siteN3 n) +
                (siteP2 n * siteR2 n * siteN3 n) * (siteP1 n * siteR1 n * siteN2 n)) := by abel
        _ = siteN1 n * siteR1 n * (siteP2 n * (siteN2 n * siteR2 n) + siteN2 n * siteR2 n * siteP2 n) *
              siteP3 n +
            siteP1 n * siteR1 n * (siteN2 n * (siteP2 n * siteR2 n) + siteP2 n * siteR2 n * siteN2 n) *
              siteN3 n := by
              rw [t1, t2, t3, t4, sub_zero, sub_zero]
    rw [hexp, smul_add, ← smul_mul_assoc, ← mul_smul_comm, s2_PN,
      ← smul_mul_assoc, ← mul_smul_comm, s2_NP]
    simp only [mul_neg, neg_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      smul_add, smul_sub, smul_neg, smul_smul, Matrix.mul_assoc]
    abel
  -- Combine all 4 pieces and compare with `2q (8Q_{123}) - 2 (8Q_{13}) + 2 q^2`!
  rw [h12, h23, casimir123_expand, casimir13_expand]
  have hsplit : (A1 + B1) * (A2 + B2) + (A2 + B2) * (A1 + B1) =
      (A1 * A2 + A2 * A1) + (A1 * B2 + B2 * A1) + (B1 * A2 + A2 * B1) + (B1 * B2 + B2 * B1) := by
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add]
    abel
  rw [hsplit, hAA, hA1B2, hB1A2, hB1B2]
  simp only [q, smul_add, smul_sub, smul_smul, sub_mul, mul_sub]
  have hq2 : (2 * ((2 * n + 1 : ℕ) : ℂ)) * ((2 * n + 1 : ℕ) : ℂ) =
      2 * ((2 * n + 1 : ℕ) : ℂ) ^ 2 := by ring
  have hq4 : (2 * ((2 * n + 1 : ℕ) : ℂ)) * 2 = 4 * ((2 * n + 1 : ℕ) : ℂ) := by ring
  have hq8 : (2 * ((2 * n + 1 : ℕ) : ℂ)) * 4 = 8 * ((2 * n + 1 : ℕ) : ℂ) := by ring
  have h24 : (2 : ℂ) * 4 = 8 := by norm_num
  rw [hq2, hq4, hq8, h24]
  abel

/-- Graded transposition involutions `τ₁₂² = 1`, `τ₂₃² = 1`. -/
theorem tau12_sq : tau12 n * tau12 n = 1 := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((j, i), k)]
  · simp only [tau12, Matrix.of_apply, and_self, ↓reduceIte]
    by_cases h1 : j = j' ∧ i = i' ∧ k = k'
    · rcases h1 with ⟨rfl, rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl, rfl⟩, ite_eq_left rfl, ← pow_add,
        show i.val * j.val + j.val * i.val = 2 * (i.val * j.val) by ring, pow_mul]
      norm_num
    · have h2 : ((i, j), k) ≠ ((i', j'), k') := fun h => by
        cases h; exact h1 ⟨rfl, rfl, rfl⟩
      rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
  · intro ⟨⟨a, b⟩, c⟩ _ hne
    simp only [tau12, Matrix.of_apply]
    rw [ite_eq_right (fun h => hne (Prod.ext (Prod.ext h.2.1.symm h.1.symm) h.2.2.symm)), zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem tau23_sq : tau23 n * tau23 n = 1 := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((i, k), j)]
  · simp only [tau23, Matrix.of_apply, and_self, ↓reduceIte]
    by_cases h1 : i = i' ∧ k = k' ∧ j = j'
    · rcases h1 with ⟨rfl, rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl, rfl⟩, ite_eq_left rfl, ← pow_add,
        show j.val * k.val + k.val * j.val = 2 * (j.val * k.val) by ring, pow_mul]
      norm_num
    · have h2 : ((i, j), k) ≠ ((i', j'), k') := fun h => by
        cases h; exact h1 ⟨rfl, rfl, rfl⟩
      rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
  · intro ⟨⟨a, b⟩, c⟩ _ hne
    simp only [tau23, Matrix.of_apply]
    rw [ite_eq_right (fun h => hne (Prod.ext (Prod.ext h.1.symm h.2.2.symm) h.2.1.symm)), zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Helper: entry formula for conjugating any matrix by `τ₁₂` or `τ₂₃`. -/
private theorem tau12_conj_apply (M : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ)
    (i j k i' j' k' : Fin (2 * n + 1)) :
    (tau12 n * M * tau12 n) ((i, j), k) ((i', j'), k') =
      (-1 : ℂ) ^ (i.val * j.val + i'.val * j'.val) * M ((j, i), k) ((j', i'), k') := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single ((j', i'), k')]
  · rw [Matrix.mul_apply, Finset.sum_eq_single ((j, i), k)]
    · simp only [tau12, Matrix.of_apply, and_self, ↓reduceIte, pow_add, mul_comm j'.val i'.val]
      ring
    · intro ⟨⟨a, b⟩, c⟩ _ hne
      simp only [tau12, Matrix.of_apply]
      rw [ite_eq_right (fun h => hne (Prod.ext (Prod.ext h.2.1.symm h.1.symm) h.2.2.symm)), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro ⟨⟨a, b⟩, c⟩ _ hne
    simp only [tau12, Matrix.of_apply]
    rw [ite_eq_right (fun h => hne (Prod.ext (Prod.ext h.1 h.2.1) h.2.2)), mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem tau23_conj_apply (M : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ)
    (i j k i' j' k' : Fin (2 * n + 1)) :
    (tau23 n * M * tau23 n) ((i, j), k) ((i', j'), k') =
      (-1 : ℂ) ^ (j.val * k.val + j'.val * k'.val) * M ((i, k), j) ((i', k'), j') := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single ((i', k'), j')]
  · rw [Matrix.mul_apply, Finset.sum_eq_single ((i, k), j)]
    · simp only [tau23, Matrix.of_apply, and_self, ↓reduceIte, pow_add, mul_comm k'.val j'.val]
      ring
    · intro ⟨⟨a, b⟩, c⟩ _ hne
      simp only [tau23, Matrix.of_apply]
      rw [ite_eq_right (fun h => hne (Prod.ext (Prod.ext h.1.symm h.2.2.symm) h.2.1.symm)), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro ⟨⟨a, b⟩, c⟩ _ hne
    simp only [tau23, Matrix.of_apply]
    rw [ite_eq_right (fun h => hne (Prod.ext (Prod.ext h.1 h.2.1) h.2.2)), mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Conjugation by an involution `τ` (`τ * τ = 1`) distributes over products and is involutive. -/
private theorem conj_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : Matrix ι ι ℂ) (hτ : τ * τ = 1) (A B : Matrix ι ι ℂ) :
    τ * (A * B) * τ = (τ * A * τ) * (τ * B * τ) := by
  calc
    τ * (A * B) * τ = τ * A * 1 * B * τ := by simp only [Matrix.mul_assoc, mul_one]
    _ = τ * A * (τ * τ) * B * τ := by rw [hτ]
    _ = (τ * A * τ) * (τ * B * τ) := by simp only [Matrix.mul_assoc]

private theorem conj_invol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : Matrix ι ι ℂ) (hτ : τ * τ = 1) (A : Matrix ι ι ℂ) :
    τ * (τ * A * τ) * τ = A := by
  calc
    τ * (τ * A * τ) * τ = (τ * τ) * A * (τ * τ) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [hτ, one_mul, mul_one]

-- Conjugation of single-site operators by `τ₁₂` and `τ₂₃`
private theorem tau12_conj_R1 : tau12 n * siteR1 n * tau12 n = siteR2 n := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  rw [tau12_conj_apply]
  simp only [siteR1, siteR2, V_n, irredRep, irredR, Matrix.kronecker_apply, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs <;> (try simp only [mul_zero, zero_mul])
  subst_vars
  rw [← two_mul, pow_mul]; norm_num

private theorem tau12_conj_R2 : tau12 n * siteR2 n * tau12 n = siteR1 n := by
  have h := congrArg (fun M => tau12 n * M * tau12 n) (tau12_conj_R1 n)
  rw [conj_invol _ (tau12_sq n)] at h
  exact h.symm

private theorem tau12_conj_R3 : tau12 n * siteR3 n * tau12 n = siteR3 n := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  rw [tau12_conj_apply]
  simp only [siteR3, V_n, irredRep, irredR, Matrix.kronecker_apply, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs <;> (try simp only [mul_zero, zero_mul])
  subst_vars; rw [← two_mul, pow_mul]; norm_num

private theorem tau12_conj_P1 : tau12 n * siteP1 n * tau12 n = siteR1 n * siteP2 n := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  rw [tau12_conj_apply]
  have hR : (siteR1 n * siteP2 n) ((i, j), k) ((i', j'), k') =
      (if i = i' then (-1 : ℂ) ^ i.val else 0) *
      (if j.val + 1 = j'.val then raiseCoeff n j'.val else 0) *
      (if k = k' then 1 else 0) := by
    simp only [siteR1, siteP2, kronecker_mul_kronecker, mul_one, one_mul, V_n, irredRep,
      irredR, irredP, Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.one_apply]
  rw [hR]
  simp only [siteP1, V_n, irredRep, irredP, Matrix.kronecker_apply, Matrix.of_apply,
    Matrix.one_apply]
  split_ifs with h1 h2 h3 <;> (try simp only [mul_zero, zero_mul])
  subst h2 h3
  rw [← h1]
  have hpow : (-1 : ℂ) ^ (i.val * j.val + i.val * (j.val + 1)) = (-1 : ℂ) ^ i.val := by
    have : i.val * j.val + i.val * (j.val + 1) = 2 * (i.val * j.val) + i.val := by ring
    rw [this, pow_add, pow_mul]; norm_num
  rw [hpow]; ring

private theorem tau12_conj_N1 : tau12 n * siteN1 n * tau12 n = siteR1 n * siteN2 n := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  rw [tau12_conj_apply]
  have hR : (siteR1 n * siteN2 n) ((i, j), k) ((i', j'), k') =
      (if i = i' then (-1 : ℂ) ^ i.val else 0) *
      (if j.val = j'.val + 1 then 1 else 0) *
      (if k = k' then 1 else 0) := by
    simp only [siteR1, siteN2, kronecker_mul_kronecker, mul_one, one_mul, V_n, irredRep,
      irredR, irredN, Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.one_apply]
  rw [hR]
  simp only [siteN1, V_n, irredRep, irredN, Matrix.kronecker_apply, Matrix.of_apply,
    Matrix.one_apply]
  split_ifs with h1 h2 h3 <;> (try simp only [mul_zero, zero_mul])
  subst h2 h3
  rw [h1]
  have hpow : (-1 : ℂ) ^ (i.val * (j'.val + 1) + i.val * j'.val) = (-1 : ℂ) ^ i.val := by
    have : i.val * (j'.val + 1) + i.val * j'.val = 2 * (i.val * j'.val) + i.val := by ring
    rw [this, pow_add, pow_mul]; norm_num
  rw [hpow]; ring

private theorem tau12_conj_P2 : tau12 n * siteP2 n * tau12 n = siteP1 n * siteR2 n := by
  have h := congrArg (fun M => tau12 n * M * tau12 n) (tau12_conj_P1 n)
  rw [conj_invol _ (tau12_sq n), conj_mul _ (tau12_sq n), tau12_conj_R1] at h
  have hmul := congrArg (siteR2 n * ·) h
  rw [← Matrix.mul_assoc, siteR2_sq, one_mul] at hmul
  rw [← hmul]
  exact ((single_site_comm_eq n (V_n n).P (V_n n).R).1).symm

private theorem tau12_conj_N2 : tau12 n * siteN2 n * tau12 n = siteN1 n * siteR2 n := by
  have h := congrArg (fun M => tau12 n * M * tau12 n) (tau12_conj_N1 n)
  rw [conj_invol _ (tau12_sq n), conj_mul _ (tau12_sq n), tau12_conj_R1] at h
  have hmul := congrArg (siteR2 n * ·) h
  rw [← Matrix.mul_assoc, siteR2_sq, one_mul] at hmul
  rw [← hmul]
  exact ((single_site_comm_eq n (V_n n).N (V_n n).R).1).symm

private theorem tau12_conj_P3 : tau12 n * siteP3 n * tau12 n = siteP3 n := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  rw [tau12_conj_apply]
  simp only [siteP3, V_n, irredRep, irredP, Matrix.kronecker_apply, Matrix.of_apply,
    Matrix.one_apply]
  split_ifs <;> (try simp only [mul_zero, zero_mul])
  subst_vars; rw [← two_mul, pow_mul]; norm_num

private theorem tau12_conj_N3 : tau12 n * siteN3 n * tau12 n = siteN3 n := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  rw [tau12_conj_apply]
  simp only [siteN3, V_n, irredRep, irredN, Matrix.kronecker_apply, Matrix.of_apply,
    Matrix.one_apply]
  split_ifs <;> (try simp only [mul_zero, zero_mul])
  subst_vars; rw [← two_mul, pow_mul]; norm_num

private theorem tau23_conj_R1 : tau23 n * siteR1 n * tau23 n = siteR1 n := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  rw [tau23_conj_apply]
  simp only [siteR1, V_n, irredRep, irredR, Matrix.kronecker_apply, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs <;> (try simp only [mul_zero, zero_mul])
  subst_vars; rw [← two_mul, pow_mul]; norm_num

private theorem tau23_conj_R2 : tau23 n * siteR2 n * tau23 n = siteR3 n := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  rw [tau23_conj_apply]
  simp only [siteR2, siteR3, V_n, irredRep, irredR, Matrix.kronecker_apply, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs <;> (try simp only [mul_zero, zero_mul])
  subst_vars; rw [← two_mul, pow_mul]; norm_num

private theorem tau23_conj_R3 : tau23 n * siteR3 n * tau23 n = siteR2 n := by
  have h := congrArg (fun M => tau23 n * M * tau23 n) (tau23_conj_R2 n)
  rw [conj_invol _ (tau23_sq n)] at h
  exact h.symm

private theorem tau23_conj_P1 : tau23 n * siteP1 n * tau23 n = siteP1 n := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  rw [tau23_conj_apply]
  simp only [siteP1, V_n, irredRep, irredP, Matrix.kronecker_apply, Matrix.of_apply,
    Matrix.one_apply]
  split_ifs <;> (try simp only [mul_zero, zero_mul])
  subst_vars; rw [← two_mul, pow_mul]; norm_num

private theorem tau23_conj_N1 : tau23 n * siteN1 n * tau23 n = siteN1 n := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  rw [tau23_conj_apply]
  simp only [siteN1, V_n, irredRep, irredN, Matrix.kronecker_apply, Matrix.of_apply,
    Matrix.one_apply]
  split_ifs <;> (try simp only [mul_zero, zero_mul])
  subst_vars; rw [← two_mul, pow_mul]; norm_num

private theorem tau23_conj_P2 : tau23 n * siteP2 n * tau23 n = siteR2 n * siteP3 n := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  rw [tau23_conj_apply]
  have hR : (siteR2 n * siteP3 n) ((i, j), k) ((i', j'), k') =
      (if i = i' then 1 else 0) *
      (if j = j' then (-1 : ℂ) ^ j.val else 0) *
      (if k.val + 1 = k'.val then raiseCoeff n k'.val else 0) := by
    simp only [siteR2, siteP3, kronecker_mul_kronecker, mul_one, one_mul, V_n, irredRep,
      irredR, irredP, Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.one_apply]
  rw [hR]
  simp only [siteP2, V_n, irredRep, irredP, Matrix.kronecker_apply, Matrix.of_apply,
    Matrix.one_apply]
  split_ifs with h1 h2 h3 <;> (try simp only [mul_zero, zero_mul])
  subst h1 h3
  rw [← h2]
  have hpow : (-1 : ℂ) ^ (j.val * k.val + j.val * (k.val + 1)) = (-1 : ℂ) ^ j.val := by
    have : j.val * k.val + j.val * (k.val + 1) = 2 * (j.val * k.val) + j.val := by ring
    rw [this, pow_add, pow_mul]; norm_num
  rw [hpow]; ring

private theorem tau23_conj_N2 : tau23 n * siteN2 n * tau23 n = siteR2 n * siteN3 n := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  rw [tau23_conj_apply]
  have hR : (siteR2 n * siteN3 n) ((i, j), k) ((i', j'), k') =
      (if i = i' then 1 else 0) *
      (if j = j' then (-1 : ℂ) ^ j.val else 0) *
      (if k.val = k'.val + 1 then 1 else 0) := by
    simp only [siteR2, siteN3, kronecker_mul_kronecker, mul_one, one_mul, V_n, irredRep,
      irredR, irredN, Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.one_apply]
  rw [hR]
  simp only [siteN2, V_n, irredRep, irredN, Matrix.kronecker_apply, Matrix.of_apply,
    Matrix.one_apply]
  split_ifs with h1 h2 h3 <;> (try simp only [mul_zero, zero_mul])
  subst h1 h3
  rw [h2]
  have hpow : (-1 : ℂ) ^ (j.val * (k'.val + 1) + j.val * k'.val) = (-1 : ℂ) ^ j.val := by
    have : j.val * (k'.val + 1) + j.val * k'.val = 2 * (j.val * k'.val) + j.val := by ring
    rw [this, pow_add, pow_mul]; norm_num
  rw [hpow]; ring

private theorem tau23_conj_P3 : tau23 n * siteP3 n * tau23 n = siteP2 n * siteR3 n := by
  have h := congrArg (fun M => tau23 n * M * tau23 n) (tau23_conj_P2 n)
  rw [conj_invol _ (tau23_sq n), conj_mul _ (tau23_sq n), tau23_conj_R2] at h
  have hmul := congrArg (siteR3 n * ·) h
  rw [← Matrix.mul_assoc, siteR3_sq, one_mul] at hmul
  rw [← hmul]
  exact ((single_site_comm_eq n (V_n n).P (V_n n).R).2.2).symm

private theorem tau23_conj_N3 : tau23 n * siteN3 n * tau23 n = siteN2 n * siteR3 n := by
  have h := congrArg (fun M => tau23 n * M * tau23 n) (tau23_conj_N2 n)
  rw [conj_invol _ (tau23_sq n), conj_mul _ (tau23_sq n), tau23_conj_R2] at h
  have hmul := congrArg (siteR3 n * ·) h
  rw [← Matrix.mul_assoc, siteR3_sq, one_mul] at hmul
  rw [← hmul]
  exact ((single_site_comm_eq n (V_n n).N (V_n n).R).2.2).symm

private theorem rep123_P_eq :
    (rep123 n).P = siteP1 n * siteR2 n * siteR3 n + siteP2 n * siteR3 n + siteP3 n := by
  unfold rep123 Osp12MatRep.tensor
  simp only [siteP1, siteR2, siteR3, siteP2, siteP3, kronecker_mul_kronecker, one_mul, mul_one,
    ← Matrix.one_kronecker_one, Matrix.add_kronecker]

private theorem rep123_N_eq :
    (rep123 n).N = siteN1 n * siteR2 n * siteR3 n + siteN2 n * siteR3 n + siteN3 n := by
  unfold rep123 Osp12MatRep.tensor
  simp only [siteN1, siteR2, siteR3, siteN2, siteN3, kronecker_mul_kronecker, one_mul, mul_one,
    ← Matrix.one_kronecker_one, Matrix.add_kronecker]

private theorem rep123_R_eq :
    (rep123 n).R = siteR1 n * siteR2 n * siteR3 n := by
  unfold rep123 Osp12MatRep.tensor
  simp only [siteR1, siteR2, siteR3, kronecker_mul_kronecker, one_mul, mul_one]

/-- Both graded transpositions `τ₁₂, τ₂₃` belong to the centralizer `C_n`. -/
theorem tau12_mem_C_n : tau12 n ∈ C_n n := by
  have hP : tau12 n * (rep123 n).P * tau12 n = (rep123 n).P := by
    rw [rep123_P_eq, mul_add, add_mul, mul_add, add_mul,
      conj_mul _ (tau12_sq n), conj_mul _ (tau12_sq n), conj_mul _ (tau12_sq n),
      tau12_conj_P1, tau12_conj_R2, tau12_conj_R3, tau12_conj_P2, tau12_conj_P3]
    have h1 : siteR1 n * siteP2 n * siteR1 n = siteP2 n := by
      have c := (single_site_comm_eq n (V_n n).R (V_n n).P).1
      change siteR1 n * siteP2 n = siteP2 n * siteR1 n at c
      rw [Matrix.mul_assoc, ← c, ← Matrix.mul_assoc, siteR1_sq, one_mul]
    rw [h1]
    abel
  have hN : tau12 n * (rep123 n).N * tau12 n = (rep123 n).N := by
    rw [rep123_N_eq, mul_add, add_mul, mul_add, add_mul,
      conj_mul _ (tau12_sq n), conj_mul _ (tau12_sq n), conj_mul _ (tau12_sq n),
      tau12_conj_N1, tau12_conj_R2, tau12_conj_R3, tau12_conj_N2, tau12_conj_N3]
    have h1 : siteR1 n * siteN2 n * siteR1 n = siteN2 n := by
      have c := (single_site_comm_eq n (V_n n).R (V_n n).N).1
      change siteR1 n * siteN2 n = siteN2 n * siteR1 n at c
      rw [Matrix.mul_assoc, ← c, ← Matrix.mul_assoc, siteR1_sq, one_mul]
    rw [h1]
    abel
  have hR : tau12 n * (rep123 n).R * tau12 n = (rep123 n).R := by
    rw [rep123_R_eq, conj_mul _ (tau12_sq n), conj_mul _ (tau12_sq n),
      tau12_conj_R1, tau12_conj_R2, tau12_conj_R3]
    have c := (single_site_comm_eq n (V_n n).R (V_n n).R).1
    change siteR1 n * siteR2 n = siteR2 n * siteR1 n at c
    rw [← c]
  have cP : tau12 n * (rep123 n).P = (rep123 n).P * tau12 n := by
    have := congrArg (· * tau12 n) hP
    simpa [Matrix.mul_assoc, tau12_sq] using this
  have cN : tau12 n * (rep123 n).N = (rep123 n).N * tau12 n := by
    have := congrArg (· * tau12 n) hN
    simpa [Matrix.mul_assoc, tau12_sq] using this
  have cR : tau12 n * (rep123 n).R = (rep123 n).R * tau12 n := by
    have := congrArg (· * tau12 n) hR
    simpa [Matrix.mul_assoc, tau12_sq] using this
  have cH2 : tau12 n * (rep123 n).H2 = (rep123 n).H2 * tau12 n := by
    have hPN : tau12 n * ((rep123 n).P * (rep123 n).N) = (rep123 n).P * (rep123 n).N * tau12 n := by
      rw [← Matrix.mul_assoc, cP, Matrix.mul_assoc, cN, ← Matrix.mul_assoc]
    have hNP : tau12 n * ((rep123 n).N * (rep123 n).P) = (rep123 n).N * (rep123 n).P * tau12 n := by
      rw [← Matrix.mul_assoc, cN, Matrix.mul_assoc, cP, ← Matrix.mul_assoc]
    rw [← (rep123 n).PN_add_NP, mul_add, add_mul, hPN, hNP]
  exact ⟨cP, cN, cR, cH2⟩

theorem tau23_mem_C_n : tau23 n ∈ C_n n := by
  have hP : tau23 n * (rep123 n).P * tau23 n = (rep123 n).P := by
    rw [rep123_P_eq, mul_add, add_mul, mul_add, add_mul,
      conj_mul _ (tau23_sq n), conj_mul _ (tau23_sq n), conj_mul _ (tau23_sq n),
      tau23_conj_P1, tau23_conj_R2, tau23_conj_R3, tau23_conj_P2, tau23_conj_P3]
    have h1 : siteR2 n * siteP3 n * siteR2 n = siteP3 n := by
      have c := (single_site_comm_eq n (V_n n).R (V_n n).P).2.2
      change siteR2 n * siteP3 n = siteP3 n * siteR2 n at c
      rw [Matrix.mul_assoc, ← c, ← Matrix.mul_assoc, siteR2_sq, one_mul]
    have c23 := (single_site_comm_eq n (V_n n).R (V_n n).R).2.2
    change siteR2 n * siteR3 n = siteR3 n * siteR2 n at c23
    rw [h1, Matrix.mul_assoc (siteP1 n), ← c23, ← Matrix.mul_assoc (siteP1 n)]
    abel
  have hN : tau23 n * (rep123 n).N * tau23 n = (rep123 n).N := by
    rw [rep123_N_eq, mul_add, add_mul, mul_add, add_mul,
      conj_mul _ (tau23_sq n), conj_mul _ (tau23_sq n), conj_mul _ (tau23_sq n),
      tau23_conj_N1, tau23_conj_R2, tau23_conj_R3, tau23_conj_N2, tau23_conj_N3]
    have h1 : siteR2 n * siteN3 n * siteR2 n = siteN3 n := by
      have c := (single_site_comm_eq n (V_n n).R (V_n n).N).2.2
      change siteR2 n * siteN3 n = siteN3 n * siteR2 n at c
      rw [Matrix.mul_assoc, ← c, ← Matrix.mul_assoc, siteR2_sq, one_mul]
    have c23 := (single_site_comm_eq n (V_n n).R (V_n n).R).2.2
    change siteR2 n * siteR3 n = siteR3 n * siteR2 n at c23
    rw [h1, Matrix.mul_assoc (siteN1 n), ← c23, ← Matrix.mul_assoc (siteN1 n)]
    abel
  have hR : tau23 n * (rep123 n).R * tau23 n = (rep123 n).R := by
    rw [rep123_R_eq, conj_mul _ (tau23_sq n), conj_mul _ (tau23_sq n),
      tau23_conj_R1, tau23_conj_R2, tau23_conj_R3]
    have c23 := (single_site_comm_eq n (V_n n).R (V_n n).R).2.2
    change siteR2 n * siteR3 n = siteR3 n * siteR2 n at c23
    rw [Matrix.mul_assoc, ← c23, ← Matrix.mul_assoc]
  have cP : tau23 n * (rep123 n).P = (rep123 n).P * tau23 n := by
    have := congrArg (· * tau23 n) hP
    simpa [Matrix.mul_assoc, tau23_sq] using this
  have cN : tau23 n * (rep123 n).N = (rep123 n).N * tau23 n := by
    have := congrArg (· * tau23 n) hN
    simpa [Matrix.mul_assoc, tau23_sq] using this
  have cR : tau23 n * (rep123 n).R = (rep123 n).R * tau23 n := by
    have := congrArg (· * tau23 n) hR
    simpa [Matrix.mul_assoc, tau23_sq] using this
  have cH2 : tau23 n * (rep123 n).H2 = (rep123 n).H2 * tau23 n := by
    have hPN : tau23 n * ((rep123 n).P * (rep123 n).N) = (rep123 n).P * (rep123 n).N * tau23 n := by
      rw [← Matrix.mul_assoc, cP, Matrix.mul_assoc, cN, ← Matrix.mul_assoc]
    have hNP : tau23 n * ((rep123 n).N * (rep123 n).P) = (rep123 n).N * (rep123 n).P * tau23 n := by
      rw [← Matrix.mul_assoc, cN, Matrix.mul_assoc, cP, ← Matrix.mul_assoc]
    rw [← (rep123 n).PN_add_NP, mul_add, add_mul, hPN, hNP]
  exact ⟨cP, cN, cR, cH2⟩

/-- Conjugation action of `τ₂₃` and `τ₁₂` on `XMat, YMat, ZMat, omegaMat`. -/
theorem tau23_conj_casimir12 : tau23 n * casimir12 n * tau23 n = casimir13 n := by
  rw [casimir12_expand, casimir13_expand]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  rw [conj_mul _ (tau23_sq n), conj_mul _ (tau23_sq n), conj_mul _ (tau23_sq n),
    conj_mul _ (tau23_sq n), conj_mul _ (tau23_sq n),
    tau23_conj_R1, tau23_conj_R2, tau23_conj_P1, tau23_conj_N1, tau23_conj_P2, tau23_conj_N2]
  simp only [Matrix.mul_assoc]

theorem tau12_conj_casimir13 : tau12 n * casimir13 n * tau12 n = casimir23 n := by
  rw [casimir13_expand, casimir23_expand]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  rw [conj_mul _ (tau12_sq n), conj_mul _ (tau12_sq n), conj_mul _ (tau12_sq n),
    conj_mul _ (tau12_sq n), conj_mul _ (tau12_sq n), conj_mul _ (tau12_sq n),
    conj_mul _ (tau12_sq n),
    tau12_conj_R1, tau12_conj_R2, tau12_conj_R3, tau12_conj_P1, tau12_conj_N1,
    tau12_conj_P3, tau12_conj_N3]
  have cR1N2 := (single_site_comm_eq n (V_n n).R (V_n n).N).1
  have cR1P2 := (single_site_comm_eq n (V_n n).R (V_n n).P).1
  have cR1R2 := (single_site_comm_eq n (V_n n).R (V_n n).R).1
  change siteR1 n * siteN2 n = siteN2 n * siteR1 n at cR1N2
  change siteR1 n * siteP2 n = siteP2 n * siteR1 n at cR1P2
  change siteR1 n * siteR2 n = siteR2 n * siteR1 n at cR1R2
  have h1 : siteR1 n * siteN2 n * siteR2 n * siteR1 n = siteN2 n * siteR2 n := by
    calc
      siteR1 n * siteN2 n * siteR2 n * siteR1 n
          = siteR1 n * siteN2 n * (siteR1 n * siteR2 n) := by rw [Matrix.mul_assoc, ← cR1R2]
      _ = (siteR1 n * siteR1 n) * siteN2 n * siteR2 n := by
          rw [← Matrix.mul_assoc (siteR1 n * siteN2 n), Matrix.mul_assoc (siteR1 n), ← cR1N2]
          simp only [Matrix.mul_assoc]
      _ = siteN2 n * siteR2 n := by rw [siteR1_sq, one_mul]
  have h2 : siteR1 n * siteP2 n * siteR2 n * siteR1 n = siteP2 n * siteR2 n := by
    calc
      siteR1 n * siteP2 n * siteR2 n * siteR1 n
          = siteR1 n * siteP2 n * (siteR1 n * siteR2 n) := by rw [Matrix.mul_assoc, ← cR1R2]
      _ = (siteR1 n * siteR1 n) * siteP2 n * siteR2 n := by
          rw [← Matrix.mul_assoc (siteR1 n * siteP2 n), Matrix.mul_assoc (siteR1 n), ← cR1P2]
          simp only [Matrix.mul_assoc]
      _ = siteP2 n * siteR2 n := by rw [siteR1_sq, one_mul]
  rw [h1, h2]

theorem tau23_conj_casimir23 : tau23 n * casimir23 n * tau23 n = casimir23 n := by
  rw [casimir23_expand]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  rw [conj_mul _ (tau23_sq n), conj_mul _ (tau23_sq n), conj_mul _ (tau23_sq n),
    conj_mul _ (tau23_sq n), conj_mul _ (tau23_sq n),
    tau23_conj_R2, tau23_conj_R3, tau23_conj_P2, tau23_conj_N2, tau23_conj_P3, tau23_conj_N3]
  have cP2R3 := (single_site_comm_eq n (V_n n).P (V_n n).R).2.2
  have cN2R3 := (single_site_comm_eq n (V_n n).N (V_n n).R).2.2
  have cR2R3 := (single_site_comm_eq n (V_n n).R (V_n n).R).2.2
  have cR2N3 := (single_site_comm_eq n (V_n n).R (V_n n).N).2.2
  have cR2P3 := (single_site_comm_eq n (V_n n).R (V_n n).P).2.2
  have cP2N3 := (single_site_comm_eq n (V_n n).P (V_n n).N).2.2
  have cN2P3 := (single_site_comm_eq n (V_n n).N (V_n n).P).2.2
  change siteP2 n * siteR3 n = siteR3 n * siteP2 n at cP2R3
  change siteN2 n * siteR3 n = siteR3 n * siteN2 n at cN2R3
  change siteR2 n * siteR3 n = siteR3 n * siteR2 n at cR2R3
  change siteR2 n * siteN3 n = siteN3 n * siteR2 n at cR2N3
  change siteR2 n * siteP3 n = siteP3 n * siteR2 n at cR2P3
  change siteP2 n * siteN3 n = siteN3 n * siteP2 n at cP2N3
  change siteN2 n * siteP3 n = siteP3 n * siteN2 n at cN2P3
  have h1 : siteR2 n * siteN3 n * siteR3 n * (siteP2 n * siteR3 n) =
      -(siteP2 n * siteR2 n * siteN3 n) := by
    calc
      siteR2 n * siteN3 n * siteR3 n * (siteP2 n * siteR3 n)
          = siteR2 n * siteN3 n * (siteR3 n * siteP2 n) * siteR3 n := by simp only [Matrix.mul_assoc]
      _ = siteR2 n * (siteN3 n * siteP2 n) * (siteR3 n * siteR3 n) := by
          rw [← cP2R3]; simp only [Matrix.mul_assoc]
      _ = (siteR2 n * siteP2 n) * siteN3 n := by
          rw [siteR3_sq, mul_one, ← cP2N3]; simp only [Matrix.mul_assoc]
        _ = -(siteP2 n * siteR2 n * siteN3 n) := by
            rw [neg_of_eq_neg (siteP2_R2 n), Matrix.neg_mul]
  have h2 : siteR2 n * siteP3 n * siteR3 n * (siteN2 n * siteR3 n) =
      -(siteN2 n * siteR2 n * siteP3 n) := by
    calc
      siteR2 n * siteP3 n * siteR3 n * (siteN2 n * siteR3 n)
          = siteR2 n * siteP3 n * (siteR3 n * siteN2 n) * siteR3 n := by simp only [Matrix.mul_assoc]
      _ = siteR2 n * (siteP3 n * siteN2 n) * (siteR3 n * siteR3 n) := by
          rw [← cN2R3]; simp only [Matrix.mul_assoc]
      _ = (siteR2 n * siteN2 n) * siteP3 n := by
          rw [siteR3_sq, mul_one, ← cN2P3]; simp only [Matrix.mul_assoc]
      _ = -(siteN2 n * siteR2 n * siteP3 n) := by
          rw [neg_of_eq_neg (siteN2_R2 n), Matrix.neg_mul]
  rw [add_comm (siteR3 n) (siteR2 n), ← cR2R3, h1, h2]
  congr 1
  rw [sub_neg_eq_add, add_comm (-(siteP2 n * siteR2 n * siteN3 n)), ← sub_eq_add_neg]

theorem tau12_conj_casimir12 : tau12 n * casimir12 n * tau12 n = casimir12 n := by
  rw [casimir12_expand]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  rw [conj_mul _ (tau12_sq n), conj_mul _ (tau12_sq n), conj_mul _ (tau12_sq n),
    conj_mul _ (tau12_sq n), conj_mul _ (tau12_sq n),
    tau12_conj_R1, tau12_conj_R2, tau12_conj_P1, tau12_conj_N1, tau12_conj_P2, tau12_conj_N2]
  have cP1R2 := (single_site_comm_eq n (V_n n).P (V_n n).R).1
  have cN1R2 := (single_site_comm_eq n (V_n n).N (V_n n).R).1
  have cR1R2 := (single_site_comm_eq n (V_n n).R (V_n n).R).1
  have cP1N2 := (single_site_comm_eq n (V_n n).P (V_n n).N).1
  have cN1P2 := (single_site_comm_eq n (V_n n).N (V_n n).P).1
  change siteP1 n * siteR2 n = siteR2 n * siteP1 n at cP1R2
  change siteN1 n * siteR2 n = siteR2 n * siteN1 n at cN1R2
  change siteR1 n * siteR2 n = siteR2 n * siteR1 n at cR1R2
  change siteP1 n * siteN2 n = siteN2 n * siteP1 n at cP1N2
  change siteN1 n * siteP2 n = siteP2 n * siteN1 n at cN1P2
  have h1 : siteR1 n * siteN2 n * siteR2 n * (siteP1 n * siteR2 n) =
      -(siteP1 n * siteR1 n * siteN2 n) := by
    calc
      siteR1 n * siteN2 n * siteR2 n * (siteP1 n * siteR2 n)
          = siteR1 n * siteN2 n * (siteR2 n * siteP1 n) * siteR2 n := by simp only [Matrix.mul_assoc]
      _ = siteR1 n * (siteN2 n * siteP1 n) * (siteR2 n * siteR2 n) := by
          rw [← cP1R2]; simp only [Matrix.mul_assoc]
      _ = (siteR1 n * siteP1 n) * siteN2 n := by
          rw [siteR2_sq, mul_one, ← cP1N2]; simp only [Matrix.mul_assoc]
      _ = -(siteP1 n * siteR1 n * siteN2 n) := by
          rw [neg_of_eq_neg (siteP1_R1 n), Matrix.neg_mul]
  have h2 : siteR1 n * siteP2 n * siteR2 n * (siteN1 n * siteR2 n) =
      -(siteN1 n * siteR1 n * siteP2 n) := by
    calc
      siteR1 n * siteP2 n * siteR2 n * (siteN1 n * siteR2 n)
          = siteR1 n * siteP2 n * (siteR2 n * siteN1 n) * siteR2 n := by simp only [Matrix.mul_assoc]
      _ = siteR1 n * (siteP2 n * siteN1 n) * (siteR2 n * siteR2 n) := by
          rw [← cN1R2]; simp only [Matrix.mul_assoc]
      _ = (siteR1 n * siteN1 n) * siteP2 n := by
          rw [siteR2_sq, mul_one, ← cN1P2]; simp only [Matrix.mul_assoc]
      _ = -(siteN1 n * siteR1 n * siteP2 n) := by
          rw [neg_of_eq_neg (siteN1_R1 n), Matrix.neg_mul]
  rw [add_comm (siteR2 n) (siteR1 n), ← cR1R2, h1, h2]
  congr 1
  rw [sub_neg_eq_add, add_comm (-(siteP1 n * siteR1 n * siteN2 n)), ← sub_eq_add_neg]

theorem tau23_conj_X : tau23 n * XMat n * tau23 n = ZMat n := by
  unfold XMat ZMat
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, tau23_sq, tau23_conj_casimir12]

theorem tau23_conj_Z : tau23 n * ZMat n * tau23 n = XMat n := by
  have h := congrArg (fun M => tau23 n * M * tau23 n) (tau23_conj_X n)
  rw [conj_invol _ (tau23_sq n)] at h
  exact h.symm

theorem tau23_conj_Y : tau23 n * YMat n * tau23 n = YMat n := by
  unfold YMat
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, tau23_sq, tau23_conj_casimir23]

theorem tau12_conj_Z : tau12 n * ZMat n * tau12 n = YMat n := by
  unfold ZMat YMat
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, tau12_sq, tau12_conj_casimir13]

theorem tau12_conj_Y : tau12 n * YMat n * tau12 n = ZMat n := by
  have h := congrArg (fun M => tau12 n * M * tau12 n) (tau12_conj_Z n)
  rw [conj_invol _ (tau12_sq n)] at h
  exact h.symm

theorem tau12_conj_X : tau12 n * XMat n * tau12 n = XMat n := by
  unfold XMat
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, tau12_sq, tau12_conj_casimir12]

/-- Any element of `C_n` commutes with `casimir123 n` and `omegaMat n`. -/
theorem mem_C_n_comm_casimir123 {T : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ} (hT : T ∈ C_n n) :
    T * casimir123 n = casimir123 n * T := by
  change T * (rep123 n).P = (rep123 n).P * T ∧ T * (rep123 n).N = (rep123 n).N * T ∧
    T * (rep123 n).R = (rep123 n).R * T ∧ T * (rep123 n).H2 = (rep123 n).H2 * T at hT
  rcases hT with ⟨hP, hN, hR, _⟩
  have hPN : T * (rep123 n).P * (rep123 n).N = (rep123 n).P * (rep123 n).N * T := by
    rw [hP, Matrix.mul_assoc, hN, ← Matrix.mul_assoc]
  have hNP : T * (rep123 n).N * (rep123 n).P = (rep123 n).N * (rep123 n).P * T := by
    rw [hN, Matrix.mul_assoc, hP, ← Matrix.mul_assoc]
  unfold casimir123 Osp12MatRep.casimir8
  calc
    T * (((2 : ℂ) • ((rep123 n).P * (rep123 n).N - (rep123 n).N * (rep123 n).P) + 1) *
        (rep123 n).R)
        = (T * ((2 : ℂ) • ((rep123 n).P * (rep123 n).N - (rep123 n).N * (rep123 n).P) + 1)) *
            (rep123 n).R := by rw [Matrix.mul_assoc]
    _ = ((2 : ℂ) • (T * (rep123 n).P * (rep123 n).N - T * (rep123 n).N * (rep123 n).P) + T) *
          (rep123 n).R := by
          rw [mul_add, mul_one, mul_smul_comm, mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = ((2 : ℂ) • ((rep123 n).P * (rep123 n).N * T - (rep123 n).N * (rep123 n).P * T) + T) *
          (rep123 n).R := by rw [hPN, hNP]
    _ = (((2 : ℂ) • ((rep123 n).P * (rep123 n).N - (rep123 n).N * (rep123 n).P) + 1) * T) *
          (rep123 n).R := by
          conv_rhs => rw [add_mul, one_mul, smul_mul_assoc, sub_mul]
    _ = (((2 : ℂ) • ((rep123 n).P * (rep123 n).N - (rep123 n).N * (rep123 n).P) + 1) *
          (rep123 n).R) * T := by rw [Matrix.mul_assoc, hR, ← Matrix.mul_assoc]

theorem mem_C_n_comm_omega {T : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ} (hT : T ∈ C_n n) :
    T * omegaMat n = omegaMat n * T := by
  unfold omegaMat
  rw [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mem_C_n_comm_casimir123 n hT]

theorem tau23_conj_omega : tau23 n * omegaMat n * tau23 n = omegaMat n := by
  rw [mem_C_n_comm_omega n (tau23_mem_C_n n), Matrix.mul_assoc, tau23_sq, mul_one]

theorem tau12_conj_omega : tau12 n * omegaMat n * tau12 n = omegaMat n := by
  rw [mem_C_n_comm_omega n (tau12_mem_C_n n), Matrix.mul_assoc, tau12_sq, mul_one]

/-- All four generators `X, Y, Z, ω` lie in the centralizer `C_n`. -/
theorem XMat_mem_C_n : XMat n ∈ C_n n := by
  have hQ12 : casimir12 n ∈ C_n n := by
    let ρ12 := Osp12MatRep.tensor (V_n n) (V_n n)
    have cP : casimir12 n * (rep123 n).P = (rep123 n).P * casimir12 n := by
      change (ρ12.casimir8 ⊗ₖ (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)) *
          (ρ12.P ⊗ₖ (V_n n).R + 1 ⊗ₖ (V_n n).P) =
          (ρ12.P ⊗ₖ (V_n n).R + 1 ⊗ₖ (V_n n).P) * (ρ12.casimir8 ⊗ₖ 1)
      simp only [mul_add, add_mul, kronecker_mul_kronecker, one_mul, mul_one,
        ρ12.casimir8_comm_P]
    have cN : casimir12 n * (rep123 n).N = (rep123 n).N * casimir12 n := by
      change (ρ12.casimir8 ⊗ₖ (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)) *
          (ρ12.N ⊗ₖ (V_n n).R + 1 ⊗ₖ (V_n n).N) =
          (ρ12.N ⊗ₖ (V_n n).R + 1 ⊗ₖ (V_n n).N) * (ρ12.casimir8 ⊗ₖ 1)
      simp only [mul_add, add_mul, kronecker_mul_kronecker, one_mul, mul_one,
        ρ12.casimir8_comm_N]
    have cR : casimir12 n * (rep123 n).R = (rep123 n).R * casimir12 n := by
      change (ρ12.casimir8 ⊗ₖ (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)) *
          (ρ12.R ⊗ₖ (V_n n).R) = (ρ12.R ⊗ₖ (V_n n).R) * (ρ12.casimir8 ⊗ₖ 1)
      simp only [kronecker_mul_kronecker, one_mul, mul_one, ρ12.casimir8_comm_R]
    have cH2 : casimir12 n * (rep123 n).H2 = (rep123 n).H2 * casimir12 n := by
      change (ρ12.casimir8 ⊗ₖ (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)) *
          (ρ12.H2 ⊗ₖ 1 + 1 ⊗ₖ (V_n n).H2) =
          (ρ12.H2 ⊗ₖ 1 + 1 ⊗ₖ (V_n n).H2) * (ρ12.casimir8 ⊗ₖ 1)
      simp only [mul_add, add_mul, kronecker_mul_kronecker, one_mul, mul_one,
        ρ12.casimir8_comm_H2]
    exact ⟨cP, cN, cR, cH2⟩
  unfold XMat
  exact (C_n n).smul_mem ((C_n n).sub_mem (C_n n).one_mem hQ12) _

theorem ZMat_mem_C_n : ZMat n ∈ C_n n := by
  rw [← tau23_conj_X n]
  exact (C_n n).mul_mem ((C_n n).mul_mem (tau23_mem_C_n n) (XMat_mem_C_n n)) (tau23_mem_C_n n)

theorem YMat_mem_C_n : YMat n ∈ C_n n := by
  rw [← tau12_conj_Z n]
  exact (C_n n).mul_mem ((C_n n).mul_mem (tau12_mem_C_n n) (ZMat_mem_C_n n)) (tau12_mem_C_n n)

theorem omegaMat_mem_C_n : omegaMat n ∈ C_n n := by
  have hQ : casimir123 n ∈ C_n n :=
    ⟨(rep123 n).casimir8_comm_P, (rep123 n).casimir8_comm_N,
     (rep123 n).casimir8_comm_R, (rep123 n).casimir8_comm_H2⟩
  unfold omegaMat
  exact (C_n n).sub_mem
    ((C_n n).smul_mem ((C_n n).add_mem ((C_n n).smul_mem (C_n n).one_mem _) hQ) _)
    (C_n n).one_mem

/-- The three Bannai-Ito anticommutators hold identically on `V_n^{⊗ 3}`! -/
theorem XMat_anticomm_YMat :
    XMat n * YMat n + YMat n * XMat n = XMat n + YMat n + ZMat n + omegaMat n := by
  have hQ := casimir12_anticomm_casimir23 n
  let q : ℂ := ((2 * n + 1 : ℕ) : ℂ)
  have hX : casimir12 n = 1 - (2 : ℂ) • XMat n := by
    unfold XMat; rw [smul_smul]; norm_num
  have hY : casimir23 n = 1 - (2 : ℂ) • YMat n := by
    unfold YMat; rw [smul_smul]; norm_num
  have hZ : casimir13 n = 1 - (2 : ℂ) • ZMat n := by
    unfold ZMat; rw [smul_smul]; norm_num
  have hW : (2 * q) • casimir123 n + (2 * q ^ 2) • (1 : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ) =
      (4 : ℂ) • (omegaMat n + 1) := by
    unfold omegaMat
    rw [sub_add_cancel, smul_smul, smul_add, smul_smul]
    have h1 : (4 : ℂ) * (q / 2) = 2 * q := by ring
    have h2 : (4 : ℂ) * (q / 2) * q = 2 * q ^ 2 := by ring
    change (2 * q) • casimir123 n + (2 * q ^ 2) • (1 : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ) =
      ((4 : ℂ) * (q / 2) * q) • 1 + ((4 : ℂ) * (q / 2)) • casimir123 n
    rw [h2, h1, add_comm]
  have h4 : (4 : ℂ) • (XMat n * YMat n + YMat n * XMat n) =
      (4 : ℂ) • (XMat n + YMat n + ZMat n + omegaMat n) := by
    have hL : casimir12 n * casimir23 n + casimir23 n * casimir12 n =
        (2 : ℂ) • 1 - (4 : ℂ) • (XMat n + YMat n) +
        (4 : ℂ) • (XMat n * YMat n + YMat n * XMat n) := by
      simp only [hX, hY, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
        smul_sub, smul_smul, smul_add]
      have h21 : (2 : ℂ) • (1 : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ) = 1 + 1 := two_smul ℂ 1
      have h4eq : (2 : ℂ) * 2 = 4 := by norm_num
      have h4s : (4 : ℂ) • XMat n = (2 : ℂ) • XMat n + (2 : ℂ) • XMat n := by
        rw [← add_smul]; norm_num
      have h4y : (4 : ℂ) • YMat n = (2 : ℂ) • YMat n + (2 : ℂ) • YMat n := by
        rw [← add_smul]; norm_num
      rw [h21, h4eq, h4s, h4y]
      abel
    have hR : (2 * q) • casimir123 n - (2 : ℂ) • casimir13 n + (2 * q ^ 2) • 1 =
        (2 : ℂ) • 1 + (4 : ℂ) • ZMat n + (4 : ℂ) • omegaMat n := by
      have hr1 : (2 * q) • casimir123 n - (2 : ℂ) • casimir13 n + (2 * q ^ 2) • 1 =
          ((2 * q) • casimir123 n + (2 * q ^ 2) • 1) - (2 : ℂ) • casimir13 n := by abel
      rw [hr1, hW, hZ, smul_add, smul_sub, smul_smul]
      have h22 : (2 : ℂ) * 2 = 4 := by norm_num
      have h41 : (4 : ℂ) • (1 : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ) -
          (2 : ℂ) • (1 : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ) =
          (2 : ℂ) • (1 : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ) := by
        rw [← sub_smul]; norm_num
      rw [h22]
      calc
        (4 : ℂ) • omegaMat n + (4 : ℂ) • 1 - ((2 : ℂ) • 1 - (4 : ℂ) • ZMat n)
            = ((4 : ℂ) • 1 - (2 : ℂ) • 1) + (4 : ℂ) • ZMat n + (4 : ℂ) • omegaMat n := by abel
        _ = (2 : ℂ) • 1 + (4 : ℂ) • ZMat n + (4 : ℂ) • omegaMat n := by rw [h41]
    have heq : (2 : ℂ) • 1 - (4 : ℂ) • (XMat n + YMat n) +
        (4 : ℂ) • (XMat n * YMat n + YMat n * XMat n) =
        (2 : ℂ) • 1 + (4 : ℂ) • ZMat n + (4 : ℂ) • omegaMat n := by
      rw [← hL, ← hR]; exact hQ
    simp only [smul_add] at heq ⊢
    calc
      (4 : ℂ) • (XMat n * YMat n) + (4 : ℂ) • (YMat n * XMat n)
          = ((2 : ℂ) • 1 - ((4 : ℂ) • XMat n + (4 : ℂ) • YMat n) +
              ((4 : ℂ) • (XMat n * YMat n) + (4 : ℂ) • (YMat n * XMat n))) -
              (2 : ℂ) • 1 + ((4 : ℂ) • XMat n + (4 : ℂ) • YMat n) := by abel
      _ = ((2 : ℂ) • 1 + (4 : ℂ) • ZMat n + (4 : ℂ) • omegaMat n) -
              (2 : ℂ) • 1 + ((4 : ℂ) • XMat n + (4 : ℂ) • YMat n) := by rw [heq]
      _ = (4 : ℂ) • XMat n + (4 : ℂ) • YMat n + (4 : ℂ) • ZMat n + (4 : ℂ) • omegaMat n := by abel
  have hsub : (4 : ℂ) • ((XMat n * YMat n + YMat n * XMat n) -
      (XMat n + YMat n + ZMat n + omegaMat n)) = 0 := by
    rw [smul_sub, h4, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (by norm_num))

theorem YMat_anticomm_ZMat :
    YMat n * ZMat n + ZMat n * YMat n = YMat n + ZMat n + XMat n + omegaMat n := by
  have h := congrArg (fun M => tau23 n * M * tau23 n) (XMat_anticomm_YMat n)
  simp only [mul_add, add_mul, conj_mul _ (tau23_sq n), tau23_conj_X, tau23_conj_Y,
    tau23_conj_Z, tau23_conj_omega] at h
  rw [add_comm (ZMat n * YMat n)] at h
  simpa [add_assoc, add_left_comm, add_comm] using h

theorem ZMat_anticomm_XMat :
    ZMat n * XMat n + XMat n * ZMat n = ZMat n + XMat n + YMat n + omegaMat n := by
  have h := congrArg (fun M => tau12 n * M * tau12 n) (XMat_anticomm_YMat n)
  simp only [mul_add, add_mul, conj_mul _ (tau12_sq n), tau12_conj_X, tau12_conj_Y,
    tau12_conj_Z, tau12_conj_omega] at h
  rw [add_comm (XMat n * ZMat n)] at h
  simpa [add_assoc, add_left_comm, add_comm] using h

end SiteAlgebra

/-! ## 5. Threefold Decomposition and Exact Centralizer Isomorphism -/

/-- Index type of the threefold isotypic decomposition:
`(s, (idx, k))` with `0 ≤ s ≤ 3n`, `0 ≤ idx < U(s) - L(s) + 1`, `0 ≤ k < 2s + 1`. -/
abbrev DecompIdx3 (n : ℕ) :=
  Σ s : Fin (3 * n + 1), Fin (blockDim n s.val) × Fin (2 * s.val + 1)

/-- Canonical `osp(1|2)` representation on `DecompIdx3 n`: each `(s, idx)` copy is `V_s^{(-1)^{3n-s}}`. -/
def decompRep3 (n : ℕ) : Osp12MatRep (DecompIdx3 n) :=
  let εs : Fin (3 * n + 1) → ℂ := fun s => (-1 : ℂ) ^ (3 * n - s.val)
  let hεs : ∀ s : Fin (3 * n + 1), εs s * εs s = 1 := fun s => by
    dsimp only [εs]
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  { P := Matrix.of fun p q =>
      if h : p.1 = q.1 then
        if p.2.1 = h ▸ q.2.1 then (irredRep p.1.val (εs p.1) (hεs p.1)).P p.2.2 (h ▸ q.2.2) else 0
      else 0
    N := Matrix.of fun p q =>
      if h : p.1 = q.1 then
        if p.2.1 = h ▸ q.2.1 then (irredRep p.1.val (εs p.1) (hεs p.1)).N p.2.2 (h ▸ q.2.2) else 0
      else 0
    R := Matrix.of fun p q =>
      if h : p.1 = q.1 then
        if p.2.1 = h ▸ q.2.1 then (irredRep p.1.val (εs p.1) (hεs p.1)).R p.2.2 (h ▸ q.2.2) else 0
      else 0
    H2 := Matrix.of fun p q =>
      if h : p.1 = q.1 then
        if p.2.1 = h ▸ q.2.1 then (irredRep p.1.val (εs p.1) (hεs p.1)).H2 p.2.2 (h ▸ q.2.2) else 0
      else 0
    PN_add_NP := by
      ext ⟨s₁, i₁, k₁⟩ ⟨s₂, i₂, k₂⟩
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
      have hmul : ∀ (A B : ∀ s : Fin (3 * n + 1), Matrix (Fin (2 * s.val + 1)) (Fin (2 * s.val + 1)) ℂ),
          ∑ p : DecompIdx3 n,
            (if h : s₁ = p.1 then if i₁ = h ▸ p.2.1 then A s₁ k₁ (h ▸ p.2.2) else 0 else 0) *
            (if h : p.1 = s₂ then if p.2.1 = h ▸ i₂ then B p.1 p.2.2 (h ▸ k₂) else 0 else 0) =
          if h : s₁ = s₂ then if i₁ = h ▸ i₂ then (A s₁ * B s₁) k₁ (h ▸ k₂) else 0 else 0 := by
        intro A B
        by_cases hs : s₁ = s₂
        · subst hs
          rw [dite_eq_left rfl, Fintype.sum_sigma, Finset.sum_eq_single s₁]
          · rw [Fintype.sum_prod_type]
            by_cases hi : i₁ = i₂
            · subst hi
              rw [ite_eq_left rfl, Finset.sum_eq_single i₁]
              · simp [Matrix.mul_apply]
              · intro j _ hji; refine Finset.sum_eq_zero fun l _ => by simp [hji.symm]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · rw [ite_eq_right hi]
              refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
              by_cases h1 : i₁ = j
              · subst h1; simp [hi]
              · simp [h1]
          · intro s' _ hs'
            refine Finset.sum_eq_zero fun x _ => by rw [dite_eq_right hs'.symm, zero_mul]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · rw [dite_eq_right hs]
          refine Finset.sum_eq_zero fun p _ => ?_
          by_cases h1 : s₁ = p.1
          · rw [dite_eq_right (fun h2 => hs (h1.trans h2)), mul_zero]
          · rw [dite_eq_right h1, zero_mul]
      rw [hmul (fun s => (irredRep s.val (εs s) (hεs s)).P) (fun s => (irredRep s.val (εs s) (hεs s)).N),
        hmul (fun s => (irredRep s.val (εs s) (hεs s)).N) (fun s => (irredRep s.val (εs s) (hεs s)).P)]
      by_cases hs : s₁ = s₂
      · subst hs; simp only [↓reduceDIte]
        split_ifs
        · rw [← Matrix.add_apply, (irredRep s₁.val (εs s₁) (hεs s₁)).PN_add_NP]
        · simp
      · simp [dite_eq_right hs]
    H2_comm_P := by
      ext ⟨s₁, i₁, k₁⟩ ⟨s₂, i₂, k₂⟩
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
      have hmul : ∀ (A B : ∀ s : Fin (3 * n + 1), Matrix (Fin (2 * s.val + 1)) (Fin (2 * s.val + 1)) ℂ),
          ∑ p : DecompIdx3 n,
            (if h : s₁ = p.1 then if i₁ = h ▸ p.2.1 then A s₁ k₁ (h ▸ p.2.2) else 0 else 0) *
            (if h : p.1 = s₂ then if p.2.1 = h ▸ i₂ then B p.1 p.2.2 (h ▸ k₂) else 0 else 0) =
          if h : s₁ = s₂ then if i₁ = h ▸ i₂ then (A s₁ * B s₁) k₁ (h ▸ k₂) else 0 else 0 := by
        intro A B
        by_cases hs : s₁ = s₂
        · subst hs
          rw [dite_eq_left rfl, Fintype.sum_sigma, Finset.sum_eq_single s₁]
          · rw [Fintype.sum_prod_type]
            by_cases hi : i₁ = i₂
            · subst hi; rw [ite_eq_left rfl, Finset.sum_eq_single i₁]
              · simp [Matrix.mul_apply]
              · intro j _ hji; refine Finset.sum_eq_zero fun l _ => by simp [hji.symm]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · rw [ite_eq_right hi]; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
              by_cases h1 : i₁ = j
              · subst h1; simp [hi]
              · simp [h1]
          · intro s' _ hs'; refine Finset.sum_eq_zero fun x _ => by rw [dite_eq_right hs'.symm, zero_mul]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · rw [dite_eq_right hs]; refine Finset.sum_eq_zero fun p _ => ?_
          by_cases h1 : s₁ = p.1
          · rw [dite_eq_right (fun h2 => hs (h1.trans h2)), mul_zero]
          · rw [dite_eq_right h1, zero_mul]
      rw [hmul (fun s => (irredRep s.val (εs s) (hεs s)).H2) (fun s => (irredRep s.val (εs s) (hεs s)).P),
        hmul (fun s => (irredRep s.val (εs s) (hεs s)).P) (fun s => (irredRep s.val (εs s) (hεs s)).H2)]
      by_cases hs : s₁ = s₂
      · subst hs; simp only [↓reduceDIte]
        split_ifs
        · rw [← Matrix.sub_apply, (irredRep s₁.val (εs s₁) (hεs s₁)).H2_comm_P]
        · simp
      · simp [dite_eq_right hs]
    H2_comm_N := by
      ext ⟨s₁, i₁, k₁⟩ ⟨s₂, i₂, k₂⟩
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply]
      have hmul : ∀ (A B : ∀ s : Fin (3 * n + 1), Matrix (Fin (2 * s.val + 1)) (Fin (2 * s.val + 1)) ℂ),
          ∑ p : DecompIdx3 n,
            (if h : s₁ = p.1 then if i₁ = h ▸ p.2.1 then A s₁ k₁ (h ▸ p.2.2) else 0 else 0) *
            (if h : p.1 = s₂ then if p.2.1 = h ▸ i₂ then B p.1 p.2.2 (h ▸ k₂) else 0 else 0) =
          if h : s₁ = s₂ then if i₁ = h ▸ i₂ then (A s₁ * B s₁) k₁ (h ▸ k₂) else 0 else 0 := by
        intro A B
        by_cases hs : s₁ = s₂
        · subst hs
          rw [dite_eq_left rfl, Fintype.sum_sigma, Finset.sum_eq_single s₁]
          · rw [Fintype.sum_prod_type]
            by_cases hi : i₁ = i₂
            · subst hi; rw [ite_eq_left rfl, Finset.sum_eq_single i₁]
              · simp [Matrix.mul_apply]
              · intro j _ hji; refine Finset.sum_eq_zero fun l _ => by simp [hji.symm]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · rw [ite_eq_right hi]; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
              by_cases h1 : i₁ = j
              · subst h1; simp [hi]
              · simp [h1]
          · intro s' _ hs'; refine Finset.sum_eq_zero fun x _ => by rw [dite_eq_right hs'.symm, zero_mul]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · rw [dite_eq_right hs]; refine Finset.sum_eq_zero fun p _ => ?_
          by_cases h1 : s₁ = p.1
          · rw [dite_eq_right (fun h2 => hs (h1.trans h2)), mul_zero]
          · rw [dite_eq_right h1, zero_mul]
      rw [hmul (fun s => (irredRep s.val (εs s) (hεs s)).H2) (fun s => (irredRep s.val (εs s) (hεs s)).N),
        hmul (fun s => (irredRep s.val (εs s) (hεs s)).N) (fun s => (irredRep s.val (εs s) (hεs s)).H2)]
      by_cases hs : s₁ = s₂
      · subst hs; simp only [↓reduceDIte]
        split_ifs
        · rw [← Matrix.sub_apply, (irredRep s₁.val (εs s₁) (hεs s₁)).H2_comm_N, Matrix.neg_apply]
        · simp
      · simp [dite_eq_right hs]
    PR_add_RP := by
      ext ⟨s₁, i₁, k₁⟩ ⟨s₂, i₂, k₂⟩
      simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.of_apply]
      have hmul : ∀ (A B : ∀ s : Fin (3 * n + 1), Matrix (Fin (2 * s.val + 1)) (Fin (2 * s.val + 1)) ℂ),
          ∑ p : DecompIdx3 n,
            (if h : s₁ = p.1 then if i₁ = h ▸ p.2.1 then A s₁ k₁ (h ▸ p.2.2) else 0 else 0) *
            (if h : p.1 = s₂ then if p.2.1 = h ▸ i₂ then B p.1 p.2.2 (h ▸ k₂) else 0 else 0) =
          if h : s₁ = s₂ then if i₁ = h ▸ i₂ then (A s₁ * B s₁) k₁ (h ▸ k₂) else 0 else 0 := by
        intro A B
        by_cases hs : s₁ = s₂
        · subst hs
          rw [dite_eq_left rfl, Fintype.sum_sigma, Finset.sum_eq_single s₁]
          · rw [Fintype.sum_prod_type]
            by_cases hi : i₁ = i₂
            · subst hi; rw [ite_eq_left rfl, Finset.sum_eq_single i₁]
              · simp [Matrix.mul_apply]
              · intro j _ hji; refine Finset.sum_eq_zero fun l _ => by simp [hji.symm]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · rw [ite_eq_right hi]; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
              by_cases h1 : i₁ = j
              · subst h1; simp [hi]
              · simp [h1]
          · intro s' _ hs'; refine Finset.sum_eq_zero fun x _ => by rw [dite_eq_right hs'.symm, zero_mul]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · rw [dite_eq_right hs]; refine Finset.sum_eq_zero fun p _ => ?_
          by_cases h1 : s₁ = p.1
          · rw [dite_eq_right (fun h2 => hs (h1.trans h2)), mul_zero]
          · rw [dite_eq_right h1, zero_mul]
      rw [hmul (fun s => (irredRep s.val (εs s) (hεs s)).P) (fun s => (irredRep s.val (εs s) (hεs s)).R),
        hmul (fun s => (irredRep s.val (εs s) (hεs s)).R) (fun s => (irredRep s.val (εs s) (hεs s)).P)]
      by_cases hs : s₁ = s₂
      · subst hs; simp only [↓reduceDIte]
        split_ifs
        · rw [← Matrix.add_apply, (irredRep s₁.val (εs s₁) (hεs s₁)).PR_add_RP, Matrix.zero_apply]
        · simp
      · simp [dite_eq_right hs]
    NR_add_RN := by
      ext ⟨s₁, i₁, k₁⟩ ⟨s₂, i₂, k₂⟩
      simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.of_apply]
      have hmul : ∀ (A B : ∀ s : Fin (3 * n + 1), Matrix (Fin (2 * s.val + 1)) (Fin (2 * s.val + 1)) ℂ),
          ∑ p : DecompIdx3 n,
            (if h : s₁ = p.1 then if i₁ = h ▸ p.2.1 then A s₁ k₁ (h ▸ p.2.2) else 0 else 0) *
            (if h : p.1 = s₂ then if p.2.1 = h ▸ i₂ then B p.1 p.2.2 (h ▸ k₂) else 0 else 0) =
          if h : s₁ = s₂ then if i₁ = h ▸ i₂ then (A s₁ * B s₁) k₁ (h ▸ k₂) else 0 else 0 := by
        intro A B
        by_cases hs : s₁ = s₂
        · subst hs
          rw [dite_eq_left rfl, Fintype.sum_sigma, Finset.sum_eq_single s₁]
          · rw [Fintype.sum_prod_type]
            by_cases hi : i₁ = i₂
            · subst hi; rw [ite_eq_left rfl, Finset.sum_eq_single i₁]
              · simp [Matrix.mul_apply]
              · intro j _ hji; refine Finset.sum_eq_zero fun l _ => by simp [hji.symm]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · rw [ite_eq_right hi]; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
              by_cases h1 : i₁ = j
              · subst h1; simp [hi]
              · simp [h1]
          · intro s' _ hs'; refine Finset.sum_eq_zero fun x _ => by rw [dite_eq_right hs'.symm, zero_mul]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · rw [dite_eq_right hs]; refine Finset.sum_eq_zero fun p _ => ?_
          by_cases h1 : s₁ = p.1
          · rw [dite_eq_right (fun h2 => hs (h1.trans h2)), mul_zero]
          · rw [dite_eq_right h1, zero_mul]
      rw [hmul (fun s => (irredRep s.val (εs s) (hεs s)).N) (fun s => (irredRep s.val (εs s) (hεs s)).R),
        hmul (fun s => (irredRep s.val (εs s) (hεs s)).R) (fun s => (irredRep s.val (εs s) (hεs s)).N)]
      by_cases hs : s₁ = s₂
      · subst hs; simp only [↓reduceDIte]
        split_ifs
        · rw [← Matrix.add_apply, (irredRep s₁.val (εs s₁) (hεs s₁)).NR_add_RN, Matrix.zero_apply]
        · simp
      · simp [dite_eq_right hs]
    R_sq := by
      ext ⟨s₁, i₁, k₁⟩ ⟨s₂, i₂, k₂⟩
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      by_cases hs : s₁ = s₂
      · subst hs
        rw [Fintype.sum_sigma, Finset.sum_eq_single s₁]
        · rw [Fintype.sum_prod_type]
          by_cases hi : i₁ = i₂
          · subst hi
            rw [Finset.sum_eq_single i₁]
            · simp only [↓reduceDIte, ↓reduceIte, Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq,
                true_and]
              have h := congrFun (congrFun (irredRep s₁.val (εs s₁) (hεs s₁)).R_sq k₁) k₂
              simpa [Matrix.mul_apply, Matrix.one_apply] using h
            · intro j _ hji; refine Finset.sum_eq_zero fun l _ => by simp [hji.symm]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · rw [ite_eq_right (by rintro ⟨⟩; exact hi rfl)]
            refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
            by_cases h1 : i₁ = j
            · subst h1; simp [hi]
            · simp [h1]
        · intro s' _ hs'; refine Finset.sum_eq_zero fun x _ => by rw [dite_eq_right hs'.symm, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [ite_eq_right (by intro h; exact hs (congrArg Sigma.fst h))]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases h1 : s₁ = p.1
        · rw [dite_eq_right (fun h2 => hs (h1.trans h2)), mul_zero]
        · rw [dite_eq_right h1, zero_mul] }

/-- The universal Casimir `8Q` on `decompRep3 n` is diagonal with eigenvalue
`(-1)^{3n - s} (2s + 1)` on every `(s, idx, k)` basis vector. -/
private theorem decompRep3_casimir8 (n : ℕ) :
    (decompRep3 n).casimir8 =
      Matrix.diagonal (fun p : DecompIdx3 n =>
        (-1 : ℂ) ^ (3 * n - p.1.val) * (2 * (p.1.val : ℂ) + 1)) := by
  let εs : Fin (3 * n + 1) → ℂ := fun s => (-1 : ℂ) ^ (3 * n - s.val)
  have hεs : ∀ s : Fin (3 * n + 1), εs s * εs s = 1 := fun s => by
    dsimp only [εs]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  let blk : (∀ s : Fin (3 * n + 1), Matrix (Fin (2 * s.val + 1)) (Fin (2 * s.val + 1)) ℂ) →
      Matrix (DecompIdx3 n) (DecompIdx3 n) ℂ := fun A =>
    Matrix.of fun p q =>
      if h : p.1 = q.1 then if p.2.1 = h ▸ q.2.1 then A p.1 p.2.2 (h ▸ q.2.2) else 0 else 0
  have hblk_mul : ∀ A B, blk A * blk B = blk (fun s => A s * B s) := fun A B => by
    ext ⟨s₁, i₁, k₁⟩ ⟨s₂, i₂, k₂⟩
    rw [Matrix.mul_apply]
    by_cases hs : s₁ = s₂
    · subst hs
      simp only [blk, Matrix.of_apply, ↓reduceDIte]
      rw [Fintype.sum_sigma, Finset.sum_eq_single s₁]
      · rw [Fintype.sum_prod_type]
        by_cases hi : i₁ = i₂
        · subst hi; rw [ite_eq_left rfl, Finset.sum_eq_single i₁]
          · simp [Matrix.mul_apply]
          · intro j _ hji; refine Finset.sum_eq_zero fun l _ => by simp [hji.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · rw [ite_eq_right hi]; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
          by_cases h1 : i₁ = j
          · subst h1; simp [hi]
          · simp [h1]
      · intro s' _ hs'; refine Finset.sum_eq_zero fun x _ => by simp [dite_eq_right hs'.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · simp only [blk, Matrix.of_apply, dite_eq_right hs]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases h1 : s₁ = p.1
      · subst h1; simp [dite_eq_right hs]
      · simp [dite_eq_right h1]
  have hblk_sub : ∀ A B, blk A - blk B = blk (fun s => A s - B s) := fun A B => by
    ext ⟨s₁, i₁, k₁⟩ ⟨s₂, i₂, k₂⟩
    by_cases hs : s₁ = s₂
    · subst hs; by_cases hi : i₁ = i₂ <;> simp [blk, hi]
    · simp [blk, dite_eq_right hs]
  have hblk_add : ∀ A B, blk A + blk B = blk (fun s => A s + B s) := fun A B => by
    ext ⟨s₁, i₁, k₁⟩ ⟨s₂, i₂, k₂⟩
    by_cases hs : s₁ = s₂
    · subst hs; by_cases hi : i₁ = i₂ <;> simp [blk, hi]
    · simp [blk, dite_eq_right hs]
  have hblk_smul : ∀ (c : ℂ) A, c • blk A = blk (fun s => c • A s) := fun c A => by
    ext ⟨s₁, i₁, k₁⟩ ⟨s₂, i₂, k₂⟩
    by_cases hs : s₁ = s₂
    · subst hs; by_cases hi : i₁ = i₂ <;> simp [blk, hi]
    · simp [blk, dite_eq_right hs]
  have hblk_one : (1 : Matrix (DecompIdx3 n) (DecompIdx3 n) ℂ) = blk (fun _ => 1) := by
    ext ⟨s₁, i₁, k₁⟩ ⟨s₂, i₂, k₂⟩
    by_cases hs : s₁ = s₂
    · subst hs; by_cases hi : i₁ = i₂
      · subst hi; simp [blk, Matrix.one_apply]
      · simp [blk, hi]
    · simp [blk, hs]
  have hfold : (decompRep3 n).casimir8 =
      blk (fun s => (irredRep s.val (εs s) (hεs s)).casimir8) := by
    let fP := fun s : Fin (3 * n + 1) => (irredRep s.val (εs s) (hεs s)).P
    let fN := fun s : Fin (3 * n + 1) => (irredRep s.val (εs s) (hεs s)).N
    let fR := fun s : Fin (3 * n + 1) => (irredRep s.val (εs s) (hεs s)).R
    let fPN := fun s : Fin (3 * n + 1) => fP s * fN s
    let fNP := fun s : Fin (3 * n + 1) => fN s * fP s
    let fC := fun s : Fin (3 * n + 1) => fPN s - fNP s
    let f2C := fun s : Fin (3 * n + 1) => (2 : ℂ) • fC s
    let fOne := fun s : Fin (3 * n + 1) => (1 : Matrix (Fin (2 * s.val + 1)) (Fin (2 * s.val + 1)) ℂ)
    let f2C1 := fun s : Fin (3 * n + 1) => f2C s + fOne s
    have h1 : blk fP * blk fN = blk fPN := hblk_mul fP fN
    have h2 : blk fN * blk fP = blk fNP := hblk_mul fN fP
    have h3 : blk fPN - blk fNP = blk fC := hblk_sub fPN fNP
    have h4 : (2 : ℂ) • blk fC = blk f2C := hblk_smul 2 fC
    have h5 : blk f2C + blk fOne = blk f2C1 := hblk_add f2C fOne
    have h6 : blk f2C1 * blk fR = blk (fun s => f2C1 s * fR s) := hblk_mul f2C1 fR
    calc
      (decompRep3 n).casimir8
          = ((2 : ℂ) • (blk fP * blk fN - blk fN * blk fP) + 1) * blk fR := rfl
      _ = ((2 : ℂ) • (blk fPN - blk fNP) + blk fOne) * blk fR := by rw [h1, h2, hblk_one]
      _ = blk (fun s => f2C1 s * fR s) := by rw [h3, h4, h5, h6]
      _ = blk (fun s => (irredRep s.val (εs s) (hεs s)).casimir8) := rfl
  rw [hfold]
  ext ⟨s₁, i₁, k₁⟩ ⟨s₂, i₂, k₂⟩
  by_cases hs : s₁ = s₂
  · subst hs
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [blk, Matrix.of_apply, ↓reduceDIte, ↓reduceIte, Matrix.diagonal_apply,
        Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, true_and]
      have hcas := congrFun (congrFun (irredRep_casimir8 s₁.val (εs s₁) (hεs s₁)) k₁) k₂
      simpa [εs, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hcas
    · simp [blk, hi]
  · simp [blk, hs]

/-- Exact threefold tensor-product decomposition: there exists an invertible matrix `W`
intertwining `decompRep3 n` with `rep123 n` and simultaneously diagonalizing `XMat n`
and `omegaMat n` to `x_r` (`r = L(s) + idx`) and `t_s - 1`. -/
theorem threefold_decomp (n : ℕ) :
    ∃ (W : Matrix (TensorIdx3 n) (DecompIdx3 n) ℂ)
      (Winv : Matrix (DecompIdx3 n) (TensorIdx3 n) ℂ),
      W * Winv = 1 ∧ Winv * W = 1 ∧
      (rep123 n).P * W = W * (decompRep3 n).P ∧
      (rep123 n).N * W = W * (decompRep3 n).N ∧
      (rep123 n).R * W = W * (decompRep3 n).R ∧
      (rep123 n).H2 * W = W * (decompRep3 n).H2 ∧
      Winv * XMat n * W =
        Matrix.diagonal (fun p : DecompIdx3 n => xVal (LIdx n p.1.val + p.2.1.val)) ∧
      Winv * omegaMat n * W =
        Matrix.diagonal (fun p : DecompIdx3 n => tVal n p.1.val - 1) := by
  -- Step 1: Decompose `V_n ⊗ V_n` via `twofold_decomp n n 1 1`.
  obtain ⟨U1, U1inv, hU1_R, hU1_L, hU1_P, hU1_N, hU1_Rop, hU1_H2⟩ :=
    twofold_decomp n n 1 1 (mul_one 1) (mul_one 1)
  -- Step 2: For each `h1 : Fin (2 * min n n + 1)` (intermediate spin `r = 2n - h1`),
  -- decompose `V_r^{(-1)^r} ⊗ V_n` via `twofold_decomp`.
  let rOf : Fin (2 * min n n + 1) → ℕ := fun h1 => n + n - h1.val
  let ε1 : Fin (2 * min n n + 1) → ℂ := fun h1 => 1 * 1 * (-1 : ℂ) ^ h1.val
  have hε1 : ∀ h1, ε1 h1 * ε1 h1 = 1 := fun h1 => by
    dsimp only [ε1]; rw [one_mul, one_mul, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hstep2 : ∀ h1 : Fin (2 * min n n + 1),
      let ρ := Osp12MatRep.tensor (irredRep (rOf h1) (ε1 h1) (hε1 h1)) (V_n n)
      let ε2 : Fin (2 * min (rOf h1) n + 1) → ℂ := fun h2 => ε1 h1 * 1 * (-1 : ℂ) ^ h2.val
      let hε2 : ∀ h2, ε2 h2 * ε2 h2 = 1 := fun h2 => by
        dsimp only [ε2]
        calc
          ε1 h1 * 1 * (-1 : ℂ) ^ h2.val * (ε1 h1 * 1 * (-1 : ℂ) ^ h2.val)
              = (ε1 h1 * ε1 h1) * ((-1 : ℂ) * (-1 : ℂ)) ^ h2.val := by rw [mul_pow]; ring
          _ = 1 := by rw [hε1 h1]; norm_num
      let ρsum := directSumRep (fun h2 : Fin (2 * min (rOf h1) n + 1) =>
        irredRep (rOf h1 + n - h2.val) (ε2 h2) (hε2 h2))
      ∃ (U2 : Matrix (Fin (2 * rOf h1 + 1) × Fin (2 * n + 1)) (TwofoldIdx (rOf h1) n) ℂ)
        (U2inv : Matrix (TwofoldIdx (rOf h1) n) (Fin (2 * rOf h1 + 1) × Fin (2 * n + 1)) ℂ),
        U2 * U2inv = 1 ∧ U2inv * U2 = 1 ∧
        ρ.P * U2 = U2 * ρsum.P ∧ ρ.N * U2 = U2 * ρsum.N ∧
        ρ.R * U2 = U2 * ρsum.R ∧ ρ.H2 * U2 = U2 * ρsum.H2 :=
    fun h1 => twofold_decomp (rOf h1) n (ε1 h1) 1 (hε1 h1) (mul_one 1)
  choose U2 U2inv hU2_R hU2_L hU2_P hU2_N hU2_Rop hU2_H2 using hstep2
  -- Step 3: Build the explicit bijection between `Σ h1, TwofoldIdx (rOf h1) n` and `DecompIdx3 n`.
  let MidIdx := Σ h1 : Fin (2 * min n n + 1), TwofoldIdx (rOf h1) n
  have hmin_nn : min n n = n := min_self n
  let toDecomp : MidIdx → DecompIdx3 n := fun ⟨h1, ⟨h2, k⟩⟩ =>
    let r := rOf h1
    let s := r + n - h2.val
    have hs_le : s ≤ 3 * n := by dsimp only [s, r, rOf]; omega
    have hr_ge : LIdx n s ≤ r := by
      unfold LIdx; dsimp only [s, r, rOf]
      split_ifs <;> omega
    have hr_le : r ≤ UIdx n s := by
      unfold UIdx; dsimp only [s, r, rOf]
      have h2lt : h2.val ≤ 2 * min r n := Nat.lt_succ_iff.mp h2.isLt
      omega
    ⟨⟨s, Nat.lt_succ_iff.mpr hs_le⟩, ⟨⟨r - LIdx n s, by dsimp only; unfold blockDim; omega⟩, k⟩⟩
  let ofDecomp : DecompIdx3 n → MidIdx := fun ⟨s, ⟨idx, k⟩⟩ =>
    let r := LIdx n s.val + idx.val
    have hr_le2n : r ≤ 2 * n := by
      have : idx.val < blockDim n s.val := idx.isLt
      have hL : LIdx n s.val ≤ UIdx n s.val := LIdx_le_UIdx (Nat.lt_succ_iff.mp s.isLt)
      have hU : UIdx n s.val ≤ 2 * n := UIdx_le_two_mul n s.val
      unfold blockDim at this
      omega
    let h1 : Fin (2 * min n n + 1) := ⟨2 * n - r, by rw [hmin_nn]; omega⟩
    have hrOf : rOf h1 = r := by dsimp only [rOf, h1]; omega
    let h2 : Fin (2 * min (rOf h1) n + 1) := ⟨rOf h1 + n - s.val, by
      rw [hrOf]
      have hL : LIdx n s.val ≤ r := by dsimp only [r]; omega
      have hU : r ≤ UIdx n s.val := by
        have : idx.val < blockDim n s.val := idx.isLt
        unfold blockDim at this
        have := LIdx_le_UIdx (Nat.lt_succ_iff.mp s.isLt)
        dsimp only [r]; omega
      unfold LIdx at hL
      unfold UIdx at hU
      split_ifs at hL <;> omega⟩
    have hs_eq : rOf h1 + n - h2.val = s.val := by
      dsimp only [h2]
      have hL : LIdx n s.val ≤ r := by dsimp only [r]; omega
      unfold LIdx at hL
      split_ifs at hL <;> omega
    ⟨h1, ⟨h2, hs_eq ▸ k⟩⟩
  have hleft : Function.LeftInverse ofDecomp toDecomp := by
    rintro ⟨h1, ⟨h2, k⟩⟩
    have h1lt : h1.val ≤ 2 * n := by have := h1.isLt; omega
    have h2lt : h2.val ≤ 2 * min (n + n - h1.val) n := Nat.lt_succ_iff.mp h2.isLt
    have hL : LIdx n (n + n - h1.val + n - h2.val) ≤ n + n - h1.val := by
      unfold LIdx; split_ifs <;> omega
    have h1_val : (ofDecomp (toDecomp ⟨h1, ⟨h2, k⟩⟩)).1.val = h1.val := by
      dsimp only [ofDecomp, toDecomp, rOf]
      omega
    have h2_val : (ofDecomp (toDecomp ⟨h1, ⟨h2, k⟩⟩)).2.1.val = h2.val := by
      dsimp only [ofDecomp, toDecomp, rOf]
      omega
    have hk_val : (ofDecomp (toDecomp ⟨h1, ⟨h2, k⟩⟩)).2.2.val = k.val := by
      dsimp only [ofDecomp, toDecomp]
      have heq_val : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : Fin (2 * m₁ + 1)), (h ▸ x).val = x.val := by
        rintro m₁ _ rfl x; rfl
      exact heq_val _ k
    generalize hres : ofDecomp (toDecomp ⟨h1, ⟨h2, k⟩⟩) = res
    rw [hres] at h1_val h2_val hk_val
    rcases res with ⟨h1', ⟨h2', k'⟩⟩
    have hh1 : h1' = h1 := Fin.ext h1_val
    subst hh1
    have hh2 : h2' = h2 := Fin.ext h2_val
    subst hh2
    have hkk : k' = k := Fin.ext hk_val
    subst hkk
    rfl
  have hright : Function.RightInverse ofDecomp toDecomp := by
    rintro ⟨s, ⟨idx, k⟩⟩
    have hL : LIdx n s.val ≤ LIdx n s.val + idx.val := Nat.le_add_right _ _
    have hU : LIdx n s.val + idx.val ≤ UIdx n s.val := by
      have := idx.isLt; unfold blockDim at this
      have := LIdx_le_UIdx (Nat.lt_succ_iff.mp s.isLt); omega
    have hU2 : UIdx n s.val ≤ 2 * n := UIdx_le_two_mul n s.val
    have h1 : n + n - (2 * n - (LIdx n s.val + idx.val)) = LIdx n s.val + idx.val := by omega
    have h2 : LIdx n s.val + idx.val + n - (LIdx n s.val + idx.val + n - s.val) = s.val := by
      unfold LIdx
      split_ifs <;> omega
    have hs_val : (toDecomp (ofDecomp ⟨s, ⟨idx, k⟩⟩)).1.val = s.val := by
      dsimp only [toDecomp, ofDecomp, rOf]
      rw [h1, h2]
    have hidx_val : (toDecomp (ofDecomp ⟨s, ⟨idx, k⟩⟩)).2.1.val = idx.val := by
      dsimp only [toDecomp, ofDecomp, rOf]
      rw [h1, h2]
      omega
    have hk_val : (toDecomp (ofDecomp ⟨s, ⟨idx, k⟩⟩)).2.2.val = k.val := by
      dsimp only [toDecomp, ofDecomp]
      have heq_val : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : Fin (2 * m₁ + 1)), (h ▸ x).val = x.val := by
        rintro m₁ _ rfl x; rfl
      exact heq_val _ k
    generalize hres : toDecomp (ofDecomp ⟨s, ⟨idx, k⟩⟩) = res
    rw [hres] at hs_val hidx_val hk_val
    rcases res with ⟨s', ⟨idx', k'⟩⟩
    have hss : s' = s := Fin.ext hs_val
    subst hss
    have hii : idx' = idx := Fin.ext hidx_val
    subst hii
    have hkk : k' = k := Fin.ext hk_val
    subst hkk
    rfl
  let eIdx : MidIdx ≃ DecompIdx3 n := ⟨toDecomp, ofDecomp, hleft, hright⟩
  -- Step 4: Assemble `W : Matrix (TensorIdx3 n) (DecompIdx3 n) ℂ` and `Winv` from `U1 ⊗ₖ 1` and `U2`.
  let U1_3 : Matrix (TensorIdx3 n) (TwofoldIdx n n × Fin (2 * n + 1)) ℂ := U1 ⊗ₖ 1
  let U1inv_3 : Matrix (TwofoldIdx n n × Fin (2 * n + 1)) (TensorIdx3 n) ℂ := U1inv ⊗ₖ 1
  have hU1_3_R : U1_3 * U1inv_3 = 1 := by
    simp [U1_3, U1inv_3, kronecker_mul_kronecker, hU1_R]
  have hU1_3_L : U1inv_3 * U1_3 = 1 := by
    simp [U1_3, U1inv_3, kronecker_mul_kronecker, hU1_L]
  let U2_blk : Matrix (TwofoldIdx n n × Fin (2 * n + 1)) MidIdx ℂ :=
    Matrix.of fun ⟨⟨h1, a⟩, b⟩ ⟨h1', q⟩ =>
      if h : h1 = h1' then U2 h1 (a, b) (h ▸ q) else 0
  let U2inv_blk : Matrix MidIdx (TwofoldIdx n n × Fin (2 * n + 1)) ℂ :=
    Matrix.of fun ⟨h1', q⟩ ⟨⟨h1, a⟩, b⟩ =>
      if h : h1' = h1 then U2inv h1' q (h ▸ a, b) else 0
  have hU2_blk_R : U2_blk * U2inv_blk = 1 := by
    ext ⟨⟨h1, a⟩, b⟩ ⟨⟨h1', a'⟩, b'⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hh : h1 = h1'
    · subst hh
      rw [Fintype.sum_sigma, Finset.sum_eq_single h1]
      · simp only [U2_blk, U2inv_blk, Matrix.of_apply, ↓reduceDIte, Prod.mk.injEq,
          Sigma.mk.injEq, heq_eq_eq, true_and]
        have h := congrFun (congrFun (hU2_R h1) (a, b)) (a', b')
        simpa [Matrix.mul_apply, Matrix.one_apply, Prod.mk.injEq] using h
      · intro r _ hrh
        refine Finset.sum_eq_zero fun q _ => by simp [U2_blk, dite_eq_right hrh.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [ite_eq_right (by intro h; exact hh (by simpa using congrArg (fun p => p.1.1) h))]
      refine Finset.sum_eq_zero fun ⟨r, q⟩ _ => ?_
      by_cases h1r : h1 = r
      · subst h1r; simp [U2inv_blk, dite_eq_right hh]
      · simp [U2_blk, dite_eq_right h1r]
  have hU2_blk_L : U2inv_blk * U2_blk = 1 := by
    ext ⟨h1, q⟩ ⟨h1', q'⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hh : h1 = h1'
    · subst hh
      rw [Fintype.sum_prod_type]
      have hsum : ∑ x : TwofoldIdx n n, ∑ b : Fin (2 * n + 1),
          U2inv_blk ⟨h1, q⟩ (x, b) * U2_blk (x, b) ⟨h1, q'⟩ =
          ∑ a : Fin (2 * rOf h1 + 1), ∑ b : Fin (2 * n + 1),
            U2inv h1 q (a, b) * U2 h1 (a, b) q' := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single h1]
        · simp only [U2inv_blk, U2_blk, Matrix.of_apply, ↓reduceDIte]
          rfl
        · intro r _ hrh
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          simp [U2inv_blk, dite_eq_right hrh.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hsum]
      have h := congrFun (congrFun (hU2_L h1) q) q'
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
      simpa [Matrix.one_apply] using h
    · rw [ite_eq_right (by intro h; exact hh (congrArg Sigma.fst h))]
      refine Finset.sum_eq_zero fun ⟨⟨r, a⟩, b⟩ _ => ?_
      by_cases h1r : h1 = r
      · subst h1r; simp [U2_blk, dite_eq_right hh]
      · simp [U2inv_blk, dite_eq_right h1r]
  let P_reidx : Matrix MidIdx (DecompIdx3 n) ℂ :=
    Matrix.of fun m d => if eIdx m = d then 1 else 0
  let P_reidx_inv : Matrix (DecompIdx3 n) MidIdx ℂ :=
    Matrix.of fun d m => if eIdx m = d then 1 else 0
  have hP_R : P_reidx * P_reidx_inv = 1 := by
    ext m₁ m₂
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (eIdx m₁)]
    · simp only [P_reidx, P_reidx_inv, Matrix.of_apply, ↓reduceIte, one_mul]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 (eIdx.injective h1.symm)
      · exfalso; subst h2; exact h1 rfl
      · rfl
    · intro d _ hd; simp [P_reidx, hd.symm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hP_L : P_reidx_inv * P_reidx = 1 := by
    ext d₁ d₂
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (eIdx.symm d₁)]
    · simp only [P_reidx, P_reidx_inv, Matrix.of_apply, Equiv.apply_symm_apply, ↓reduceIte,
        one_mul]
    · intro m _ hm
      simp only [P_reidx_inv, Matrix.of_apply]
      rw [ite_eq_right (fun h => hm (by rw [← h, Equiv.symm_apply_apply])), zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  let W : Matrix (TensorIdx3 n) (DecompIdx3 n) ℂ := U1_3 * U2_blk * P_reidx
  let Winv : Matrix (DecompIdx3 n) (TensorIdx3 n) ℂ := P_reidx_inv * U2inv_blk * U1inv_3
  have hWR : W * Winv = 1 := by
    calc
      W * Winv = U1_3 * (U2_blk * (P_reidx * P_reidx_inv) * U2inv_blk) * U1inv_3 := by
        simp only [W, Winv, Matrix.mul_assoc]
      _ = 1 := by rw [hP_R, Matrix.mul_one, hU2_blk_R, Matrix.mul_one, hU1_3_R]
  have hWL : Winv * W = 1 := by
    calc
      Winv * W = P_reidx_inv * (U2inv_blk * (U1inv_3 * U1_3) * U2_blk) * P_reidx := by
        simp only [W, Winv, Matrix.mul_assoc]
      _ = 1 := by rw [hU1_3_L, Matrix.mul_one, hU2_blk_L, Matrix.mul_one, hP_L]
  -- Intermediate representations on `TwofoldIdx n n × Fin (2n+1)` and `MidIdx`
  let ρ1sum := directSumRep (fun h1 : Fin (2 * min n n + 1) => irredRep (rOf h1) (ε1 h1) (hε1 h1))
  let ρmid1 := Osp12MatRep.tensor ρ1sum (V_n n)
  let ε2 : ∀ h1 : Fin (2 * min n n + 1), Fin (2 * min (rOf h1) n + 1) → ℂ :=
    fun h1 h2 => ε1 h1 * 1 * (-1 : ℂ) ^ h2.val
  have hε2 : ∀ h1 h2, ε2 h1 h2 * ε2 h1 h2 = 1 := fun h1 h2 => by
    dsimp only [ε2]
    calc
      ε1 h1 * 1 * (-1 : ℂ) ^ h2.val * (ε1 h1 * 1 * (-1 : ℂ) ^ h2.val)
          = (ε1 h1 * ε1 h1) * ((-1 : ℂ) * (-1 : ℂ)) ^ h2.val := by rw [mul_pow]; ring
      _ = 1 := by rw [hε1 h1]; norm_num
  -- Parity agreement: `ε2 h1 h2 = (-1)^(3n - s)` where `s = rOf h1 + n - h2`.
  have hpar_eq : ∀ (h1 : Fin (2 * min n n + 1)) (h2 : Fin (2 * min (rOf h1) n + 1)),
      ε2 h1 h2 = (-1 : ℂ) ^ (3 * n - (rOf h1 + n - h2.val)) := fun h1 h2 => by
    dsimp only [ε2, ε1, rOf]
    rw [one_mul, one_mul, mul_one, ← pow_add]
    have h2lt : h2.val ≤ 2 * min (n + n - h1.val) n := Nat.lt_succ_iff.mp h2.isLt
    have h2le : h2.val ≤ n + n - h1.val + n := by omega
    have h1le : h1.val ≤ 2 * n := by rw [hmin_nn] at h1; omega
    have heq : 3 * n - (n + n - h1.val + n - h2.val) = h1.val + h2.val := by omega
    rw [heq]
  -- Helper: intertwining `rep123` with `ρmid1` via `U1_3 = U1 ⊗ₖ 1`
  have hU1_3_P : (rep123 n).P * U1_3 = U1_3 * ρmid1.P := by
    change (((irredRep n 1 (mul_one 1)).tensor (irredRep n 1 (mul_one 1))).P ⊗ₖ (V_n n).R +
        1 ⊗ₖ (V_n n).P) * (U1 ⊗ₖ 1) =
      (U1 ⊗ₖ 1) * (ρ1sum.P ⊗ₖ (V_n n).R + 1 ⊗ₖ (V_n n).P)
    simp only [Matrix.add_mul, Matrix.mul_add, kronecker_mul_kronecker, Matrix.mul_one,
      Matrix.one_mul, hU1_P]
    rfl
  have hU1_3_N : (rep123 n).N * U1_3 = U1_3 * ρmid1.N := by
    change (((irredRep n 1 (mul_one 1)).tensor (irredRep n 1 (mul_one 1))).N ⊗ₖ (V_n n).R +
        1 ⊗ₖ (V_n n).N) * (U1 ⊗ₖ 1) =
      (U1 ⊗ₖ 1) * (ρ1sum.N ⊗ₖ (V_n n).R + 1 ⊗ₖ (V_n n).N)
    simp only [Matrix.add_mul, Matrix.mul_add, kronecker_mul_kronecker, Matrix.mul_one,
      Matrix.one_mul, hU1_N]
    rfl
  have hU1_3_Rop : (rep123 n).R * U1_3 = U1_3 * ρmid1.R := by
    change (((irredRep n 1 (mul_one 1)).tensor (irredRep n 1 (mul_one 1))).R ⊗ₖ (V_n n).R) *
        (U1 ⊗ₖ 1) =
      (U1 ⊗ₖ 1) * (ρ1sum.R ⊗ₖ (V_n n).R)
    simp only [kronecker_mul_kronecker, Matrix.mul_one, Matrix.one_mul, hU1_Rop]
    rfl
  have hU1_3_H2 : (rep123 n).H2 * U1_3 = U1_3 * ρmid1.H2 := by
    change (((irredRep n 1 (mul_one 1)).tensor (irredRep n 1 (mul_one 1))).H2 ⊗ₖ 1 +
        1 ⊗ₖ (V_n n).H2) * (U1 ⊗ₖ 1) =
      (U1 ⊗ₖ 1) * (ρ1sum.H2 ⊗ₖ 1 + 1 ⊗ₖ (V_n n).H2)
    simp only [Matrix.add_mul, Matrix.mul_add, kronecker_mul_kronecker, Matrix.mul_one,
      Matrix.one_mul, hU1_H2]
    rfl
  -- Helper: intertwining `ρmid1` with blockwise `ρsum` on `MidIdx` via `U2_blk`, then reindexing!
  have hstep23 : ∀ (f1 : ∀ h1, Matrix (Fin (2 * rOf h1 + 1) × Fin (2 * n + 1)) (Fin (2 * rOf h1 + 1) × Fin (2 * n + 1)) ℂ)
      (f2 : ∀ h1 h2, Matrix (Fin (2 * (rOf h1 + n - h2.val) + 1)) (Fin (2 * (rOf h1 + n - h2.val) + 1)) ℂ)
      (A1 : Matrix (TwofoldIdx n n × Fin (2 * n + 1)) (TwofoldIdx n n × Fin (2 * n + 1)) ℂ)
      (A3 : Matrix (DecompIdx3 n) (DecompIdx3 n) ℂ),
      (∀ (h1 : Fin (2 * min n n + 1)) (a : Fin (2 * rOf h1 + 1)) (b : Fin (2 * n + 1))
         (h1' : Fin (2 * min n n + 1)) (a' : Fin (2 * rOf h1' + 1)) (b' : Fin (2 * n + 1)),
        A1 (⟨h1, a⟩, b) (⟨h1', a'⟩, b') =
          if h : h1 = h1' then f1 h1 (a, b) (h ▸ a', b') else 0) →
      (∀ h1, f1 h1 * U2 h1 = U2 h1 *
        Matrix.of (fun p q : TwofoldIdx (rOf h1) n =>
          if hpq : p.1 = q.1 then f2 h1 p.1 p.2 (hpq ▸ q.2) else 0)) →
      (∀ (h1 : Fin (2 * min n n + 1)) (h2 : Fin (2 * min (rOf h1) n + 1))
         (k : Fin (2 * (rOf h1 + n - h2.val) + 1))
         (h1' : Fin (2 * min n n + 1)) (h2' : Fin (2 * min (rOf h1') n + 1))
         (k' : Fin (2 * (rOf h1' + n - h2'.val) + 1)),
        A3 (eIdx ⟨h1, ⟨h2, k⟩⟩) (eIdx ⟨h1', ⟨h2', k'⟩⟩) =
        if h : h1 = h1' then
          if hh2 : h2 = h ▸ h2' then
            f2 h1 h2 k (by cases h; cases hh2; exact k')
          else 0
        else 0) →
      A1 * (U2_blk * P_reidx) = (U2_blk * P_reidx) * A3 := by
    intro f1 f2 A1 A3 hA1 hU2_int hA3
    have hM2 : A1 * U2_blk = U2_blk * Matrix.of (fun m₁ m₂ : MidIdx => A3 (eIdx m₁) (eIdx m₂)) := by
      ext ⟨⟨h1, a⟩, b⟩ ⟨h1', ⟨h2', k'⟩⟩
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.of_apply]
      by_cases hh : h1 = h1'
      · subst hh
        have hL : ∑ x : TwofoldIdx n n × Fin (2 * n + 1),
            A1 (⟨h1, a⟩, b) x * U2_blk x ⟨h1, ⟨h2', k'⟩⟩ = (f1 h1 * U2 h1) (a, b) ⟨h2', k'⟩ := by
          rw [Fintype.sum_prod_type, Fintype.sum_sigma, Finset.sum_eq_single h1]
          · rw [Matrix.mul_apply, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
            simp [hA1, U2_blk]
          · intro r _ hrh
            refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => ?_
            simp [hA1, dite_eq_right hrh.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hR : ∑ m : MidIdx, U2_blk (⟨h1, a⟩, b) m * A3 (eIdx m) (eIdx ⟨h1, ⟨h2', k'⟩⟩) =
            (U2 h1 * Matrix.of (fun p q : TwofoldIdx (rOf h1) n =>
              if hpq : p.1 = q.1 then f2 h1 p.1 p.2 (hpq ▸ q.2) else 0)) (a, b) ⟨h2', k'⟩ := by
          rw [Fintype.sum_sigma, Finset.sum_eq_single h1]
          · rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun ⟨h2, k⟩ _ => ?_
            simp only [U2_blk, Matrix.of_apply, ↓reduceDIte, hA3]
            by_cases hh2 : h2 = h2'
            · subst hh2; rfl
            · simp [dite_eq_right hh2]
          · intro r _ hrh
            refine Finset.sum_eq_zero fun p _ => by simp [U2_blk, dite_eq_right hrh.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hL, hR, hU2_int h1]
      · have hL : ∑ x : TwofoldIdx n n × Fin (2 * n + 1),
            A1 (⟨h1, a⟩, b) x * U2_blk x ⟨h1', ⟨h2', k'⟩⟩ = 0 := by
          refine Finset.sum_eq_zero fun ⟨⟨r, a'⟩, b'⟩ _ => ?_
          by_cases h1r : h1 = r
          · subst h1r; simp [U2_blk, dite_eq_right hh]
          · simp [hA1, dite_eq_right h1r]
        have hR : ∑ m : MidIdx, U2_blk (⟨h1, a⟩, b) m * A3 (eIdx m) (eIdx ⟨h1', ⟨h2', k'⟩⟩) = 0 := by
          refine Finset.sum_eq_zero fun ⟨r, ⟨h2, k⟩⟩ _ => ?_
          by_cases h1r : h1 = r
          · subst h1r; simp [hA3, dite_eq_right hh]
          · simp [U2_blk, dite_eq_right h1r]
        rw [hL, hR]
    have hP_int : Matrix.of (fun m₁ m₂ : MidIdx => A3 (eIdx m₁) (eIdx m₂)) * P_reidx =
        P_reidx * A3 := by
      ext m d
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (eIdx.symm d),
        Finset.sum_eq_single (eIdx m)]
      · simp [P_reidx]
      · intro d' _ hd'; simp [P_reidx, hd'.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro m' _ hm'
        simp only [P_reidx, Matrix.of_apply]
        rw [ite_eq_right (fun h => hm' (by rw [← h, Equiv.symm_apply_apply])), mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [← Matrix.mul_assoc, hM2, Matrix.mul_assoc, hP_int, ← Matrix.mul_assoc]
  -- Helper: check `A3 (eIdx m₁) (eIdx m₂)` for a `decompRep3` matrix
  have hdecomp_reidx : ∀ (F : ∀ c : ℕ, (ε : ℂ) → (ε * ε = 1) → Matrix (Fin (2 * c + 1)) (Fin (2 * c + 1)) ℂ),
      ∀ (h1 : Fin (2 * min n n + 1)) (h2 : Fin (2 * min (rOf h1) n + 1))
        (k : Fin (2 * (rOf h1 + n - h2.val) + 1))
        (h1' : Fin (2 * min n n + 1)) (h2' : Fin (2 * min (rOf h1') n + 1))
        (k' : Fin (2 * (rOf h1' + n - h2'.val) + 1)),
        (Matrix.of fun p q : DecompIdx3 n =>
          if h : p.1 = q.1 then
            if p.2.1 = h ▸ q.2.1 then
              F p.1.val ((-1 : ℂ) ^ (3 * n - p.1.val))
                (by rw [← pow_add, ← two_mul, pow_mul]; norm_num) p.2.2 (h ▸ q.2.2)
            else 0
          else 0) (eIdx ⟨h1, ⟨h2, k⟩⟩) (eIdx ⟨h1', ⟨h2', k'⟩⟩) =
        if h : h1 = h1' then
          if hh2 : h2 = h ▸ h2' then
            F (rOf h1 + n - h2.val) (ε2 h1 h2) (hε2 h1 h2) k (by cases h; cases hh2; exact k')
          else 0
        else 0 := by
    intro F h1 h2 k h1' h2' k'
    simp only [Matrix.of_apply]
    by_cases hh1 : h1 = h1'
    · subst hh1
      rw [dite_eq_left rfl]
      by_cases hh2 : h2 = h2'
      · subst hh2
        rw [dite_eq_left rfl]
        have hs : (eIdx ⟨h1, ⟨h2, k⟩⟩).1 = (eIdx ⟨h1, ⟨h2, k'⟩⟩).1 := rfl
        have hi : (eIdx ⟨h1, ⟨h2, k⟩⟩).2.1 = (eIdx ⟨h1, ⟨h2, k'⟩⟩).2.1 := rfl
        rw [dite_eq_left hs, ite_eq_left hi]
        have hF_eq : ∀ {c : ℕ} {ε₁ ε₂ : ℂ} (hp1 : ε₁ * ε₁ = 1) (hp2 : ε₂ * ε₂ = 1),
            ε₁ = ε₂ → F c ε₁ hp1 = F c ε₂ hp2 := by
          rintro c ε _ hp1 hp2 rfl; rfl
        exact congrFun (congrFun (hF_eq _ _ (hpar_eq h1 h2).symm) k) k'
      · rw [dite_eq_right hh2]
        by_cases hs : (eIdx ⟨h1, ⟨h2, k⟩⟩).1 = (eIdx ⟨h1, ⟨h2', k'⟩⟩).1
        · exfalso
          have hval : rOf h1 + n - h2.val = rOf h1 + n - h2'.val := congrArg Fin.val hs
          have h2lt : h2.val ≤ rOf h1 + n := by
            have := Nat.lt_succ_iff.mp h2.isLt; omega
          have h2'lt : h2'.val ≤ rOf h1 + n := by
            have := Nat.lt_succ_iff.mp h2'.isLt; omega
          exact hh2 (Fin.ext (by omega))
        · rw [dite_eq_right hs]
    · rw [dite_eq_right hh1]
      by_cases hs : (eIdx ⟨h1, ⟨h2, k⟩⟩).1 = (eIdx ⟨h1', ⟨h2', k'⟩⟩).1
      · rw [dite_eq_left hs]
        have hne_i : (eIdx ⟨h1, ⟨h2, k⟩⟩).2.1 ≠ hs ▸ (eIdx ⟨h1', ⟨h2', k'⟩⟩).2.1 := by
          intro hi
          have hval : (eIdx ⟨h1, ⟨h2, k⟩⟩).2.1.val = (eIdx ⟨h1', ⟨h2', k'⟩⟩).2.1.val := by
            have h1'' : ∀ {s₁ s₂ : Fin (3 * n + 1)} (he : s₁ = s₂)
                (x : Fin (blockDim n s₂.val)), (he ▸ x).val = x.val := by
              rintro s _ rfl x; rfl
            rw [← h1'' hs, ← hi]
          have hval' : n + n - h1.val - LIdx n (n + n - h1.val + n - h2.val) =
              n + n - h1'.val - LIdx n (n + n - h1'.val + n - h2'.val) := hval
          have hs_val : n + n - h1.val + n - h2.val = n + n - h1'.val + n - h2'.val :=
            congrArg Fin.val hs
          have h1lt : h1.val ≤ 2 * n := by have := h1.isLt; omega
          have h1'lt : h1'.val ≤ 2 * n := by have := h1'.isLt; omega
          have h2lt : h2.val ≤ 2 * min (n + n - h1.val) n := Nat.lt_succ_iff.mp h2.isLt
          have h2'lt : h2'.val ≤ 2 * min (n + n - h1'.val) n := Nat.lt_succ_iff.mp h2'.isLt
          have hL1 : LIdx n (n + n - h1.val + n - h2.val) ≤ n + n - h1.val := by
            unfold LIdx; split_ifs <;> omega
          have hL2 : LIdx n (n + n - h1'.val + n - h2'.val) ≤ n + n - h1'.val := by
            unfold LIdx; split_ifs <;> omega
          rw [hs_val] at hL1 hval'
          have h1eq : h1.val = h1'.val := by omega
          exact hh1 (Fin.ext h1eq)
        rw [ite_eq_right hne_i]
      · rw [dite_eq_right hs]
  -- Apply `hstep23` to `P, N, R, H2`!
  have hW_P : (rep123 n).P * W = W * (decompRep3 n).P := by
    dsimp only [W]
    rw [Matrix.mul_assoc U1_3, ← Matrix.mul_assoc (rep123 n).P, hU1_3_P, Matrix.mul_assoc,
      Matrix.mul_assoc U1_3 (U2_blk * P_reidx)]
    refine congrArg (U1_3 * ·) (hstep23
      (fun h1 => (Osp12MatRep.tensor (irredRep (rOf h1) (ε1 h1) (hε1 h1)) (V_n n)).P)
      (fun h1 h2 => (irredRep (rOf h1 + n - h2.val) (ε2 h1 h2) (hε2 h1 h2)).P)
      ρmid1.P (decompRep3 n).P ?_ hU2_P
      (hdecomp_reidx (fun c ε hε => (irredRep c ε hε).P)))
    intro h1 a b h1' a' b'
    simp only [ρmid1, ρ1sum, Osp12MatRep.tensor, directSumRep, blockDiagMat, Matrix.add_apply,
      Matrix.kronecker_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hh : h1 = h1'
    · subst hh; simp
    · simp [Sigma.mk.injEq, hh]
  have hW_N : (rep123 n).N * W = W * (decompRep3 n).N := by
    dsimp only [W]
    rw [Matrix.mul_assoc U1_3, ← Matrix.mul_assoc (rep123 n).N, hU1_3_N, Matrix.mul_assoc,
      Matrix.mul_assoc U1_3 (U2_blk * P_reidx)]
    refine congrArg (U1_3 * ·) (hstep23
      (fun h1 => (Osp12MatRep.tensor (irredRep (rOf h1) (ε1 h1) (hε1 h1)) (V_n n)).N)
      (fun h1 h2 => (irredRep (rOf h1 + n - h2.val) (ε2 h1 h2) (hε2 h1 h2)).N)
      ρmid1.N (decompRep3 n).N ?_ hU2_N
      (hdecomp_reidx (fun c ε hε => (irredRep c ε hε).N)))
    intro h1 a b h1' a' b'
    simp only [ρmid1, ρ1sum, Osp12MatRep.tensor, directSumRep, blockDiagMat, Matrix.add_apply,
      Matrix.kronecker_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hh : h1 = h1'
    · subst hh; simp
    · simp [Sigma.mk.injEq, hh]
  have hW_Rop : (rep123 n).R * W = W * (decompRep3 n).R := by
    dsimp only [W]
    rw [Matrix.mul_assoc U1_3, ← Matrix.mul_assoc (rep123 n).R, hU1_3_Rop, Matrix.mul_assoc,
      Matrix.mul_assoc U1_3 (U2_blk * P_reidx)]
    refine congrArg (U1_3 * ·) (hstep23
      (fun h1 => (Osp12MatRep.tensor (irredRep (rOf h1) (ε1 h1) (hε1 h1)) (V_n n)).R)
      (fun h1 h2 => (irredRep (rOf h1 + n - h2.val) (ε2 h1 h2) (hε2 h1 h2)).R)
      ρmid1.R (decompRep3 n).R ?_ hU2_Rop
      (hdecomp_reidx (fun c ε hε => (irredRep c ε hε).R)))
    intro h1 a b h1' a' b'
    simp only [ρmid1, ρ1sum, Osp12MatRep.tensor, directSumRep, blockDiagMat, Matrix.kronecker_apply,
      Matrix.of_apply]
    by_cases hh : h1 = h1'
    · subst hh; simp
    · simp [dite_eq_right hh]
  have hW_H2 : (rep123 n).H2 * W = W * (decompRep3 n).H2 := by
    dsimp only [W]
    rw [Matrix.mul_assoc U1_3, ← Matrix.mul_assoc (rep123 n).H2, hU1_3_H2, Matrix.mul_assoc,
      Matrix.mul_assoc U1_3 (U2_blk * P_reidx)]
    refine congrArg (U1_3 * ·) (hstep23
      (fun h1 => (Osp12MatRep.tensor (irredRep (rOf h1) (ε1 h1) (hε1 h1)) (V_n n)).H2)
      (fun h1 h2 => (irredRep (rOf h1 + n - h2.val) (ε2 h1 h2) (hε2 h1 h2)).H2)
      ρmid1.H2 (decompRep3 n).H2 ?_ hU2_H2
      (hdecomp_reidx (fun c ε hε => (irredRep c ε hε).H2)))
    intro h1 a b h1' a' b'
    simp only [ρmid1, ρ1sum, Osp12MatRep.tensor, directSumRep, blockDiagMat, Matrix.add_apply,
      Matrix.kronecker_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hh : h1 = h1'
    · subst hh; simp
    · simp [Sigma.mk.injEq, hh]
  -- Compute `Winv * XMat n * W`!
  have hQ12_diag : U1inv_3 * casimir12 n * U1_3 =
      Matrix.diagonal (fun p : TwofoldIdx n n × Fin (2 * n + 1) =>
        ε1 p.1.1 * (2 * (rOf p.1.1 : ℂ) + 1)) := by
    have hQ1 : (Osp12MatRep.tensor (V_n n) (V_n n)).casimir8 * U1 = U1 * ρ1sum.casimir8 := by
      have hU1_P' : (Osp12MatRep.tensor (V_n n) (V_n n)).P * U1 = U1 * ρ1sum.P := hU1_P
      have hU1_N' : (Osp12MatRep.tensor (V_n n) (V_n n)).N * U1 = U1 * ρ1sum.N := hU1_N
      have hU1_R' : (Osp12MatRep.tensor (V_n n) (V_n n)).R * U1 = U1 * ρ1sum.R := hU1_Rop
      have hPN1 : (Osp12MatRep.tensor (V_n n) (V_n n)).P * (Osp12MatRep.tensor (V_n n) (V_n n)).N * U1 =
          U1 * (ρ1sum.P * ρ1sum.N) := by
        rw [Matrix.mul_assoc, hU1_N', ← Matrix.mul_assoc, hU1_P', Matrix.mul_assoc]
      have hNP1 : (Osp12MatRep.tensor (V_n n) (V_n n)).N * (Osp12MatRep.tensor (V_n n) (V_n n)).P * U1 =
          U1 * (ρ1sum.N * ρ1sum.P) := by
        rw [Matrix.mul_assoc, hU1_P', ← Matrix.mul_assoc, hU1_N', Matrix.mul_assoc]
      unfold Osp12MatRep.casimir8
      calc
        ((2 : ℂ) • ((Osp12MatRep.tensor (V_n n) (V_n n)).P * (Osp12MatRep.tensor (V_n n) (V_n n)).N -
            (Osp12MatRep.tensor (V_n n) (V_n n)).N * (Osp12MatRep.tensor (V_n n) (V_n n)).P) + 1) *
            (Osp12MatRep.tensor (V_n n) (V_n n)).R * U1
            = ((2 : ℂ) • ((Osp12MatRep.tensor (V_n n) (V_n n)).P *
                (Osp12MatRep.tensor (V_n n) (V_n n)).N -
                (Osp12MatRep.tensor (V_n n) (V_n n)).N *
                (Osp12MatRep.tensor (V_n n) (V_n n)).P) + 1) * (U1 * ρ1sum.R) := by
              rw [Matrix.mul_assoc, hU1_R']
        _ = ((2 : ℂ) • ((Osp12MatRep.tensor (V_n n) (V_n n)).P *
                (Osp12MatRep.tensor (V_n n) (V_n n)).N * U1 -
                (Osp12MatRep.tensor (V_n n) (V_n n)).N *
                (Osp12MatRep.tensor (V_n n) (V_n n)).P * U1) + U1) * ρ1sum.R := by
              rw [← Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_mul]
        _ = ((2 : ℂ) • (U1 * (ρ1sum.P * ρ1sum.N) - U1 * (ρ1sum.N * ρ1sum.P)) + U1) * ρ1sum.R := by
              rw [hPN1, hNP1]
        _ = U1 * (((2 : ℂ) • (ρ1sum.P * ρ1sum.N - ρ1sum.N * ρ1sum.P) + 1) * ρ1sum.R) := by
              have hadd : (2 : ℂ) • (U1 * (ρ1sum.P * ρ1sum.N) - U1 * (ρ1sum.N * ρ1sum.P)) + U1 =
                  U1 * ((2 : ℂ) • (ρ1sum.P * ρ1sum.N - ρ1sum.N * ρ1sum.P) + 1) := by
                rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_sub]
              rw [hadd, Matrix.mul_assoc]
    have hρ1Q : ρ1sum.casimir8 =
        Matrix.diagonal (fun p : TwofoldIdx n n => ε1 p.1 * (2 * (rOf p.1 : ℂ) + 1)) := by
      have hsmul : ∀ (c : ℂ) (A : ∀ i : Fin (2 * min n n + 1),
          Matrix (Fin (2 * rOf i + 1)) (Fin (2 * rOf i + 1)) ℂ),
          c • blockDiagMat A = blockDiagMat (fun i => c • A i) := fun c A => by
        ext ⟨i, a⟩ ⟨j, b⟩
        by_cases h : i = j
        · subst h; simp [blockDiagMat]
        · simp [blockDiagMat, dite_eq_right h]
      unfold Osp12MatRep.casimir8
      simp only [ρ1sum, directSumRep, blockDiagMat_mul, blockDiagMat_sub, ← blockDiagMat_one]
      rw [hsmul, blockDiagMat_add, blockDiagMat_mul]
      ext ⟨h1, a⟩ ⟨h1', a'⟩
      by_cases hh : h1 = h1'
      · subst hh
        simp only [blockDiagMat, Matrix.of_apply, ↓reduceDIte, Matrix.diagonal_apply,
          Sigma.mk.injEq, heq_eq_eq, true_and]
        have hcas := congrFun (congrFun (irredRep_casimir8 (rOf h1) (ε1 h1) (hε1 h1)) a) a'
        simpa [Osp12MatRep.casimir8, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hcas
      · simp [blockDiagMat, Sigma.mk.injEq, hh]
    unfold U1inv_3 casimir12 U1_3
    rw [kronecker_mul_kronecker, kronecker_mul_kronecker, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc, hQ1, ← Matrix.mul_assoc, hU1_L, Matrix.one_mul, hρ1Q]
    ext ⟨p, b⟩ ⟨p', b'⟩
    simp only [Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hp : p = p' <;> by_cases hb : b = b' <;> simp [hp, hb]
  have hWX : Winv * XMat n * W =
      Matrix.diagonal (fun p : DecompIdx3 n => xVal (LIdx n p.1.val + p.2.1.val)) := by
    have hXQ : Winv * XMat n * W = (1 / 2 : ℂ) • (1 - Winv * casimir12 n * W) := by
      unfold XMat
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hWL]
    rw [hXQ]
    have hWQ12 : Winv * casimir12 n * W =
        Matrix.diagonal (fun p : DecompIdx3 n =>
          (-1 : ℂ) ^ (LIdx n p.1.val + p.2.1.val) * (2 * ((LIdx n p.1.val + p.2.1.val : ℕ) : ℂ) + 1)) := by
      have hmid : U2inv_blk * (U1inv_3 * casimir12 n * U1_3) * U2_blk =
          Matrix.diagonal (fun m : MidIdx => ε1 m.1 * (2 * (rOf m.1 : ℂ) + 1)) := by
        rw [hQ12_diag]
        have hcomm : Matrix.diagonal (fun p : TwofoldIdx n n × Fin (2 * n + 1) =>
              ε1 p.1.1 * (2 * (rOf p.1.1 : ℂ) + 1)) * U2_blk =
            U2_blk * Matrix.diagonal (fun m : MidIdx => ε1 m.1 * (2 * (rOf m.1 : ℂ) + 1)) := by
          ext ⟨⟨h1, a⟩, b⟩ ⟨h1', q⟩
          simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, U2_blk, Matrix.of_apply]
          by_cases hh : h1 = h1'
          · subst hh; simp [mul_comm]
          · simp [dite_eq_right hh]
        rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hU2_blk_L, Matrix.one_mul]
      calc
        Winv * casimir12 n * W
            = P_reidx_inv * (U2inv_blk * (U1inv_3 * casimir12 n * U1_3) * U2_blk) * P_reidx := by
              simp only [W, Winv, Matrix.mul_assoc]
        _ = P_reidx_inv * Matrix.diagonal (fun m : MidIdx => ε1 m.1 * (2 * (rOf m.1 : ℂ) + 1)) *
              P_reidx := by rw [hmid]
        _ = Matrix.diagonal (fun p : DecompIdx3 n =>
              (-1 : ℂ) ^ (LIdx n p.1.val + p.2.1.val) *
                (2 * ((LIdx n p.1.val + p.2.1.val : ℕ) : ℂ) + 1)) := by
              ext d₁ d₂
              rw [Matrix.mul_apply, Matrix.diagonal_apply]
              simp only [Matrix.mul_diagonal]
              rw [Finset.sum_eq_single (eIdx.symm d₁)]
              · simp only [P_reidx_inv, P_reidx, Matrix.of_apply, Equiv.apply_symm_apply,
                  ↓reduceIte, one_mul]
                split_ifs with hd
                · subst hd
                  rw [mul_one]
                  have hr : rOf (eIdx.symm d₁).1 = LIdx n d₁.1.val + d₁.2.1.val := by
                    change n + n - (2 * n - (LIdx n d₁.1.val + d₁.2.1.val)) =
                      LIdx n d₁.1.val + d₁.2.1.val
                    have hU : LIdx n d₁.1.val + d₁.2.1.val ≤ UIdx n d₁.1.val := by
                      have := d₁.2.1.isLt; unfold blockDim at this
                      have := LIdx_le_UIdx (Nat.lt_succ_iff.mp d₁.1.isLt); omega
                    have hU2 : UIdx n d₁.1.val ≤ 2 * n := UIdx_le_two_mul n d₁.1.val
                    omega
                  have he1 : ε1 (eIdx.symm d₁).1 = (-1 : ℂ) ^ (LIdx n d₁.1.val + d₁.2.1.val) := by
                    change 1 * 1 * (-1 : ℂ) ^ (2 * n - (LIdx n d₁.1.val + d₁.2.1.val)) =
                      (-1 : ℂ) ^ (LIdx n d₁.1.val + d₁.2.1.val)
                    rw [one_mul, one_mul]
                    have hle : LIdx n d₁.1.val + d₁.2.1.val ≤ 2 * n := by
                      have := d₁.2.1.isLt; unfold blockDim at this
                      have := LIdx_le_UIdx (Nat.lt_succ_iff.mp d₁.1.isLt)
                      have := UIdx_le_two_mul n d₁.1.val; omega
                    have hdiff : (-1 : ℂ) ^ (2 * n - (LIdx n d₁.1.val + d₁.2.1.val)) *
                        (-1 : ℂ) ^ (LIdx n d₁.1.val + d₁.2.1.val) = 1 := by
                      rw [← pow_add, Nat.sub_add_cancel hle, pow_mul]; norm_num
                    have hsq : (-1 : ℂ) ^ (LIdx n d₁.1.val + d₁.2.1.val) *
                        (-1 : ℂ) ^ (LIdx n d₁.1.val + d₁.2.1.val) = 1 := by
                      rw [← pow_add, ← two_mul, pow_mul]; norm_num
                    calc
                      (-1 : ℂ) ^ (2 * n - (LIdx n d₁.1.val + d₁.2.1.val))
                          = (-1 : ℂ) ^ (2 * n - (LIdx n d₁.1.val + d₁.2.1.val)) *
                              ((-1 : ℂ) ^ (LIdx n d₁.1.val + d₁.2.1.val) *
                                (-1 : ℂ) ^ (LIdx n d₁.1.val + d₁.2.1.val)) := by rw [hsq, mul_one]
                      _ = (-1 : ℂ) ^ (LIdx n d₁.1.val + d₁.2.1.val) := by
                            rw [← mul_assoc, hdiff, one_mul]
                  rw [hr, he1]
                · rw [mul_zero]
              · intro m _ hm
                simp only [P_reidx_inv, Matrix.of_apply]
                rw [ite_eq_right (fun h => hm (by rw [← h, Equiv.symm_apply_apply])), zero_mul, zero_mul]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hWQ12]
    ext d₁ d₂
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs with h
    · subst h; rw [xVal_formula]; ring
    · simp
  -- Compute `Winv * omegaMat n * W`!
  have hWW : Winv * omegaMat n * W =
      Matrix.diagonal (fun p : DecompIdx3 n => tVal n p.1.val - 1) := by
    have hQ123_W : casimir123 n * W = W * (decompRep3 n).casimir8 := by
      have hPNW : (rep123 n).P * (rep123 n).N * W = W * ((decompRep3 n).P * (decompRep3 n).N) := by
        rw [Matrix.mul_assoc, hW_N, ← Matrix.mul_assoc, hW_P, Matrix.mul_assoc]
      have hNPW : (rep123 n).N * (rep123 n).P * W = W * ((decompRep3 n).N * (decompRep3 n).P) := by
        rw [Matrix.mul_assoc, hW_P, ← Matrix.mul_assoc, hW_N, Matrix.mul_assoc]
      unfold casimir123 Osp12MatRep.casimir8
      calc
        ((2 : ℂ) • ((rep123 n).P * (rep123 n).N - (rep123 n).N * (rep123 n).P) + 1) *
            (rep123 n).R * W
            = ((2 : ℂ) • ((rep123 n).P * (rep123 n).N - (rep123 n).N * (rep123 n).P) + 1) *
                (W * (decompRep3 n).R) := by rw [Matrix.mul_assoc, hW_Rop]
        _ = ((2 : ℂ) • ((rep123 n).P * (rep123 n).N * W - (rep123 n).N * (rep123 n).P * W) + W) *
              (decompRep3 n).R := by
              rw [← Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_mul]
        _ = ((2 : ℂ) • (W * ((decompRep3 n).P * (decompRep3 n).N) -
                W * ((decompRep3 n).N * (decompRep3 n).P)) + W) * (decompRep3 n).R := by
              rw [hPNW, hNPW]
        _ = W * (((2 : ℂ) • ((decompRep3 n).P * (decompRep3 n).N -
                (decompRep3 n).N * (decompRep3 n).P) + 1) * (decompRep3 n).R) := by
              have hadd : (2 : ℂ) • (W * ((decompRep3 n).P * (decompRep3 n).N) -
                  W * ((decompRep3 n).N * (decompRep3 n).P)) + W =
                  W * ((2 : ℂ) • ((decompRep3 n).P * (decompRep3 n).N -
                    (decompRep3 n).N * (decompRep3 n).P) + 1) := by
                rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_sub]
              rw [hadd, Matrix.mul_assoc]
    unfold omegaMat
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hWL, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hWL,
      Matrix.mul_assoc Winv, hQ123_W, ← Matrix.mul_assoc, hWL, Matrix.one_mul, decompRep3_casimir8]
    ext d₁ d₂
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      rw [tVal_formula n d₁.1.val]
      push_cast; ring
    · simp
  exact ⟨W, Winv, hWR, hWL, hW_P, hW_N, hW_Rop, hW_H2, hWX, hWW⟩

/-- Concrete generators of `C_n n` as subtype elements. -/
noncomputable def X_cn (n : ℕ) : C_n n := ⟨XMat n, XMat_mem_C_n n⟩
noncomputable def Y_cn (n : ℕ) : C_n n := ⟨YMat n, YMat_mem_C_n n⟩
noncomputable def Z_cn (n : ℕ) : C_n n := ⟨ZMat n, ZMat_mem_C_n n⟩
noncomputable def omega_cn (n : ℕ) : C_n n := ⟨omegaMat n, omegaMat_mem_C_n n⟩

/-- Exact centralizer isomorphism:
`C_n ≃ₐ[ℂ] ∀ s : Fin (3n + 1), Matrix (Fin (U(s) - L(s) + 1)) (Fin (U(s) - L(s) + 1)) ℂ`,
sending `X_cn` to the diagonal `x_{L(s) + idx}` matrix in each block and `omega_cn` to the
scalar `(t_s - 1) • 1` matrix in each block. -/
theorem exists_centralizerEquiv (n : ℕ) :
    ∃ Φ : C_n n ≃ₐ[ℂ]
        (∀ s : Fin (3 * n + 1), Matrix (Fin (blockDim n s.val)) (Fin (blockDim n s.val)) ℂ),
      (∀ s, Φ (X_cn n) s = Matrix.diagonal (fun idx : Fin (blockDim n s.val) =>
        xVal (LIdx n s.val + idx.val))) ∧
      (∀ s, Φ (omega_cn n) s = (tVal n s.val - 1) • 1) := by
  obtain ⟨W, Winv, hWR, hWL, hW_P, hW_N, hW_R, hW_H2, hWX, hWW⟩ := threefold_decomp n
  let εs : Fin (3 * n + 1) → ℂ := fun s => (-1 : ℂ) ^ (3 * n - s.val)
  have hεs : ∀ s : Fin (3 * n + 1), εs s * εs s = 1 := fun s => by
    dsimp only [εs]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  -- Characterization of matrices on `DecompIdx3 n` commuting with `decompRep3 n`.
  have hcomm_decomp : ∀ M : Matrix (DecompIdx3 n) (DecompIdx3 n) ℂ,
      M * (decompRep3 n).P = (decompRep3 n).P * M →
      M * (decompRep3 n).N = (decompRep3 n).N * M →
      M * (decompRep3 n).R = (decompRep3 n).R * M →
      M * (decompRep3 n).H2 = (decompRep3 n).H2 * M →
      ∀ (s₁ s₂ : Fin (3 * n + 1)) (i₁ : Fin (blockDim n s₁.val)) (i₂ : Fin (blockDim n s₂.val))
        (k₁ : Fin (2 * s₁.val + 1)) (k₂ : Fin (2 * s₂.val + 1)),
        M ⟨s₁, i₁, k₁⟩ ⟨s₂, i₂, k₂⟩ =
          if h : s₁ = s₂ then
            if k₁ = h ▸ k₂ then M ⟨s₁, i₁, ⟨0, Nat.succ_pos _⟩⟩ ⟨s₂, i₂, ⟨0, Nat.succ_pos _⟩⟩ else 0
          else 0 := by
    intro M hP hN hR hH2 s₁ s₂ i₁ i₂ k₁ k₂
    let B : Matrix (Fin (2 * s₁.val + 1)) (Fin (2 * s₂.val + 1)) ℂ :=
      Matrix.of fun a b => M ⟨s₁, i₁, a⟩ ⟨s₂, i₂, b⟩
    have hblock : ∀ (F : ∀ s : Fin (3 * n + 1), Matrix (Fin (2 * s.val + 1)) (Fin (2 * s.val + 1)) ℂ),
        M * Matrix.of (fun p q : DecompIdx3 n =>
          if h : p.1 = q.1 then if p.2.1 = h ▸ q.2.1 then F p.1 p.2.2 (h ▸ q.2.2) else 0 else 0) =
        Matrix.of (fun p q : DecompIdx3 n =>
          if h : p.1 = q.1 then if p.2.1 = h ▸ q.2.1 then F p.1 p.2.2 (h ▸ q.2.2) else 0 else 0) * M →
        F s₁ * B = B * F s₂ := by
      intro F hF
      ext a b
      have h := congrFun (congrFun hF ⟨s₁, i₁, a⟩) ⟨s₂, i₂, b⟩
      rw [Matrix.mul_apply, Matrix.mul_apply] at h
      simp only [Matrix.of_apply] at h
      have hL : ∑ p : DecompIdx3 n, M ⟨s₁, i₁, a⟩ p *
          (if h : p.1 = s₂ then if p.2.1 = h ▸ i₂ then F p.1 p.2.2 (h ▸ b) else 0 else 0) =
          (B * F s₂) a b := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single s₂]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single i₂]
          · simp [B, Matrix.mul_apply]
          · intro j _ hji; refine Finset.sum_eq_zero fun l _ => by simp [hji]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro s' _ hs'; refine Finset.sum_eq_zero fun x _ => by simp [dite_eq_right hs']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hR' : ∑ p : DecompIdx3 n,
          (if h : s₁ = p.1 then if i₁ = h ▸ p.2.1 then F s₁ a (h ▸ p.2.2) else 0 else 0) *
          M p ⟨s₂, i₂, b⟩ = (F s₁ * B) a b := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single s₁]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single i₁]
          · simp [B, Matrix.mul_apply]
          · intro j _ hji; refine Finset.sum_eq_zero fun l _ => by simp [hji.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro s' _ hs'; refine Finset.sum_eq_zero fun x _ => by simp [dite_eq_right hs'.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hL, hR'] at h
      exact h.symm
    have hBP := hblock (fun s => (irredRep s.val (εs s) (hεs s)).P) hP
    have hBN := hblock (fun s => (irredRep s.val (εs s) (hεs s)).N) hN
    have hBR := hblock (fun s => (irredRep s.val (εs s) (hεs s)).R) hR
    have hBH2 := hblock (fun s => (irredRep s.val (εs s) (hεs s)).H2) hH2
    by_cases hs : s₁ = s₂
    · subst hs
      rw [dite_eq_left rfl]
      have hsc := irredRep_end_eq_smul (hεs s₁) B hBN hBH2
      have hk := congrFun (congrFun hsc k₁) k₂
      simpa [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hk
    · rw [dite_eq_right hs]
      have h0 := irredRep_intertwiner_eq_zero_of_ne (hεs s₁) (hεs s₂) (Fin.val_ne_of_ne hs)
        B hBP hBN hBR
      exact congrFun (congrFun h0 k₁) k₂
  -- Helper: conjugation of any `T ∈ C_n n` commutes with `decompRep3 n`.
  have hconj_comm : ∀ T : C_n n,
      (Winv * T.1 * W) * (decompRep3 n).P = (decompRep3 n).P * (Winv * T.1 * W) ∧
      (Winv * T.1 * W) * (decompRep3 n).N = (decompRep3 n).N * (Winv * T.1 * W) ∧
      (Winv * T.1 * W) * (decompRep3 n).R = (decompRep3 n).R * (Winv * T.1 * W) ∧
      (Winv * T.1 * W) * (decompRep3 n).H2 = (decompRep3 n).H2 * (Winv * T.1 * W) := by
    intro T
    rcases T.2 with ⟨hTP, hTN, hTR, hTH2⟩
    have step : ∀ (A : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ)
        (B : Matrix (DecompIdx3 n) (DecompIdx3 n) ℂ),
        A * W = W * B → T.1 * A = A * T.1 →
        (Winv * T.1 * W) * B = B * (Winv * T.1 * W) := by
      intro A B hAW hTA
      calc
        (Winv * T.1 * W) * B = Winv * T.1 * (W * B) := by simp only [Matrix.mul_assoc]
        _ = Winv * T.1 * (A * W) := by rw [← hAW]
        _ = Winv * (T.1 * A) * W := by simp only [Matrix.mul_assoc]
        _ = Winv * (A * T.1) * W := by rw [hTA]
        _ = Winv * A * (1 : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ) * T.1 * W := by
            rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Winv * A * (W * Winv) * T.1 * W := by rw [hWR]
        _ = (Winv * (A * W)) * (Winv * T.1 * W) := by simp only [Matrix.mul_assoc]
        _ = (Winv * W * B) * (Winv * T.1 * W) := by rw [hAW]; simp only [Matrix.mul_assoc]
        _ = B * (Winv * T.1 * W) := by rw [hWL, Matrix.one_mul]
    exact ⟨step _ _ hW_P hTP, step _ _ hW_N hTN, step _ _ hW_R hTR, step _ _ hW_H2 hTH2⟩
  let toBlocks : C_n n →ₐ[ℂ]
      (∀ s : Fin (3 * n + 1), Matrix (Fin (blockDim n s.val)) (Fin (blockDim n s.val)) ℂ) :=
    { toFun := fun T s =>
        Matrix.of fun i j => (Winv * T.1 * W) ⟨s, i, ⟨0, Nat.succ_pos _⟩⟩ ⟨s, j, ⟨0, Nat.succ_pos _⟩⟩
      map_one' := by
        funext s; ext i j
        simp [Matrix.mul_one, hWL, Matrix.one_apply, Sigma.mk.injEq, Prod.mk.injEq]
      map_mul' := fun T₁ T₂ => by
        funext s; ext i j
        have hprod : Winv * (T₁.1 * T₂.1) * W = (Winv * T₁.1 * W) * (Winv * T₂.1 * W) := by
          calc
            Winv * (T₁.1 * T₂.1) * W =
                Winv * T₁.1 * (1 : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ) * T₂.1 * W := by
              rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = Winv * T₁.1 * (W * Winv) * T₂.1 * W := by rw [hWR]
            _ = (Winv * T₁.1 * W) * (Winv * T₂.1 * W) := by simp only [Matrix.mul_assoc]
        show (Winv * (T₁.1 * T₂.1) * W) ⟨s, i, ⟨0, Nat.succ_pos _⟩⟩ ⟨s, j, ⟨0, Nat.succ_pos _⟩⟩ =
          ((Matrix.of fun i j => (Winv * T₁.1 * W) ⟨s, i, ⟨0, Nat.succ_pos _⟩⟩ ⟨s, j, ⟨0, Nat.succ_pos _⟩⟩) *
           (Matrix.of fun i j => (Winv * T₂.1 * W) ⟨s, i, ⟨0, Nat.succ_pos _⟩⟩ ⟨s, j, ⟨0, Nat.succ_pos _⟩⟩)) i j
        rw [hprod, Matrix.mul_apply, Matrix.mul_apply]
        have hc1 := hconj_comm T₁
        have hm1 := hcomm_decomp (Winv * T₁.1 * W) hc1.1 hc1.2.1 hc1.2.2.1 hc1.2.2.2
        rw [Fintype.sum_sigma, Finset.sum_eq_single s]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single ⟨0, Nat.succ_pos _⟩]
          · simp
          · intro k _ hk0
            rw [hm1 s s i r ⟨0, Nat.succ_pos _⟩ k, dite_eq_left rfl, ite_eq_right hk0.symm, zero_mul]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro s' _ hs'
          refine Finset.sum_eq_zero fun ⟨r, k⟩ _ => ?_
          rw [hm1 s s' i r ⟨0, Nat.succ_pos _⟩ k, dite_eq_right hs'.symm, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      map_zero' := by funext s; ext i j; simp
      map_add' := fun T₁ T₂ => by
        funext s; ext i j
        simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c => by
        funext s; ext i j
        simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, hWL,
          Matrix.one_apply, Sigma.mk.injEq, Prod.mk.injEq] }
  let ofBlocksMat :
      (∀ s : Fin (3 * n + 1), Matrix (Fin (blockDim n s.val)) (Fin (blockDim n s.val)) ℂ) →
      Matrix (DecompIdx3 n) (DecompIdx3 n) ℂ := fun B =>
    Matrix.of fun p q =>
      if h : p.1 = q.1 then if p.2.2 = h ▸ q.2.2 then B p.1 p.2.1 (h ▸ q.2.1) else 0 else 0
  have hof_mem : ∀ B, W * ofBlocksMat B * Winv ∈ C_n n := by
    intro B
    have hcomm : ∀ (F : ∀ s : Fin (3 * n + 1), Matrix (Fin (2 * s.val + 1)) (Fin (2 * s.val + 1)) ℂ),
        ofBlocksMat B * Matrix.of (fun p q : DecompIdx3 n =>
          if h : p.1 = q.1 then if p.2.1 = h ▸ q.2.1 then F p.1 p.2.2 (h ▸ q.2.2) else 0 else 0) =
        Matrix.of (fun p q : DecompIdx3 n =>
          if h : p.1 = q.1 then if p.2.1 = h ▸ q.2.1 then F p.1 p.2.2 (h ▸ q.2.2) else 0 else 0) *
          ofBlocksMat B := by
      intro F
      ext ⟨s₁, i₁, k₁⟩ ⟨s₂, i₂, k₂⟩
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.of_apply]
      by_cases hs : s₁ = s₂
      · subst hs
        rw [Fintype.sum_sigma, Finset.sum_eq_single s₁, Fintype.sum_sigma, Finset.sum_eq_single s₁]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single i₂, Finset.sum_eq_single k₁,
            Fintype.sum_prod_type, Finset.sum_eq_single i₁, Finset.sum_eq_single k₂]
          · simp [ofBlocksMat, mul_comm]
          · intro l _ hl; simp [ofBlocksMat, hl]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro j _ hj; refine Finset.sum_eq_zero fun l _ => by simp [hj.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro l _ hl; simp [ofBlocksMat, hl.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro j _ hj; refine Finset.sum_eq_zero fun l _ => by simp [hj]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro s' _ hs'; refine Finset.sum_eq_zero fun x _ => by simp [dite_eq_right hs'.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro s' _ hs'; refine Finset.sum_eq_zero fun x _ => by simp [ofBlocksMat, dite_eq_right hs']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · have hL : ∑ p : DecompIdx3 n, ofBlocksMat B ⟨s₁, i₁, k₁⟩ p *
            (if h : p.1 = s₂ then if p.2.1 = h ▸ i₂ then F p.1 p.2.2 (h ▸ k₂) else 0 else 0) = 0 := by
          refine Finset.sum_eq_zero fun p _ => ?_
          by_cases h1 : s₁ = p.1
          · subst h1; simp [dite_eq_right hs]
          · simp [ofBlocksMat, dite_eq_right h1]
        have hR : ∑ p : DecompIdx3 n,
            (if h : s₁ = p.1 then if i₁ = h ▸ p.2.1 then F s₁ k₁ (h ▸ p.2.2) else 0 else 0) *
            ofBlocksMat B p ⟨s₂, i₂, k₂⟩ = 0 := by
          refine Finset.sum_eq_zero fun p _ => ?_
          by_cases h1 : s₁ = p.1
          · subst h1; simp [ofBlocksMat, dite_eq_right hs]
          · simp [dite_eq_right h1]
        rw [hL, hR]
    have lift : ∀ (A : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ)
        (D : Matrix (DecompIdx3 n) (DecompIdx3 n) ℂ),
        A * W = W * D → ofBlocksMat B * D = D * ofBlocksMat B →
        (W * ofBlocksMat B * Winv) * A = A * (W * ofBlocksMat B * Winv) := by
      intro A D hAW hD
      have hWinvA : Winv * A = D * Winv := by
        calc
          Winv * A = Winv * A * (1 : Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ) := by
            rw [Matrix.mul_one]
          _ = Winv * A * (W * Winv) := by rw [hWR]
          _ = Winv * (A * W) * Winv := by simp only [Matrix.mul_assoc]
          _ = (Winv * W) * D * Winv := by rw [hAW]; simp only [Matrix.mul_assoc]
          _ = D * Winv := by rw [hWL, Matrix.one_mul]
      calc
        (W * ofBlocksMat B * Winv) * A = W * ofBlocksMat B * (Winv * A) := by
          simp only [Matrix.mul_assoc]
        _ = W * (ofBlocksMat B * D) * Winv := by rw [hWinvA]; simp only [Matrix.mul_assoc]
        _ = (W * D) * ofBlocksMat B * Winv := by rw [hD]; simp only [Matrix.mul_assoc]
        _ = A * (W * ofBlocksMat B * Winv) := by rw [← hAW]; simp only [Matrix.mul_assoc]
    exact ⟨lift _ _ hW_P (hcomm (fun s => (irredRep s.val (εs s) (hεs s)).P)),
      lift _ _ hW_N (hcomm (fun s => (irredRep s.val (εs s) (hεs s)).N)),
      lift _ _ hW_R (hcomm (fun s => (irredRep s.val (εs s) (hεs s)).R)),
      lift _ _ hW_H2 (hcomm (fun s => (irredRep s.val (εs s) (hεs s)).H2))⟩
  have hbij : Function.Bijective toBlocks := by
    refine ⟨?_, ?_⟩
    · intro T₁ T₂ hEq
      apply Subtype.ext
      have hconj : Winv * T₁.1 * W = Winv * T₂.1 * W := by
        have hc1 := hconj_comm T₁
        have hc2 := hconj_comm T₂
        have hm1 := hcomm_decomp (Winv * T₁.1 * W) hc1.1 hc1.2.1 hc1.2.2.1 hc1.2.2.2
        have hm2 := hcomm_decomp (Winv * T₂.1 * W) hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2
        ext ⟨s₁, i₁, k₁⟩ ⟨s₂, i₂, k₂⟩
        rw [hm1, hm2]
        by_cases hs : s₁ = s₂
        · subst hs
          simp only [↓reduceDIte]
          split_ifs
          · exact congrFun (congrFun (congrFun hEq s₁) i₁) i₂
          · rfl
        · simp [dite_eq_right hs]
      calc
        T₁.1 = (W * Winv) * T₁.1 * (W * Winv) := by rw [hWR, Matrix.one_mul, Matrix.mul_one]
        _ = W * (Winv * T₁.1 * W) * Winv := by simp only [Matrix.mul_assoc]
        _ = W * (Winv * T₂.1 * W) * Winv := by rw [hconj]
        _ = (W * Winv) * T₂.1 * (W * Winv) := by simp only [Matrix.mul_assoc]
        _ = T₂.1 := by rw [hWR, Matrix.one_mul, Matrix.mul_one]
    · intro B
      refine ⟨⟨W * ofBlocksMat B * Winv, hof_mem B⟩, ?_⟩
      funext s; ext i j
      have hmid : Winv * (W * ofBlocksMat B * Winv) * W = ofBlocksMat B := by
        calc
          Winv * (W * ofBlocksMat B * Winv) * W
              = (Winv * W) * ofBlocksMat B * (Winv * W) := by simp only [Matrix.mul_assoc]
          _ = ofBlocksMat B := by rw [hWL, Matrix.one_mul, Matrix.mul_one]
      change (Winv * (W * ofBlocksMat B * Winv) * W) ⟨s, i, ⟨0, Nat.succ_pos _⟩⟩
        ⟨s, j, ⟨0, Nat.succ_pos _⟩⟩ = B s i j
      rw [hmid]
      simp [ofBlocksMat]
  refine ⟨AlgEquiv.ofBijective toBlocks hbij, ?_, ?_⟩
  · intro s
    ext i j
    change (Winv * XMat n * W) ⟨s, i, ⟨0, Nat.succ_pos _⟩⟩ ⟨s, j, ⟨0, Nat.succ_pos _⟩⟩ =
      Matrix.diagonal (fun idx : Fin (blockDim n s.val) => xVal (LIdx n s.val + idx.val)) i j
    rw [hWX]
    simp [Matrix.diagonal_apply, Sigma.mk.injEq, Prod.mk.injEq]
  · intro s
    ext i j
    change (Winv * omegaMat n * W) ⟨s, i, ⟨0, Nat.succ_pos _⟩⟩ ⟨s, j, ⟨0, Nat.succ_pos _⟩⟩ =
      ((tVal n s.val - 1) • (1 : Matrix (Fin (blockDim n s.val)) (Fin (blockDim n s.val)) ℂ)) i j
    rw [hWW]
    simp [Matrix.diagonal_apply, Matrix.one_apply, Sigma.mk.injEq, Prod.mk.injEq]

/-- Chosen exact centralizer isomorphism `C_n ≃ₐ[ℂ] ∏ s, M_{U(s)-L(s)+1}(ℂ)`. -/
noncomputable def centralizerEquiv (n : ℕ) :
    C_n n ≃ₐ[ℂ]
      (∀ s : Fin (3 * n + 1), Matrix (Fin (blockDim n s.val)) (Fin (blockDim n s.val)) ℂ) :=
  (exists_centralizerEquiv n).choose

theorem centralizerEquiv_X (n : ℕ) (s : Fin (3 * n + 1)) :
    centralizerEquiv n (X_cn n) s =
      Matrix.diagonal (fun idx : Fin (blockDim n s.val) => xVal (LIdx n s.val + idx.val)) :=
  (exists_centralizerEquiv n).choose_spec.1 s

theorem centralizerEquiv_omega (n : ℕ) (s : Fin (3 * n + 1)) :
    centralizerEquiv n (omega_cn n) s = (tVal n s.val - 1) • 1 :=
  (exists_centralizerEquiv n).choose_spec.2 s

/-- Exact dimension of the threefold centralizer: `finrank ℂ (C_n n) = (n + 1)^4 - n^4`. -/
theorem finrank_C_n (n : ℕ) : Module.finrank ℂ (C_n n) = (n + 1) ^ 4 - n ^ 4 := by
  rw [(centralizerEquiv n).toLinearEquiv.finrank_eq, AlgebraCore.finrank_pi_matrix,
    sum_blockDim_sq]

/-! ## 6. Verification of All Defining Relations of `D_n` inside `C_n` -/

theorem omega_cn_comm (n : ℕ) (T : C_n n) : omega_cn n * T = T * omega_cn n := by
  apply Subtype.ext
  exact (mem_C_n_comm_omega n T.2).symm

theorem X_cn_anticomm_Y_cn (n : ℕ) :
    X_cn n * Y_cn n + Y_cn n * X_cn n = X_cn n + Y_cn n + Z_cn n + omega_cn n :=
  Subtype.ext (XMat_anticomm_YMat n)

theorem Y_cn_anticomm_Z_cn (n : ℕ) :
    Y_cn n * Z_cn n + Z_cn n * Y_cn n = Y_cn n + Z_cn n + X_cn n + omega_cn n :=
  Subtype.ext (YMat_anticomm_ZMat n)

theorem Z_cn_anticomm_X_cn (n : ℕ) :
    Z_cn n * X_cn n + X_cn n * Z_cn n = Z_cn n + X_cn n + Y_cn n + omega_cn n :=
  Subtype.ext (ZMat_anticomm_XMat n)

/-- Helper: a polynomial `P` annihilates a diagonal matrix `diagonal d` if `P.eval (d i) = 0`
for every `i`. -/
private theorem aeval_diagonal_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (P : ℂ[X]) (hP : ∀ i, P.eval (d i) = 0) :
    Polynomial.aeval (Matrix.diagonal d) P = 0 := by
  have hdiag : ∀ f : ℂ[X], Polynomial.aeval (Matrix.diagonal d) f =
      Matrix.diagonal (fun i => f.eval (d i)) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, hp, hq, Matrix.diagonal_add]
      congr 1; ext i; simp
    | monomial k c =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.diagonal_pow, ← Matrix.diagonal_smul]
      congr 1; ext i; simp
  rw [hdiag P]
  ext i j
  simp [Matrix.diagonal_apply, hP]

theorem specPolyX_aeval_X_cn (n : ℕ) : Polynomial.aeval (X_cn n) (specPolyX n) = 0 := by
  apply (centralizerEquiv n).injective
  rw [← Polynomial.aeval_algHom_apply, map_zero]
  funext s
  have heval : (Polynomial.aeval (centralizerEquiv n (X_cn n)) (specPolyX n)) s =
      Polynomial.aeval (centralizerEquiv n (X_cn n) s) (specPolyX n) := by
    simpa using (Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℂ _ s)
      (centralizerEquiv n (X_cn n)) (specPolyX n)).symm
  rw [heval, centralizerEquiv_X, specPolyX_eq_prod_xVal]
  apply aeval_diagonal_eq_zero
  intro idx
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (i := LIdx n s.val + idx.val) ?_ (by simp)
  rw [Finset.mem_range]
  have hlt := idx.isLt
  unfold blockDim at hlt
  have hL := LIdx_le_UIdx (Nat.lt_succ_iff.mp s.isLt)
  have hU := UIdx_le_two_mul n s.val
  omega

theorem specPolyW_aeval_omega_cn (n : ℕ) : Polynomial.aeval (omega_cn n) (specPolyW n) = 0 := by
  apply (centralizerEquiv n).injective
  rw [← Polynomial.aeval_algHom_apply, map_zero]
  funext s
  have heval : (Polynomial.aeval (centralizerEquiv n (omega_cn n)) (specPolyW n)) s =
      Polynomial.aeval (centralizerEquiv n (omega_cn n) s) (specPolyW n) := by
    simpa using (Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℂ _ s)
      (centralizerEquiv n (omega_cn n)) (specPolyW n)).symm
  rw [heval, centralizerEquiv_omega]
  have hdiag : (tVal n s.val - 1) • (1 : Matrix (Fin (blockDim n s.val)) (Fin (blockDim n s.val)) ℂ) =
      Matrix.diagonal (fun _ => tVal n s.val - 1) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag]
  apply aeval_diagonal_eq_zero
  intro _
  unfold specPolyW
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr s.isLt) (by simp)

theorem bratteliPoly_aeval_X_sub_omega_cn (n : ℕ) :
    Polynomial.aeval (X_cn n - omega_cn n) (bratteliPoly n) = 0 := by
  apply (centralizerEquiv n).injective
  rw [← Polynomial.aeval_algHom_apply, map_zero]
  funext s
  have heval : (Polynomial.aeval (centralizerEquiv n (X_cn n - omega_cn n)) (bratteliPoly n)) s =
      Polynomial.aeval (centralizerEquiv n (X_cn n - omega_cn n) s) (bratteliPoly n) := by
    simpa using (Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℂ _ s)
      (centralizerEquiv n (X_cn n - omega_cn n)) (bratteliPoly n)).symm
  rw [heval, map_sub, Pi.sub_apply, centralizerEquiv_X, centralizerEquiv_omega]
  have hdiag : Matrix.diagonal (fun idx : Fin (blockDim n s.val) => xVal (LIdx n s.val + idx.val)) -
      (tVal n s.val - 1) • (1 : Matrix (Fin (blockDim n s.val)) (Fin (blockDim n s.val)) ℂ) =
      Matrix.diagonal (fun idx : Fin (blockDim n s.val) =>
        xVal (LIdx n s.val + idx.val) - (tVal n s.val - 1)) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> ring
  rw [hdiag]
  apply aeval_diagonal_eq_zero
  intro idx
  unfold bratteliPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (i := xVal (LIdx n s.val + idx.val) - (tVal n s.val - 1)) ?_ (by simp)
  have hs := Nat.lt_succ_iff.mp s.isLt
  have hlt := idx.isLt
  unfold blockDim at hlt
  have hL := LIdx_le_UIdx hs
  have hU := UIdx_le_two_mul n s.val
  rw [mem_bratteliSet_iff_of_block hs (by omega)]
  omega

/-- Conjugation algebra automorphism of `C_n n` by an involution `τ ∈ C_n n`. -/
def conjAlgHom (n : ℕ) (τ : C_n n) (hτ : τ * τ = 1) : C_n n →ₐ[ℂ] C_n n where
  toFun a := τ * a * τ
  map_one' := by simp [hτ]
  map_mul' a b := by
    calc
      τ * (a * b) * τ = τ * a * 1 * b * τ := by simp [mul_assoc]
      _ = τ * a * (τ * τ) * b * τ := by rw [hτ]
      _ = (τ * a * τ) * (τ * b * τ) := by simp [mul_assoc]
  map_zero' := by simp
  map_add' a b := by rw [mul_add, add_mul]
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one, hτ]

theorem specPolyX_aeval_Z_cn (n : ℕ) : Polynomial.aeval (Z_cn n) (specPolyX n) = 0 := by
  let τ : C_n n := ⟨tau23 n, tau23_mem_C_n n⟩
  have hτ : τ * τ = 1 := Subtype.ext (tau23_sq n)
  have hZ : conjAlgHom n τ hτ (X_cn n) = Z_cn n := Subtype.ext (tau23_conj_X n)
  rw [← hZ, Polynomial.aeval_algHom_apply, specPolyX_aeval_X_cn, map_zero]

theorem specPolyX_aeval_Y_cn (n : ℕ) : Polynomial.aeval (Y_cn n) (specPolyX n) = 0 := by
  let τ : C_n n := ⟨tau12 n, tau12_mem_C_n n⟩
  have hτ : τ * τ = 1 := Subtype.ext (tau12_sq n)
  have hY : conjAlgHom n τ hτ (Z_cn n) = Y_cn n := Subtype.ext (tau12_conj_Z n)
  rw [← hY, Polynomial.aeval_algHom_apply, specPolyX_aeval_Z_cn, map_zero]

theorem bratteliPoly_aeval_Z_sub_omega_cn (n : ℕ) :
    Polynomial.aeval (Z_cn n - omega_cn n) (bratteliPoly n) = 0 := by
  let τ : C_n n := ⟨tau23 n, tau23_mem_C_n n⟩
  have hτ : τ * τ = 1 := Subtype.ext (tau23_sq n)
  have hZW : conjAlgHom n τ hτ (X_cn n - omega_cn n) = Z_cn n - omega_cn n := by
    rw [map_sub]
    exact congrArg₂ Sub.sub (Subtype.ext (tau23_conj_X n)) (Subtype.ext (tau23_conj_omega n))
  rw [← hZW, Polynomial.aeval_algHom_apply, bratteliPoly_aeval_X_sub_omega_cn, map_zero]

theorem bratteliPoly_aeval_Y_sub_omega_cn (n : ℕ) :
    Polynomial.aeval (Y_cn n - omega_cn n) (bratteliPoly n) = 0 := by
  let τ : C_n n := ⟨tau12 n, tau12_mem_C_n n⟩
  have hτ : τ * τ = 1 := Subtype.ext (tau12_sq n)
  have hYW : conjAlgHom n τ hτ (Z_cn n - omega_cn n) = Y_cn n - omega_cn n := by
    rw [map_sub]
    exact congrArg₂ Sub.sub (Subtype.ext (tau12_conj_Z n)) (Subtype.ext (tau12_conj_omega n))
  rw [← hYW, Polynomial.aeval_algHom_apply, bratteliPoly_aeval_Z_sub_omega_cn, map_zero]

end TensorDecompositions

end CrampeFrappatVinet
