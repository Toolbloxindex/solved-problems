import RealIPT2.BaseMap
import RealIPT2.CertData
import RealIPT2.QuotientCertData
import RealIPT2.RabinCerts
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Exact 16-Dimensional Quotient Algebra, `Gal(f/ℚ) = S_16`, and General Position

This file formalizes Section 4 of the manuscript (Lemmas 4.1 and 4.2):
1. The exact `5 × 3` polynomial matrix `Mtilde` and its 10 maximal `3 × 3` minors `p_minor`.
2. Pure-kernel verification of `W4 * M4 = 189 I_4`, `W15 * H15 = 8897288 I_15`,
   yielding the upper bound `dim_ℚ A_quot ≤ 16`.
3. Exact `16 × 16` commuting rational multiplication matrices `N_1, N_2, N_3` annihilating all 10
   minors and acting cyclically on `e_0`, proving `dim_ℚ A_quot = 16` and `f_rat(N_1) = 0`.
4. Field isomorphism `AdjoinRoot f_rat ≃ₐ[ℚ] A_quot`, constructing the 16 residual singular points
   `x_pt : Fin 16 → Fin 4 → ℂ` outside the line `ℓ = {x_2 = x_3 = 0}` with `x̃_j ⊗ x̃_j ∈ ker(Z)`.
5. Simultaneous quadratic general position (Lemma 4.2): every nonzero `α ∈ ℂ^{10}` vanishes on at
   most 9 Veronese vectors `x̃_j`, and every nonzero `β ∈ C_in^⊥` vanishes on at most 6.
-/

namespace RealIPT2

open scoped Matrix BigOperators
open RealIPT2.Cert RealIPT2.Galois

/-!
## Part 1: Fast Kernel Integer Helpers and Exact Algebraic Certificates
-/

/-- Structurally recursive integer sum over `Fin n` for fast kernel evaluation. -/
def sumBelow : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => sumBelow n (fun i => f i.castSucc) + f (Fin.last n)

lemma sumBelow_eq_finset_sum : ∀ (n : ℕ) (f : Fin n → ℤ), sumBelow n f = ∑ i : Fin n, f i
  | 0, _ => rfl
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, sumBelow, sumBelow_eq_finset_sum n]

/-- Structurally recursive universal quantifier over `Fin n` returning `Bool`,
producing a single `Eq.refl true` kernel proof term. -/
def allFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allFin n (fun i => f i.castSucc) && f (Fin.last n)

lemma allFin_true : ∀ {n : ℕ} {f : Fin n → Bool}, allFin n f = true → ∀ i : Fin n, f i = true
  | 0, _, _, i => Fin.elim0 i
  | n + 1, f, h, i => by
    simp only [allFin, Bool.and_eq_true] at h
    refine Fin.lastCases h.2 (fun j => allFin_true h.1 j) i

/-- Zero-skipping integer product for fast sparse kernel matrix multiplication. -/
def mulSkip0 (a b : ℤ) : ℤ :=
  if a == 0 then 0 else if b == 0 then 0 else a * b

lemma mulSkip0_eq (a b : ℤ) : mulSkip0 a b = a * b := by
  unfold mulSkip0
  split_ifs with h1 h2
  · rw [beq_iff_eq.mp h1, zero_mul]
  · rw [beq_iff_eq.mp h2, mul_zero]
  · rfl

lemma cert_W4_mul_M4 :
    ∀ i j : Fin 4, sumBelow 4 (fun k => W4_int i k * M4_lead_int k j) = if i = j then D_M4 else 0 := by
  have h : allFin 4 (fun i => allFin 4 (fun j =>
      sumBelow 4 (fun k => mulSkip0 (W4_int i k) (M4_lead_int k j)) ==
        if i = j then D_M4 else 0)) = true := by decide
  intro i j
  have hij := beq_iff_eq.mp (allFin_true (allFin_true h i) j)
  simpa only [mulSkip0_eq] using hij

lemma cert_W15_mul_H15 :
    ∀ i j : Fin 15, sumBelow 15 (fun k => W15_int i k * H15_int k j) = if i = j then D_H15 else 0 := by
  have h : allFin 15 (fun i => allFin 15 (fun j =>
      sumBelow 15 (fun k => mulSkip0 (W15_int i k) (H15_int k j)) ==
        if i = j then D_H15 else 0)) = true := by decide
  intro i j
  have hij := beq_iff_eq.mp (allFin_true (allFin_true h i) j)
  simpa only [mulSkip0_eq] using hij

lemma cert_M_N_comm :
    ∀ (a b : Fin 3) (i j : Fin 16),
      sumBelow 16 (fun k => M_N_int a i k * M_N_int b k j) =
      sumBelow 16 (fun k => M_N_int b i k * M_N_int a k j) := by
  have h01 : allFin 16 (fun i => allFin 16 (fun j =>
      sumBelow 16 (fun k => mulSkip0 (M_N1_int i k) (M_N2_int k j)) ==
      sumBelow 16 (fun k => mulSkip0 (M_N2_int i k) (M_N1_int k j)))) = true := by decide
  have h02 : allFin 16 (fun i => allFin 16 (fun j =>
      sumBelow 16 (fun k => mulSkip0 (M_N1_int i k) (M_N3_int k j)) ==
      sumBelow 16 (fun k => mulSkip0 (M_N3_int i k) (M_N1_int k j)))) = true := by decide
  have h12 : allFin 16 (fun i => allFin 16 (fun j =>
      sumBelow 16 (fun k => mulSkip0 (M_N2_int i k) (M_N3_int k j)) ==
      sumBelow 16 (fun k => mulSkip0 (M_N3_int i k) (M_N2_int k j)))) = true := by decide
  intro a b i j
  fin_cases a <;> fin_cases b
  · rfl
  · change sumBelow 16 (fun k => M_N1_int i k * M_N2_int k j) =
      sumBelow 16 (fun k => M_N2_int i k * M_N1_int k j)
    simpa only [mulSkip0_eq] using beq_iff_eq.mp (allFin_true (allFin_true h01 i) j)
  · change sumBelow 16 (fun k => M_N1_int i k * M_N3_int k j) =
      sumBelow 16 (fun k => M_N3_int i k * M_N1_int k j)
    simpa only [mulSkip0_eq] using beq_iff_eq.mp (allFin_true (allFin_true h02 i) j)
  · change sumBelow 16 (fun k => M_N2_int i k * M_N1_int k j) =
      sumBelow 16 (fun k => M_N1_int i k * M_N2_int k j)
    simpa only [mulSkip0_eq] using (beq_iff_eq.mp (allFin_true (allFin_true h01 i) j)).symm
  · rfl
  · change sumBelow 16 (fun k => M_N2_int i k * M_N3_int k j) =
      sumBelow 16 (fun k => M_N3_int i k * M_N2_int k j)
    simpa only [mulSkip0_eq] using beq_iff_eq.mp (allFin_true (allFin_true h12 i) j)
  · change sumBelow 16 (fun k => M_N3_int i k * M_N1_int k j) =
      sumBelow 16 (fun k => M_N1_int i k * M_N3_int k j)
    simpa only [mulSkip0_eq] using (beq_iff_eq.mp (allFin_true (allFin_true h02 i) j)).symm
  · change sumBelow 16 (fun k => M_N3_int i k * M_N2_int k j) =
      sumBelow 16 (fun k => M_N2_int i k * M_N3_int k j)
    simpa only [mulSkip0_eq] using (beq_iff_eq.mp (allFin_true (allFin_true h12 i) j)).symm
  · rfl

/-- Single-step variable-and-predecessor table generating `basisExps 1..15` from `basisExps 0`. -/
private def basisStep : Fin 15 → Fin 3 × Fin 16 :=
  ![(2, 0), (1, 0), (0, 0), (2, 1), (1, 1), (1, 2), (0, 1), (0, 2), (0, 3),
    (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9)]

private lemma cert_basisStep_exp :
    ∀ s : Fin 15,
      let v := (basisStep s).1
      let prev := basisExps (basisStep s).2
      let cur := basisExps s.succ
      (basisStep s).2.val < s.succ.val ∧
      cur = (prev.1 + (if v = 0 then 1 else 0),
             prev.2.1 + (if v = 1 then 1 else 0),
             prev.2.2 + (if v = 2 then 1 else 0)) := by
  decide

private lemma cert_M_N_cyclic_col :
    ∀ (s : Fin 15) (i : Fin 16),
      M_N_int (basisStep s).1 i (basisStep s).2 = if i = s.succ then D_N else 0 := by
  have h : allFin 15 (fun s => allFin 16 (fun i =>
      M_N_int (basisStep s).1 i (basisStep s).2 == if i = s.succ then D_N else 0)) = true := by
    decide
  intro s i
  exact beq_iff_eq.mp (allFin_true (allFin_true h s) i)

/-- Decomposition of the 35 monomials `all35Exps` into at most two `M_N_int` steps from `basisExps`:
`Sum.inl β` means `basisExps β`;
`Sum.inr (Sum.inl (c, β))` means `t_c * basisExps β`;
`Sum.inr (Sum.inr (p, c1, c2, β))` means `t_{c1} * t_{c2} * basisExps β` (precomputed in `pure4_vec p`). -/
private def decomp35 : Fin 35 → Fin 16 ⊕ ((Fin 3 × Fin 16) ⊕ (Fin 5 × Fin 3 × Fin 3 × Fin 16)) :=
  ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7,
    Sum.inl 8, Sum.inl 9, Sum.inl 10, Sum.inl 11, Sum.inl 12, Sum.inl 13, Sum.inl 14, Sum.inl 15,
    -- elim3Exps (16..19): (0,0,3), (0,1,2), (0,2,1), (0,3,0)
    Sum.inr (Sum.inl (2, 4)), Sum.inr (Sum.inl (2, 5)),
    Sum.inr (Sum.inl (2, 6)), Sum.inr (Sum.inl (1, 6)),
    -- deg4 pure (t2,t3) (20..24): (0,0,4), (0,1,3), (0,2,2), (0,3,1), (0,4,0)
    Sum.inr (Sum.inr (0, 2, 2, 4)), Sum.inr (Sum.inr (1, 2, 2, 5)),
    Sum.inr (Sum.inr (2, 2, 2, 6)), Sum.inr (Sum.inr (3, 1, 2, 6)), Sum.inr (Sum.inr (4, 1, 1, 6)),
    -- deg4 with a >= 1 (25..34): (1,0,3)..(4,0,0)
    Sum.inr (Sum.inl (2, 10)), Sum.inr (Sum.inl (2, 11)), Sum.inr (Sum.inl (2, 12)),
    Sum.inr (Sum.inl (1, 12)), Sum.inr (Sum.inl (2, 13)), Sum.inr (Sum.inl (2, 14)),
    Sum.inr (Sum.inl (1, 14)), Sum.inr (Sum.inl (2, 15)), Sum.inr (Sum.inl (1, 15)),
    Sum.inr (Sum.inl (0, 15))]

private def unitExp (v : Fin 3) : ℕ × ℕ × ℕ :=
  (if v = 0 then 1 else 0, if v = 1 then 1 else 0, if v = 2 then 1 else 0)

private def addExp (e1 e2 : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (e1.1 + e2.1, e1.2.1 + e2.2.1, e1.2.2 + e2.2.2)

private lemma cert_decomp35_exp :
    ∀ k : Fin 35,
      all35Exps k = match decomp35 k with
        | Sum.inl β => basisExps β
        | Sum.inr (Sum.inl (c, β)) => addExp (unitExp c) (basisExps β)
        | Sum.inr (Sum.inr (_, c1, c2, β)) => addExp (unitExp c1) (addExp (unitExp c2) (basisExps β)) := by
  decide

private def pure4_spec : Fin 5 → Fin 3 × Fin 3 × Fin 16 :=
  ![(2, 2, 4), (2, 2, 5), (2, 2, 6), (1, 2, 6), (1, 1, 6)]

private lemma cert_pure4_spec :
    ∀ (p : Fin 5) (i : Fin 16),
      pure4_vec p i =
        sumBelow 16 (fun m => M_N_int (pure4_spec p).1 i m * M_N_int (pure4_spec p).2.1 m (pure4_spec p).2.2) := by
  have h : allFin 5 (fun p => allFin 16 (fun i =>
      pure4_vec p i == sumBelow 16 (fun m => mulSkip0 (M_N_int (pure4_spec p).1 i m)
        (M_N_int (pure4_spec p).2.1 m (pure4_spec p).2.2)))) = true := by
    decide
  intro p i
  simpa only [mulSkip0_eq] using beq_iff_eq.mp (allFin_true (allFin_true h p) i)

private lemma cert_decomp35_pure4 :
    ∀ k : Fin 35,
      (match decomp35 k with
       | Sum.inr (Sum.inr (p, c1, c2, β)) => pure4_spec p == (c1, c2, β)
       | _ => true) = true := by
  decide

/-- Scaled integer vector `D_N^2 * (N^(all35Exps k) *ᵥ e_0)` with zero nested matrix-vector loops. -/
private def vec35_int (k : Fin 35) (i : Fin 16) : ℤ :=
  match decomp35 k with
  | Sum.inl β => if i = β then D_N * D_N else 0
  | Sum.inr (Sum.inl (c, β)) => D_N * M_N_int c i β
  | Sum.inr (Sum.inr (p, _, _, _)) => pure4_vec p i

private lemma cert_M_N_minors_zero :
    ∀ (ρ : Fin 10) (i : Fin 16), sumBelow 35 (fun k => P_coeff_int ρ k * vec35_int k i) = 0 := by
  have h : allFin 10 (fun ρ => allFin 16 (fun i =>
      sumBelow 35 (fun k => mulSkip0 (P_coeff_int ρ k) (vec35_int k i)) == 0)) = true := by decide
  intro ρ i
  simpa only [mulSkip0_eq] using beq_iff_eq.mp (allFin_true (allFin_true h ρ) i)

private lemma cert_powN1_init :
    powN1_den 0 = 1 ∧ ∀ i : Fin 16, powN1_num 0 i = if i = 0 then 1 else 0 := by
  decide

private lemma cert_powN1_step :
    ∀ (k : Fin 16) (i : Fin 16),
      powN1_den k.succ * sumBelow 16 (fun j => M_N1_int i j * powN1_num k.castSucc j) =
      (D_N * powN1_den k.castSucc) * powN1_num k.succ i := by
  have h : allFin 16 (fun k => allFin 16 (fun i =>
      powN1_den k.succ * sumBelow 16 (fun j => mulSkip0 (M_N1_int i j) (powN1_num k.castSucc j)) ==
      (D_N * powN1_den k.castSucc) * powN1_num k.succ i)) = true := by decide
  intro k i
  simpa only [mulSkip0_eq] using beq_iff_eq.mp (allFin_true (allFin_true h k) i)

private lemma cert_powN1_div :
    ∀ k : Fin 17, powN1_den k ≠ 0 ∧ powN1_den k * (powN1_lcm / powN1_den k) = powN1_lcm := by
  decide

private lemma cert_powN1_charpoly :
    ∀ i : Fin 16,
      sumBelow 17 (fun k => f_int k * (powN1_lcm / powN1_den k) * powN1_num k i) = 0 := by
  have h : allFin 16 (fun i =>
      sumBelow 17 (fun k => f_int k * (powN1_lcm / powN1_den k) * powN1_num k i) == 0) = true := by
    decide
  intro i
  exact beq_iff_eq.mp (allFin_true h i)

/-!
## Part 2: The `5 × 3` Polynomial Matrix `Mtilde`, Its 10 Maximal Minors, and Ideal `I_ideal`
-/

/-- The monomial `t_1^a t_2^b t_3^c ∈ ℚ[t_1, t_2, t_3]`. -/
noncomputable def monom3 (e : ℕ × ℕ × ℕ) : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.X 0 ^ e.1 * MvPolynomial.X 1 ^ e.2.1 * MvPolynomial.X 2 ^ e.2.2

/-- Exact `5 × 3` polynomial matrix `Mtilde(t_1, t_2, t_3)` from Equation (4.1). -/
noncomputable def Mtilde : Matrix (Fin 5) (Fin 3) (MvPolynomial (Fin 3) ℚ) :=
  let t1 : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
  let t2 : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
  let t3 : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
  !![1 - t1 + t3,      -t2 - 2 * t3,   -t2;
     -t2 - 2 * t3,     1 + t2,         -t2 + 2 * t3;
     -t2,              -t2 + 2 * t3,   1 + t1 - t2 + t3;
     t1 + t2 + t3,     t1 - t3,        t1 - t2 + t3;
     -t2 ^ 2 - t2 * t3 + t3 ^ 2, 0,    t2 ^ 2 - t2 * t3 - t3 ^ 2]

/-- The 10 row-triples indexing the 10 maximal `3 × 3` minors of `Mtilde`. -/
def minorRows : Fin 10 → Fin 3 → Fin 5 :=
  ![![0, 1, 2], ![0, 1, 3], ![0, 2, 3], ![1, 2, 3],
    ![0, 1, 4], ![0, 2, 4], ![0, 3, 4], ![1, 2, 4], ![1, 3, 4], ![2, 3, 4]]

/-- The 10 maximal `3 × 3` minors `p_1, ..., p_{10} ∈ ℚ[t_1, t_2, t_3]` of `Mtilde`. -/
noncomputable def p_minor (ρ : Fin 10) : MvPolynomial (Fin 3) ℚ :=
  (Mtilde.submatrix (minorRows ρ) id).det

/-- Sparse integer polynomial representation for fast shallow-depth coefficient matching. -/
private abbrev IntPoly3 := List ((ℕ × ℕ × ℕ) × ℤ)

private noncomputable def evalIntPoly3 (p : IntPoly3) : MvPolynomial (Fin 3) ℚ :=
  (p.map (fun term => MvPolynomial.C (term.2 : ℚ) * monom3 term.1)).sum

private def Mtilde_sp : Fin 5 → Fin 3 → IntPoly3 :=
  ![![[((0,0,0), 1), ((1,0,0), -1), ((0,0,1), 1)],
      [((0,1,0), -1), ((0,0,1), -2)],
      [((0,1,0), -1)]],
    ![[((0,1,0), -1), ((0,0,1), -2)],
      [((0,0,0), 1), ((0,1,0), 1)],
      [((0,1,0), -1), ((0,0,1), 2)]],
    ![[((0,1,0), -1)],
      [((0,1,0), -1), ((0,0,1), 2)],
      [((0,0,0), 1), ((1,0,0), 1), ((0,1,0), -1), ((0,0,1), 1)]],
    ![[((1,0,0), 1), ((0,1,0), 1), ((0,0,1), 1)],
      [((1,0,0), 1), ((0,0,1), -1)],
      [((1,0,0), 1), ((0,1,0), -1), ((0,0,1), 1)]],
    ![[((0,2,0), -1), ((0,1,1), -1), ((0,0,2), 1)],
      [],
      [((0,2,0), 1), ((0,1,1), -1), ((0,0,2), -1)]]]

private lemma Mtilde_eq_evalIntPoly3 (i : Fin 5) (j : Fin 3) :
    Mtilde i j = evalIntPoly3 (Mtilde_sp i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [Mtilde, Mtilde_sp, evalIntPoly3, monom3] <;> ring

private def coeffTriple (a b c : IntPoly3) (e : ℕ × ℕ × ℕ) : ℤ :=
  a.foldl (fun acc1 ta =>
    b.foldl (fun acc2 tb =>
      c.foldl (fun acc3 tc =>
        if addExp (addExp ta.1 tb.1) tc.1 == e then acc3 + ta.2 * tb.2 * tc.2 else acc3)
      acc2)
    acc1) 0

private def det3_sp_coeff (r0 r1 r2 : Fin 5) (e : ℕ × ℕ × ℕ) : ℤ :=
  coeffTriple (Mtilde_sp r0 0) (Mtilde_sp r1 1) (Mtilde_sp r2 2) e -
  coeffTriple (Mtilde_sp r0 0) (Mtilde_sp r1 2) (Mtilde_sp r2 1) e -
  coeffTriple (Mtilde_sp r0 1) (Mtilde_sp r1 0) (Mtilde_sp r2 2) e +
  coeffTriple (Mtilde_sp r0 1) (Mtilde_sp r1 2) (Mtilde_sp r2 0) e +
  coeffTriple (Mtilde_sp r0 2) (Mtilde_sp r1 0) (Mtilde_sp r2 1) e -
  coeffTriple (Mtilde_sp r0 2) (Mtilde_sp r1 1) (Mtilde_sp r2 0) e

private lemma cert_det3_eq_P_coeff :
    ∀ (ρ : Fin 10) (k : Fin 35),
      det3_sp_coeff (minorRows ρ 0) (minorRows ρ 1) (minorRows ρ 2) (all35Exps k) =
        P_coeff_int ρ k := by
  have h : allFin 10 (fun ρ => allFin 35 (fun k =>
      det3_sp_coeff (minorRows ρ 0) (minorRows ρ 1) (minorRows ρ 2) (all35Exps k) ==
        P_coeff_int ρ k)) = true := by decide
  intro ρ k
  exact beq_iff_eq.mp (allFin_true (allFin_true h ρ) k)

private def degOfExp (e : ℕ × ℕ × ℕ) : ℕ := e.1 + e.2.1 + e.2.2

private lemma cert_Mtilde_sp_deg :
    ∀ (i : Fin 5) (j : Fin 3),
      (Mtilde_sp i j).all (fun t => degOfExp t.1 ≤ if i.val < 4 then 1 else 2) = true := by
  decide

private lemma cert_minorRows_deg4 :
    ∀ ρ : Fin 10,
      (if (minorRows ρ 0).val < 4 then 1 else 2) +
      (if (minorRows ρ 1).val < 4 then 1 else 2) +
      (if (minorRows ρ 2).val < 4 then 1 else 2) ≤ 4 := by
  decide

/-- Map an exponent triple `(a, b, c)` to `Fin 3 →₀ ℕ`. -/
private noncomputable def expToFinsupp (e : ℕ × ℕ × ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![e.1, e.2.1, e.2.2]

private lemma monom3_eq_monomial (e : ℕ × ℕ × ℕ) :
    monom3 e = MvPolynomial.monomial (expToFinsupp e) (1 : ℚ) := by
  simp only [monom3, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow,
    MvPolynomial.monomial_mul, mul_one]
  refine congrArg (fun d => MvPolynomial.monomial d (1 : ℚ)) ?_
  ext i
  fin_cases i <;> simp [expToFinsupp]

private lemma expToFinsupp_add (e1 e2 : ℕ × ℕ × ℕ) :
    expToFinsupp (addExp e1 e2) = expToFinsupp e1 + expToFinsupp e2 := by
  ext i
  fin_cases i <;> simp [expToFinsupp, addExp]

private lemma expToFinsupp_injective : Function.Injective expToFinsupp := by
  rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
  have h0 := congrFun (congrArg DFunLike.coe h) 0
  have h1 := congrFun (congrArg DFunLike.coe h) 1
  have h2 := congrFun (congrArg DFunLike.coe h) 2
  simp [expToFinsupp] at h0 h1 h2
  ext <;> assumption

private lemma finsupp_eq_expToFinsupp (d : Fin 3 →₀ ℕ) :
    d = expToFinsupp (d 0, d 1, d 2) := by
  ext i
  fin_cases i <;> simp [expToFinsupp]

private lemma list_foldl_eq_add_map_sum {α : Type} (l : List α) (g : α → ℤ → ℤ) (f : α → ℤ)
    (hg : ∀ x init, g x init = init + f x) :
    ∀ init, l.foldl (fun acc x => g x acc) init = init + (l.map f).sum := by
  induction l with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    rw [List.foldl_cons, hg, ih, List.map_cons, List.sum_cons]
    ring

private lemma coeff_evalIntPoly3_triple (a b c : IntPoly3) (e : ℕ × ℕ × ℕ) :
    MvPolynomial.coeff (expToFinsupp e) (evalIntPoly3 a * evalIntPoly3 b * evalIntPoly3 c) =
      (coeffTriple a b c e : ℚ) := by
  have hcoeffTriple : coeffTriple a b c e =
      (a.map fun ta => (b.map fun tb => (c.map fun tc =>
        if addExp (addExp ta.1 tb.1) tc.1 == e then ta.2 * tb.2 * tc.2 else 0).sum).sum).sum := by
    unfold coeffTriple
    let f3 : ((ℕ × ℕ × ℕ) × ℤ) → ((ℕ × ℕ × ℕ) × ℤ) → ((ℕ × ℕ × ℕ) × ℤ) → ℤ :=
      fun ta tb tc => if addExp (addExp ta.1 tb.1) tc.1 == e then ta.2 * tb.2 * tc.2 else 0
    have hc : ∀ (ta tb : (ℕ × ℕ × ℕ) × ℤ) (init : ℤ),
        c.foldl (fun acc3 tc =>
          if addExp (addExp ta.1 tb.1) tc.1 == e then acc3 + ta.2 * tb.2 * tc.2 else acc3) init =
        init + (c.map (f3 ta tb)).sum := fun ta tb =>
      list_foldl_eq_add_map_sum c
        (fun tc acc3 => if addExp (addExp ta.1 tb.1) tc.1 == e then acc3 + ta.2 * tb.2 * tc.2 else acc3)
        (f3 ta tb)
        (fun tc acc => by dsimp only [f3]; split_ifs <;> ring)
    have hb : ∀ (ta : (ℕ × ℕ × ℕ) × ℤ) (init : ℤ),
        b.foldl (fun acc2 tb =>
          c.foldl (fun acc3 tc =>
            if addExp (addExp ta.1 tb.1) tc.1 == e then acc3 + ta.2 * tb.2 * tc.2 else acc3) acc2) init =
        init + (b.map fun tb => (c.map (f3 ta tb)).sum).sum := fun ta =>
      list_foldl_eq_add_map_sum b
        (fun tb acc2 => c.foldl (fun acc3 tc =>
          if addExp (addExp ta.1 tb.1) tc.1 == e then acc3 + ta.2 * tb.2 * tc.2 else acc3) acc2)
        (fun tb => (c.map (f3 ta tb)).sum)
        (fun tb acc => hc ta tb acc)
    have ha := list_foldl_eq_add_map_sum a
      (fun ta acc1 => b.foldl (fun acc2 tb => c.foldl (fun acc3 tc =>
        if addExp (addExp ta.1 tb.1) tc.1 == e then acc3 + ta.2 * tb.2 * tc.2 else acc3) acc2) acc1)
      (fun ta => (b.map fun tb => (c.map (f3 ta tb)).sum).sum)
      (fun ta acc => hb ta acc) 0
    rw [ha, zero_add]
  rw [hcoeffTriple]
  -- Expand `evalIntPoly3 a * evalIntPoly3 b * evalIntPoly3 c` by list induction
  have hlin : ∀ (l : List (MvPolynomial (Fin 3) ℚ)),
      MvPolynomial.coeff (expToFinsupp e) l.sum =
        (l.map (MvPolynomial.coeff (expToFinsupp e))).sum := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih => simp [ih]
  have hsum_mul : ∀ (l : List (MvPolynomial (Fin 3) ℚ)) (y : MvPolynomial (Fin 3) ℚ),
      l.sum * y = (l.map (· * y)).sum := by
    intro l y
    induction l with
    | nil => simp
    | cons x xs ih => simp [add_mul, ih]
  have hmul_sum : ∀ (x : MvPolynomial (Fin 3) ℚ) (l : List (MvPolynomial (Fin 3) ℚ)),
      x * l.sum = (l.map (x * ·)).sum := by
    intro x l
    induction l with
    | nil => simp
    | cons y ys ih => simp [mul_add, ih]
  have hmul_list : ∀ (p q r : List (MvPolynomial (Fin 3) ℚ)),
      p.sum * q.sum * r.sum =
        (p.map fun x => (q.map fun y => (r.map fun z => x * y * z).sum).sum).sum := by
    intro p q r
    rw [hsum_mul p q.sum, hsum_mul (p.map _) r.sum, List.map_map]
    congr 1
    apply List.map_congr_left; intro x _
    dsimp only [Function.comp_def]
    rw [hmul_sum x q, hsum_mul (q.map _) r.sum, List.map_map]
    congr 1
    apply List.map_congr_left; intro y _
    exact hmul_sum (x * y) r
  simp only [evalIntPoly3, hmul_list, hlin, List.map_map, Function.comp_def, Int.cast_list_sum]
  congr 1; apply List.map_congr_left; intro ta _
  congr 1; apply List.map_congr_left; intro tb _
  congr 1; apply List.map_congr_left; intro tc _
  have hprod :
      MvPolynomial.C (ta.2 : ℚ) * monom3 ta.1 * (MvPolynomial.C (tb.2 : ℚ) * monom3 tb.1) *
        (MvPolynomial.C (tc.2 : ℚ) * monom3 tc.1) =
      MvPolynomial.monomial (expToFinsupp (addExp (addExp ta.1 tb.1) tc.1))
        ((ta.2 * tb.2 * tc.2 : ℤ) : ℚ) := by
    simp only [monom3_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.monomial_mul, expToFinsupp_add, Int.cast_mul]
  rw [hprod, MvPolynomial.coeff_monomial]
  by_cases h : addExp (addExp ta.1 tb.1) tc.1 = e
  · subst h; simp
  · have hne : expToFinsupp (addExp (addExp ta.1 tb.1) tc.1) ≠ expToFinsupp e :=
      fun heq => h (expToFinsupp_injective heq)
    simp [h, hne]

private lemma coeff_evalIntPoly3_triple_zero_of_deg_gt (a b c : IntPoly3) (da db dc : ℕ)
    (ha : a.all (fun t => degOfExp t.1 ≤ da) = true)
    (hb : b.all (fun t => degOfExp t.1 ≤ db) = true)
    (hc : c.all (fun t => degOfExp t.1 ≤ dc) = true)
    (e : ℕ × ℕ × ℕ) (hgt : da + db + dc < degOfExp e) :
    coeffTriple a b c e = 0 := by
  have hall : ∀ (l : IntPoly3) (d : ℕ), l.all (fun t => degOfExp t.1 ≤ d) = true →
      ∀ t ∈ l, degOfExp t.1 ≤ d := fun l d h t ht => by
    simpa using List.all_eq_true.mp h t ht
  have ha' := hall a da ha
  have hb' := hall b db hb
  have hc' := hall c dc hc
  have hfold_zero : ∀ (l : IntPoly3) (f : ((ℕ × ℕ × ℕ) × ℤ) → ℤ → ℤ),
      (∀ x ∈ l, ∀ acc, f x acc = acc) → ∀ init, l.foldl (fun acc x => f x acc) init = init := by
    intro l f hf
    induction l with
    | nil => intro init; rfl
    | cons x xs ih =>
      intro init
      rw [List.foldl_cons, hf x (List.mem_cons_self ..), ih (fun y hy => hf y (List.mem_cons_of_mem x hy))]
  unfold coeffTriple
  refine hfold_zero a _ (fun ta hta acc1 => ?_) 0
  refine hfold_zero b _ (fun tb htb acc2 => ?_) acc1
  refine hfold_zero c _ (fun tc htc acc3 => ?_) acc2
  have hne : (addExp (addExp ta.1 tb.1) tc.1 == e) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have h1 := ha' ta hta
    have h2 := hb' tb htb
    have h3 := hc' tc htc
    have hdeg : degOfExp (addExp (addExp ta.1 tb.1) tc.1) = degOfExp ta.1 + degOfExp tb.1 + degOfExp tc.1 := by
      simp [degOfExp, addExp]; omega
    rw [heq] at hdeg
    omega
  simp [hne]

private lemma exists_all35_of_deg_le_4 (e : ℕ × ℕ × ℕ) (h : degOfExp e ≤ 4) :
    ∃ k : Fin 35, all35Exps k = e := by
  rcases e with ⟨a, b, c⟩
  simp only [degOfExp] at h
  have ha : a ≤ 4 := by omega
  have hb : b ≤ 4 := by omega
  have hc : c ≤ 4 := by omega
  have hcheck : ∀ a' : Fin 5, ∀ b' : Fin 5, ∀ c' : Fin 5,
      a'.val + b'.val + c'.val ≤ 4 → ∃ k : Fin 35, all35Exps k = (a'.val, b'.val, c'.val) := by
    decide
  exact hcheck ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ h

private lemma all35Exps_injective : Function.Injective all35Exps := by
  decide

/-- Exact integer-coefficient expansion of all 10 maximal `3 × 3` minors of `Mtilde`. -/
theorem p_minor_eq_P_coeff (ρ : Fin 10) :
    p_minor ρ = ∑ k : Fin 35, MvPolynomial.C (P_coeff_int ρ k : ℚ) * monom3 (all35Exps k) := by
  ext d
  rw [finsupp_eq_expToFinsupp d]
  set e := (d 0, d 1, d 2)
  have hdet : p_minor ρ =
      evalIntPoly3 (Mtilde_sp (minorRows ρ 0) 0) * evalIntPoly3 (Mtilde_sp (minorRows ρ 1) 1) *
        evalIntPoly3 (Mtilde_sp (minorRows ρ 2) 2) -
      evalIntPoly3 (Mtilde_sp (minorRows ρ 0) 0) * evalIntPoly3 (Mtilde_sp (minorRows ρ 1) 2) *
        evalIntPoly3 (Mtilde_sp (minorRows ρ 2) 1) -
      evalIntPoly3 (Mtilde_sp (minorRows ρ 0) 1) * evalIntPoly3 (Mtilde_sp (minorRows ρ 1) 0) *
        evalIntPoly3 (Mtilde_sp (minorRows ρ 2) 2) +
      evalIntPoly3 (Mtilde_sp (minorRows ρ 0) 1) * evalIntPoly3 (Mtilde_sp (minorRows ρ 1) 2) *
        evalIntPoly3 (Mtilde_sp (minorRows ρ 2) 0) +
      evalIntPoly3 (Mtilde_sp (minorRows ρ 0) 2) * evalIntPoly3 (Mtilde_sp (minorRows ρ 1) 0) *
        evalIntPoly3 (Mtilde_sp (minorRows ρ 2) 1) -
      evalIntPoly3 (Mtilde_sp (minorRows ρ 0) 2) * evalIntPoly3 (Mtilde_sp (minorRows ρ 1) 1) *
        evalIntPoly3 (Mtilde_sp (minorRows ρ 2) 0) := by
    simp only [p_minor, Matrix.det_fin_three, Matrix.submatrix_apply, id_eq, Mtilde_eq_evalIntPoly3]
  rw [hdet]
  simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_add, coeff_evalIntPoly3_triple,
    MvPolynomial.coeff_sum]
  have hlhs :
      (coeffTriple (Mtilde_sp (minorRows ρ 0) 0) (Mtilde_sp (minorRows ρ 1) 1)
          (Mtilde_sp (minorRows ρ 2) 2) e : ℚ) -
      (coeffTriple (Mtilde_sp (minorRows ρ 0) 0) (Mtilde_sp (minorRows ρ 1) 2)
          (Mtilde_sp (minorRows ρ 2) 1) e : ℚ) -
      (coeffTriple (Mtilde_sp (minorRows ρ 0) 1) (Mtilde_sp (minorRows ρ 1) 0)
          (Mtilde_sp (minorRows ρ 2) 2) e : ℚ) +
      (coeffTriple (Mtilde_sp (minorRows ρ 0) 1) (Mtilde_sp (minorRows ρ 1) 2)
          (Mtilde_sp (minorRows ρ 2) 0) e : ℚ) +
      (coeffTriple (Mtilde_sp (minorRows ρ 0) 2) (Mtilde_sp (minorRows ρ 1) 0)
          (Mtilde_sp (minorRows ρ 2) 1) e : ℚ) -
      (coeffTriple (Mtilde_sp (minorRows ρ 0) 2) (Mtilde_sp (minorRows ρ 1) 1)
          (Mtilde_sp (minorRows ρ 2) 0) e : ℚ) =
      (det3_sp_coeff (minorRows ρ 0) (minorRows ρ 1) (minorRows ρ 2) e : ℚ) := by
    simp [det3_sp_coeff]
  rw [hlhs]
  have hrhs_term : ∀ k : Fin 35,
      MvPolynomial.coeff (expToFinsupp e)
        (MvPolynomial.C (P_coeff_int ρ k : ℚ) * monom3 (all35Exps k)) =
      if all35Exps k = e then (P_coeff_int ρ k : ℚ) else 0 := by
    intro k
    rw [monom3_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    by_cases h : all35Exps k = e
    · simp [h]
    · have hne : expToFinsupp (all35Exps k) ≠ expToFinsupp e :=
        fun heq => h (expToFinsupp_injective heq)
      simp [h, hne]
  simp_rw [hrhs_term]
  by_cases hdeg : degOfExp e ≤ 4
  · obtain ⟨k0, hk0⟩ := exists_all35_of_deg_le_4 e hdeg
    rw [Finset.sum_eq_single k0]
    · rw [← hk0, cert_det3_eq_P_coeff]; simp
    · intro k _ hne
      have : all35Exps k ≠ e := fun h => hne (all35Exps_injective (h.trans hk0.symm))
      simp [this]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · have hgt : 4 < degOfExp e := not_le.mp hdeg
    have hdeg_le := cert_minorRows_deg4 ρ
    have h0 : det3_sp_coeff (minorRows ρ 0) (minorRows ρ 1) (minorRows ρ 2) e = 0 := by
      unfold det3_sp_coeff
      have hz : ∀ j0 j1 j2 : Fin 3,
          coeffTriple (Mtilde_sp (minorRows ρ 0) j0) (Mtilde_sp (minorRows ρ 1) j1)
            (Mtilde_sp (minorRows ρ 2) j2) e = 0 := fun j0 j1 j2 =>
        coeff_evalIntPoly3_triple_zero_of_deg_gt _ _ _ _ _ _
          (cert_Mtilde_sp_deg _ j0) (cert_Mtilde_sp_deg _ j1) (cert_Mtilde_sp_deg _ j2)
          e (lt_of_le_of_lt hdeg_le hgt)
      simp [hz]
    rw [h0, Int.cast_zero]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk_le : degOfExp (all35Exps k) ≤ 4 := by
      have hall : ∀ j : Fin 35, degOfExp (all35Exps j) ≤ 4 := by decide
      exact hall k
    have hne : all35Exps k ≠ e := fun h => by rw [h] at hk_le; omega
    simp [hne]

/-- The ideal `I = (p_1, ..., p_{10}) ⊂ ℚ[t_1, t_2, t_3]`. -/
noncomputable def I_ideal : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span (Set.range p_minor)

/-- The quotient algebra `A = ℚ[t_1, t_2, t_3] / I`. -/
abbrev A_quot := MvPolynomial (Fin 3) ℚ ⧸ I_ideal

/-- Images of the 16 basis monomials `ℬ` in `A_quot`. -/
noncomputable def basisMk (α : Fin 16) : A_quot :=
  Ideal.Quotient.mk I_ideal (monom3 (basisExps α))

lemma p_minor_mk_eq_zero (ρ : Fin 10) : Ideal.Quotient.mk I_ideal (p_minor ρ) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨ρ, rfl⟩)

/-!
## Part 3: Upper Bound `dim_ℚ A_quot ≤ 16` via Exact Rank-15 & Rank-4 Inverses
-/

private lemma cert_all35_split :
    (∀ k : Fin 16, all35Exps ⟨k.val, by omega⟩ = basisExps k) ∧
    (∀ k : Fin 4, all35Exps ⟨16 + k.val, by omega⟩ = elim3Exps k) ∧
    (∀ k : Fin 15, all35Exps ⟨20 + k.val, by omega⟩ = deg4Exps k) := by
  decide

private lemma cert_deg3_minor_lead :
    (∀ (r : Fin 4) (c : Fin 4), P_coeff_int ⟨r.val, by omega⟩ ⟨16 + c.val, by omega⟩ = M4_lead_int r c) ∧
    (∀ (r : Fin 4) (c : Fin 15), P_coeff_int ⟨r.val, by omega⟩ ⟨20 + c.val, by omega⟩ = 0) := by
  decide

/-- The 15 degree-4 generators in `I_ideal` whose leading matrix on `deg4Exps` is `H15_int`:
rows `0..5` are `p_minor 4..9`, rows `6..9` are `t_1 * p_minor 0..3`,
rows `10..13` are `t_2 * p_minor 0..3`, row `14` is `t_3 * p_minor 0`. -/
private noncomputable def deg4Gen (r : Fin 15) : MvPolynomial (Fin 3) ℚ :=
  if h6 : r.val < 6 then p_minor ⟨4 + r.val, by omega⟩
  else if h10 : r.val < 10 then MvPolynomial.X 0 * p_minor ⟨r.val - 6, by omega⟩
  else if h14 : r.val < 14 then MvPolynomial.X 1 * p_minor ⟨r.val - 10, by omega⟩
  else MvPolynomial.X 2 * p_minor 0

private lemma deg4Gen_mem_I (r : Fin 15) : deg4Gen r ∈ I_ideal := by
  unfold deg4Gen
  split_ifs
  · exact Ideal.subset_span ⟨_, rfl⟩
  · exact I_ideal.mul_mem_left _ (Ideal.subset_span ⟨_, rfl⟩)
  · exact I_ideal.mul_mem_left _ (Ideal.subset_span ⟨_, rfl⟩)
  · exact I_ideal.mul_mem_left _ (Ideal.subset_span ⟨_, rfl⟩)

private def deg4Gen_deg4_coeff (r : Fin 15) (c : Fin 15) : ℤ :=
  if h6 : r.val < 6 then P_coeff_int ⟨4 + r.val, by omega⟩ ⟨20 + c.val, by omega⟩
  else
    let ρ : Fin 10 :=
      if r.val < 10 then ⟨r.val - 6, by omega⟩
      else if r.val < 14 then ⟨r.val - 10, by omega⟩
      else 0
    let dv : ℕ × ℕ × ℕ :=
      if r.val < 10 then (1, 0, 0)
      else if r.val < 14 then (0, 1, 0)
      else (0, 0, 1)
    sumBelow 20 (fun k =>
      if addExp dv (all35Exps ⟨k.val, by omega⟩) == deg4Exps c then
        P_coeff_int ρ ⟨k.val, by omega⟩
      else 0)

private lemma cert_deg4Gen_eq_H15 :
    ∀ r c : Fin 15, deg4Gen_deg4_coeff r c = H15_int r c := by
  have h : allFin 15 (fun r => allFin 15 (fun c => deg4Gen_deg4_coeff r c == H15_int r c)) = true := by
    decide
  intro r c
  exact beq_iff_eq.mp (allFin_true (allFin_true h r) c)

private lemma monom3_mul_X (v : Fin 3) (e : ℕ × ℕ × ℕ) :
    MvPolynomial.X v * monom3 e = monom3 (addExp (unitExp v) e) := by
  fin_cases v <;> simp [monom3, addExp, unitExp] <;> ring

private lemma sum_fin35_split {M : Type*} [AddCommMonoid M] (f : Fin 35 → M) :
    ∑ k : Fin 35, f k =
      (∑ k : Fin 16, f ⟨k.val, by omega⟩) +
      (∑ k : Fin 4, f ⟨16 + k.val, by omega⟩) +
      (∑ k : Fin 15, f ⟨20 + k.val, by omega⟩) := by
  have h20 : ∀ (g : Fin 20 → M),
      ∑ k : Fin 20, g k = (∑ k : Fin 16, g ⟨k.val, by omega⟩) + (∑ k : Fin 4, g ⟨16 + k.val, by omega⟩) := by
    intro g
    rw [Fin.sum_univ_add (a := 16) (b := 4) (f := g)]
    rfl
  rw [Fin.sum_univ_add (a := 20) (b := 15) (f := f)]
  rw [h20 (fun k => f (Fin.castAdd 15 k))]
  rfl

private lemma mk_C_mul (c : ℚ) (p : MvPolynomial (Fin 3) ℚ) :
    Ideal.Quotient.mk I_ideal (MvPolynomial.C c * p) = c • Ideal.Quotient.mk I_ideal p := by
  rw [← MvPolynomial.smul_eq_C_mul]
  exact map_smul (Ideal.Quotient.mkₐ ℚ I_ideal) c p

private lemma cert_deg4_deg : ∀ c : Fin 15, degOfExp (deg4Exps c) = 4 := by decide
private lemma cert_first20_deg : ∀ j : Fin 20, degOfExp (all35Exps ⟨j.val, by omega⟩) ≤ 3 := by decide
private lemma cert_basis_deg : ∀ β : Fin 16, degOfExp (basisExps β) ≤ 3 := by decide
private lemma deg4Exps_injective : Function.Injective deg4Exps := by decide

private lemma elim3_mem_span (j : Fin 4) :
    Ideal.Quotient.mk I_ideal (monom3 (elim3Exps j)) ∈ Submodule.span ℚ (Set.range basisMk) := by
  set S : Submodule ℚ A_quot := Submodule.span ℚ (Set.range basisMk)
  have hbasis_mem : ∀ α : Fin 16, Ideal.Quotient.mk I_ideal (monom3 (basisExps α)) ∈ S :=
    fun α => Submodule.subset_span ⟨α, rfl⟩
  have hrel : ∀ r : Fin 4,
      ∑ c : Fin 4, (M4_lead_int r c : ℚ) • Ideal.Quotient.mk I_ideal (monom3 (elim3Exps c)) ∈ S := by
    intro r
    have hp0 := p_minor_mk_eq_zero ⟨r.val, by omega⟩
    rw [p_minor_eq_P_coeff, map_sum, sum_fin35_split] at hp0
    have hdeg4_zero : (∑ c : Fin 15, Ideal.Quotient.mk I_ideal
        (MvPolynomial.C (P_coeff_int ⟨r.val, by omega⟩ ⟨20 + c.val, by omega⟩ : ℚ) *
          monom3 (all35Exps ⟨20 + c.val, by omega⟩))) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [cert_deg3_minor_lead.2 r c]; simp
    rw [hdeg4_zero, add_zero] at hp0
    have hsum_eq :
        (∑ k : Fin 16, (P_coeff_int ⟨r.val, by omega⟩ ⟨k.val, by omega⟩ : ℚ) •
          Ideal.Quotient.mk I_ideal (monom3 (basisExps k))) +
        (∑ c : Fin 4, (M4_lead_int r c : ℚ) •
          Ideal.Quotient.mk I_ideal (monom3 (elim3Exps c))) = 0 := by
      convert hp0 using 2
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [cert_all35_split.1 k, mk_C_mul]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [cert_all35_split.2.1 c, cert_deg3_minor_lead.1 r c, mk_C_mul]
    rw [eq_neg_of_add_eq_zero_right hsum_eq]
    exact S.neg_mem (S.sum_mem fun k _ => S.smul_mem _ (hbasis_mem k))
  have hcomb :
      ∑ r : Fin 4, (W4_int j r : ℚ) •
        (∑ c : Fin 4, (M4_lead_int r c : ℚ) • Ideal.Quotient.mk I_ideal (monom3 (elim3Exps c))) ∈ S :=
    S.sum_mem fun r _ => S.smul_mem _ (hrel r)
  have hsimpl :
      ∑ r : Fin 4, (W4_int j r : ℚ) •
        (∑ c : Fin 4, (M4_lead_int r c : ℚ) • Ideal.Quotient.mk I_ideal (monom3 (elim3Exps c))) =
      (D_M4 : ℚ) • Ideal.Quotient.mk I_ideal (monom3 (elim3Exps j)) := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hinner : ∀ c : Fin 4,
        (∑ r : Fin 4, ((W4_int j r : ℚ) * (M4_lead_int r c : ℚ)) •
          Ideal.Quotient.mk I_ideal (monom3 (elim3Exps c))) =
        (if j = c then (D_M4 : ℚ) else 0) • Ideal.Quotient.mk I_ideal (monom3 (elim3Exps c)) := by
      intro c
      rw [← Finset.sum_smul]
      congr 1
      have hcert := congrArg (Int.cast : ℤ → ℚ) (cert_W4_mul_M4 j c)
      rw [sumBelow_eq_finset_sum] at hcert
      simpa [apply_ite] using hcert
    simp_rw [hinner]
    rw [Finset.sum_eq_single j]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hsimpl] at hcomb
  have hD : (D_M4 : ℚ) ≠ 0 := by norm_num [D_M4]
  have hsmul := S.smul_mem (D_M4 : ℚ)⁻¹ hcomb
  rwa [smul_smul, inv_mul_cancel₀ hD, one_smul] at hsmul

private lemma deg_le3_mem_span (e : ℕ × ℕ × ℕ) (hle : degOfExp e ≤ 3) :
    Ideal.Quotient.mk I_ideal (monom3 e) ∈ Submodule.span ℚ (Set.range basisMk) := by
  obtain ⟨k, hk⟩ := exists_all35_of_deg_le_4 e (by omega)
  have hk_lt : k.val < 20 := by
    by_contra hge
    have hge20 : 20 ≤ k.val := not_lt.mp hge
    have heq := cert_all35_split.2.2 ⟨k.val - 20, by omega⟩
    have hidx : (⟨20 + (k.val - 20), by omega⟩ : Fin 35) = k := Fin.ext (by dsimp; omega)
    rw [hidx, hk] at heq
    have := cert_deg4_deg ⟨k.val - 20, by omega⟩
    rw [← heq] at this; omega
  by_cases hk16 : k.val < 16
  · have hidx : (⟨k.val, by omega⟩ : Fin 35) = k := Fin.ext rfl
    have heq := cert_all35_split.1 ⟨k.val, hk16⟩
    rw [hidx, hk] at heq
    rw [heq]; exact Submodule.subset_span ⟨⟨k.val, hk16⟩, rfl⟩
  · have hidx : (⟨16 + (k.val - 16), by omega⟩ : Fin 35) = k := Fin.ext (by dsimp; omega)
    have heq := cert_all35_split.2.1 ⟨k.val - 16, by omega⟩
    rw [hidx, hk] at heq
    rw [heq]; exact elim3_mem_span ⟨k.val - 16, by omega⟩

private lemma shift_minor_decomp (v : Fin 3) (ρ : Fin 4) :
    ∃ s_low ∈ Submodule.span ℚ (Set.range basisMk),
      s_low + ∑ c : Fin 15,
        (sumBelow 20 (fun k =>
          if addExp (unitExp v) (all35Exps ⟨k.val, by omega⟩) == deg4Exps c then
            P_coeff_int ⟨ρ.val, by omega⟩ ⟨k.val, by omega⟩
          else 0) : ℚ) • Ideal.Quotient.mk I_ideal (monom3 (deg4Exps c)) =
      Ideal.Quotient.mk I_ideal (MvPolynomial.X v * p_minor ⟨ρ.val, by omega⟩) := by
  set S : Submodule ℚ A_quot := Submodule.span ℚ (Set.range basisMk)
  have hxp : MvPolynomial.X v * p_minor ⟨ρ.val, by omega⟩ =
      ∑ k : Fin 20, MvPolynomial.C (P_coeff_int ⟨ρ.val, by omega⟩ ⟨k.val, by omega⟩ : ℚ) *
        monom3 (addExp (unitExp v) (all35Exps ⟨k.val, by omega⟩)) := by
    rw [p_minor_eq_P_coeff, Finset.mul_sum, sum_fin35_split]
    have hz4 : (∑ c : Fin 15, MvPolynomial.X v *
        (MvPolynomial.C (P_coeff_int ⟨ρ.val, by omega⟩ ⟨20 + c.val, by omega⟩ : ℚ) *
          monom3 (all35Exps ⟨20 + c.val, by omega⟩))) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [cert_deg3_minor_lead.2 ρ c]; simp
    rw [hz4, add_zero]
    have h20 : (∑ k : Fin 16, MvPolynomial.X v *
        (MvPolynomial.C (P_coeff_int ⟨ρ.val, by omega⟩ ⟨k.val, by omega⟩ : ℚ) *
          monom3 (all35Exps ⟨k.val, by omega⟩))) +
      (∑ k : Fin 4, MvPolynomial.X v *
        (MvPolynomial.C (P_coeff_int ⟨ρ.val, by omega⟩ ⟨16 + k.val, by omega⟩ : ℚ) *
          monom3 (all35Exps ⟨16 + k.val, by omega⟩))) =
      ∑ k : Fin 20, MvPolynomial.X v *
        (MvPolynomial.C (P_coeff_int ⟨ρ.val, by omega⟩ ⟨k.val, by omega⟩ : ℚ) *
          monom3 (all35Exps ⟨k.val, by omega⟩)) := by
      rw [Fin.sum_univ_add (a := 16) (b := 4)]
      rfl
    rw [h20]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, mul_comm (MvPolynomial.X v) (MvPolynomial.C _), mul_assoc, monom3_mul_X]
  let term : Fin 20 → A_quot := fun k =>
    (P_coeff_int ⟨ρ.val, by omega⟩ ⟨k.val, by omega⟩ : ℚ) •
      Ideal.Quotient.mk I_ideal (monom3 (addExp (unitExp v) (all35Exps ⟨k.val, by omega⟩)))
  refine ⟨∑ k ∈ Finset.univ.filter (fun k : Fin 20 => degOfExp (all35Exps ⟨k.val, by omega⟩) ≤ 2), term k,
    S.sum_mem fun k hk => S.smul_mem _ (deg_le3_mem_span _ (by
      have hle2 : degOfExp (all35Exps ⟨k.val, by omega⟩) ≤ 2 := (Finset.mem_filter.mp hk).2
      have hv1 : degOfExp (unitExp v) = 1 := by fin_cases v <;> decide
      have hadd : degOfExp (addExp (unitExp v) (all35Exps ⟨k.val, by omega⟩)) =
          degOfExp (unitExp v) + degOfExp (all35Exps ⟨k.val, by omega⟩) := by
        simp [degOfExp, addExp]; omega
      omega)), ?_⟩
  rw [hxp, map_sum]
  have hmk_sum :
      (∑ k : Fin 20, Ideal.Quotient.mk I_ideal
        (MvPolynomial.C (P_coeff_int ⟨ρ.val, by omega⟩ ⟨k.val, by omega⟩ : ℚ) *
          monom3 (addExp (unitExp v) (all35Exps ⟨k.val, by omega⟩)))) =
      ∑ k : Fin 20, term k := by
    refine Finset.sum_congr rfl fun k _ => mk_C_mul _ _
  rw [hmk_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin 20 => degOfExp (all35Exps ⟨k.val, by omega⟩) ≤ 2) term]
  apply congrArg ((∑ k ∈ Finset.univ.filter (fun k : Fin 20 => degOfExp (all35Exps ⟨k.val, by omega⟩) ≤ 2), term k) + ·)
  have hmatch : ∀ c : Fin 15,
      (sumBelow 20 (fun k =>
        if addExp (unitExp v) (all35Exps ⟨k.val, by omega⟩) == deg4Exps c then
          P_coeff_int ⟨ρ.val, by omega⟩ ⟨k.val, by omega⟩
        else 0) : ℚ) • Ideal.Quotient.mk I_ideal (monom3 (deg4Exps c)) =
      ∑ k : Fin 20,
        if addExp (unitExp v) (all35Exps ⟨k.val, by omega⟩) = deg4Exps c then
          (P_coeff_int ⟨ρ.val, by omega⟩ ⟨k.val, by omega⟩ : ℚ) •
            Ideal.Quotient.mk I_ideal (monom3 (deg4Exps c))
        else 0 := by
    intro c
    rw [sumBelow_eq_finset_sum, Int.cast_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases heq : addExp (unitExp v) (all35Exps ⟨k.val, by omega⟩) = deg4Exps c
    · simp [heq]
    · simp [heq]
  simp_rw [hmatch]
  rw [Finset.sum_comm]
  have hinner_k : ∀ k : Fin 20,
      (∑ c : Fin 15,
        if addExp (unitExp v) (all35Exps ⟨k.val, by omega⟩) = deg4Exps c then
          (P_coeff_int ⟨ρ.val, by omega⟩ ⟨k.val, by omega⟩ : ℚ) •
            Ideal.Quotient.mk I_ideal (monom3 (deg4Exps c))
        else 0) =
      if ¬ degOfExp (all35Exps ⟨k.val, by omega⟩) ≤ 2 then term k else 0 := by
    intro k
    have hv1 : degOfExp (unitExp v) = 1 := by fin_cases v <;> decide
    have hadd : degOfExp (addExp (unitExp v) (all35Exps ⟨k.val, by omega⟩)) =
        1 + degOfExp (all35Exps ⟨k.val, by omega⟩) := by
      simp [degOfExp, addExp] at hv1 ⊢; omega
    by_cases hle2 : degOfExp (all35Exps ⟨k.val, by omega⟩) ≤ 2
    · rw [if_neg (not_not.mpr hle2)]
      refine Finset.sum_eq_zero fun c _ => ?_
      have hne : addExp (unitExp v) (all35Exps ⟨k.val, by omega⟩) ≠ deg4Exps c := by
        intro heq; have := congrArg degOfExp heq; rw [hadd, cert_deg4_deg c] at this; omega
      simp [hne]
    · rw [if_pos hle2]
      have hk3 : degOfExp (all35Exps ⟨k.val, by omega⟩) = 3 := by
        have := cert_first20_deg k; omega
      have hdeg_e4 : degOfExp (addExp (unitExp v) (all35Exps ⟨k.val, by omega⟩)) = 4 := by omega
      obtain ⟨k35, hk35⟩ := exists_all35_of_deg_le_4 _ (le_of_eq hdeg_e4)
      have hk35_ge : 20 ≤ k35.val := by
        by_contra hlt20
        have := cert_first20_deg ⟨k35.val, not_le.mp hlt20⟩
        have hidx : (⟨k35.val, by omega⟩ : Fin 35) = k35 := Fin.ext rfl
        rw [hidx, hk35] at this; omega
      set c0 : Fin 15 := ⟨k35.val - 20, by omega⟩
      have hc0 : deg4Exps c0 = addExp (unitExp v) (all35Exps ⟨k.val, by omega⟩) := by
        have := cert_all35_split.2.2 c0
        have hidx : (⟨20 + c0.val, by omega⟩ : Fin 35) = k35 := Fin.ext (by dsimp [c0]; omega)
        rw [hidx, hk35] at this
        exact this.symm
      rw [Finset.sum_eq_single c0]
      · simp [hc0, term]
      · intro c _ hcne
        have hne : addExp (unitExp v) (all35Exps ⟨k.val, by omega⟩) ≠ deg4Exps c :=
          fun h => hcne (deg4Exps_injective (h.symm.trans hc0.symm))
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  simp_rw [hinner_k, Finset.sum_filter]

private lemma deg4_mem_span (j : Fin 15) :
    Ideal.Quotient.mk I_ideal (monom3 (deg4Exps j)) ∈ Submodule.span ℚ (Set.range basisMk) := by
  set S : Submodule ℚ A_quot := Submodule.span ℚ (Set.range basisMk)
  have hbasis_mem : ∀ α : Fin 16, Ideal.Quotient.mk I_ideal (monom3 (basisExps α)) ∈ S :=
    fun α => Submodule.subset_span ⟨α, rfl⟩
  have hrel : ∀ r : Fin 15,
      ∑ c : Fin 15, (H15_int r c : ℚ) • Ideal.Quotient.mk I_ideal (monom3 (deg4Exps c)) ∈ S := by
    intro r
    have hgen0 : Ideal.Quotient.mk I_ideal (deg4Gen r) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (deg4Gen_mem_I r)
    have hsplit_r :
        ∃ s_low ∈ S,
          s_low + ∑ c : Fin 15, (H15_int r c : ℚ) • Ideal.Quotient.mk I_ideal (monom3 (deg4Exps c)) = 0 := by
      by_cases h6 : r.val < 6
      · have hdeg4_eq : ∀ c : Fin 15, H15_int r c = P_coeff_int ⟨4 + r.val, by omega⟩ ⟨20 + c.val, by omega⟩ := by
          intro c; rw [← cert_deg4Gen_eq_H15 r c]; simp [deg4Gen_deg4_coeff, h6]
        have hp0 := p_minor_mk_eq_zero ⟨4 + r.val, by omega⟩
        rw [p_minor_eq_P_coeff, map_sum, sum_fin35_split] at hp0
        refine ⟨(∑ k : Fin 16, Ideal.Quotient.mk I_ideal
            (MvPolynomial.C (P_coeff_int ⟨4 + r.val, by omega⟩ ⟨k.val, by omega⟩ : ℚ) *
              monom3 (all35Exps ⟨k.val, by omega⟩))) +
          (∑ k : Fin 4, Ideal.Quotient.mk I_ideal
            (MvPolynomial.C (P_coeff_int ⟨4 + r.val, by omega⟩ ⟨16 + k.val, by omega⟩ : ℚ) *
              monom3 (all35Exps ⟨16 + k.val, by omega⟩))), ?_, ?_⟩
        · refine S.add_mem (S.sum_mem fun k _ => ?_) (S.sum_mem fun k _ => ?_)
          · rw [cert_all35_split.1 k, mk_C_mul]
            exact S.smul_mem _ (hbasis_mem k)
          · rw [cert_all35_split.2.1 k, mk_C_mul]
            exact S.smul_mem _ (elim3_mem_span k)
        · convert hp0 using 2
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [cert_all35_split.2.2 c, hdeg4_eq c, mk_C_mul]
      · by_cases h10 : r.val < 10
        · obtain ⟨s_low, hs_low, heq⟩ := shift_minor_decomp 0 ⟨r.val - 6, by omega⟩
          have hgen_eq : deg4Gen r = MvPolynomial.X 0 * p_minor ⟨r.val - 6, by omega⟩ := by
            simp [deg4Gen, h6, h10]
          rw [← hgen_eq, hgen0] at heq
          refine ⟨s_low, hs_low, ?_⟩
          convert heq using 2
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← cert_deg4Gen_eq_H15 r c]
          simp [deg4Gen_deg4_coeff, h6, h10, unitExp]
        · by_cases h14 : r.val < 14
          · obtain ⟨s_low, hs_low, heq⟩ := shift_minor_decomp 1 ⟨r.val - 10, by omega⟩
            have hgen_eq : deg4Gen r = MvPolynomial.X 1 * p_minor ⟨r.val - 10, by omega⟩ := by
              simp [deg4Gen, h6, h10, h14]
            rw [← hgen_eq, hgen0] at heq
            refine ⟨s_low, hs_low, ?_⟩
            convert heq using 2
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← cert_deg4Gen_eq_H15 r c]
            simp [deg4Gen_deg4_coeff, h6, h10, h14, unitExp]
          · obtain ⟨s_low, hs_low, heq⟩ := shift_minor_decomp 2 0
            have hgen_eq : deg4Gen r = MvPolynomial.X 2 * p_minor 0 := by
              simp [deg4Gen, h6, h10, h14]
            have h0idx : (⟨(0 : Fin 4).val, by omega⟩ : Fin 10) = 0 := rfl
            rw [h0idx, ← hgen_eq, hgen0] at heq
            refine ⟨s_low, hs_low, ?_⟩
            convert heq using 2
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← cert_deg4Gen_eq_H15 r c]
            simp [deg4Gen_deg4_coeff, h6, h10, h14, unitExp]
    rcases hsplit_r with ⟨s_low, hs_low, hsum0⟩
    rw [eq_neg_of_add_eq_zero_right hsum0]
    exact S.neg_mem hs_low
  have hcomb :
      ∑ r : Fin 15, (W15_int j r : ℚ) •
        (∑ c : Fin 15, (H15_int r c : ℚ) • Ideal.Quotient.mk I_ideal (monom3 (deg4Exps c))) ∈ S :=
    S.sum_mem fun r _ => S.smul_mem _ (hrel r)
  have hsimpl :
      ∑ r : Fin 15, (W15_int j r : ℚ) •
        (∑ c : Fin 15, (H15_int r c : ℚ) • Ideal.Quotient.mk I_ideal (monom3 (deg4Exps c))) =
      (D_H15 : ℚ) • Ideal.Quotient.mk I_ideal (monom3 (deg4Exps j)) := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hinner : ∀ c : Fin 15,
        (∑ r : Fin 15, ((W15_int j r : ℚ) * (H15_int r c : ℚ)) •
          Ideal.Quotient.mk I_ideal (monom3 (deg4Exps c))) =
        (if j = c then (D_H15 : ℚ) else 0) • Ideal.Quotient.mk I_ideal (monom3 (deg4Exps c)) := by
      intro c
      rw [← Finset.sum_smul]
      congr 1
      have hcert := congrArg (Int.cast : ℤ → ℚ) (cert_W15_mul_H15 j c)
      rw [sumBelow_eq_finset_sum] at hcert
      simpa [apply_ite] using hcert
    simp_rw [hinner]
    rw [Finset.sum_eq_single j]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hsimpl] at hcomb
  have hD : (D_H15 : ℚ) ≠ 0 := by norm_num [D_H15]
  have hsmul := S.smul_mem (D_H15 : ℚ)⁻¹ hcomb
  rwa [smul_smul, inv_mul_cancel₀ hD, one_smul] at hsmul

/-- Upper bound: the 16 basis monomials `ℬ` span `A_quot` over `ℚ`. -/
theorem basisMk_span : Submodule.span ℚ (Set.range basisMk) = ⊤ := by
  set S : Submodule ℚ A_quot := Submodule.span ℚ (Set.range basisMk)
  have hdeg_le4_mem : ∀ e : ℕ × ℕ × ℕ, degOfExp e ≤ 4 → Ideal.Quotient.mk I_ideal (monom3 e) ∈ S := by
    intro e hle
    by_cases h3 : degOfExp e ≤ 3
    · exact deg_le3_mem_span e h3
    · obtain ⟨k, hk⟩ := exists_all35_of_deg_le_4 e hle
      have hk_ge : 20 ≤ k.val := by
        by_contra hlt20
        have := cert_first20_deg ⟨k.val, not_le.mp hlt20⟩
        have hidx : (⟨k.val, by omega⟩ : Fin 35) = k := Fin.ext rfl
        rw [hidx, hk] at this; omega
      have heq := cert_all35_split.2.2 ⟨k.val - 20, by omega⟩
      have hidx : (⟨20 + (k.val - 20), by omega⟩ : Fin 35) = k := Fin.ext (by dsimp; omega)
      rw [hidx, hk] at heq
      rw [heq]; exact deg4_mem_span ⟨k.val - 20, by omega⟩
  have hmul_X_mem : ∀ (v : Fin 3) (x : A_quot), x ∈ S →
      Ideal.Quotient.mk I_ideal (MvPolynomial.X v) * x ∈ S := by
    intro v x hx
    refine Submodule.span_induction (p := fun y _ => Ideal.Quotient.mk I_ideal (MvPolynomial.X v) * y ∈ S)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨α, rfl⟩
      rw [basisMk, ← map_mul, monom3_mul_X]
      refine hdeg_le4_mem _ ?_
      have hv1 : degOfExp (unitExp v) = 1 := by fin_cases v <;> decide
      have hadd : degOfExp (addExp (unitExp v) (basisExps α)) =
          degOfExp (unitExp v) + degOfExp (basisExps α) := by simp [degOfExp, addExp]; omega
      have := cert_basis_deg α; omega
    · simp
    · intro a b _ _ ha hb; rw [mul_add]; exact S.add_mem ha hb
    · intro c a _ ha; rw [mul_smul_comm]; exact S.smul_mem c ha
  have hall_monom : ∀ e : ℕ × ℕ × ℕ, Ideal.Quotient.mk I_ideal (monom3 e) ∈ S := by
    rintro ⟨a, b, c⟩
    induction a with
    | zero =>
      induction b with
      | zero =>
        induction c with
        | zero => exact hdeg_le4_mem (0, 0, 0) (by decide)
        | succ c ihc =>
          have hstep : monom3 (0, 0, c + 1) = MvPolynomial.X 2 * monom3 (0, 0, c) := by
            simp [monom3, pow_succ]; ring
          rw [hstep, map_mul]; exact hmul_X_mem 2 _ ihc
      | succ b ihb =>
        have hstep : monom3 (0, b + 1, c) = MvPolynomial.X 1 * monom3 (0, b, c) := by
          simp [monom3, pow_succ]; ring
        rw [hstep, map_mul]; exact hmul_X_mem 1 _ ihb
    | succ a iha =>
      have hstep : monom3 (a + 1, b, c) = MvPolynomial.X 0 * monom3 (a, b, c) := by
        simp [monom3, pow_succ]; ring
      rw [hstep, map_mul]; exact hmul_X_mem 0 _ iha
  rw [eq_top_iff]
  intro q hq
  clear hq
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have hm : MvPolynomial.monomial d c = MvPolynomial.C c * monom3 (d 0, d 1, d 2) := by
      rw [monom3_eq_monomial, ← finsupp_eq_expToFinsupp d, MvPolynomial.C_mul_monomial, mul_one]
    rw [hm, mk_C_mul]
    exact S.smul_mem c (hall_monom (d 0, d 1, d 2))
  | add p1 p2 h1 h2 =>
    rw [map_add]; exact S.add_mem h1 h2

/-!
## Part 4: Exact `16 × 16` Multiplication Matrices `N_1, N_2, N_3`, `dim_ℚ A = 16`, and `A ≃ₐ[ℚ] AdjoinRoot f_rat`
-/

/-- The three exact `16 × 16` rational multiplication matrices `N_1, N_2, N_3` on `A_quot`. -/
def N_mat (k : Fin 3) : Matrix (Fin 16) (Fin 16) ℚ :=
  fun i j => (M_N_int k i j : ℚ) / (D_N : ℚ)

/-- Standard unit vector `e_0 ∈ ℚ^{16}`. -/
def e0_rat : Fin 16 → ℚ := Pi.single 0 1

lemma N_mat_comm (a b : Fin 3) : N_mat a * N_mat b = N_mat b * N_mat a := by
  ext i j
  have hcert := congrArg (Int.cast : ℤ → ℚ) (cert_M_N_comm a b i j)
  rw [sumBelow_eq_finset_sum, sumBelow_eq_finset_sum] at hcert
  have hD : (D_N : ℚ) ≠ 0 := by norm_num [D_N]
  simp only [Matrix.mul_apply, N_mat]
  calc
    ∑ k : Fin 16, (M_N_int a i k : ℚ) / (D_N : ℚ) * ((M_N_int b k j : ℚ) / (D_N : ℚ))
      = (∑ k : Fin 16, (M_N_int a i k : ℚ) * (M_N_int b k j : ℚ)) / ((D_N : ℚ) * (D_N : ℚ)) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = (∑ k : Fin 16, (M_N_int b i k : ℚ) * (M_N_int a k j : ℚ)) / ((D_N : ℚ) * (D_N : ℚ)) := by
          simpa using congrArg (· / ((D_N : ℚ) * (D_N : ℚ))) hcert
    _ = ∑ k : Fin 16, (M_N_int b i k : ℚ) / (D_N : ℚ) * ((M_N_int a k j : ℚ) / (D_N : ℚ)) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring

/-- Monomial evaluation in the commuting matrix subalgebra generated by `N_1, N_2, N_3`. -/
def N_monom (e : ℕ × ℕ × ℕ) : Matrix (Fin 16) (Fin 16) ℚ :=
  N_mat 0 ^ e.1 * N_mat 1 ^ e.2.1 * N_mat 2 ^ e.2.2

lemma N_monom_add (e1 e2 : ℕ × ℕ × ℕ) :
    N_monom (addExp e1 e2) = N_monom e1 * N_monom e2 := by
  have hc01 : Commute (N_mat 0) (N_mat 1) := N_mat_comm 0 1
  have hc02 : Commute (N_mat 0) (N_mat 2) := N_mat_comm 0 2
  have hc12 : Commute (N_mat 1) (N_mat 2) := N_mat_comm 1 2
  simp only [N_monom, addExp, pow_add]
  have h10 : N_mat 1 ^ e1.2.1 * N_mat 0 ^ e2.1 = N_mat 0 ^ e2.1 * N_mat 1 ^ e1.2.1 :=
    (hc01.pow_left e2.1 |>.pow_right e1.2.1).symm
  have h20 : N_mat 2 ^ e1.2.2 * N_mat 0 ^ e2.1 = N_mat 0 ^ e2.1 * N_mat 2 ^ e1.2.2 :=
    (hc02.pow_left e2.1 |>.pow_right e1.2.2).symm
  have h21 : N_mat 2 ^ e1.2.2 * N_mat 1 ^ e2.2.1 = N_mat 1 ^ e2.2.1 * N_mat 2 ^ e1.2.2 :=
    (hc12.pow_left e2.2.1 |>.pow_right e1.2.2).symm
  calc
    N_mat 0 ^ e1.1 * N_mat 0 ^ e2.1 * (N_mat 1 ^ e1.2.1 * N_mat 1 ^ e2.2.1) *
        (N_mat 2 ^ e1.2.2 * N_mat 2 ^ e2.2.2)
      = N_mat 0 ^ e1.1 * (N_mat 0 ^ e2.1 * N_mat 1 ^ e1.2.1) * N_mat 1 ^ e2.2.1 *
          N_mat 2 ^ e1.2.2 * N_mat 2 ^ e2.2.2 := by simp only [Matrix.mul_assoc]
    _ = N_mat 0 ^ e1.1 * (N_mat 1 ^ e1.2.1 * N_mat 0 ^ e2.1) * N_mat 1 ^ e2.2.1 *
          N_mat 2 ^ e1.2.2 * N_mat 2 ^ e2.2.2 := by rw [← h10]
    _ = N_mat 0 ^ e1.1 * N_mat 1 ^ e1.2.1 * N_mat 0 ^ e2.1 *
          (N_mat 1 ^ e2.2.1 * N_mat 2 ^ e1.2.2) * N_mat 2 ^ e2.2.2 := by simp only [Matrix.mul_assoc]
    _ = N_mat 0 ^ e1.1 * N_mat 1 ^ e1.2.1 * N_mat 0 ^ e2.1 *
          (N_mat 2 ^ e1.2.2 * N_mat 1 ^ e2.2.1) * N_mat 2 ^ e2.2.2 := by rw [← h21]
    _ = N_mat 0 ^ e1.1 * N_mat 1 ^ e1.2.1 * (N_mat 0 ^ e2.1 * N_mat 2 ^ e1.2.2) *
          N_mat 1 ^ e2.2.1 * N_mat 2 ^ e2.2.2 := by simp only [Matrix.mul_assoc]
    _ = N_mat 0 ^ e1.1 * N_mat 1 ^ e1.2.1 * (N_mat 2 ^ e1.2.2 * N_mat 0 ^ e2.1) *
          N_mat 1 ^ e2.2.1 * N_mat 2 ^ e2.2.2 := by rw [← h20]
    _ = (N_mat 0 ^ e1.1 * N_mat 1 ^ e1.2.1 * N_mat 2 ^ e1.2.2) *
          (N_mat 0 ^ e2.1 * N_mat 1 ^ e2.2.1 * N_mat 2 ^ e2.2.2) := by simp only [Matrix.mul_assoc]

lemma N_monom_unitExp (v : Fin 3) : N_monom (unitExp v) = N_mat v := by
  fin_cases v <;> simp [N_monom, unitExp]

/-- Cyclicity: `N^(basisExps α) *ᵥ e_0 = e_α` for every `α : Fin 16`. -/
lemma N_mat_cyclic (α : Fin 16) : N_monom (basisExps α) *ᵥ e0_rat = Pi.single α 1 := by
  have hstrong : ∀ n : ℕ, ∀ h : n < 16, N_monom (basisExps ⟨n, h⟩) *ᵥ e0_rat = Pi.single ⟨n, h⟩ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      cases n with
      | zero =>
        have h0 : basisExps (0 : Fin 16) = (0, 0, 0) := rfl
        change N_monom (basisExps 0) *ᵥ e0_rat = Pi.single 0 1
        rw [h0, N_monom, pow_zero, pow_zero, pow_zero, mul_one, mul_one, Matrix.one_mulVec]
        rfl
      | succ m =>
        set s : Fin 15 := ⟨m, by omega⟩
        have hs := cert_basisStep_exp s
        have hlt : (basisStep s).2.val < m + 1 := hs.1
        have hexp : basisExps s.succ = addExp (unitExp (basisStep s).1) (basisExps (basisStep s).2) := by
          simpa [addExp, unitExp, Nat.add_comm] using hs.2
        have hind := ih (basisStep s).2.val hlt (basisStep s).2.isLt
        have hfin : (⟨(basisStep s).2.val, (basisStep s).2.isLt⟩ : Fin 16) = (basisStep s).2 := Fin.ext rfl
        rw [hfin] at hind
        have hsucc : (⟨m + 1, hn⟩ : Fin 16) = s.succ := Fin.ext rfl
        rw [hsucc, hexp, N_monom_add, N_monom_unitExp, ← Matrix.mulVec_mulVec, hind]
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, N_mat]
        rw [cert_M_N_cyclic_col s i]
        have hD : (D_N : ℚ) ≠ 0 := by norm_num [D_N]
        by_cases hi : i = s.succ
        · subst hi; simp [div_self hD]
        · simp [hi]
  exact hstrong α.val α.isLt

/-- Direct monomial-sum evaluation `ℚ[t_1, t_2, t_3] → M_16(ℚ)` sending `X k ↦ N_mat k`. -/
private noncomputable def evN_map (p : MvPolynomial (Fin 3) ℚ) : Matrix (Fin 16) (Fin 16) ℚ :=
  ∑ d ∈ p.support, MvPolynomial.coeff d p • N_monom (d 0, d 1, d 2)

private lemma evN_map_eq_sum_of_subset (p : MvPolynomial (Fin 3) ℚ)
    {s : Finset (Fin 3 →₀ ℕ)} (hs : p.support ⊆ s) :
    evN_map p = ∑ d ∈ s, MvPolynomial.coeff d p • N_monom (d 0, d 1, d 2) := by
  unfold evN_map
  refine Finset.sum_subset hs fun d _ hd => ?_
  rw [MvPolynomial.notMem_support_iff.mp hd, zero_smul]

private lemma evN_map_monomial (d : Fin 3 →₀ ℕ) (c : ℚ) :
    evN_map (MvPolynomial.monomial d c) = c • N_monom (d 0, d 1, d 2) := by
  by_cases hc : c = 0
  · subst hc; simp [evN_map]
  · simp [evN_map, MvPolynomial.support_monomial, hc]

private lemma evN_map_add (p q : MvPolynomial (Fin 3) ℚ) :
    evN_map (p + q) = evN_map p + evN_map q := by
  classical
  let s := p.support ∪ q.support
  rw [evN_map_eq_sum_of_subset (p + q) MvPolynomial.support_add,
    evN_map_eq_sum_of_subset p Finset.subset_union_left,
    evN_map_eq_sum_of_subset q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_add, add_smul]

private lemma evN_map_mul (p q : MvPolynomial (Fin 3) ℚ) :
    evN_map (p * q) = evN_map p * evN_map q := by
  induction p using MvPolynomial.induction_on' with
  | monomial d1 c1 =>
    induction q using MvPolynomial.induction_on' with
    | monomial d2 c2 =>
      rw [MvPolynomial.monomial_mul, evN_map_monomial, evN_map_monomial, evN_map_monomial]
      have hadd : ((d1 + d2) 0, (d1 + d2) 1, (d1 + d2) 2) =
          addExp (d1 0, d1 1, d1 2) (d2 0, d2 1, d2 2) := rfl
      rw [hadd, N_monom_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    | add q1 q2 ih1 ih2 =>
      rw [mul_add, evN_map_add, evN_map_add, Matrix.mul_add, ih1, ih2]
  | add p1 p2 ih1 ih2 =>
    rw [add_mul, evN_map_add, evN_map_add, Matrix.add_mul, ih1, ih2]

/-- Evaluation algebra homomorphism `ℚ[t_1, t_2, t_3] →ₐ[ℚ] M_16(ℚ)` sending `X k ↦ N_mat k`. -/
noncomputable def evN : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Matrix (Fin 16) (Fin 16) ℚ where
  toFun := evN_map
  map_one' := by
    change evN_map (MvPolynomial.monomial 0 1) = 1
    rw [evN_map_monomial]
    simp [N_monom]
  map_mul' := evN_map_mul
  map_zero' := by simp [evN_map]
  map_add' := evN_map_add
  commutes' r := by
    change evN_map (MvPolynomial.monomial 0 r) = algebraMap ℚ (Matrix (Fin 16) (Fin 16) ℚ) r
    rw [evN_map_monomial, Algebra.algebraMap_eq_smul_one]
    simp [N_monom]

lemma evN_C (c : ℚ) : evN (MvPolynomial.C c) = c • (1 : Matrix (Fin 16) (Fin 16) ℚ) := by
  change evN_map (MvPolynomial.monomial 0 c) = _
  rw [evN_map_monomial]
  simp [N_monom]

lemma evN_X (k : Fin 3) : evN (MvPolynomial.X k) = N_mat k := by
  change evN_map (MvPolynomial.monomial (Finsupp.single k 1) 1) = N_mat k
  rw [evN_map_monomial, one_smul]
  fin_cases k <;> simp [N_monom]

lemma evN_monom3 (e : ℕ × ℕ × ℕ) : evN (monom3 e) = N_monom e := by
  simp [monom3, N_monom, map_mul, map_pow, evN_X]

lemma evN_comm_N_monom (p : MvPolynomial (Fin 3) ℚ) (e : ℕ × ℕ × ℕ) :
    evN p * N_monom e = N_monom e * evN p := by
  rw [← evN_monom3 e, ← map_mul, ← map_mul, mul_comm]

/-- If a matrix in the range of `evN` annihilates `e_0`, it is the zero matrix. -/
lemma evN_eq_zero_of_mulVec_e0 {p : MvPolynomial (Fin 3) ℚ}
    (h0 : evN p *ᵥ e0_rat = 0) : evN p = 0 := by
  ext i α
  have hcol : (evN p *ᵥ Pi.single α 1) i = 0 := by
    rw [← N_mat_cyclic α, Matrix.mulVec_mulVec, evN_comm_N_monom p (basisExps α),
      ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero, Pi.zero_apply]
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcol

/-- All 10 maximal minors vanish on `(N_1, N_2, N_3)`. -/
lemma evN_p_minor_eq_zero (ρ : Fin 10) : evN (p_minor ρ) = 0 := by
  apply evN_eq_zero_of_mulVec_e0
  have hvec35 : ∀ (k : Fin 35) (i : Fin 16),
      (N_monom (all35Exps k) *ᵥ e0_rat) i = (vec35_int k i : ℚ) / ((D_N : ℚ) * (D_N : ℚ)) := by
    intro k i
    have hD : (D_N : ℚ) ≠ 0 := by norm_num [D_N]
    have hsp := cert_decomp35_pure4 k
    rw [cert_decomp35_exp k]
    unfold vec35_int
    rcases hdec : decomp35 k with β | (⟨c, β⟩ | ⟨p, c1, c2, β⟩)
    · dsimp only
      rw [N_mat_cyclic β]
      by_cases hi : i = β
      · subst hi
        simp only [Pi.single_eq_same, ↓reduceIte, Int.cast_mul]
        exact (div_self (mul_ne_zero hD hD)).symm
      · simp [hi]
    · dsimp only
      rw [N_monom_add, N_monom_unitExp, ← Matrix.mulVec_mulVec, N_mat_cyclic β]
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, N_mat, Int.cast_mul]
      field_simp [hD]
    · dsimp only
      rw [hdec] at hsp
      have hsp' : pure4_spec p = (c1, c2, β) := beq_iff_eq.mp hsp
      have hpure := cert_pure4_spec p i
      rw [hsp'] at hpure
      rw [hpure, N_monom_add, N_monom_add, N_monom_unitExp, N_monom_unitExp,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, N_mat_cyclic β]
      have hcol : ∀ m : Fin 16, (N_mat c2 *ᵥ Pi.single β 1) m = (M_N_int c2 m β : ℚ) / (D_N : ℚ) := by
        intro m; simp [Matrix.mulVec, dotProduct, Pi.single_apply, N_mat]
      change ∑ m : Fin 16, N_mat c1 i m * (N_mat c2 *ᵥ Pi.single β 1) m = _
      simp_rw [hcol]
      simp only [N_mat, sumBelow_eq_finset_sum, Int.cast_sum, Int.cast_mul]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => by ring
  ext i
  rw [p_minor_eq_P_coeff, map_sum]
  simp only [Matrix.sum_mulVec, Finset.sum_apply, map_mul, evN_C, evN_monom3,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hsum : ∑ k : Fin 35, (P_coeff_int ρ k : ℚ) * (N_monom (all35Exps k) *ᵥ e0_rat) i =
      (∑ k : Fin 35, (P_coeff_int ρ k : ℚ) * (vec35_int k i : ℚ)) / ((D_N : ℚ) * (D_N : ℚ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => by rw [hvec35 k i]; ring
  rw [hsum]
  have hcert := congrArg (Int.cast : ℤ → ℚ) (cert_M_N_minors_zero ρ i)
  rw [sumBelow_eq_finset_sum, Int.cast_sum] at hcert
  have hnum : (∑ k : Fin 35, (P_coeff_int ρ k : ℚ) * (vec35_int k i : ℚ)) = 0 := by
    simpa [Int.cast_mul] using hcert
  rw [hnum, zero_div]

/-- The descended `ℚ`-algebra homomorphism `evA : A_quot →ₐ[ℚ] M_16(ℚ)`. -/
noncomputable def evA : A_quot →ₐ[ℚ] Matrix (Fin 16) (Fin 16) ℚ :=
  Ideal.Quotient.liftₐ I_ideal evN (fun a ha => by
    refine Submodule.span_induction (p := fun x _ => evN x = 0) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨ρ, rfl⟩; exact evN_p_minor_eq_zero ρ
    · exact map_zero evN
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro r x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero])

lemma evA_mk (p : MvPolynomial (Fin 3) ℚ) : evA (Ideal.Quotient.mk I_ideal p) = evN p := rfl

lemma basisMk_linearIndependent : LinearIndependent ℚ basisMk := by
  rw [Fintype.linearIndependent_iff]
  intro c hc α
  have h1 : (evA (∑ i : Fin 16, c i • basisMk i) *ᵥ e0_rat) α = 0 := by
    rw [hc, map_zero, Matrix.zero_mulVec, Pi.zero_apply]
  rw [map_sum] at h1
  simp only [map_smul, basisMk, evA_mk, evN_monom3, Matrix.sum_mulVec, Finset.sum_apply,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, N_mat_cyclic, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
  exact h1

/-- Explicit 16-element `ℚ`-basis of `A_quot`. -/
noncomputable def A_basis : Module.Basis (Fin 16) ℚ A_quot :=
  Module.Basis.mk basisMk_linearIndependent (by rw [basisMk_span])

/-- Lemma 4.1(1a): `dim_ℚ A_quot = 16`. -/
theorem finrank_A_quot : Module.finrank ℚ A_quot = 16 := by
  rw [Module.finrank_eq_card_basis A_basis, Fintype.card_fin]

lemma evA_injective : Function.Injective evA := by
  intro x y hxy
  have hdiff : evA (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hrepr : x - y = ∑ i : Fin 16, A_basis.repr (x - y) i • basisMk i := by
    simpa [A_basis] using (A_basis.sum_repr (x - y)).symm
  have hzero : ∀ α : Fin 16, A_basis.repr (x - y) α = 0 := by
    intro α
    have h1 : (evA (x - y) *ᵥ e0_rat) α = 0 := by rw [hdiff, Matrix.zero_mulVec, Pi.zero_apply]
    rw [hrepr, map_sum] at h1
    simp only [map_smul, basisMk, evA_mk, evN_monom3, Matrix.sum_mulVec, Finset.sum_apply,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, N_mat_cyclic, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
    exact h1
  have hxy0 : x - y = 0 := by
    rw [hrepr]; exact Finset.sum_eq_zero fun i _ => by rw [hzero i, zero_smul]
  exact sub_eq_zero.mp hxy0

/-- Exact matrix Cayley-Hamilton identity `f_rat(N_1) = 0` verified in the kernel. -/
theorem f_rat_aeval_N1_zero : Polynomial.aeval (N_mat 0) f_rat = 0 := by
  -- Express `Polynomial.aeval (N_mat 0) f_rat` as `evN p_f` so `evN_eq_zero_of_mulVec_e0` applies!
  let p_f : MvPolynomial (Fin 3) ℚ :=
    ∑ k : Fin 17, MvPolynomial.C ((f_int k : ℚ) / (D_f : ℚ)) * MvPolynomial.X 0 ^ (k : ℕ)
  have heq : Polynomial.aeval (N_mat 0) f_rat = evN p_f := by
    simp only [f_rat, p_f, map_sum, Polynomial.aeval_monomial, map_mul, evN_C, map_pow, evN_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Algebra.algebraMap_eq_smul_one]
  rw [heq]
  apply evN_eq_zero_of_mulVec_e0
  have hpow : ∀ k : Fin 17, ∀ i : Fin 16,
      ((N_mat 0 ^ (k : ℕ)) *ᵥ e0_rat) i = (powN1_num k i : ℚ) / (powN1_den k : ℚ) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      intro i
      rw [Fin.val_zero, pow_zero, Matrix.one_mulVec, cert_powN1_init.1, cert_powN1_init.2 i]
      simp [e0_rat, Pi.single_apply]
    | succ k ih =>
      intro i
      rw [Fin.val_succ, pow_succ', ← Matrix.mulVec_mulVec]
      have hDk : (powN1_den k.castSucc : ℚ) ≠ 0 := by exact_mod_cast (cert_powN1_div k.castSucc).1
      have hDk1 : (powN1_den k.succ : ℚ) ≠ 0 := by exact_mod_cast (cert_powN1_div k.succ).1
      have hDN : (D_N : ℚ) ≠ 0 := by norm_num [D_N]
      have hstep := congrArg (Int.cast : ℤ → ℚ) (cert_powN1_step k i)
      rw [sumBelow_eq_finset_sum] at hstep
      simp only [Int.cast_mul, Int.cast_sum] at hstep
      have ih' : ∀ j : Fin 16, (N_mat 0 ^ (k : ℕ) *ᵥ e0_rat) j =
          (powN1_num k.castSucc j : ℚ) / (powN1_den k.castSucc : ℚ) := fun j => ih j
      change ∑ j : Fin 16, N_mat 0 i j * (N_mat 0 ^ (k : ℕ) *ᵥ e0_rat) j = _
      simp_rw [ih', N_mat]
      have hsum :
          ∑ j : Fin 16, (M_N_int 0 i j : ℚ) / (D_N : ℚ) *
              ((powN1_num k.castSucc j : ℚ) / (powN1_den k.castSucc : ℚ)) =
          (∑ j : Fin 16, (M_N1_int i j : ℚ) * (powN1_num k.castSucc j : ℚ)) /
              ((D_N : ℚ) * (powN1_den k.castSucc : ℚ)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (M_N1_int i j : ℚ) / (D_N : ℚ) *
            ((powN1_num k.castSucc j : ℚ) / (powN1_den k.castSucc : ℚ)) = _
        ring
      rw [hsum, div_eq_div_iff (mul_ne_zero hDN hDk) hDk1]
      linarith
  ext i
  simp only [p_f, map_sum, Matrix.sum_mulVec, Finset.sum_apply, map_mul, map_pow, evN_C, evN_X,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hpow,
    Pi.zero_apply]
  have hDf : (D_f : ℚ) ≠ 0 := by norm_num [D_f]
  have hlcm : (powN1_lcm : ℚ) ≠ 0 := by
    have hne : powN1_lcm ≠ 0 := by decide
    exact_mod_cast hne
  have hsum :
      ∑ k : Fin 17, (f_int k : ℚ) / (D_f : ℚ) * ((powN1_num k i : ℚ) / (powN1_den k : ℚ)) =
      (∑ k : Fin 17, (f_int k : ℚ) * ((powN1_lcm / powN1_den k : ℤ) : ℚ) * (powN1_num k i : ℚ)) /
        ((D_f : ℚ) * (powN1_lcm : ℚ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hDk : (powN1_den k : ℚ) ≠ 0 := by exact_mod_cast (cert_powN1_div k).1
    have hdiv : (powN1_den k : ℚ) * ((powN1_lcm / powN1_den k : ℤ) : ℚ) = (powN1_lcm : ℚ) := by
      exact_mod_cast (cert_powN1_div k).2
    have hqk : ((powN1_lcm / powN1_den k : ℤ) : ℚ) ≠ 0 :=
      right_ne_zero_of_mul (hdiv.symm ▸ hlcm)
    rw [← hdiv]
    field_simp [hDf, hDk, hqk]
  rw [hsum]
  have hcert := congrArg (Int.cast : ℤ → ℚ) (cert_powN1_charpoly i)
  rw [sumBelow_eq_finset_sum] at hcert
  have hnum : (∑ k : Fin 17, (f_int k : ℚ) * ((powN1_lcm / powN1_den k : ℤ) : ℚ) *
      (powN1_num k i : ℚ)) = 0 := by
    simpa [Int.cast_sum, Int.cast_mul] using hcert
  rw [hnum, zero_div]

lemma f_rat_aeval_t1_zero :
    Polynomial.aeval (Ideal.Quotient.mk I_ideal (MvPolynomial.X 0)) f_rat = 0 := by
  apply evA_injective
  rw [map_zero]
  have hcomp : evA (Polynomial.aeval (Ideal.Quotient.mk I_ideal (MvPolynomial.X 0)) f_rat) =
      Polynomial.aeval (evA (Ideal.Quotient.mk I_ideal (MvPolynomial.X 0))) f_rat :=
    (Polynomial.aeval_algHom_apply evA (Ideal.Quotient.mk I_ideal (MvPolynomial.X 0)) f_rat).symm
  rw [hcomp]
  have h0 : evA (Ideal.Quotient.mk I_ideal (MvPolynomial.X 0)) = N_mat 0 := by
    rw [evA_mk, evN_X]
  rw [h0]
  exact f_rat_aeval_N1_zero

/-- Lemma 4.1(1b): `A_quot ≃ₐ[ℚ] AdjoinRoot f_rat` (so `A_quot = ℚ[t_1]` is a degree-16 field). -/
noncomputable def adjoinRootEquivA : AdjoinRoot f_rat ≃ₐ[ℚ] A_quot := by
  have : Fact (Irreducible f_rat) := ⟨f_rat_irreducible⟩
  let φ : AdjoinRoot f_rat →ₐ[ℚ] A_quot :=
    AdjoinRoot.liftAlgHom f_rat (Algebra.ofId ℚ A_quot)
      (Ideal.Quotient.mk I_ideal (MvPolynomial.X 0))
      (by simpa [Polynomial.aeval_def] using f_rat_aeval_t1_zero)
  have hnt : Nontrivial A_quot := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have := congrArg (fun x => (evA x *ᵥ e0_rat) 0) h
    simp [e0_rat] at this
  have hinj : Function.Injective φ := φ.toRingHom.injective
  let pb := AdjoinRoot.powerBasis f_rat_monic_and_deg.1.ne_zero
  have hfin1 : Module.finrank ℚ (AdjoinRoot f_rat) = 16 := by
    rw [pb.finrank]; exact f_rat_monic_and_deg.2
  haveI : FiniteDimensional ℚ A_quot := Module.Finite.of_basis A_basis
  have hsurj : Function.Surjective φ := by
    have hrange : LinearMap.range φ.toLinearMap = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((LinearMap.finrank_range_of_inj hinj).trans (hfin1.trans finrank_A_quot.symm))
    exact LinearMap.range_eq_top.mp hrange
  exact AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩

lemma adjoinRootEquivA_root :
    adjoinRootEquivA (AdjoinRoot.root f_rat) = Ideal.Quotient.mk I_ideal (MvPolynomial.X 0) :=
  AdjoinRoot.liftAlgHom_root f_rat (Algebra.ofId ℚ A_quot)
    (Ideal.Quotient.mk I_ideal (MvPolynomial.X 0))
    (by simpa [Polynomial.aeval_def] using f_rat_aeval_t1_zero)

/-!
## Part 5: 16 Residual Singular Points, Disjointness from Line `ℓ`, and Simultaneous General Position
-/

/-- The 16 `ℚ`-algebra characters `χ_L j : A_quot →ₐ[ℚ] L_field` sending `t_1 ↦ lambda_L j`. -/
noncomputable def chi_L (j : Fin 16) : A_quot →ₐ[ℚ] L_field :=
  (AdjoinRoot.liftAlgHom f_rat (Algebra.ofId ℚ L_field) (lambda_L j)
    (by simpa [Polynomial.aeval_def] using lambda_L_isRoot j)).comp adjoinRootEquivA.symm.toAlgHom

lemma chi_L_t1 (j : Fin 16) :
    chi_L j (Ideal.Quotient.mk I_ideal (MvPolynomial.X 0)) = lambda_L j := by
  simp only [chi_L, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [← adjoinRootEquivA_root, adjoinRootEquivA.symm_apply_apply]
  exact AdjoinRoot.liftAlgHom_root f_rat (Algebra.ofId ℚ L_field) (lambda_L j)
    (by simpa [Polynomial.aeval_def] using lambda_L_isRoot j)

/-- Galois equivariance of the 16 characters `chi_L`: if `σ ∈ Gal(L_field/ℚ)` maps
`lambda_L j ↦ lambda_L (τ j)`, then `σ (chi_L j a) = chi_L (τ j) a` for EVERY `a ∈ A_quot`. -/
lemma gal_comp_chi_L {σ : L_field ≃ₐ[ℚ] L_field} {τ : Equiv.Perm (Fin 16)}
    (hσ : ∀ i : Fin 16, σ (lambda_L i) = lambda_L (τ i)) (j : Fin 16) (a : A_quot) :
    σ (chi_L j a) = chi_L (τ j) a := by
  have hhom : (σ.toAlgHom.comp (chi_L j)).comp adjoinRootEquivA.toAlgHom =
      (chi_L (τ j)).comp adjoinRootEquivA.toAlgHom := by
    apply AdjoinRoot.algHom_ext
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, adjoinRootEquivA_root, chi_L_t1]
    exact hσ j
  have h1 := AlgHom.congr_fun hhom (adjoinRootEquivA.symm a)
  simpa using h1

/-- Complex embedding `ι_C : L_field →ₐ[ℚ] ℂ` (via algebraic closure of `ℂ`). -/
noncomputable def iota_C : L_field →ₐ[ℚ] ℂ :=
  IsAlgClosed.lift

/-- The 16 residual singular points `x_L j ∈ L_field^4` in affine chart `x_0 = 1`. -/
noncomputable def x_L (j : Fin 16) : Fin 4 → L_field :=
  ![1,
    chi_L j (Ideal.Quotient.mk I_ideal (MvPolynomial.X 0)),
    chi_L j (Ideal.Quotient.mk I_ideal (MvPolynomial.X 1)),
    chi_L j (Ideal.Quotient.mk I_ideal (MvPolynomial.X 2))]

/-- Complex images `x_pt j ∈ ℂ^4` of the 16 residual singular points. -/
noncomputable def x_pt (j : Fin 16) : Fin 4 → ℂ :=
  fun k => iota_C (x_L j k)

/-- Veronese vector over `L_field` (identical coordinates `x_i x_j` for `(i, j) ∈ symPairs`). -/
noncomputable def veronese_L (x : Fin 4 → L_field) : Fin 10 → L_field :=
  fun idx => x (symPairs idx).1 * x (symPairs idx).2

lemma veronese_x_pt (j : Fin 16) (idx : Fin 10) :
    veronese (x_pt j) idx = iota_C (veronese_L (x_L j) idx) := by
  simp [veronese, veronese_L, x_pt, map_mul]

/-- Exact injection mapping `symPairs : Fin 10` to its monomial index in `basisExps : Fin 16`. -/
def veroneseToBasis : Fin 10 → Fin 16 :=
  ![0, 3, 2, 1, 9, 8, 7, 6, 5, 4]

lemma veroneseToBasis_injective : Function.Injective veroneseToBasis := by
  decide

lemma veronese_L_eq_chi_L (j : Fin 16) (idx : Fin 10) :
    veronese_L (x_L j) idx = chi_L j (basisMk (veroneseToBasis idx)) := by
  fin_cases idx <;>
    (simp [veronese_L, x_L, symPairs, veroneseToBasis, basisMk, basisExps, monom3, pow_two]; try ring)

lemma chi_L_eval_mv (j : Fin 16) (p : MvPolynomial (Fin 3) ℚ) :
    chi_L j (Ideal.Quotient.mk I_ideal p) =
      MvPolynomial.aeval (fun k : Fin 3 => x_L j k.succ) p := by
  have hhom : (chi_L j).comp (Ideal.Quotient.mkₐ ℚ I_ideal) =
      MvPolynomial.aeval (fun k : Fin 3 => x_L j k.succ) := by
    apply MvPolynomial.algHom_ext
    intro k
    fin_cases k <;> simp [x_L]
  exact AlgHom.congr_fun hhom p

/-- Disjointness from the line `ℓ = {x_2 = x_3 = 0}`: exact Bézout identity
`2 p_0 - p_1 + p_3 ≡ 2 (mod (t_2, t_3))`. -/
theorem x_pt_disjoint_line (j : Fin 16) : x_pt j 2 ≠ 0 ∨ x_pt j 3 ≠ 0 := by
  by_contra h
  push Not at h
  have h2 : x_L j 2 = 0 := iota_C.toRingHom.injective (by simpa [x_pt] using h.1)
  have h3 : x_L j 3 = 0 := iota_C.toRingHom.injective (by simpa [x_pt] using h.2)
  have hev : ∀ ρ : Fin 10, MvPolynomial.aeval (fun k : Fin 3 => x_L j k.succ) (p_minor ρ) = 0 := by
    intro ρ
    rw [← chi_L_eval_mv, p_minor_mk_eq_zero, map_zero]
  set t : L_field := x_L j 1
  have hm_eval : ∀ r : Fin 5, ∀ c : Fin 3,
      MvPolynomial.aeval (fun k : Fin 3 => x_L j k.succ) (Mtilde r c) =
      ![![1 - t, 0, 0],
        ![0, 1, 0],
        ![0, 0, 1 + t],
        ![t, t, t],
        ![0, 0, 0]] r c := by
    intro r c
    fin_cases r <;> fin_cases c <;>
      simp [Mtilde, t, h2, h3]
  have hp0 : (1 - t) * (1 + t) = 0 := by
    have h0 := hev 0
    simp only [p_minor, Matrix.det_fin_three, Matrix.submatrix_apply, id_eq, minorRows,
      map_sub, map_add, map_mul, hm_eval] at h0
    simp at h0
    exact mul_eq_zero.mpr h0
  have hp1 : t * (1 - t) = 0 := by
    have h1 := hev 1
    simp only [p_minor, Matrix.det_fin_three, Matrix.submatrix_apply, id_eq, minorRows,
      map_sub, map_add, map_mul, hm_eval] at h1
    simp at h1
    exact mul_eq_zero.mpr h1.symm
  have hp3 : t * (1 + t) = 0 := by
    have h3' := hev 3
    simp only [p_minor, Matrix.det_fin_three, Matrix.submatrix_apply, id_eq, minorRows,
      map_sub, map_add, map_mul, hm_eval] at h3'
    simp at h3'
    exact mul_eq_zero.mpr h3'.symm
  have h2_eq_0 : (2 : L_field) = 0 := by
    linear_combination 2 * hp0 - hp1 + hp3
  exact (by norm_num : (2 : L_field) ≠ 0) h2_eq_0

/-- Over a field, a square matrix has `det = 0` iff it has a nonzero kernel vector. -/
private lemma det_eq_zero_iff_exists_mulVec_zero {K : Type*} [Field K] {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n K) :
    M.det = 0 ↔ ∃ v : n → K, v ≠ 0 ∧ M *ᵥ v = 0 := by
  constructor
  · intro hdet0
    have hnot_inj : ¬ Function.Injective M.mulVec := by
      rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      exact not_not.mpr hdet0
    by_contra hno
    push Not at hno
    apply hnot_inj
    intro x y hxy
    have h0 : M *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    by_contra hne
    exact hno (x - y) (sub_ne_zero.mpr hne) h0
  · rintro ⟨v, hv_ne, hv0⟩
    by_contra hdet_ne
    have hinj : Function.Injective M.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet_ne))
    exact hv_ne (hinj (by rw [hv0, Matrix.mulVec_zero]))

/-- Every `5 × 3` matrix over a field whose ten `3 × 3` minors all vanish has a nonzero kernel vector. -/
private lemma exists_ker_of_all_minors_zero {K : Type*} [Field K] (A : Matrix (Fin 5) (Fin 3) K)
    (hmin : ∀ ρ : Fin 10, (A.submatrix (minorRows ρ) id).det = 0) :
    ∃ u : Fin 3 → K, u ≠ 0 ∧ A *ᵥ u = 0 := by
  by_contra hno
  push Not at hno
  have hspan : Submodule.span K (Set.range (fun i : Fin 5 => A i)) = ⊤ := by
    by_contra hne
    set W := Submodule.span K (Set.range (fun i : Fin 5 => A i))
    obtain ⟨φ, hφ_ne, hφ_le⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.mpr hne)
    have hφ_W : ∀ w ∈ W, φ w = 0 := fun w hw => LinearMap.mem_ker.mp (hφ_le hw)
    let u : Fin 3 → K := fun j => φ (Pi.single j 1)
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hφ_ne
      ext j
      exact congrFun hu0 j
    have hAu : A *ᵥ u = 0 := by
      ext i
      have hAi : A i = ∑ j : Fin 3, A i j • Pi.single j 1 := by
        ext k; simp [Pi.single_apply]
      have h0 := hφ_W (A i) (Submodule.subset_span ⟨i, rfl⟩)
      rw [hAi, map_sum] at h0
      simpa [Matrix.mulVec, dotProduct, u] using h0
    exact hno u hu_ne hAu
  -- Extract 3 linearly independent rows of `A` from the spanning set `Set.range A`
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent K (Set.range (fun i : Fin 5 => A i))
  rw [hspan] at hs_span
  let : Fintype s := ((Set.finite_range (fun i : Fin 5 => A i)).subset hs_sub).fintype
  have hfin : Fintype.card s = 3 := by
    let b : Module.Basis s K (Fin 3 → K) :=
      Module.Basis.mk hs_li (by rw [Subtype.range_coe, hs_span])
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e3 : Fin 3 ≃ s := (Fintype.equivFinOfCardEq hfin).symm
  -- Map each basis row back to an index in `Fin 5`
  have hpick : ∀ k : Fin 3, ∃ i : Fin 5, A i = (e3 k).1 := fun k => hs_sub (e3 k).2
  choose idx hidx using hpick
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    apply e3.injective
    apply Subtype.ext
    rw [← hidx a, ← hidx b, hab]
  -- Sort the 3 distinct indices `{idx 0, idx 1, idx 2} ⊆ Fin 5` into an order-embedding `f : Fin 3 ↪o Fin 5`
  let S3 : Finset (Fin 5) := Finset.univ.image idx
  have hS3_card : S3.card = 3 := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_fin]
  let f : Fin 3 ↪o Fin 5 := S3.orderEmbOfFin hS3_card
  -- `f` is strictly monotone, so `f` equals `minorRows ρ` for some `ρ : Fin 10`
  have hf_match : ∃ ρ : Fin 10, ∀ k : Fin 3, f k = minorRows ρ k := by
    have hmon : f 0 < f 1 ∧ f 1 < f 2 := ⟨f.strictMono (by decide), f.strictMono (by decide)⟩
    have hcheck : ∀ a b c : Fin 5, a < b → b < c →
        ∃ ρ : Fin 10, a = minorRows ρ 0 ∧ b = minorRows ρ 1 ∧ c = minorRows ρ 2 := by
      decide
    obtain ⟨ρ, h0, h1, h2⟩ := hcheck (f 0) (f 1) (f 2) hmon.1 hmon.2
    exact ⟨ρ, fun k => by fin_cases k <;> assumption⟩
  obtain ⟨ρ, hρ⟩ := hf_match
  -- The rows of `A.submatrix (minorRows ρ) id` are a permutation of `e3`, hence linearly independent!
  have hsub_li : LinearIndependent K (fun k : Fin 3 => A (minorRows ρ k)) := by
    -- Show `Set.range (fun k => A (minorRows ρ k)) = s` via a bijection `π : Fin 3 ≃ Fin 3`
    have hmem : ∀ k : Fin 3, ∃ j : Fin 3, idx j = minorRows ρ k := by
      intro k
      have : minorRows ρ k ∈ S3 := by rw [← hρ k]; exact Finset.orderEmbOfFin_mem S3 hS3_card k
      exact Finset.mem_image.mp this |>.imp fun j hj => hj.2
    choose π hπ using hmem
    have hπ_inj : Function.Injective π := by
      intro a b hab
      have h1 : f a = f b := by rw [hρ a, hρ b, ← hπ a, ← hπ b, hab]
      exact f.injective h1
    have hcomp : (fun k : Fin 3 => A (minorRows ρ k)) = (fun j : Fin 3 => (e3 j).1) ∘ π := by
      ext k j; simp [← hπ k, hidx (π k)]
    rw [hcomp]
    exact (hs_li.comp (fun j => e3 j) e3.injective).comp π hπ_inj
  have hdet_ne : (A.submatrix (minorRows ρ) id).det ≠ 0 := by
    intro hdet0
    obtain ⟨w, hw_ne, hw0⟩ := (det_eq_zero_iff_exists_mulVec_zero (A.submatrix (minorRows ρ) id)ᵀ).mp (by
      rw [Matrix.det_transpose]; exact hdet0)
    have hlin : ∑ k : Fin 3, w k • A (minorRows ρ k) = 0 := by
      ext j
      have hj := congrFun hw0 j
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
        Finset.sum_apply, mul_comm] using hj
    have hw_zero := Fintype.linearIndependent_iff.mp hsub_li w hlin
    exact hw_ne (funext hw_zero)
  exact hdet_ne (hmin ρ)

/-- Lemma 4.1(4): Every point `x_pt j` is a singular point of the pencil `M(x)`. -/
theorem x_pt_singular (j : Fin 16) :
    ∃ w : Fin 4 → ℂ, w ≠ 0 ∧ pencilC M_real (x_pt j) *ᵥ w = 0 := by
  let A : Matrix (Fin 5) (Fin 3) ℂ :=
    Mtilde.map (MvPolynomial.aeval (fun k : Fin 3 => x_pt j k.succ))
  have hmin : ∀ ρ : Fin 10, (A.submatrix (minorRows ρ) id).det = 0 := by
    intro ρ
    have hdet_map : (A.submatrix (minorRows ρ) id).det =
        MvPolynomial.aeval (fun k : Fin 3 => x_pt j k.succ) (p_minor ρ) := by
      let f_ev : MvPolynomial (Fin 3) ℚ →+* ℂ :=
        (MvPolynomial.aeval (R := ℚ) (fun k : Fin 3 => x_pt j k.succ)).toRingHom
      change (f_ev.mapMatrix (Mtilde.submatrix (minorRows ρ) id)).det = f_ev (p_minor ρ)
      exact (RingHom.map_det f_ev (Mtilde.submatrix (minorRows ρ) id)).symm
    rw [hdet_map]
    have hcomp : MvPolynomial.aeval (fun k : Fin 3 => x_pt j k.succ) (p_minor ρ) =
        iota_C (MvPolynomial.aeval (fun k : Fin 3 => x_L j k.succ) (p_minor ρ)) := by
      have hhom : iota_C.comp (MvPolynomial.aeval (fun k : Fin 3 => x_L j k.succ)) =
          MvPolynomial.aeval (fun k : Fin 3 => x_pt j k.succ) := by
        apply MvPolynomial.algHom_ext; intro k; simp [x_pt]
      exact (AlgHom.congr_fun hhom (p_minor ρ)).symm
    rw [hcomp, ← chi_L_eval_mv, p_minor_mk_eq_zero, map_zero, map_zero]
  obtain ⟨u, hu_ne, hAu⟩ := exists_ker_of_all_minors_zero A hmin
  set M := pencilC M_real (x_pt j)
  have hx0 : x_pt j 0 = 1 := by simp [x_pt, x_L]
  have hM_top : ∀ r : Fin 4, ∀ c : Fin 3,
      M ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ = A ⟨r.val, by omega⟩ c := by
    intro r c
    fin_cases r <;> fin_cases c <;>
      (simp [M, A, pencilC, M_real, M_int, Mtilde, Fin.sum_univ_four, hx0]; try ring)
  have hM_col3 : M 0 3 = 0 ∧ M 1 3 = 0 ∧ M 2 3 = 0 ∧ M 3 3 = 0 ∧
      M 4 3 = x_pt j 2 ∧ M 5 3 = x_pt j 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [M, pencilC, M_real, M_int, Fin.sum_univ_four, hx0]
  have hM_row4 : ∀ c : Fin 3,
      A 4 c = - x_pt j 3 * M 4 ⟨c.val, by omega⟩ + x_pt j 2 * M 5 ⟨c.val, by omega⟩ := by
    intro c
    fin_cases c <;>
      (simp [M, A, pencilC, M_real, M_int, Mtilde, Fin.sum_univ_four, hx0]; try ring)
  set r4 : ℂ := M 4 0 * u 0 + M 4 1 * u 1 + M 4 2 * u 2
  set r5 : ℂ := M 5 0 * u 0 + M 5 1 * u 1 + M 5 2 * u 2
  have hrel45 : - x_pt j 3 * r4 + x_pt j 2 * r5 = 0 := by
    have h4 := congrFun hAu 4
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply, hM_row4] at h4
    change (- x_pt j 3 * M 4 0 + x_pt j 2 * M 5 0) * u 0 +
      (- x_pt j 3 * M 4 1 + x_pt j 2 * M 5 1) * u 1 +
      (- x_pt j 3 * M 4 2 + x_pt j 2 * M 5 2) * u 2 = 0 at h4
    linear_combination h4
  have build_w : ∀ w3 : ℂ, r4 + x_pt j 2 * w3 = 0 → r5 + x_pt j 3 * w3 = 0 →
      ∃ w : Fin 4 → ℂ, w ≠ 0 ∧ M *ᵥ w = 0 := by
    intro w3 hw4 hw5
    refine ⟨![u 0, u 1, u 2, w3], ?_, ?_⟩
    · intro hw0
      apply hu_ne
      ext c
      have := congrFun hw0 c.castSucc
      fin_cases c <;> simpa using this
    · ext r
      fin_cases r
      · have h0 := congrFun hAu 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
          Pi.zero_apply] at h0 ⊢
        change M 0 0 * u 0 + M 0 1 * u 1 + M 0 2 * u 2 + M 0 3 * w3 = 0
        rw [hM_col3.1, show M 0 0 = A 0 0 from hM_top 0 0, show M 0 1 = A 0 1 from hM_top 0 1,
          show M 0 2 = A 0 2 from hM_top 0 2]
        linear_combination h0
      · have h1 := congrFun hAu 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
          Pi.zero_apply] at h1 ⊢
        change M 1 0 * u 0 + M 1 1 * u 1 + M 1 2 * u 2 + M 1 3 * w3 = 0
        rw [hM_col3.2.1, show M 1 0 = A 1 0 from hM_top 1 0, show M 1 1 = A 1 1 from hM_top 1 1,
          show M 1 2 = A 1 2 from hM_top 1 2]
        linear_combination h1
      · have h2 := congrFun hAu 2
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
          Pi.zero_apply] at h2 ⊢
        change M 2 0 * u 0 + M 2 1 * u 1 + M 2 2 * u 2 + M 2 3 * w3 = 0
        rw [hM_col3.2.2.1, show M 2 0 = A 2 0 from hM_top 2 0, show M 2 1 = A 2 1 from hM_top 2 1,
          show M 2 2 = A 2 2 from hM_top 2 2]
        linear_combination h2
      · have h3 := congrFun hAu 3
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
          Pi.zero_apply] at h3 ⊢
        change M 3 0 * u 0 + M 3 1 * u 1 + M 3 2 * u 2 + M 3 3 * w3 = 0
        rw [hM_col3.2.2.2.1, show M 3 0 = A 3 0 from hM_top 3 0, show M 3 1 = A 3 1 from hM_top 3 1,
          show M 3 2 = A 3 2 from hM_top 3 2]
        linear_combination h3
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply]
        change M 4 0 * u 0 + M 4 1 * u 1 + M 4 2 * u 2 + M 4 3 * w3 = 0
        rw [hM_col3.2.2.2.2.1]
        exact hw4
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply]
        change M 5 0 * u 0 + M 5 1 * u 1 + M 5 2 * u 2 + M 5 3 * w3 = 0
        rw [hM_col3.2.2.2.2.2]
        exact hw5
  rcases x_pt_disjoint_line j with h2 | h3
  · refine build_w (- r4 / x_pt j 2) ?_ ?_
    · field_simp [h2]; ring
    · field_simp [h2]; linear_combination hrel45
  · refine build_w (- r5 / x_pt j 3) ?_ ?_
    · field_simp [h3]; linear_combination -hrel45
    · field_simp [h3]; ring

/-- All 16 Veronese tensor squares `x̃_j ⊗ x̃_j` lie in `ker(Z)`. -/
theorem x_pt_in_kerZ (j : Fin 16) :
    Z_matC *ᵥ (fun a : Fin 10 × Fin 10 => veronese (x_pt j) a.1 * veronese (x_pt j) a.2) = 0 :=
  kerZ_contains_singular (x_pt j) (x_pt_singular j)

/-- Helper: extend any injection `rows : Fin m → Fin 16` from `rows₀ : Fin m → Fin 16`
to a full permutation `τ : Equiv.Perm (Fin 16)` satisfying `τ (rows₀ k) = rows k`. -/
private lemma exists_perm_map_injective {m : ℕ} {rows₀ rows : Fin m → Fin 16}
    (h0 : Function.Injective rows₀) (h1 : Function.Injective rows) :
    ∃ τ : Equiv.Perm (Fin 16), ∀ k : Fin m, τ (rows₀ k) = rows k := by
  classical
  let S0 : Finset (Fin 16) := Finset.univ.image rows₀
  let S1 : Finset (Fin 16) := Finset.univ.image rows
  have hc0 : S0.card = m := by rw [Finset.card_image_of_injective _ h0, Finset.card_fin]
  have hc1 : S1.card = m := by rw [Finset.card_image_of_injective _ h1, Finset.card_fin]
  have hcomp_card : Fintype.card {x : Fin 16 // x ∉ S0} = Fintype.card {x : Fin 16 // x ∉ S1} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_coe, hc0, hc1]
  let eComp : {x : Fin 16 // x ∉ S0} ≃ {x : Fin 16 // x ∉ S1} :=
    Fintype.equivOfCardEq hcomp_card
  let e0 : Fin m ≃ S0 := Equiv.ofBijective (fun k => ⟨rows₀ k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
    ⟨fun a b h => h0 (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨k, rfl⟩⟩
  let e1 : Fin m ≃ S1 := Equiv.ofBijective (fun k => ⟨rows k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
    ⟨fun a b h => h1 (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨k, rfl⟩⟩
  let eS : {x : Fin 16 // x ∈ S0} ≃ {x : Fin 16 // x ∈ S1} := e0.symm.trans e1
  let τ : Equiv.Perm (Fin 16) :=
    (Equiv.sumCompl (· ∈ S0)).symm.trans ((Equiv.sumCongr eS eComp).trans (Equiv.sumCompl (· ∈ S1)))
  refine ⟨τ, fun k => ?_⟩
  have hk : rows₀ k ∈ S0 := Finset.mem_image_of_mem _ (Finset.mem_univ k)
  change (Equiv.sumCompl (· ∈ S1))
    ((Equiv.sumCongr eS eComp) ((Equiv.sumCompl (· ∈ S0)).symm (rows₀ k))) = rows k
  have hsym : (Equiv.sumCompl (· ∈ S0)).symm (rows₀ k) = Sum.inl ⟨rows₀ k, hk⟩ := by
    apply (Equiv.sumCompl (· ∈ S0)).injective; simp
  rw [hsym]
  simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
  change (e1 (e0.symm ⟨rows₀ k, hk⟩)).1 = rows k
  have he0 : e0.symm ⟨rows₀ k, hk⟩ = k := by
    apply e0.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [he0]
  rfl

/-- Helper: if a `16 × m` matrix `E` over a field `K` has linearly independent columns,
there exists an injective row selection `rows₀ : Fin m → Fin 16` with `(E.submatrix rows₀ id).det ≠ 0`. -/
private lemma exists_nonzero_minor_of_col_li {K : Type*} [Field K] {m : ℕ}
    (E : Matrix (Fin 16) (Fin m) K)
    (hli : ∀ c : Fin m → K, E *ᵥ c = 0 → c = 0) :
    ∃ rows₀ : Fin m → Fin 16, Function.Injective rows₀ ∧ (E.submatrix rows₀ id).det ≠ 0 := by
  classical
  have hspan : Submodule.span K (Set.range (fun j : Fin 16 => E j)) = ⊤ := by
    by_contra hne
    set W := Submodule.span K (Set.range (fun j : Fin 16 => E j))
    obtain ⟨φ, hφ_ne, hφ_le⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.mpr hne)
    have hφ_W : ∀ w ∈ W, φ w = 0 := fun w hw => LinearMap.mem_ker.mp (hφ_le hw)
    let c : Fin m → K := fun α => φ (Pi.single α 1)
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hφ_ne
      ext α
      exact congrFun hc0 α
    have hEc : E *ᵥ c = 0 := by
      ext j
      have hEj : E j = ∑ α : Fin m, E j α • Pi.single α 1 := by ext k; simp [Pi.single_apply]
      have h0 := hφ_W (E j) (Submodule.subset_span ⟨j, rfl⟩)
      rw [hEj, map_sum] at h0
      simpa [Matrix.mulVec, dotProduct, c] using h0
    exact hc_ne (hli c hEc)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent K (Set.range (fun j : Fin 16 => E j))
  rw [hspan] at hs_span
  let : Fintype s := ((Set.finite_range (fun j : Fin 16 => E j)).subset hs_sub).fintype
  have hfin : Fintype.card s = m := by
    let b : Module.Basis s K (Fin m → K) :=
      Module.Basis.mk hs_li (by rw [Subtype.range_coe, hs_span])
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let em : Fin m ≃ s := (Fintype.equivFinOfCardEq hfin).symm
  have hpick : ∀ k : Fin m, ∃ j : Fin 16, E j = (em k).1 := fun k => hs_sub (em k).2
  choose rows₀ hrows₀ using hpick
  have hinj : Function.Injective rows₀ := by
    intro a b hab; apply em.injective; apply Subtype.ext; rw [← hrows₀ a, ← hrows₀ b, hab]
  refine ⟨rows₀, hinj, ?_⟩
  intro hdet0
  obtain ⟨w, hw_ne, hw0⟩ := (det_eq_zero_iff_exists_mulVec_zero (E.submatrix rows₀ id)ᵀ).mp (by
    rw [Matrix.det_transpose]; exact hdet0)
  have hlin : ∑ k : Fin m, w k • (em k).1 = 0 := by
    ext α
    have hα := congrFun hw0 α
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
      Finset.sum_apply, mul_comm, hrows₀] using hα
  have hli_em : LinearIndependent K (fun k : Fin m => (em k).1) :=
    hs_li.comp (fun k => em k) em.injective
  exact hw_ne (funext (Fintype.linearIndependent_iff.mp hli_em w hlin))

/-- The full `16 × 16` evaluation matrix `E_16 j β = chi_L j (basisMk β)` over `L_field`
has linearly independent columns (in fact is invertible). -/
private lemma E16_col_li :
    ∀ c : Fin 16 → L_field,
      (fun j : Fin 16 => ∑ β : Fin 16, chi_L j (basisMk β) * c β) = 0 → c = 0 := by
  classical
  intro c hc
  -- Express each `basisMk β` in the `powerBasis` of `AdjoinRoot f_rat`
  let pb := AdjoinRoot.powerBasis f_rat_monic_and_deg.1.ne_zero
  have hdim : pb.dim = 16 := f_rat_monic_and_deg.2
  let eDim : Fin 16 ≃ Fin pb.dim := finCongr hdim.symm
  -- Rational change-of-basis matrix `Q : M_16(ℚ)` from `pb.basis` to `adjoinRootEquivA.symm ∘ basisMk`
  let B_AR : Module.Basis (Fin 16) ℚ (AdjoinRoot f_rat) :=
    A_basis.map adjoinRootEquivA.symm.toLinearEquiv
  let B_pow : Module.Basis (Fin 16) ℚ (AdjoinRoot f_rat) :=
    pb.basis.reindex eDim.symm
  let Q : Matrix (Fin 16) (Fin 16) ℚ := B_pow.toMatrix B_AR
  let Qinv : Matrix (Fin 16) (Fin 16) ℚ := B_AR.toMatrix B_pow
  have hQinv : Qinv * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip B_AR B_pow
  -- Define the degree-< 16 polynomial `P(X) = ∑ k : Fin 16, (∑ β, Q k β * c β) X^k ∈ L_field[X]`
  let d_vec : Fin 16 → L_field := fun k => ∑ β : Fin 16, (Q k β : L_field) * c β
  let P : Polynomial L_field := ∑ k : Fin 16, Polynomial.monomial (k : ℕ) (d_vec k)
  -- For every `j : Fin 16`, `P.eval (lambda_L j) = 0`!
  have hP_eval : ∀ j : Fin 16, P.eval (lambda_L j) = 0 := by
    intro j
    have hbasis_eval : ∀ β : Fin 16,
        chi_L j (basisMk β) = ∑ k : Fin 16, (Q k β : L_field) * lambda_L j ^ (k : ℕ) := by
      intro β
      have hrepr : adjoinRootEquivA.symm (basisMk β) =
          ∑ k : Fin 16, Q k β • B_pow k := by
        have h1 := (B_pow.sum_repr (B_AR β)).symm
        have hL : B_AR β = adjoinRootEquivA.symm (basisMk β) := by simp [B_AR, A_basis]
        rw [hL] at h1
        rw [h1]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Q, Module.Basis.toMatrix_apply, hL]
      have hchi := congrArg (AdjoinRoot.liftAlgHom f_rat (Algebra.ofId ℚ L_field) (lambda_L j)
        (by simpa [Polynomial.aeval_def] using lambda_L_isRoot j)) hrepr
      change chi_L j (basisMk β) = _
      simp only [chi_L, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      rw [hchi, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Algebra.smul_def]
      congr 1
      have hBk : B_pow k = AdjoinRoot.root f_rat ^ (k : ℕ) := by
        simp [B_pow, eDim, pb, AdjoinRoot.powerBasis_gen]
      rw [hBk, map_pow, AdjoinRoot.liftAlgHom_root]
    have hPe : P.eval (lambda_L j) = ∑ k : Fin 16, d_vec k * lambda_L j ^ (k : ℕ) := by
      simp [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    rw [hPe]
    calc
      ∑ k : Fin 16, (∑ β : Fin 16, (Q k β : L_field) * c β) * lambda_L j ^ (k : ℕ)
        = ∑ β : Fin 16, (∑ k : Fin 16, (Q k β : L_field) * lambda_L j ^ (k : ℕ)) * c β := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ β : Fin 16, chi_L j (basisMk β) * c β := by
            refine Finset.sum_congr rfl fun β _ => by rw [hbasis_eval β]
      _ = 0 := congrFun hc j
  -- Since `P` has degree < 16 and vanishes on 16 distinct elements `lambda_L j`, `P = 0`!
  have hP0 : P = 0 := by
    by_contra hne
    have hdeg_lt : P.natDegree < 16 := by
      have hle : P.natDegree ≤ 15 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun k _ => ?_
        have : (k : ℕ) ≠ n := by omega
        simp [this]
      omega
    have hsub : (Finset.univ.image lambda_L).val ⊆ P.roots := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
      exact (Polynomial.mem_roots hne).mpr (hP_eval j)
    have hcard : 16 ≤ P.roots.card := by
      have h1 : (Finset.univ.image lambda_L).card = 16 := by
        rw [Finset.card_image_of_injective _ lambda_L_injective, Finset.card_fin]
      rw [← h1]
      exact Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
    have hbound := Polynomial.card_roots' P
    omega
  -- Therefore `d_vec = 0`, i.e., `Q_L *ᵥ c = 0`, so multiplying by `Qinv_L` gives `c = 0`!
  have hd0 : ∀ k : Fin 16, d_vec k = 0 := by
    intro k
    have hck := congrArg (fun p : Polynomial L_field => p.coeff k.val) hP0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hck
    rw [Finset.sum_eq_single k] at hck
    · simpa using hck
    · intro j _ hj; simp [Fin.val_ne_of_ne hj]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hQL : (Qinv.map (algebraMap ℚ L_field)) * (Q.map (algebraMap ℚ L_field)) = 1 := by
    rw [← Matrix.map_mul, hQinv]
    ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  have hQc : (Q.map (algebraMap ℚ L_field)) *ᵥ c = 0 := by
    ext k; simpa [Matrix.mulVec, dotProduct, d_vec] using hd0 k
  have hc0 := congrArg (fun v => (Qinv.map (algebraMap ℚ L_field)) *ᵥ v) hQc
  rw [Matrix.mulVec_mulVec, hQL, Matrix.one_mulVec, Matrix.mulVec_zero] at hc0
  exact hc0

/-- The 7 coordinate indices of `C_in^⊥ = Fin 10 \ {0, 1, 4}`. -/
def C_in_compl_idx : Fin 7 → Fin 10 :=
  ![2, 3, 5, 6, 7, 8, 9]

lemma C_in_compl_idx_injective : Function.Injective C_in_compl_idx := by
  decide

lemma C_in_compl_idx_not_mem (k : Fin 7) : C_in_compl_idx k ∉ C_in_idx := by
  revert k; decide

/-- Lemma 4.2(1): Simultaneous quadratic general position in `ℂ^{10}`.
Every nonzero `α ∈ ℂ^{10}` satisfies `α* x̃_j = 0` for at most 9 of the 16 points `x_pt j`. -/
theorem simultaneous_general_position_10 (α : Fin 10 → ℂ) (hα : α ≠ 0) :
    (Finset.univ.filter (fun j : Fin 16 => star α ⬝ᵥ veronese (x_pt j) = 0)).card ≤ 9 := by
  classical
  let E10 : Matrix (Fin 16) (Fin 10) L_field := fun j i => veronese_L (x_L j) i
  have hli10 : ∀ c : Fin 10 → L_field, E10 *ᵥ c = 0 → c = 0 := by
    intro c hc
    let c16 : Fin 16 → L_field := fun β =>
      ∑ i : Fin 10, if veroneseToBasis i = β then c i else 0
    have hc16 : (fun j : Fin 16 => ∑ β : Fin 16, chi_L j (basisMk β) * c16 β) = 0 := by
      ext j
      have h0 := congrFun hc j
      simp only [c16, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      have hsum : ∑ i : Fin 10, ∑ β : Fin 16,
            (if veroneseToBasis i = β then chi_L j (basisMk β) * c i else 0) =
          ∑ i : Fin 10, chi_L j (basisMk (veroneseToBasis i)) * c i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [hsum]
      simpa [E10, Matrix.mulVec, dotProduct, veronese_L_eq_chi_L] using h0
    have hc16_0 := E16_col_li c16 hc16
    ext i
    have hi := congrFun hc16_0 (veroneseToBasis i)
    simp only [c16, Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro k _ hki
      rw [if_neg (fun h => hki (veroneseToBasis_injective h))]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  obtain ⟨rows₀, hrows₀_inj, hdet0⟩ := exists_nonzero_minor_of_col_li E10 hli10
  -- Every 10×10 minor of `E10` over `L_field` is nonzero by `Gal(f/ℚ) = S_16`!
  have hall_det : ∀ rows : Fin 10 → Fin 16, Function.Injective rows →
      (E10.submatrix rows id).det ≠ 0 := by
    intro rows hrows_inj
    obtain ⟨τ, hτ⟩ := exists_perm_map_injective hrows₀_inj hrows_inj
    obtain ⟨σ, hσ⟩ := gal_f_surjective_S16 τ
    have hmap : σ.toRingHom.mapMatrix (E10.submatrix rows₀ id) = E10.submatrix rows id := by
      ext k i
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
      dsimp only [E10]
      rw [veronese_L_eq_chi_L, veronese_L_eq_chi_L]
      have hgal := gal_comp_chi_L hσ (rows₀ k) (basisMk (veroneseToBasis i))
      rw [hτ k] at hgal
      exact hgal
    rw [← hmap, ← RingHom.map_det]
    exact map_ne_zero_iff σ.toRingHom σ.injective |>.mpr hdet0
  -- Contradict `card ≥ 10`
  by_contra hgt
  set S := Finset.univ.filter (fun j : Fin 16 => star α ⬝ᵥ veronese (x_pt j) = 0)
  have hge10 : 10 ≤ S.card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge10
  let rows : Fin 10 → Fin 16 := fun k => (T.orderEmbOfFin hTcard k)
  have hrows_inj : Function.Injective rows := (T.orderEmbOfFin hTcard).injective
  have hdetC : (iota_C.toRingHom.mapMatrix (E10.submatrix rows id)).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact map_ne_zero_iff iota_C.toRingHom iota_C.toRingHom.injective |>.mpr (hall_det rows hrows_inj)
  have hmul0 : (iota_C.toRingHom.mapMatrix (E10.submatrix rows id)) *ᵥ (star α) = 0 := by
    ext k
    have hkT : rows k ∈ T := Finset.orderEmbOfFin_mem T hTcard k
    have hkS : rows k ∈ S := hTsub hkT
    have hdot := (Finset.mem_filter.mp hkS).2
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.submatrix_apply, id_eq, Pi.zero_apply]
    have hcomm : ∑ i : Fin 10, iota_C.toRingHom (E10 (rows k) i) * star α i =
        star α ⬝ᵥ veronese (x_pt (rows k)) := by
      simp only [dotProduct, E10, veronese_x_pt]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm, hdot]
  have hstar_ne : star α ≠ 0 := fun h => hα (by simpa using congrArg star h)
  exact hdetC ((det_eq_zero_iff_exists_mulVec_zero _).mpr ⟨star α, hstar_ne, hmul0⟩)

/-- Lemma 4.2(2): Simultaneous quadratic general position in `C_in^⊥ ≅ ℂ^7`.
Every nonzero `β ∈ C_in^⊥` satisfies `β* x̃_j = 0` for at most 6 of the 16 points `x_pt j`. -/
theorem simultaneous_general_position_7 (β : Fin 10 → ℂ) (hβ : β ≠ 0)
    (hperp : ∀ i : Fin 10, i ∈ C_in_idx → β i = 0) :
    (Finset.univ.filter (fun j : Fin 16 => star β ⬝ᵥ veronese (x_pt j) = 0)).card ≤ 6 := by
  classical
  let E7 : Matrix (Fin 16) (Fin 7) L_field := fun j k => veronese_L (x_L j) (C_in_compl_idx k)
  have hli7 : ∀ c : Fin 7 → L_field, E7 *ᵥ c = 0 → c = 0 := by
    intro c hc
    let c16 : Fin 16 → L_field := fun b =>
      ∑ k : Fin 7, if veroneseToBasis (C_in_compl_idx k) = b then c k else 0
    have hc16 : (fun j : Fin 16 => ∑ b : Fin 16, chi_L j (basisMk b) * c16 b) = 0 := by
      ext j
      have h0 := congrFun hc j
      simp only [c16, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      have hsum : ∑ k : Fin 7, ∑ b : Fin 16,
            (if veroneseToBasis (C_in_compl_idx k) = b then chi_L j (basisMk b) * c k else 0) =
          ∑ k : Fin 7, chi_L j (basisMk (veroneseToBasis (C_in_compl_idx k))) * c k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp
      rw [hsum]
      simpa [E7, Matrix.mulVec, dotProduct, veronese_L_eq_chi_L] using h0
    have hc16_0 := E16_col_li c16 hc16
    ext k
    have hk := congrFun hc16_0 (veroneseToBasis (C_in_compl_idx k))
    simp only [c16, Pi.zero_apply] at hk
    rw [Finset.sum_eq_single k] at hk
    · simpa using hk
    · intro l _ hlk
      rw [if_neg (fun h => hlk (C_in_compl_idx_injective (veroneseToBasis_injective h)))]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  obtain ⟨rows₀, hrows₀_inj, hdet0⟩ := exists_nonzero_minor_of_col_li E7 hli7
  have hall_det : ∀ rows : Fin 7 → Fin 16, Function.Injective rows →
      (E7.submatrix rows id).det ≠ 0 := by
    intro rows hrows_inj
    obtain ⟨τ, hτ⟩ := exists_perm_map_injective hrows₀_inj hrows_inj
    obtain ⟨σ, hσ⟩ := gal_f_surjective_S16 τ
    have hmap : σ.toRingHom.mapMatrix (E7.submatrix rows₀ id) = E7.submatrix rows id := by
      ext k l
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
      dsimp only [E7]
      rw [veronese_L_eq_chi_L, veronese_L_eq_chi_L]
      have hgal := gal_comp_chi_L hσ (rows₀ k) (basisMk (veroneseToBasis (C_in_compl_idx l)))
      rw [hτ k] at hgal
      exact hgal
    rw [← hmap, ← RingHom.map_det]
    exact map_ne_zero_iff σ.toRingHom σ.injective |>.mpr hdet0
  by_contra hgt
  set S := Finset.univ.filter (fun j : Fin 16 => star β ⬝ᵥ veronese (x_pt j) = 0)
  have hge7 : 7 ≤ S.card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge7
  let rows : Fin 7 → Fin 16 := fun k => (T.orderEmbOfFin hTcard k)
  have hrows_inj : Function.Injective rows := (T.orderEmbOfFin hTcard).injective
  have hdetC : (iota_C.toRingHom.mapMatrix (E7.submatrix rows id)).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact map_ne_zero_iff iota_C.toRingHom iota_C.toRingHom.injective |>.mpr (hall_det rows hrows_inj)
  let β7 : Fin 7 → ℂ := fun l => star (β (C_in_compl_idx l))
  have hβ7_ne : β7 ≠ 0 := by
    intro h0
    apply hβ
    ext i
    by_cases hi : i ∈ C_in_idx
    · exact hperp i hi
    · have hex : ∃ l : Fin 7, C_in_compl_idx l = i := by
        fin_cases i <;> simp [C_in_idx] at hi <;> decide
      obtain ⟨l, rfl⟩ := hex
      have hl := congrFun h0 l
      simpa [β7] using congrArg star hl
  have hmul0 : (iota_C.toRingHom.mapMatrix (E7.submatrix rows id)) *ᵥ β7 = 0 := by
    ext k
    have hkT : rows k ∈ T := Finset.orderEmbOfFin_mem T hTcard k
    have hkS : rows k ∈ S := hTsub hkT
    have hdot := (Finset.mem_filter.mp hkS).2
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.submatrix_apply, id_eq, β7, Pi.zero_apply]
    have hsum7 : ∑ l : Fin 7, iota_C.toRingHom (E7 (rows k) l) *
          star (β (C_in_compl_idx l)) =
        star β ⬝ᵥ veronese (x_pt (rows k)) := by
      rw [dotProduct]
      have hcomp_sum : ∑ i : Fin 10, star β i * veronese (x_pt (rows k)) i =
          ∑ i ∈ Finset.univ.image C_in_compl_idx, star β i * veronese (x_pt (rows k)) i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have hiC : i ∈ C_in_idx := by
          by_contra hnot
          have hex : ∃ l : Fin 7, C_in_compl_idx l = i := by
            fin_cases i <;> simp [C_in_idx] at hnot <;> decide
          obtain ⟨l, rfl⟩ := hex
          exact hi (Finset.mem_image_of_mem _ (Finset.mem_univ l))
        simp [hperp i hiC]
      rw [hcomp_sum, Finset.sum_image (fun a _ b _ h => C_in_compl_idx_injective h)]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [E7, veronese_x_pt, mul_comm]
    rw [hsum7, hdot]
  exact hdetC ((det_eq_zero_iff_exists_mulVec_zero _).mpr ⟨β7, hβ7_ne, hmul0⟩)

end RealIPT2
