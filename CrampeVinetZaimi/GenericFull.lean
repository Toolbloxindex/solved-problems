module

public import CrampeVinetZaimi.BlockStructure

@[expose] public section

/-!
# GenericFull: Abstract Generic Isomorphism for Definition 4.1 (`AWFull`)

This module proves that the literal Definition 4.1 quotient `AWFull K q tj₁ tj₂ tj₃` over a
field `K` with a non-root of unity `q : Kˣ` is isomorphic to `∀ k ∈ totalSpins, Mat_{d_k}(K)`
via `φ_aw_full` whenever nonzero differences `χ_{k₁} - χ_{j₁}` are injective on spins
`≤ tj₁ + tj₂ + tj₃`:
```
∀ k₁ j₁ k₂ j₂ ≤ tj₁ + tj₂ + tj₃, k₁ ≠ j₁ → χ_{k₁} - χ_{j₁} = χ_{k₂} - χ_{j₂} → k₁ = k₂ ∧ j₁ = j₂.
```
Unlike `awFull_bijective_of_diff_inj` (which required injectivity on zero differences too),
this theorem allows the extra root `j = k` when `k ∈ couple tj₁ tj₂` and `tj₃ > 2 * k`,
killing its Lagrange idempotent `e_k` unconditionally via the Casimir relation `(4.17)`,
exact 2×2 corner elimination, `AlgebraCore.PathData.toMatrixUnits` on the complementary block,
and the `B`/`D` difference relations `(4.15)`-`(4.16)`.
-/

open scoped BigOperators
open Polynomial

namespace CrampeVinetZaimi

open AlgebraCore

/-! ## 1. `awf_diffD` Extraction and Corner-Power Reduction via Matrix Units -/

section Helpers

variable {K : Type*} [Field K]

/-- Extraction of the `(K - D)` difference relation `(4.16)` in `AWFull`. -/
theorem awf_diffD (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) :
    Polynomial.aeval (awfK K q tj₁ tj₂ tj₃ - awfD K q tj₁ tj₂ tj₃)
      (splitPoly (awDiffSet q tj₁ tj₃ tj₂) id) = 0 := by
  have hmem : Polynomial.aeval (awfGenK K - awfGenD K)
      (splitPoly (awDiffSet q tj₁ tj₃ tj₂) id) ∈ relSetAWFull K q tj₁ tj₂ tj₃ := by
    simp [relSetAWFull]
  have h0 : mkAWFull K q tj₁ tj₂ tj₃
      (Polynomial.aeval (awfGenK K - awfGenD K) (splitPoly (awDiffSet q tj₁ tj₃ tj₂) id)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span hmem))
  simpa [awfK, awfD, ← Polynomial.aeval_algHom_apply] using h0

/-- Corner power inside the idempotent `e0`: `cornerPow e0 Y 0 = e0`, `cornerPow e0 Y (n+1) = ... * Y`. -/
def cornerPow {R : Type*} [Ring R] (e0 Y : R) : ℕ → R
  | 0 => e0
  | n + 1 => cornerPow e0 Y n * Y

theorem cornerPow_mul_vec {R : Type*} [Ring R] [Module K R] [SMulCommClass K R R]
    [IsScalarTower K R R] {e0 Y v : R} {c : K}
    (he0v : e0 * v = v) (hYv : Y * v = c • v) :
    ∀ n : ℕ, cornerPow e0 Y n * v = c ^ n • v
  | 0 => by simp [cornerPow, he0v]
  | n + 1 => by
    simp only [cornerPow, mul_assoc, hYv, mul_smul_comm, cornerPow_mul_vec he0v hYv n, smul_smul,
      pow_succ']

/-- **Corner-Power Compression under Vanishing Coupling `p_0 * q_0 = 0`:**
Suppose `e0` is an idempotent in a `K`-algebra `R`, `Phi = 1 - e0` carries a complete family
of `d × d` matrix units `U` (`d > 0`, `i0 = ⟨0, hd⟩`, `∑ i, U i i = Phi`), and `X : R` couples
`e0` to `Phi` only through vertex `i0` with `(e0 * X * U i0 i0) * (U i0 i0 * X * e0) = 0`, while
`Phi * X * Phi` lies in the `K`-span of `{ U i j }`. Then `e0 * X^n * e0 = cornerPow e0 (e0 * X * e0) n`
for every `n : ℕ`. -/
theorem corner_pow_eq_of_matrix_units_hi {R : Type*} [Ring R] [Algebra K R]
    {d : ℕ} (hd : 0 < d) (e0 : R) (he0 : e0 * e0 = e0)
    (U : Fin d → Fin d → R)
    (hUmul : ∀ i j k l, U i j * U k l = if j = k then U i l else 0)
    (X : R)
    (hX_eP : e0 * X * (1 - e0) = e0 * X * U ⟨0, hd⟩ ⟨0, hd⟩)
    (hX_Pe : (1 - e0) * X * e0 = U ⟨0, hd⟩ ⟨0, hd⟩ * X * e0)
    (hX_pq0 : (e0 * X * U ⟨0, hd⟩ ⟨0, hd⟩) * (U ⟨0, hd⟩ ⟨0, hd⟩ * X * e0) = 0)
    (hX_PP : (1 - e0) * X * (1 - e0) ∈
      Submodule.span K (Set.range (fun p : Fin d × Fin d => U p.1 p.2))) :
    ∀ n : ℕ, e0 * X ^ n * e0 = cornerPow e0 (e0 * X * e0) n := by
  let i0 : Fin d := ⟨0, hd⟩
  let Phi : R := 1 - e0
  let X00 : R := e0 * X * e0
  let p0 : R := e0 * X * U i0 i0
  let q0 : R := U i0 i0 * X * e0
  have hPhi_mul_e0 : Phi * e0 = 0 := by simp [Phi, sub_mul, he0]
  have he0_mul_Phi : e0 * Phi = 0 := by simp [Phi, mul_sub, he0]
  have hPhi_idem : Phi * Phi = Phi := by simp [Phi, mul_sub, sub_mul, he0]
  have hp0_U0 : p0 * U i0 i0 = p0 := by
    simp only [p0, mul_assoc, hUmul, ↓reduceIte]
  let W : Submodule K R :=
    Submodule.span K (Set.range (fun p : ℕ × Fin d => cornerPow e0 X00 p.1 * p0 * U i0 p.2))
  have hW_mul_q0 : ∀ w ∈ W, w * q0 = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | zero => rw [zero_mul]
    | add x y _ _ hx hy => rw [add_mul, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_mul_assoc, hx, smul_zero]
    | mem x hx =>
      rcases hx with ⟨⟨k, j⟩, rfl⟩
      have hq0_eq : q0 = U i0 i0 * q0 := by
        simp only [q0, ← mul_assoc, hUmul, ↓reduceIte]
      by_cases hj : j = i0
      · subst hj
        calc
          cornerPow e0 X00 k * p0 * U i0 i0 * q0
              = cornerPow e0 X00 k * (p0 * U i0 i0) * q0 := by simp only [mul_assoc]
          _ = cornerPow e0 X00 k * (p0 * q0) := by rw [hp0_U0, mul_assoc]
          _ = 0 := by rw [hX_pq0, mul_zero]
      · calc
          cornerPow e0 X00 k * p0 * U i0 j * q0
              = cornerPow e0 X00 k * p0 * (U i0 j * U i0 i0) * q0 := by
                conv_lhs => rw [hq0_eq]
                simp only [mul_assoc]
          _ = 0 := by rw [hUmul, ite_eq_right hj, mul_zero, zero_mul]
  have hW_mul_PP : ∀ w ∈ W, w * (Phi * X * Phi) ∈ W := by
    intro w hw
    induction hw using Submodule.span_induction with
    | zero => rw [zero_mul]; exact W.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact W.add_mem hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact W.smul_mem a hx
    | mem x hx =>
      rcases hx with ⟨⟨k, j⟩, rfl⟩
      have hmul_span : ∀ y ∈ Submodule.span K (Set.range (fun p : Fin d × Fin d => U p.1 p.2)),
          cornerPow e0 X00 k * p0 * U i0 j * y ∈ W := by
        intro y hy
        induction hy using Submodule.span_induction with
        | zero => rw [mul_zero]; exact W.zero_mem
        | add y₁ y₂ _ _ hy₁ hy₂ => rw [mul_add]; exact W.add_mem hy₁ hy₂
        | smul a y _ hy => rw [mul_smul_comm]; exact W.smul_mem a hy
        | mem y hy =>
          rcases hy with ⟨⟨a, b⟩, rfl⟩
          have h1 : cornerPow e0 X00 k * p0 * U i0 j * U a b =
              if j = a then cornerPow e0 X00 k * p0 * U i0 b else 0 := by
            rw [mul_assoc (cornerPow e0 X00 k * p0), hUmul]; split_ifs <;> simp
          rw [h1]
          split_ifs
          · exact Submodule.subset_span ⟨(k, b), rfl⟩
          · exact W.zero_mem
      exact hmul_span _ hX_PP
  have hsplit_one : ∀ y : R, y = y * e0 + y * Phi := fun y => by
    simp [Phi, mul_sub]
  have hind : ∀ n : ℕ, e0 * X ^ n * e0 = cornerPow e0 X00 n ∧ e0 * X ^ n * Phi ∈ W := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [cornerPow, he0], ?_⟩
      simp only [pow_zero, mul_one, he0_mul_Phi, W.zero_mem]
    | succ n ih =>
      rcases ih with ⟨ih0, ihW⟩
      have hdecomp : e0 * X ^ (n + 1) =
          (e0 * X ^ n * e0) * (e0 * X) + (e0 * X ^ n * Phi) * (Phi * X) := by
        rw [pow_succ]
        calc
          e0 * (X ^ n * X) = (e0 * X ^ n) * X := by rw [mul_assoc]
          _ = ((e0 * X ^ n) * e0 + (e0 * X ^ n) * Phi) * X := by rw [← hsplit_one (e0 * X ^ n)]
          _ = (e0 * X ^ n * e0) * X + (e0 * X ^ n * Phi) * X := add_mul _ _ _
          _ = (e0 * X ^ n * e0) * (e0 * X) + (e0 * X ^ n * Phi) * (Phi * X) := by
              congr 1
              · calc
                  e0 * X ^ n * e0 * X = e0 * X ^ n * (e0 * e0) * X := by rw [he0]
                  _ = (e0 * X ^ n * e0) * (e0 * X) := by simp only [mul_assoc]
              · calc
                  e0 * X ^ n * Phi * X = e0 * X ^ n * (Phi * Phi) * X := by rw [hPhi_idem]
                  _ = (e0 * X ^ n * Phi) * (Phi * X) := by simp only [mul_assoc]
      constructor
      · rw [hdecomp, add_mul]
        have h1 : (e0 * X ^ n * e0) * (e0 * X) * e0 = cornerPow e0 X00 (n + 1) := by
          rw [mul_assoc (e0 * X ^ n * e0), ih0]; rfl
        have h2 : (e0 * X ^ n * Phi) * (Phi * X) * e0 = 0 := by
          rw [mul_assoc (e0 * X ^ n * Phi)]
          have hq_eq : Phi * X * e0 = q0 := hX_Pe
          rw [hq_eq]; exact hW_mul_q0 _ ihW
        rw [h1, h2, add_zero]
      · rw [hdecomp, add_mul]
        refine W.add_mem ?_ ?_
        · rw [mul_assoc (e0 * X ^ n * e0), ih0]
          have hp_eq : e0 * X * Phi = p0 * U i0 i0 := by rw [hX_eP, hp0_U0]
          rw [hp_eq, ← mul_assoc]
          exact Submodule.subset_span ⟨(n, i0), rfl⟩
        · rw [mul_assoc (e0 * X ^ n * Phi)]
          exact hW_mul_PP _ ihW
  exact fun n => (hind n).1

/-- Corollary: under the same vanishing coupling hypothesis, if `v : R` satisfies `e0 * v = v`
and `(e0 * X * e0) * v = c • v`, then `e0 * aeval (α • 1 - X) f * v = f.eval (α - c) • v`. -/
theorem corner_aeval_sub_mul_eq_smul {R : Type*} [Ring R] [Algebra K R]
    {d : ℕ} (hd : 0 < d) (e0 : R) (he0 : e0 * e0 = e0)
    (U : Fin d → Fin d → R)
    (hUmul : ∀ i j k l, U i j * U k l = if j = k then U i l else 0)
    (hUsum : ∑ i : Fin d, U i i = 1 - e0)
    (X : R)
    (hX_eP : e0 * X * (1 - e0) = e0 * X * U ⟨0, hd⟩ ⟨0, hd⟩)
    (hX_Pe : (1 - e0) * X * e0 = U ⟨0, hd⟩ ⟨0, hd⟩ * X * e0)
    (hX_pq0 : (e0 * X * U ⟨0, hd⟩ ⟨0, hd⟩) * (U ⟨0, hd⟩ ⟨0, hd⟩ * X * e0) = 0)
    (hX_PP : (1 - e0) * X * (1 - e0) ∈
      Submodule.span K (Set.range (fun p : Fin d × Fin d => U p.1 p.2)))
    (α c : K) (v : R) (he0v : e0 * v = v) (hXv : (e0 * X * e0) * v = c • v) (f : K[X]) :
    e0 * Polynomial.aeval (α • (1 : R) - X) f * v = f.eval (α - c) • v := by
  let Y : R := α • (1 : R) - X
  have he0Phi : e0 * (1 - e0) = 0 := by simp [mul_sub, he0]
  have hPhie0 : (1 - e0) * e0 = 0 := by simp [sub_mul, he0]
  have he0U0 : e0 * U ⟨0, hd⟩ ⟨0, hd⟩ = 0 := by
    have h1 : (1 - e0) * U ⟨0, hd⟩ ⟨0, hd⟩ = U ⟨0, hd⟩ ⟨0, hd⟩ := by
      rw [← hUsum, Finset.sum_mul, Finset.sum_eq_single ⟨0, hd⟩]
      · rw [hUmul, ite_eq_left rfl]
      · intro k _ hne; rw [hUmul, ite_eq_right hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [← h1, ← mul_assoc, he0Phi, zero_mul]
  have hU0e0 : U ⟨0, hd⟩ ⟨0, hd⟩ * e0 = 0 := by
    have h1 : U ⟨0, hd⟩ ⟨0, hd⟩ * (1 - e0) = U ⟨0, hd⟩ ⟨0, hd⟩ := by
      rw [← hUsum, Finset.mul_sum, Finset.sum_eq_single ⟨0, hd⟩]
      · rw [hUmul, ite_eq_left rfl]
      · intro k _ hne; rw [hUmul, ite_eq_right hne.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [← h1, mul_assoc, hPhie0, mul_zero]
  have hY_eP : e0 * Y * (1 - e0) = e0 * Y * U ⟨0, hd⟩ ⟨0, hd⟩ := by
    have h1 : e0 * Y * (1 - e0) = -(e0 * X * (1 - e0)) := by
      dsimp only [Y]
      rw [mul_sub e0, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, he0Phi, smul_zero, zero_sub]
    have h2 : e0 * Y * U ⟨0, hd⟩ ⟨0, hd⟩ = -(e0 * X * U ⟨0, hd⟩ ⟨0, hd⟩) := by
      simp only [Y, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, he0U0, smul_zero,
        zero_sub]
    rw [h1, h2, hX_eP]
  have hY_Pe : (1 - e0) * Y * e0 = U ⟨0, hd⟩ ⟨0, hd⟩ * Y * e0 := by
    have h1 : (1 - e0) * Y * e0 = -((1 - e0) * X * e0) := by
      simp only [Y, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hPhie0, smul_zero,
        zero_sub]
    have h2 : U ⟨0, hd⟩ ⟨0, hd⟩ * Y * e0 = -(U ⟨0, hd⟩ ⟨0, hd⟩ * X * e0) := by
      simp only [Y, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hU0e0, smul_zero,
        zero_sub]
    rw [h1, h2, hX_Pe]
  have hY_pq0 : (e0 * Y * U ⟨0, hd⟩ ⟨0, hd⟩) * (U ⟨0, hd⟩ ⟨0, hd⟩ * Y * e0) = 0 := by
    have h1 : e0 * Y * U ⟨0, hd⟩ ⟨0, hd⟩ = -(e0 * X * U ⟨0, hd⟩ ⟨0, hd⟩) := by
      simp only [Y, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, he0U0, smul_zero,
        zero_sub]
    have h2 : U ⟨0, hd⟩ ⟨0, hd⟩ * Y * e0 = -(U ⟨0, hd⟩ ⟨0, hd⟩ * X * e0) := by
      simp only [Y, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hU0e0, smul_zero,
        zero_sub]
    rw [h1, h2, neg_mul_neg, hX_pq0]
  have hY_PP : (1 - e0) * Y * (1 - e0) ∈
      Submodule.span K (Set.range (fun p : Fin d × Fin d => U p.1 p.2)) := by
    have hPhi_mem : (1 - e0) ∈ Submodule.span K (Set.range (fun p : Fin d × Fin d => U p.1 p.2)) := by
      rw [← hUsum]; exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨(i, i), rfl⟩
    have hPhi2 : (1 - e0) * (1 - e0) = 1 - e0 := by simp [mul_sub, sub_mul, he0]
    have heq : (1 - e0) * Y * (1 - e0) = α • (1 - e0) - (1 - e0) * X * (1 - e0) := by
      calc
        (1 - e0) * (α • (1 : R) - X) * (1 - e0)
            = α • ((1 - e0) * (1 - e0)) - (1 - e0) * X * (1 - e0) := by
              rw [mul_sub (1 - e0), sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
        _ = α • (1 - e0) - (1 - e0) * X * (1 - e0) := by rw [hPhi2]
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ α hPhi_mem) hX_PP
  have hpowY := corner_pow_eq_of_matrix_units_hi hd e0 he0 U hUmul Y hY_eP hY_Pe hY_pq0 hY_PP
  have hYv : (e0 * Y * e0) * v = (α - c) • v := by
    have hY00 : e0 * Y * e0 = α • e0 - e0 * X * e0 := by
      calc
        e0 * (α • (1 : R) - X) * e0 = α • (e0 * e0) - e0 * X * e0 := by
          simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
        _ = α • e0 - e0 * X * e0 := by rw [he0]
    rw [hY00, sub_mul, smul_mul_assoc, he0v, hXv, ← sub_smul]
  have hpow_v : ∀ n : ℕ, e0 * Y ^ n * v = (α - c) ^ n • v := fun n => by
    calc
      e0 * Y ^ n * v = e0 * Y ^ n * (e0 * v) := by rw [he0v]
      _ = (e0 * Y ^ n * e0) * v := by simp only [mul_assoc]
      _ = cornerPow e0 (e0 * Y * e0) n * v := by rw [hpowY n]
      _ = (α - c) ^ n • v := cornerPow_mul_vec he0v hYv n
  induction f using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, mul_add, add_mul, Polynomial.eval_add, add_smul, hp₁, hp₂]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, mul_smul_comm, smul_mul_assoc, hpow_v n, smul_smul]

end Helpers

/-! ## 2. Exact 2×2 Corner Elimination at Arbitrary `j` When `d' = 0` -/

section CornerElimDZero

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

/-- Helper: when `d' = 0` in an `AW(3)` sector with `A` annihilated by `splitPoly s (chi q)`,
every vertex `j ∈ s` with `0 < j` satisfies the exact 2×2 corner elimination:
`U_j = awRho j • e_j` and `qBr (j - 1) • L_j = (awRhoNum j / (qBr j ^ 2 * qBr (j + 1))) • e_j`. -/
theorem aw_corner_elim_pos_of_d'_zero {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (A B D : R)
    (h16 : A + (Delta q)⁻¹ • qComm q B D = (awA0 q tj₁ tj₂ tj₃ tk / T q) • (1 : R))
    (h17 : B + (Delta q)⁻¹ • qComm q D A = (awB0 q tj₁ tj₂ tj₃ tk / T q) • (1 : R))
    (h18 : D + (Delta q)⁻¹ • qComm q A B = (awC0 q tj₁ tj₂ tj₃ tk / T q) • (1 : R))
    (h417 : awOmega q (awA0 q tj₁ tj₂ tj₃ tk) (awB0 q tj₁ tj₂ tj₃ tk) (awC0 q tj₁ tj₂ tj₃ tk)
      A B D = awOmegaVal q tj₁ tj₂ tj₃ tk • (1 : R))
    (s : Finset ℕ) (hs : s.Nonempty)
    (hspecA : Polynomial.aeval A (splitPoly s (chi q)) = 0)
    {j : ℕ} (hj : j ∈ s) (hjpos : 0 < j) :
    let e : ℕ → R := fun n => if n ∈ s then lagrangeIdem s (chi q) A n else 0
    let Uj := e j * B * e (j + 2) * B * e j
    let Lj := if 2 ≤ j then e j * B * e (j - 2) * B * e j else 0
    Uj = awRho q tj₁ tj₂ tj₃ tk j • e j ∧
    qBr q (j - 1) • Lj =
      (awRhoNum q tj₁ tj₂ tj₃ tk j / (qBr q j ^ 2 * qBr q (j + 1))) • e j := by
  dsimp only
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hT : T q ≠ 0 := T_ne_zero hq
  have hD : Delta q ≠ 0 := Delta_ne_zero hq
  have htq : tq q ≠ 0 := tq_ne_zero hq
  have hchi_inj : Set.InjOn (chi q) (s : Set ℕ) := Set.injOn_of_injective (chi_injective hq)
  let e : ℕ → R := fun n => if n ∈ s then lagrangeIdem s (chi q) A n else 0
  have he_self : ∀ n ∈ s, e n * e n = e n := fun n hn => by
    simp only [e, hn, ↓reduceIte]; exact lagrangeIdem_mul_self hchi_inj hspecA hn
  have he_ne : ∀ n₁ n₂, n₁ ≠ n₂ → e n₁ * e n₂ = 0 := fun n₁ n₂ hne => by
    by_cases h1 : n₁ ∈ s <;> by_cases h2 : n₂ ∈ s
    · simp only [e, h1, h2, ↓reduceIte]; exact lagrangeIdem_mul_of_ne hchi_inj hspecA h2 hne
    · simp [e, h1, h2]
    · simp [e, h1, h2]
    · simp [e, h1, h2]
  have hsum_e : ∑ n ∈ s, e n = 1 := by
    have h1 : ∀ n ∈ s, e n = lagrangeIdem s (chi q) A n := fun n hn => ite_eq_left hn
    rw [Finset.sum_congr rfl h1]
    exact sum_lagrangeIdem hchi_inj hs
  have hA_mul : ∀ n ∈ s, A * e n = chi q n • e n := fun n hn => by
    simp only [e, hn, ↓reduceIte]; exact mul_lagrangeIdem hchi_inj hspecA
  have he_mul_A : ∀ n ∈ s, e n * A = chi q n • e n := fun n hn => by
    simp only [e, hn, ↓reduceIte]; exact lagrangeIdem_mul hchi_inj hspecA
  have h3a := aw_elim_3a hq (awB0 q tj₁ tj₂ tj₃ tk) (awC0 q tj₁ tj₂ tj₃ tk) A B D h17 h18
  have h3b := aw_elim_3b hq (awA0 q tj₁ tj₂ tj₃ tk) (awC0 q tj₁ tj₂ tj₃ tk) A B D h16 h18
  -- Tridiagonality of `B` on `s`.
  have hB_off : ∀ n₁ ∈ s, ∀ n₂ ∈ s, n₁ ≠ n₂ → n₁ + 2 ≠ n₂ → n₂ + 2 ≠ n₁ →
      e n₁ * B * e n₂ = 0 := by
    intro n₁ hn₁ n₂ hn₂ h0 h1 h2
    have hproj := congrArg (fun x => e n₁ * x * e n₂) h3a
    have hABA : e n₁ * (A * B * A) * e n₂ = (chi q n₁ * chi q n₂) • (e n₁ * B * e n₂) := by
      calc
        e n₁ * (A * B * A) * e n₂ = (e n₁ * A) * B * (A * e n₂) := by simp only [mul_assoc]
        _ = (chi q n₁ • e n₁) * B * (chi q n₂ • e n₂) := by rw [he_mul_A n₁ hn₁, hA_mul n₂ hn₂]
        _ = (chi q n₁ * chi q n₂) • (e n₁ * B * e n₂) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
    have hBA2 : e n₁ * (B * (A * A)) * e n₂ = (chi q n₂ * chi q n₂) • (e n₁ * B * e n₂) := by
      calc
        e n₁ * (B * (A * A)) * e n₂ = e n₁ * B * (A * (A * e n₂)) := by simp only [mul_assoc]
        _ = (chi q n₂ * chi q n₂) • (e n₁ * B * e n₂) := by
          rw [hA_mul n₂ hn₂, mul_smul_comm, hA_mul n₂ hn₂, mul_smul_comm, mul_smul_comm, smul_smul]
    have hA2B : e n₁ * (A * A * B) * e n₂ = (chi q n₁ * chi q n₁) • (e n₁ * B * e n₂) := by
      calc
        e n₁ * (A * A * B) * e n₂ = ((e n₁ * A) * A) * B * e n₂ := by simp only [mul_assoc]
        _ = (chi q n₁ * chi q n₁) • (e n₁ * B * e n₂) := by
          simp only [he_mul_A n₁ hn₁, smul_mul_assoc, smul_smul]
    have hAe : e n₁ * A * e n₂ = 0 := by
      rw [he_mul_A n₁ hn₁, smul_mul_assoc, he_ne n₁ n₂ h0, smul_zero]
    have h1e : e n₁ * (1 : R) * e n₂ = 0 := by rw [mul_one, he_ne n₁ n₂ h0]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hABA, hBA2, hA2B,
      hAe, h1e, smul_zero, add_zero, sub_zero] at hproj
    have hcoeff : (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * (chi q n₁ * chi q n₂) -
        chi q n₂ ^ 2 - chi q n₁ ^ 2 - tq q ^ 2 * T q ^ 2) • (e n₁ * B * e n₂) = 0 := by
      have hsub := sub_eq_zero.mpr hproj
      simp only [smul_smul, ← sub_smul] at hsub
      convert hsub using 2; ring
    have hc_ne : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * (chi q n₁ * chi q n₂) -
        chi q n₂ ^ 2 - chi q n₁ ^ 2 - tq q ^ 2 * T q ^ 2 ≠ 0 := by
      have hne' := aw_tridiag_coeff_ne_zero hq h0 h1 h2
      intro hc; apply hne'; linear_combination hc
    exact (smul_eq_zero.mp hcoeff).resolve_left hc_ne
  -- Diagonal scalar formula at `j > 0`.
  set β := awDiagB q tj₁ tj₂ tj₃ tk j
  set δ := (awC0 q tj₁ tj₂ tj₃ tk - chi q j * β) / T q
  have hBjj : e j * B * e j = β • e j := by
    have hproj := congrArg (fun x => e j * x * e j) h3a
    have hABA : e j * (A * B * A) * e j = (chi q j ^ 2) • (e j * B * e j) := by
      calc
        e j * (A * B * A) * e j = (e j * A) * B * (A * e j) := by simp only [mul_assoc]
        _ = (chi q j ^ 2) • (e j * B * e j) := by
          simp only [he_mul_A j hj, hA_mul j hj, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]
    have hBA2 : e j * (B * (A * A)) * e j = (chi q j ^ 2) • (e j * B * e j) := by
      calc
        e j * (B * (A * A)) * e j = e j * B * (A * (A * e j)) := by simp only [mul_assoc]
        _ = (chi q j ^ 2) • (e j * B * e j) := by
          simp only [hA_mul j hj, mul_smul_comm, smul_smul, pow_two]
    have hA2B : e j * (A * A * B) * e j = (chi q j ^ 2) • (e j * B * e j) := by
      calc
        e j * (A * A * B) * e j = ((e j * A) * A) * B * e j := by simp only [mul_assoc]
        _ = (chi q j ^ 2) • (e j * B * e j) := by
          simp only [he_mul_A j hj, smul_mul_assoc, smul_smul, pow_two]
    have hAe : e j * A * e j = chi q j • e j := by
      rw [he_mul_A j hj, smul_mul_assoc, he_self j hj]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      he_self j hj, hABA, hBA2, hA2B, hAe] at hproj
    have hqt : (q : K) ^ 2 + ((q : K) ^ 2)⁻¹ - 2 = tq q ^ 2 := by
      rw [tq_eq]; field_simp [hq0]; ring
    have hEq : (tq q ^ 2 * (chi q j ^ 2 - T q ^ 2)) • (e j * B * e j) =
        (tq q ^ 2 * (awC0 q tj₁ tj₂ tj₃ tk * chi q j - T q * awB0 q tj₁ tj₂ tj₃ tk)) • e j := by
      have hsub := congrArg (fun x => x - (tq q ^ 2 * T q ^ 2) • (e j * B * e j)) hproj
      have hL : (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (chi q j ^ 2 • (e j * B * e j)) -
          chi q j ^ 2 • (e j * B * e j) - chi q j ^ 2 • (e j * B * e j)) -
          (tq q ^ 2 * T q ^ 2) • (e j * B * e j) =
          (tq q ^ 2 * (chi q j ^ 2 - T q ^ 2)) • (e j * B * e j) := by
        simp only [smul_smul, ← sub_smul]; congr 1
        linear_combination chi q j ^ 2 * hqt
      have hR : (tq q ^ 2 • (T q ^ 2 • (e j * B * e j) +
          awC0 q tj₁ tj₂ tj₃ tk • (chi q j • e j) -
          (T q * awB0 q tj₁ tj₂ tj₃ tk) • e j)) -
          (tq q ^ 2 * T q ^ 2) • (e j * B * e j) =
          (tq q ^ 2 * (awC0 q tj₁ tj₂ tj₃ tk * chi q j - T q * awB0 q tj₁ tj₂ tj₃ tk)) • e j := by
        simp only [smul_sub, smul_add, smul_smul]
        rw [add_sub_assoc, add_sub_cancel_left, ← sub_smul]; congr 1; ring
      rw [← hL, ← hR]; exact hsub
    have hden_ne : tq q ^ 2 * (chi q j ^ 2 - T q ^ 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 htq) (chi_sq_sub_T_sq_ne_zero hq hjpos)
    have hdiv := congrArg ((tq q ^ 2 * (chi q j ^ 2 - T q ^ 2))⁻¹ • ·) hEq
    rw [smul_smul, inv_mul_cancel₀ hden_ne, one_smul, smul_smul] at hdiv
    rw [hdiv]; congr 1
    have hjne : j ≠ 0 := by omega
    simp only [β, awDiagB, hjne, ↓reduceIte]
    have hden2 : chi q j ^ 2 - T q ^ 2 ≠ 0 := chi_sq_sub_T_sq_ne_zero hq hjpos
    field_simp [htq, hden2]
  -- Corner projections of `D` from `(2.18)`.
  have hD_eq : D = (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 - (Delta q)⁻¹ • qComm q A B := by
    rw [← h18]; abel
  have hD_proj : ∀ n₁ ∈ s, ∀ n₂ ∈ s,
      e n₁ * D * e n₂ = (if n₁ = n₂ then (awC0 q tj₁ tj₂ tj₃ tk / T q) • e n₁ else 0) -
        ((Delta q)⁻¹ * ((q : K) * chi q n₁ - (q : K)⁻¹ * chi q n₂)) • (e n₁ * B * e n₂) := by
    intro n₁ hn₁ n₂ hn₂
    have hqC : e n₁ * qComm q A B * e n₂ =
        ((q : K) * chi q n₁ - (q : K)⁻¹ * chi q n₂) • (e n₁ * B * e n₂) := by
      simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      have h1 : e n₁ * (A * B) * e n₂ = chi q n₁ • (e n₁ * B * e n₂) := by
        rw [← mul_assoc (e n₁), he_mul_A n₁ hn₁, smul_mul_assoc, smul_mul_assoc]
      have h2 : e n₁ * (B * A) * e n₂ = chi q n₂ • (e n₁ * B * e n₂) := by
        rw [mul_assoc (e n₁), mul_assoc B, hA_mul n₂ hn₂, mul_smul_comm, mul_smul_comm, ← mul_assoc]
      rw [h1, h2, smul_smul, smul_smul, ← sub_smul]
    rw [hD_eq]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hqC, smul_smul]
    congr 1
    by_cases h12 : n₁ = n₂
    · subst h12; rw [ite_eq_left rfl, he_self n₁ hn₁]
    · rw [ite_eq_right h12, he_ne n₁ n₂ h12, smul_zero]
  have hq2_ne : -1 + (q : K) ^ 2 ≠ 0 := by
    intro h; exact hq 2 (by omega) (by linear_combination h)
  have hq4_ne : -1 + (q : K) ^ 4 ≠ 0 := by
    intro h; exact hq 4 (by omega) (by linear_combination h)
  have hDjj : e j * D * e j = δ • e j := by
    rw [hD_proj j hj j hj, ite_eq_left rfl, hBjj, smul_smul, ← sub_smul]
    congr 1; simp only [δ]
    rw [Delta_eq_tq_mul_T]; field_simp [hT, htq]; rw [tq_eq]; field_simp [hq0]
  have hD_sup : ∀ a : ℕ, a ∈ s → a + 2 ∈ s →
      e a * D * e (a + 2) = -((q : K) ^ ((a : ℤ) + 2))⁻¹ • (e a * B * e (a + 2)) := by
    intro a ha ha2
    rw [hD_proj a ha (a + 2) ha2, ite_eq_right (by omega), zero_sub, ← neg_smul]
    congr 1
    let v : K := (q : K) ^ ((a : ℤ) + 1)
    have hv : v ≠ 0 := zpow_ne_zero _ hq0
    have hq2v : (q : K) ^ (((a + 2 : ℕ) : ℤ) + 1) = (q : K) ^ 2 * v := by
      simp only [v]; rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; omega
    have hqv : (q : K) ^ ((a : ℤ) + 2) = (q : K) * v := by
      simp only [v]; rw [show (a : ℤ) + 2 = 1 + ((a : ℤ) + 1) by omega, zpow_add₀ hq0, zpow_one]
    have hc1 : chi q a = v + v⁻¹ := by rw [chi, mu, zpow_neg]
    have hc2 : chi q (a + 2) = (q : K) ^ 2 * v + ((q : K) ^ 2 * v)⁻¹ := by
      rw [chi, mu, zpow_neg, hq2v]
    rw [hqv, hc1, hc2]; field_simp [hD, hq0, hv]; rw [Delta_eq]; field_simp [hq0, hv]; ring
  have hD_sub : ∀ a : ℕ, a ∈ s → a + 2 ∈ s →
      e (a + 2) * D * e a = -((q : K) ^ ((a : ℤ) + 2)) • (e (a + 2) * B * e a) := by
    intro a ha ha2
    rw [hD_proj (a + 2) ha2 a ha, ite_eq_right (by omega), zero_sub, ← neg_smul]
    congr 1
    let v : K := (q : K) ^ ((a : ℤ) + 1)
    have hv : v ≠ 0 := zpow_ne_zero _ hq0
    have hq2v : (q : K) ^ (((a + 2 : ℕ) : ℤ) + 1) = (q : K) ^ 2 * v := by
      simp only [v]; rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; omega
    have hqv : (q : K) ^ ((a : ℤ) + 2) = (q : K) * v := by
      simp only [v]; rw [show (a : ℤ) + 2 = 1 + ((a : ℤ) + 1) by omega, zpow_add₀ hq0, zpow_one]
    have hc1 : chi q a = v + v⁻¹ := by rw [chi, mu, zpow_neg]
    have hc2 : chi q (a + 2) = (q : K) ^ 2 * v + ((q : K) ^ 2 * v)⁻¹ := by
      rw [chi, mu, zpow_neg, hq2v]
    rw [hqv, hc1, hc2]; field_simp [hD, hq0, hv]; rw [Delta_eq]; field_simp [hq0, hv]; ring
  -- Decompose `e j * B * e n * B * e j` and `e j * D * e n * D * e j` over `n ∈ s`.
  let Uj : R := e j * B * e (j + 2) * B * e j
  let Lj : R := if 2 ≤ j then e j * B * e (j - 2) * B * e j else 0
  have hsum_s : ∀ f : ℕ → R, (∀ n ∈ s, n ≠ j → n ≠ j + 2 → (2 ≤ j → n ≠ j - 2) → f n = 0) →
      ∑ n ∈ s, f n = f j + (if j + 2 ∈ s then f (j + 2) else 0) +
        (if 2 ≤ j ∧ j - 2 ∈ s then f (j - 2) else 0) := by
    intro f hf
    let s3 : Finset ℕ := s.filter (fun n => n = j ∨ n = j + 2 ∨ (2 ≤ j ∧ n = j - 2))
    have hsub : ∑ n ∈ s, f n = ∑ n ∈ s3, f n := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ s) fun n hn hnot => ?_
      simp only [s3, Finset.mem_filter] at hnot
      exact hf n hn (fun h => hnot ⟨hn, Or.inl h⟩) (fun h => hnot ⟨hn, Or.inr (Or.inl h)⟩)
        (fun h2 h => hnot ⟨hn, Or.inr (Or.inr ⟨h2, h⟩)⟩)
    rw [hsub]
    have hs3_eq : s3 = insert j (
        (if j + 2 ∈ s then {j + 2} else ∅) ∪ (if 2 ≤ j ∧ j - 2 ∈ s then {j - 2} else ∅)) := by
      ext n; simp only [s3, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      split_ifs with h1 h2 h3 <;> simp only [Finset.mem_singleton, Finset.notMem_empty, or_false,
        false_or]
      · constructor
        · rintro ⟨_, rfl | rfl | ⟨_, rfl⟩⟩ <;> tauto
        · rintro (rfl | rfl | rfl)
          · exact ⟨hj, Or.inl rfl⟩
          · exact ⟨h1, Or.inr (Or.inl rfl)⟩
          · exact ⟨h2.2, Or.inr (Or.inr ⟨h2.1, rfl⟩)⟩
      · constructor
        · rintro ⟨hn, rfl | rfl | ⟨h2j, rfl⟩⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (h2 ⟨h2j, hn⟩).elim
        · rintro (rfl | rfl)
          · exact ⟨hj, Or.inl rfl⟩
          · exact ⟨h1, Or.inr (Or.inl rfl)⟩
      · constructor
        · rintro ⟨hn, rfl | rfl | ⟨h2j, rfl⟩⟩
          · exact Or.inl rfl
          · exact (h1 hn).elim
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hj, Or.inl rfl⟩
          · exact ⟨h3.2, Or.inr (Or.inr ⟨h3.1, rfl⟩)⟩
      · constructor
        · rintro ⟨hn, rfl | rfl | ⟨h2j, rfl⟩⟩
          · exact rfl
          · exact (h1 hn).elim
          · exact (h3 ⟨h2j, hn⟩).elim
        · rintro rfl; exact ⟨hj, Or.inl rfl⟩
    rw [hs3_eq]
    have hj_not : j ∉ (if j + 2 ∈ s then ({j + 2} : Finset ℕ) else ∅) ∪
        (if 2 ≤ j ∧ j - 2 ∈ s then {j - 2} else ∅) := by
      simp only [Finset.mem_union]; split_ifs <;> simp <;> omega
    rw [Finset.sum_insert hj_not]
    have hdisj : Disjoint (if j + 2 ∈ s then ({j + 2} : Finset ℕ) else ∅)
        (if 2 ≤ j ∧ j - 2 ∈ s then {j - 2} else ∅) := by
      split_ifs <;> simp
      omega
    rw [Finset.sum_union hdisj, add_assoc]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  have hBB : e j * (B * B) * e j = β ^ 2 • e j + Uj + Lj := by
    have h1 : e j * (B * B) * e j = ∑ n ∈ s, (e j * B * e n) * (e n * B * e j) := by
      calc
        e j * (B * B) * e j = e j * B * 1 * B * e j := by simp only [mul_one, mul_assoc]
        _ = e j * B * (∑ n ∈ s, e n) * B * e j := by rw [hsum_e]
        _ = ∑ n ∈ s, e j * B * e n * B * e j := by
          simp only [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ n ∈ s, (e j * B * e n) * (e n * B * e j) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          calc
            e j * B * e n * B * e j = e j * B * (e n * e n) * B * e j := by rw [he_self n hn]
            _ = (e j * B * e n) * (e n * B * e j) := by simp only [mul_assoc]
    rw [h1, hsum_s _ (fun n hn h0 h2 hm2 => by
      have hne1 : j ≠ n := h0.symm
      have hne2 : j + 2 ≠ n := h2.symm
      have hne3 : n + 2 ≠ j := by intro heq; exact hm2 (by omega) (by omega)
      rw [hB_off j hj n hn hne1 hne2 hne3, zero_mul])]
    have hself : (e j * B * e j) * (e j * B * e j) = β ^ 2 • e j := by
      rw [hBjj, smul_mul_assoc, mul_smul_comm, he_self j hj, smul_smul, pow_two]
    have hnext : (if j + 2 ∈ s then (e j * B * e (j + 2)) * (e (j + 2) * B * e j) else 0) = Uj := by
      split_ifs with hp
      · calc
          (e j * B * e (j + 2)) * (e (j + 2) * B * e j)
              = e j * B * (e (j + 2) * e (j + 2)) * B * e j := by simp only [mul_assoc]
          _ = Uj := by rw [he_self (j + 2) hp]
      · simp [Uj, e, hp]
    have hprev : (if 2 ≤ j ∧ j - 2 ∈ s then (e j * B * e (j - 2)) * (e (j - 2) * B * e j) else 0) = Lj := by
      by_cases h2j : 2 ≤ j
      · by_cases hm : j - 2 ∈ s
        · simp only [Lj, h2j, hm, and_self, ↓reduceIte]
          calc
            (e j * B * e (j - 2)) * (e (j - 2) * B * e j)
                = e j * B * (e (j - 2) * e (j - 2)) * B * e j := by simp only [mul_assoc]
            _ = e j * B * e (j - 2) * B * e j := by rw [he_self (j - 2) hm]
        · simp [Lj, h2j, e, hm]
      · simp [Lj, h2j]
    rw [hself, hnext, hprev]
  have hBAB : e j * (B * A * B) * e j =
      (chi q j * β ^ 2) • e j + chi q (j + 2) • Uj + (if 2 ≤ j then chi q (j - 2) • Lj else 0) := by
    have h1 : e j * (B * A * B) * e j = ∑ n ∈ s, chi q n • ((e j * B * e n) * (e n * B * e j)) := by
      calc
        e j * (B * A * B) * e j = e j * B * (A * 1) * B * e j := by simp only [mul_one, mul_assoc]
        _ = e j * B * (A * ∑ n ∈ s, e n) * B * e j := by rw [hsum_e]
        _ = ∑ n ∈ s, e j * B * (A * e n) * B * e j := by
          simp only [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ n ∈ s, chi q n • ((e j * B * e n) * (e n * B * e j)) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [hA_mul n hn, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
          congr 1
          calc
            e j * B * e n * B * e j = e j * B * (e n * e n) * B * e j := by rw [he_self n hn]
            _ = (e j * B * e n) * (e n * B * e j) := by simp only [mul_assoc]
    rw [h1, hsum_s _ (fun n hn h0 h2 hm2 => by
      have hne1 : j ≠ n := h0.symm
      have hne2 : j + 2 ≠ n := h2.symm
      have hne3 : n + 2 ≠ j := by intro heq; exact hm2 (by omega) (by omega)
      rw [hB_off j hj n hn hne1 hne2 hne3, zero_mul, smul_zero])]
    have hself : chi q j • ((e j * B * e j) * (e j * B * e j)) = (chi q j * β ^ 2) • e j := by
      rw [hBjj, smul_mul_assoc, mul_smul_comm, he_self j hj, smul_smul, smul_smul, pow_two]; congr 1; ring
    have hnext : (if j + 2 ∈ s then chi q (j + 2) • ((e j * B * e (j + 2)) * (e (j + 2) * B * e j))
        else 0) = chi q (j + 2) • Uj := by
      split_ifs with hp
      · congr 1
        calc
          (e j * B * e (j + 2)) * (e (j + 2) * B * e j)
              = e j * B * (e (j + 2) * e (j + 2)) * B * e j := by simp only [mul_assoc]
          _ = Uj := by rw [he_self (j + 2) hp]
      · simp [Uj, e, hp]
    have hprev : (if 2 ≤ j ∧ j - 2 ∈ s then
        chi q (j - 2) • ((e j * B * e (j - 2)) * (e (j - 2) * B * e j)) else 0) =
        if 2 ≤ j then chi q (j - 2) • Lj else 0 := by
      by_cases h2j : 2 ≤ j
      · by_cases hm : j - 2 ∈ s
        · simp only [Lj, h2j, hm, and_self, ↓reduceIte]; congr 1
          calc
            (e j * B * e (j - 2)) * (e (j - 2) * B * e j)
                = e j * B * (e (j - 2) * e (j - 2)) * B * e j := by simp only [mul_assoc]
            _ = e j * B * e (j - 2) * B * e j := by rw [he_self (j - 2) hm]
        · simp [Lj, h2j, e, hm]
      · simp [h2j]
    rw [hself, hnext, hprev]
  have hDD : e j * (D * D) * e j = δ ^ 2 • e j + Uj + Lj := by
    have h1 : e j * (D * D) * e j = ∑ n ∈ s, (e j * D * e n) * (e n * D * e j) := by
      calc
        e j * (D * D) * e j = e j * D * 1 * D * e j := by simp only [mul_one, mul_assoc]
        _ = e j * D * (∑ n ∈ s, e n) * D * e j := by rw [hsum_e]
        _ = ∑ n ∈ s, e j * D * e n * D * e j := by simp only [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ n ∈ s, (e j * D * e n) * (e n * D * e j) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          calc
            e j * D * e n * D * e j = e j * D * (e n * e n) * D * e j := by rw [he_self n hn]
            _ = (e j * D * e n) * (e n * D * e j) := by simp only [mul_assoc]
    rw [h1, hsum_s _ (fun n hn h0 h2 hm2 => by
      have hne1 : j ≠ n := h0.symm
      have hne2 : j + 2 ≠ n := h2.symm
      have hne3 : n + 2 ≠ j := by intro heq; exact hm2 (by omega) (by omega)
      rw [hD_proj j hj n hn, ite_eq_right hne1, hB_off j hj n hn hne1 hne2 hne3, smul_zero, sub_zero,
        zero_mul])]
    have hself : (e j * D * e j) * (e j * D * e j) = δ ^ 2 • e j := by
      rw [hDjj, smul_mul_assoc, mul_smul_comm, he_self j hj, smul_smul, pow_two]
    have hnext : (if j + 2 ∈ s then (e j * D * e (j + 2)) * (e (j + 2) * D * e j) else 0) = Uj := by
      split_ifs with hp
      · rw [hD_sup j hj hp, hD_sub j hj hp, smul_mul_assoc, mul_smul_comm, smul_smul]
        have hc : -((q : K) ^ ((j : ℤ) + 2))⁻¹ * -((q : K) ^ ((j : ℤ) + 2)) = 1 := by
          rw [neg_mul_neg, inv_mul_cancel₀ (zpow_ne_zero _ hq0)]
        rw [hc, one_smul]
        calc
          (e j * B * e (j + 2)) * (e (j + 2) * B * e j)
              = e j * B * (e (j + 2) * e (j + 2)) * B * e j := by simp only [mul_assoc]
          _ = Uj := by rw [he_self (j + 2) hp]
      · simp [Uj, e, hp]
    have hprev : (if 2 ≤ j ∧ j - 2 ∈ s then (e j * D * e (j - 2)) * (e (j - 2) * D * e j) else 0) = Lj := by
      by_cases h2j : 2 ≤ j
      · by_cases hm : j - 2 ∈ s
        · simp only [Lj, h2j, hm, and_self, ↓reduceIte]
          have hjeq : j - 2 + 2 = j := by omega
          have h1 := hD_sub (j - 2) hm (by rwa [hjeq])
          have h2 := hD_sup (j - 2) hm (by rwa [hjeq])
          rw [hjeq] at h1 h2
          rw [h1, h2, smul_mul_assoc, mul_smul_comm, smul_smul]
          have hc : -((q : K) ^ (((j - 2 : ℕ) : ℤ) + 2)) * -((q : K) ^ (((j - 2 : ℕ) : ℤ) + 2))⁻¹ = 1 := by
            rw [neg_mul_neg, mul_inv_cancel₀ (zpow_ne_zero _ hq0)]
          rw [hc, one_smul]
          calc
            (e j * B * e (j - 2)) * (e (j - 2) * B * e j)
                = e j * B * (e (j - 2) * e (j - 2)) * B * e j := by simp only [mul_assoc]
            _ = e j * B * e (j - 2) * B * e j := by rw [he_self (j - 2) hm]
        · simp [Lj, h2j, e, hm]
      · simp [Lj, h2j]
    rw [hself, hnext, hprev]
  have hABD : e j * (A * B * D) * e j =
      (chi q j * β * δ) • e j - (chi q j * (q : K) ^ ((j : ℤ) + 2)) • Uj -
        (chi q j * ((q : K) ^ (j : ℤ))⁻¹) • Lj := by
    have h1 : e j * (A * B * D) * e j =
        chi q j • ∑ n ∈ s, (e j * B * e n) * (e n * D * e j) := by
      calc
        e j * (A * B * D) * e j = (e j * A) * B * 1 * D * e j := by simp only [mul_one, mul_assoc]
        _ = chi q j • (e j * B * (∑ n ∈ s, e n) * D * e j) := by
          rw [he_mul_A j hj, ← hsum_e]; simp only [smul_mul_assoc]
        _ = chi q j • ∑ n ∈ s, (e j * B * e n) * (e n * D * e j) := by
          congr 1; simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n hn => ?_
          calc
            e j * B * e n * D * e j = e j * B * (e n * e n) * D * e j := by rw [he_self n hn]
            _ = (e j * B * e n) * (e n * D * e j) := by simp only [mul_assoc]
    rw [h1, hsum_s _ (fun n hn h0 h2 hm2 => by
      have hne1 : j ≠ n := h0.symm
      have hne2 : j + 2 ≠ n := h2.symm
      have hne3 : n + 2 ≠ j := by intro heq; exact hm2 (by omega) (by omega)
      rw [hB_off j hj n hn hne1 hne2 hne3, zero_mul])]
    have hself : (e j * B * e j) * (e j * D * e j) = (β * δ) • e j := by
      rw [hBjj, hDjj, smul_mul_assoc, mul_smul_comm, he_self j hj, smul_smul]
    have hnext : (if j + 2 ∈ s then (e j * B * e (j + 2)) * (e (j + 2) * D * e j) else 0) =
        -((q : K) ^ ((j : ℤ) + 2)) • Uj := by
      split_ifs with hp
      · rw [hD_sub j hj hp, mul_smul_comm]
        congr 1
        have h1 : (e j * B * e (j + 2)) * (e (j + 2) * B * e j) = Uj := by
          calc
            (e j * B * e (j + 2)) * (e (j + 2) * B * e j)
                = e j * B * (e (j + 2) * e (j + 2)) * B * e j := by simp only [mul_assoc]
            _ = Uj := by rw [he_self (j + 2) hp]
        rw [h1]
      · simp [Uj, e, hp]
    have hprev : (if 2 ≤ j ∧ j - 2 ∈ s then (e j * B * e (j - 2)) * (e (j - 2) * D * e j) else 0) =
        -(((q : K) ^ (j : ℤ))⁻¹) • Lj := by
      by_cases h2j : 2 ≤ j
      · by_cases hm : j - 2 ∈ s
        · simp only [Lj, h2j, hm, and_self, ↓reduceIte]
          have hjeq : j - 2 + 2 = j := by omega
          have h2 := hD_sup (j - 2) hm (by rwa [hjeq])
          rw [hjeq] at h2
          have hexp : (((j - 2 : ℕ) : ℤ) + 2) = (j : ℤ) := by omega
          rw [hexp] at h2
          rw [h2, mul_smul_comm]; congr 1
          have h1 : (e j * B * e (j - 2)) * (e (j - 2) * B * e j) = e j * B * e (j - 2) * B * e j := by
            calc
              (e j * B * e (j - 2)) * (e (j - 2) * B * e j)
                  = e j * B * (e (j - 2) * e (j - 2)) * B * e j := by simp only [mul_assoc]
              _ = e j * B * e (j - 2) * B * e j := by rw [he_self (j - 2) hm]
          rw [h1]
        · simp [Lj, h2j, e, hm]
      · simp [Lj, h2j]
    rw [hself, hnext, hprev]
    simp only [neg_smul, ← sub_eq_add_neg, smul_sub, smul_smul, ← mul_assoc]
  -- Instantiate `aw_diag_3b_core` and `aw_om_diag_core` at `u = q^(j + 1)`.
  let u : K := (q : K) ^ ((j : ℤ) + 1)
  have hu : u ≠ 0 := zpow_ne_zero _ hq0
  let z₁ : K := (q : K) ^ ((tj₁ : ℤ) + 1)
  let z₂ : K := (q : K) ^ ((tj₂ : ℤ) + 1)
  let z₃ : K := (q : K) ^ ((tj₃ : ℤ) + 1)
  let zₖ : K := (q : K) ^ ((tk : ℤ) + 1)
  have hz₁ : z₁ ≠ 0 := zpow_ne_zero _ hq0
  have hz₂ : z₂ ≠ 0 := zpow_ne_zero _ hq0
  have hz₃ : z₃ ≠ 0 := zpow_ne_zero _ hq0
  have hzₖ : zₖ ≠ 0 := zpow_ne_zero _ hq0
  have hqm : (q : K)⁻¹ * u = (q : K) ^ (j : ℤ) := by
    simp only [u]; rw [← zpow_neg_one, ← zpow_add₀ hq0]; congr 1; omega
  have hqp : (q : K) * u = (q : K) ^ ((j : ℤ) + 2) := by
    simp only [u]; rw [show (q : K) * (q : K) ^ ((j : ℤ) + 1) = (q : K) ^ (1 : ℤ) * (q : K) ^ ((j : ℤ) + 1)
      by rw [zpow_one], ← zpow_add₀ hq0]; congr 1; omega
  have hq2p : (q : K) ^ 2 * u = (q : K) ^ ((j : ℤ) + 3) := by
    simp only [u]; rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; omega
  have hbm : sBr ((q : K)⁻¹ * u) ≠ 0 := by
    rw [hqm, ← qBr_eq_sBr]; exact qBr_ne_zero hq hjpos
  have hb0 : sBr u ≠ 0 := by
    change sBr ((q : K) ^ ((j + 1 : ℕ) : ℤ)) ≠ 0
    rw [← qBr_eq_sBr]; exact qBr_ne_zero hq (by omega)
  have hbp : sBr ((q : K) * u) ≠ 0 := by
    rw [hqp]; change sBr ((q : K) ^ ((j + 2 : ℕ) : ℤ)) ≠ 0
    rw [← qBr_eq_sBr]; exact qBr_ne_zero hq (by omega)
  have hb2 : sBr ((q : K) ^ 2 * u) ≠ 0 := by
    rw [hq2p]; change sBr ((q : K) ^ ((j + 3 : ℕ) : ℤ)) ≠ 0
    rw [← qBr_eq_sBr]; exact qBr_ne_zero hq (by omega)
  have hchi_eq : ∀ n : ℕ, sMu ((q : K) ^ ((n : ℤ) + 1)) = chi q n := fun n => by
    rw [chi, mu_eq_sMu]
  have hT_eq : sMu (q : K) = T q := by
    have h0 := hchi_eq 0
    simpa [T] using h0
  have hT_sMu : sMu (q : K) ≠ 0 := by rw [hT_eq]; exact hT
  have hd_ne : sMu u ^ 2 - sMu (q : K) ^ 2 ≠ 0 := by
    rw [hT_eq, show sMu u = chi q j from hchi_eq j]; exact chi_sq_sub_T_sq_ne_zero hq hjpos
  have hP4_eq : ∀ (a b : ℕ) (M : ℤ),
      (sMu ((q : K) ^ ((a : ℤ) + 1) * (q : K) ^ ((b : ℤ) + 1)) - sMu ((q : K) ^ M)) *
        (sMu ((q : K) ^ M) - sMu ((q : K) ^ ((a : ℤ) + 1) * ((q : K) ^ ((b : ℤ) + 1))⁻¹)) =
      awP4 q a b M := by
    intro a b M
    have e1 : (q : K) ^ ((a : ℤ) + 1) * (q : K) ^ ((b : ℤ) + 1) = (q : K) ^ ((a : ℤ) + b + 2) := by
      rw [← zpow_add₀ hq0]; congr 1; omega
    have e2 : (q : K) ^ ((a : ℤ) + 1) * ((q : K) ^ ((b : ℤ) + 1))⁻¹ =
        (q : K) ^ ((a : ℤ) - (b : ℤ)) := by
      rw [← zpow_neg, ← zpow_add₀ hq0]; congr 1; omega
    rw [e1, e2, ← mu_eq_sMu, ← mu_eq_sMu, ← mu_eq_sMu, awP4]
  set prevVal := awRhoNum q tj₁ tj₂ tj₃ tk j / (qBr q j ^ 2 * qBr q (j + 1))
  set nextVal := awRho q tj₁ tj₂ tj₃ tk j
  -- Scalar `(3b)` and `(4.17)` identities from `aw_diag_3b_core` and `aw_om_diag_core`.
  have hsc3b : (-(Delta q) * prevVal) + (Delta q * qBr q (j + 3) * nextVal) +
      tq q ^ 2 * chi q j * β ^ 2 =
      tq q ^ 2 * (T q ^ 2 * chi q j + awC0 q tj₁ tj₂ tj₃ tk * β - T q * awA0 q tj₁ tj₂ tj₃ tk) := by
    have hc := aw_diag_3b_core hq0 hz₁ hz₂ hz₃ hzₖ hu hbm hb0 hbp hb2 hd_ne
    dsimp only at hc
    have hbrq : sBr (q : K) = tq q := by rw [tq, qBr_eq_sBr]; simp
    have hbrq2 : sBr ((q : K) ^ 2) = Delta q := by rw [Delta, qBr_eq_sBr]; simp
    have hbrm : sBr ((q : K)⁻¹ * u) = qBr q j := by rw [hqm, qBr_eq_sBr]
    have hbr0 : sBr u = qBr q (j + 1) := by
      change sBr ((q : K) ^ ((j + 1 : ℕ) : ℤ)) = _; rw [qBr_eq_sBr]
    have hbrp : sBr ((q : K) * u) = qBr q (j + 2) := by
      rw [hqp]; change sBr ((q : K) ^ ((j + 2 : ℕ) : ℤ)) = _; rw [qBr_eq_sBr]
    have hbr2 : sBr ((q : K) ^ 2 * u) = qBr q (j + 3) := by
      rw [hq2p]; change sBr ((q : K) ^ ((j + 3 : ℕ) : ℤ)) = _; rw [qBr_eq_sBr]
    have hjne : j ≠ 0 := by omega
    have hβeq : (awC0 q tj₁ tj₂ tj₃ tk * chi q j - T q * awB0 q tj₁ tj₂ tj₃ tk) /
        (chi q j ^ 2 - T q ^ 2) = β := by simp [β, awDiagB, hjne]
    have hprev_eq : -(Delta q) * awP4 q tj₁ tj₂ j * awP4 q tj₃ tk j /
        (qBr q j ^ 2 * qBr q (j + 1)) = -(Delta q) * prevVal := by
      simp only [prevVal, awRhoNum]; ring
    have hnext_eq : Delta q * qBr q (j + 3) * (awP4 q tj₁ tj₂ ((j : ℤ) + 2) * awP4 q tj₃ tk ((j : ℤ) + 2) /
        (qBr q (j + 2) ^ 2 * qBr q (j + 1) * qBr q (j + 3))) =
        Delta q * qBr q (j + 3) * nextVal := by
      simp only [nextVal, awRho, awRhoNum]
    have hP_prev1 := hP4_eq tj₁ tj₂ (j : ℤ)
    have hP_prev2 := hP4_eq tj₃ tk (j : ℤ)
    have hP_next1 := hP4_eq tj₁ tj₂ ((j : ℤ) + 2)
    have hP_next2 := hP4_eq tj₃ tk ((j : ℤ) + 2)
    rw [hqm, hqp] at hc
    rw [hP_prev1, hP_prev2, hP_next1, hP_next2,
      hchi_eq tj₁, hchi_eq tj₂, hchi_eq tj₃, hchi_eq tk, hchi_eq j, hT_eq, hbrq, hbrq2,
      ← hqm, hbrm, hbr0, ← hqp, hbrp, hbr2] at hc
    change -(Delta q) * awP4 q tj₁ tj₂ j * awP4 q tj₃ tk j / (qBr q j ^ 2 * qBr q (j + 1)) +
        Delta q * qBr q (j + 3) * (awP4 q tj₁ tj₂ ((j : ℤ) + 2) * awP4 q tj₃ tk ((j : ℤ) + 2) /
          (qBr q (j + 2) ^ 2 * qBr q (j + 1) * qBr q (j + 3))) +
        tq q ^ 2 * chi q j * ((awC0 q tj₁ tj₂ tj₃ tk * chi q j - T q * awB0 q tj₁ tj₂ tj₃ tk) /
          (chi q j ^ 2 - T q ^ 2)) ^ 2 =
      tq q ^ 2 * (T q ^ 2 * chi q j + awC0 q tj₁ tj₂ tj₃ tk *
        ((awC0 q tj₁ tj₂ tj₃ tk * chi q j - T q * awB0 q tj₁ tj₂ tj₃ tk) /
          (chi q j ^ 2 - T q ^ 2)) - T q * awA0 q tj₁ tj₂ tj₃ tk) at hc
    rwa [hβeq, hprev_eq, hnext_eq] at hc
  have hscOm : (q : K) * awA0 q tj₁ tj₂ tj₃ tk * chi q j +
      (q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk * β +
      (q : K) * awC0 q tj₁ tj₂ tj₃ tk * δ -
      (q : K) ^ 2 * chi q j ^ 2 -
      ((q : K) ^ 2)⁻¹ * β ^ 2 -
      (q : K) ^ 2 * δ ^ 2 -
      (q : K) * chi q j * β * δ +
      (-(u⁻¹) * prevVal) + (u * qBr q (j + 3) * nextVal) =
      awOmegaVal q tj₁ tj₂ tj₃ tk := by
    have hc := aw_om_diag_core hq0 hz₁ hz₂ hz₃ hzₖ hu hT_sMu hbm hb0 hbp hb2
    dsimp only at hc
    have hbrm : sBr ((q : K)⁻¹ * u) = qBr q j := by rw [hqm, qBr_eq_sBr]
    have hbr0 : sBr u = qBr q (j + 1) := by
      change sBr ((q : K) ^ ((j + 1 : ℕ) : ℤ)) = _; rw [qBr_eq_sBr]
    have hbrp : sBr ((q : K) * u) = qBr q (j + 2) := by
      rw [hqp]; change sBr ((q : K) ^ ((j + 2 : ℕ) : ℤ)) = _; rw [qBr_eq_sBr]
    have hbr2 : sBr ((q : K) ^ 2 * u) = qBr q (j + 3) := by
      rw [hq2p]; change sBr ((q : K) ^ ((j + 3 : ℕ) : ℤ)) = _; rw [qBr_eq_sBr]
    have hjne : j ≠ 0 := by omega
    have hβeq : (awC0 q tj₁ tj₂ tj₃ tk * chi q j - T q * awB0 q tj₁ tj₂ tj₃ tk) /
        (chi q j ^ 2 - T q ^ 2) = β := by simp [β, awDiagB, hjne]
    have hWp_eq : (q : K) ^ 2 * u ^ 2 - ((q : K) ^ 2)⁻¹ = u * qBr q (j + 3) := by
      rw [← hbr2]; simp only [sBr]; field_simp [hq0, hu]
    have hprev_eq : -(u⁻¹) * awP4 q tj₁ tj₂ j * awP4 q tj₃ tk j /
        (qBr q j ^ 2 * qBr q (j + 1)) = -(u⁻¹) * prevVal := by
      simp only [prevVal, awRhoNum]; ring
    have hnext_eq : u * qBr q (j + 3) * (awP4 q tj₁ tj₂ ((j : ℤ) + 2) * awP4 q tj₃ tk ((j : ℤ) + 2) /
        (qBr q (j + 2) ^ 2 * qBr q (j + 1) * qBr q (j + 3))) =
        u * qBr q (j + 3) * nextVal := by
      simp only [nextVal, awRho, awRhoNum]
    have hP_prev1 := hP4_eq tj₁ tj₂ (j : ℤ)
    have hP_prev2 := hP4_eq tj₃ tk (j : ℤ)
    have hP_next1 := hP4_eq tj₁ tj₂ ((j : ℤ) + 2)
    have hP_next2 := hP4_eq tj₃ tk ((j : ℤ) + 2)
    rw [hqm, hqp] at hc
    rw [hP_prev1, hP_prev2, hP_next1, hP_next2,
      hchi_eq tj₁, hchi_eq tj₂, hchi_eq tj₃, hchi_eq tk, hchi_eq j, hT_eq,
      ← hqm, hbrm, hbr0, ← hqp, hbrp, hbr2, hWp_eq] at hc
    change (q : K) * awA0 q tj₁ tj₂ tj₃ tk * chi q j +
        (q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk *
          ((awC0 q tj₁ tj₂ tj₃ tk * chi q j - T q * awB0 q tj₁ tj₂ tj₃ tk) / (chi q j ^ 2 - T q ^ 2)) +
        (q : K) * awC0 q tj₁ tj₂ tj₃ tk *
          ((awC0 q tj₁ tj₂ tj₃ tk - chi q j *
            ((awC0 q tj₁ tj₂ tj₃ tk * chi q j - T q * awB0 q tj₁ tj₂ tj₃ tk) / (chi q j ^ 2 - T q ^ 2))) / T q) -
        (q : K) ^ 2 * chi q j ^ 2 -
        ((q : K) ^ 2)⁻¹ *
          ((awC0 q tj₁ tj₂ tj₃ tk * chi q j - T q * awB0 q tj₁ tj₂ tj₃ tk) / (chi q j ^ 2 - T q ^ 2)) ^ 2 -
        (q : K) ^ 2 *
          ((awC0 q tj₁ tj₂ tj₃ tk - chi q j *
            ((awC0 q tj₁ tj₂ tj₃ tk * chi q j - T q * awB0 q tj₁ tj₂ tj₃ tk) / (chi q j ^ 2 - T q ^ 2))) / T q) ^ 2 -
        (q : K) * chi q j *
          ((awC0 q tj₁ tj₂ tj₃ tk * chi q j - T q * awB0 q tj₁ tj₂ tj₃ tk) / (chi q j ^ 2 - T q ^ 2)) *
          ((awC0 q tj₁ tj₂ tj₃ tk - chi q j *
            ((awC0 q tj₁ tj₂ tj₃ tk * chi q j - T q * awB0 q tj₁ tj₂ tj₃ tk) / (chi q j ^ 2 - T q ^ 2))) / T q) +
        (-(u⁻¹) * awP4 q tj₁ tj₂ j * awP4 q tj₃ tk j / (qBr q j ^ 2 * qBr q (j + 1))) +
        (u * qBr q (j + 3) * (awP4 q tj₁ tj₂ ((j : ℤ) + 2) * awP4 q tj₃ tk ((j : ℤ) + 2) /
          (qBr q (j + 2) ^ 2 * qBr q (j + 1) * qBr q (j + 3)))) =
      awOmegaVal q tj₁ tj₂ tj₃ tk at hc
    rwa [hβeq, hprev_eq, hnext_eq] at hc
  -- Weight identities for `(3b)` and `(4.17)`.
  have hEp : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (j + 2) - 2 * chi q j =
      Delta q * qBr q (j + 3) := by
    have e1 : (q : K) ^ (((j + 2 : ℕ) : ℤ) + 1) = (q : K) ^ 2 * u := by
      simp only [u]; rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; omega
    have e2 : (q : K) ^ ((j + 3 : ℕ) : ℤ) = (q : K) ^ 2 * u := by
      simp only [u]; rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; omega
    simp only [chi, mu, Delta, qBr, qBrZ, zpow_neg, e1, e2, Nat.cast_ofNat, zpow_ofNat]
    change ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * ((q : K) ^ 2 * u + ((q : K) ^ 2 * u)⁻¹) -
      2 * (u + u⁻¹) = ((q : K) ^ 2 - ((q : K) ^ 2)⁻¹) * ((q : K) ^ 2 * u - ((q : K) ^ 2 * u)⁻¹)
    field_simp [hq0, hu]; ring
  have hEm : 2 ≤ j → ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (j - 2) - 2 * chi q j =
      -(Delta q) * qBr q (j - 1) := fun h2j => by
    have e0 : (q : K) ^ (((j - 2 : ℕ) : ℤ) + 1) = ((q : K) ^ 2)⁻¹ * u := by
      simp only [u]; rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq0]; congr 1; omega
    have e2 : (q : K) ^ ((j - 1 : ℕ) : ℤ) = ((q : K) ^ 2)⁻¹ * u := by
      simp only [u]; rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq0]; congr 1; omega
    simp only [chi, mu, Delta, qBr, qBrZ, zpow_neg, e0, e2, Nat.cast_ofNat, zpow_ofNat]
    change ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * (((q : K) ^ 2)⁻¹ * u + (((q : K) ^ 2)⁻¹ * u)⁻¹) -
      2 * (u + u⁻¹) = -((q : K) ^ 2 - ((q : K) ^ 2)⁻¹) * (((q : K) ^ 2)⁻¹ * u - (((q : K) ^ 2)⁻¹ * u)⁻¹)
    field_simp [hq0, hu]; ring
  have hWp : -(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 + (q : K) * chi q j * (q : K) ^ ((j : ℤ) + 2) =
      u * qBr q (j + 3) := by
    have e1 : (q : K) ^ ((j : ℤ) + 2) = (q : K) * u := by
      simp only [u]; rw [show (j : ℤ) + 2 = 1 + ((j : ℤ) + 1) by omega, zpow_add₀ hq0, zpow_one]
    have e2 : (q : K) ^ ((j + 3 : ℕ) : ℤ) = (q : K) ^ 2 * u := by
      simp only [u]; rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; omega
    simp only [chi, mu, qBr, qBrZ, zpow_neg, e1, e2]
    change -(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 + (q : K) * (u + u⁻¹) * ((q : K) * u) =
      u * ((q : K) ^ 2 * u - ((q : K) ^ 2 * u)⁻¹)
    field_simp [hq0, hu]; ring
  have hWm : -(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 + (q : K) * chi q j * ((q : K) ^ (j : ℤ))⁻¹ =
      -(u⁻¹) * qBr q (j - 1) := by
    have e1 : (q : K) ^ (j : ℤ) = (q : K)⁻¹ * u := by
      simp only [u]; rw [← zpow_neg_one, ← zpow_add₀ hq0]; congr 1; omega
    have e2 : (q : K) ^ ((j - 1 : ℕ) : ℤ) = ((q : K) ^ 2)⁻¹ * u := by
      simp only [u]; rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq0]; congr 1; omega
    simp only [chi, mu, qBr, qBrZ, zpow_neg, e1, e2]
    change -(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 + (q : K) * (u + u⁻¹) * ((q : K)⁻¹ * u)⁻¹ =
      -(u⁻¹) * (((q : K) ^ 2)⁻¹ * u - (((q : K) ^ 2)⁻¹ * u)⁻¹)
    field_simp [hq0, hu]; ring
  -- Form the 2×2 homogeneous linear system in `XL` and `XU`.
  set XL : R := qBr q (j - 1) • Lj - prevVal • e j
  set XU : R := Uj - nextVal • e j
  have heq1 : (-(Delta q)) • XL + (Delta q * qBr q (j + 3)) • XU = 0 := by
    have h3bj := congrArg (fun x => e j * x * e j) h3b
    have h1 : e j * (B * B * A) * e j = chi q j • (e j * (B * B) * e j) := by
      rw [mul_assoc (e j), mul_assoc (B * B), hA_mul j hj, mul_smul_comm, mul_smul_comm, ← mul_assoc]
    have h2 : e j * (A * (B * B)) * e j = chi q j • (e j * (B * B) * e j) := by
      rw [← mul_assoc (e j), he_mul_A j hj, smul_mul_assoc, smul_mul_assoc]
    have hAjj : e j * A * e j = chi q j • e j := by
      rw [he_mul_A j hj, smul_mul_assoc, he_self j hj]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      he_self j hj, h1, h2, hAjj, hBB, hBAB, hBjj] at h3bj
    have hLcoeff : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (if 2 ≤ j then chi q (j - 2) • Lj else 0) -
        chi q j • Lj - chi q j • Lj = (-(Delta q) * qBr q (j - 1)) • Lj := by
      by_cases h2j : 2 ≤ j
      · simp only [h2j, ↓reduceIte, smul_smul, ← sub_smul]; congr 1; rw [← hEm h2j]; ring
      · simp [Lj, h2j]
    have hUcoeff : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (j + 2) - chi q j - chi q j =
        Delta q * qBr q (j + 3) := by rw [← hEp]; ring
    have hBcoeff : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * (chi q j * β ^ 2) -
        chi q j * β ^ 2 - chi q j * β ^ 2 = tq q ^ 2 * chi q j * β ^ 2 := by
      rw [tq_eq]; field_simp [hq0]; ring
    have hLHS : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) •
          ((chi q j * β ^ 2) • e j + chi q (j + 2) • Uj +
            (if 2 ≤ j then chi q (j - 2) • Lj else 0)) -
        chi q j • (β ^ 2 • e j + Uj + Lj) - chi q j • (β ^ 2 • e j + Uj + Lj) =
        (-(Delta q) * qBr q (j - 1)) • Lj + (Delta q * qBr q (j + 3)) • Uj +
          (tq q ^ 2 * chi q j * β ^ 2) • e j := by
      have hsub1 : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • ((chi q j * β ^ 2) • e j) -
          chi q j • (β ^ 2 • e j) - chi q j • (β ^ 2 • e j) = (tq q ^ 2 * chi q j * β ^ 2) • e j := by
        simp only [smul_smul, ← sub_smul]; exact congrArg (· • e j) hBcoeff
      have hsub2 : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (chi q (j + 2) • Uj) -
          chi q j • Uj - chi q j • Uj = (Delta q * qBr q (j + 3)) • Uj := by
        simp only [smul_smul, ← sub_smul]; exact congrArg (· • Uj) hUcoeff
      simp only [smul_add]
      calc
        (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • ((chi q j * β ^ 2) • e j) +
            ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (chi q (j + 2) • Uj) +
            ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (if 2 ≤ j then chi q (j - 2) • Lj else 0)) -
          (chi q j • (β ^ 2 • e j) + chi q j • Uj + chi q j • Lj) -
          (chi q j • (β ^ 2 • e j) + chi q j • Uj + chi q j • Lj)
            = (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (if 2 ≤ j then chi q (j - 2) • Lj else 0) -
                chi q j • Lj - chi q j • Lj) +
              (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (chi q (j + 2) • Uj) - chi q j • Uj - chi q j • Uj) +
              (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • ((chi q j * β ^ 2) • e j) -
                chi q j • (β ^ 2 • e j) - chi q j • (β ^ 2 • e j)) := by abel
        _ = _ := by rw [hLcoeff, hsub2, hsub1]
    have hRHS : tq q ^ 2 • (T q ^ 2 • (chi q j • e j) + awC0 q tj₁ tj₂ tj₃ tk • (β • e j) -
        (T q * awA0 q tj₁ tj₂ tj₃ tk) • e j) =
        (tq q ^ 2 * (T q ^ 2 * chi q j + awC0 q tj₁ tj₂ tj₃ tk * β - T q * awA0 q tj₁ tj₂ tj₃ tk)) • e j := by
      simp only [smul_smul, ← add_smul, ← sub_smul]
    rw [hLHS, hRHS, ← hsc3b] at h3bj
    simp only [XL, XU, smul_sub, smul_smul]
    have hsub := sub_eq_zero.mpr h3bj
    rw [add_smul, add_smul] at hsub
    calc
      (-(Delta q) * qBr q (j - 1)) • Lj - (-(Delta q) * prevVal) • e j +
          ((Delta q * qBr q (j + 3)) • Uj - (Delta q * qBr q (j + 3) * nextVal) • e j)
          = ((-(Delta q) * qBr q (j - 1)) • Lj + (Delta q * qBr q (j + 3)) • Uj +
              (tq q ^ 2 * chi q j * β ^ 2) • e j) -
            ((-(Delta q) * prevVal) • e j + (Delta q * qBr q (j + 3) * nextVal) • e j +
              (tq q ^ 2 * chi q j * β ^ 2) • e j) := by abel
      _ = 0 := hsub
  have heq2 : (-(u⁻¹)) • XL + (u * qBr q (j + 3)) • XU = 0 := by
    have h417j := congrArg (fun x => e j * x * e j) h417
    have hAjj : e j * A * e j = chi q j • e j := by
      rw [he_mul_A j hj, smul_mul_assoc, he_self j hj]
    have hAA : e j * (A * A) * e j = chi q j ^ 2 • e j := by
      rw [← mul_assoc (e j), he_mul_A j hj, smul_mul_assoc, he_mul_A j hj, smul_mul_assoc,
        smul_mul_assoc, he_self j hj, smul_smul, pow_two]
    simp only [awOmega, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, he_self j hj, hAjj, hBjj, hDjj, hAA, hBB, hDD, hABD] at h417j
    have hLHS : ((q : K) * awA0 q tj₁ tj₂ tj₃ tk) • (chi q j • e j) +
          ((q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk) • (β • e j) +
          ((q : K) * awC0 q tj₁ tj₂ tj₃ tk) • (δ • e j) -
          (q : K) ^ 2 • (chi q j ^ 2 • e j) -
          ((q : K) ^ 2)⁻¹ • (β ^ 2 • e j + Uj + Lj) -
          (q : K) ^ 2 • (δ ^ 2 • e j + Uj + Lj) -
          (q : K) • ((chi q j * β * δ) • e j - (chi q j * (q : K) ^ ((j : ℤ) + 2)) • Uj -
            (chi q j * ((q : K) ^ (j : ℤ))⁻¹) • Lj) =
        ((q : K) * awA0 q tj₁ tj₂ tj₃ tk * chi q j +
          (q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk * β +
          (q : K) * awC0 q tj₁ tj₂ tj₃ tk * δ -
          (q : K) ^ 2 * chi q j ^ 2 -
          ((q : K) ^ 2)⁻¹ * β ^ 2 -
          (q : K) ^ 2 * δ ^ 2 -
          (q : K) * chi q j * β * δ) • e j +
        (-(u⁻¹) * qBr q (j - 1)) • Lj + (u * qBr q (j + 3)) • Uj := by
      rw [← hWp, ← hWm]
      simp only [smul_add, smul_sub, smul_smul, add_smul, sub_smul, neg_smul]
      have h1 : (q : K) * (chi q j * (q : K) ^ ((j : ℤ) + 2)) =
          (q : K) * chi q j * (q : K) ^ ((j : ℤ) + 2) := by ring
      have h2 : (q : K) * (chi q j * ((q : K) ^ (j : ℤ))⁻¹) =
          (q : K) * chi q j * ((q : K) ^ (j : ℤ))⁻¹ := by ring
      have h6 : (q : K) * (chi q j * β * δ) = (q : K) * chi q j * β * δ := by ring
      rw [h1, h2, h6]
      abel
    have hsub := sub_eq_zero.mpr h417j
    have hrew_sub : ((q : K) * awA0 q tj₁ tj₂ tj₃ tk * chi q j +
          (q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk * β +
          (q : K) * awC0 q tj₁ tj₂ tj₃ tk * δ -
          (q : K) ^ 2 * chi q j ^ 2 -
          ((q : K) ^ 2)⁻¹ * β ^ 2 -
          (q : K) ^ 2 * δ ^ 2 -
          (q : K) * chi q j * β * δ) • e j +
        (-(u⁻¹) * qBr q (j - 1)) • Lj + (u * qBr q (j + 3)) • Uj -
        awOmegaVal q tj₁ tj₂ tj₃ tk • e j = 0 := by
      rw [← hLHS]; exact hsub
    rw [← hscOm, add_smul, add_smul] at hrew_sub
    simp only [XL, XU, smul_sub, smul_smul]
    calc
      (-(u⁻¹) * qBr q (j - 1)) • Lj - (-(u⁻¹) * prevVal) • e j +
          ((u * qBr q (j + 3)) • Uj - (u * qBr q (j + 3) * nextVal) • e j)
          = (((q : K) * awA0 q tj₁ tj₂ tj₃ tk * chi q j +
                (q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk * β +
                (q : K) * awC0 q tj₁ tj₂ tj₃ tk * δ -
                (q : K) ^ 2 * chi q j ^ 2 -
                ((q : K) ^ 2)⁻¹ * β ^ 2 -
                (q : K) ^ 2 * δ ^ 2 -
                (q : K) * chi q j * β * δ) • e j +
              (-(u⁻¹) * qBr q (j - 1)) • Lj + (u * qBr q (j + 3)) • Uj) -
            (((q : K) * awA0 q tj₁ tj₂ tj₃ tk * chi q j +
                (q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk * β +
                (q : K) * awC0 q tj₁ tj₂ tj₃ tk * δ -
                (q : K) ^ 2 * chi q j ^ 2 -
                ((q : K) ^ 2)⁻¹ * β ^ 2 -
                (q : K) ^ 2 * δ ^ 2 -
                (q : K) * chi q j * β * δ) • e j +
              (-(u⁻¹) * prevVal) • e j + (u * qBr q (j + 3) * nextVal) • e j) := by abel
      _ = 0 := hrew_sub
  -- Solve the 2×2 system: determinant `-(Delta q * qBr q (j + 3) * qBr q (j + 1)) ≠ 0`.
  have hbr1 : qBr q (j + 1) ≠ 0 := qBr_ne_zero hq (by omega)
  have hbr3 : qBr q (j + 3) ≠ 0 := qBr_ne_zero hq (by omega)
  have hu_diff : u - u⁻¹ = qBr q (j + 1) := by
    simp only [u, qBr, qBrZ, zpow_neg, Nat.cast_add, Nat.cast_one]
  have hXU : XU = 0 := by
    have hcomb := congrArg (u⁻¹ • ·) heq1
    have hcomb2 := congrArg (Delta q • ·) heq2
    have hsub : Delta q • ((-(u⁻¹)) • XL + (u * qBr q (j + 3)) • XU) -
        u⁻¹ • ((-(Delta q)) • XL + (Delta q * qBr q (j + 3)) • XU) = 0 := by
      rw [heq2, heq1, smul_zero, smul_zero, sub_zero]
    have hsimp : Delta q • ((-(u⁻¹)) • XL + (u * qBr q (j + 3)) • XU) -
        u⁻¹ • ((-(Delta q)) • XL + (Delta q * qBr q (j + 3)) • XU) =
        (Delta q * qBr q (j + 3) * qBr q (j + 1)) • XU := by
      simp only [smul_add, smul_smul]
      have c1 : Delta q * -u⁻¹ = u⁻¹ * -Delta q := by ring
      rw [c1]
      calc
        (u⁻¹ * -Delta q) • XL + (Delta q * (u * qBr q (j + 3))) • XU -
            ((u⁻¹ * -Delta q) • XL + (u⁻¹ * (Delta q * qBr q (j + 3))) • XU)
            = (Delta q * (u * qBr q (j + 3)) - u⁻¹ * (Delta q * qBr q (j + 3))) • XU := by
              rw [sub_smul]; abel
        _ = (Delta q * qBr q (j + 3) * qBr q (j + 1)) • XU := by
              congr 1; rw [← hu_diff]; ring
    rw [hsimp] at hsub
    exact (smul_eq_zero.mp hsub).resolve_left (mul_ne_zero (mul_ne_zero hD hbr3) hbr1)
  have hXL : XL = 0 := by
    rw [hXU, smul_zero, add_zero] at heq1
    exact (smul_eq_zero.mp heq1).resolve_left (neg_ne_zero.mpr hD)
  exact ⟨sub_eq_zero.mp hXU, sub_eq_zero.mp hXL⟩

/-- Exact 2×2 corner elimination at `j = 0, tk = 0, tj₁ = tj₂ = t, tj₃ = s` when `d' = 0`:
1. `(tq^2 * qBr 3) • U_0 = -(((chi t ^ 2 - T ^ 2) / T ^ 2) * (chi s - chi 2) * (chi s - chi 0)) • e_0`.
2. When `s = 2` (so `U_0 = 0`), `B_00 + D_00 = (chi(t+2) + mu(t-1)) • e_0` and
   `(B_00 - chi(t+2) • e_0) * (B_00 - mu(t-1) • e_0) = 0`. -/
theorem aw_corner_elim_zero_tk0_of_d'_zero {q : Kˣ} (hq : NotRootOfUnity q)
    (h2_ne : (2 : K) ≠ 0) (t tj₃ : ℕ) (A B D : R)
    (h16 : A + (Delta q)⁻¹ • qComm q B D = (awA0 q t t tj₃ 0 / T q) • (1 : R))
    (h17 : B + (Delta q)⁻¹ • qComm q D A = (awB0 q t t tj₃ 0 / T q) • (1 : R))
    (h18 : D + (Delta q)⁻¹ • qComm q A B = (awC0 q t t tj₃ 0 / T q) • (1 : R))
    (h417 : awOmega q (awA0 q t t tj₃ 0) (awB0 q t t tj₃ 0) (awC0 q t t tj₃ 0)
      A B D = awOmegaVal q t t tj₃ 0 • (1 : R))
    (s : Finset ℕ) (hs : s.Nonempty)
    (hspecA : Polynomial.aeval A (splitPoly s (chi q)) = 0)
    (h0s : 0 ∈ s) :
    let e : ℕ → R := fun n => if n ∈ s then lagrangeIdem s (chi q) A n else 0
    let U0 := e 0 * B * e 2 * B * e 0
    let B00 := e 0 * B * e 0
    let D00 := e 0 * D * e 0
    (tq q * qBr q 3) • U0 =
      -(((chi q t ^ 2 - T q ^ 2) / T q ^ 2) * (chi q tj₃ - chi q 2) * (chi q tj₃ - chi q 0)) • e 0 ∧
    (tj₃ = 2 →
      U0 = 0 ∧
      B00 + D00 = (chi q (t + 2) + mu q ((t : ℤ) - 1)) • e 0 ∧
      (B00 - chi q (t + 2) • e 0) * (B00 - mu q ((t : ℤ) - 1) • e 0) = 0) := by
  dsimp only
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hT : T q ≠ 0 := T_ne_zero hq
  have hD : Delta q ≠ 0 := Delta_ne_zero hq
  have htq : tq q ≠ 0 := tq_ne_zero hq
  have hchi_inj : Set.InjOn (chi q) (s : Set ℕ) := Set.injOn_of_injective (chi_injective hq)
  let e : ℕ → R := fun n => if n ∈ s then lagrangeIdem s (chi q) A n else 0
  have he_self : ∀ n ∈ s, e n * e n = e n := fun n hn => by
    simp only [e, hn, ↓reduceIte]; exact lagrangeIdem_mul_self hchi_inj hspecA hn
  have he_ne : ∀ n₁ n₂, n₁ ≠ n₂ → e n₁ * e n₂ = 0 := fun n₁ n₂ hne => by
    by_cases h1 : n₁ ∈ s <;> by_cases h2 : n₂ ∈ s
    · simp only [e, h1, h2, ↓reduceIte]; exact lagrangeIdem_mul_of_ne hchi_inj hspecA h2 hne
    · simp [e, h1, h2]
    · simp [e, h1, h2]
    · simp [e, h1, h2]
  have hsum_e : ∑ n ∈ s, e n = 1 := by
    rw [Finset.sum_congr rfl fun n hn => ite_eq_left hn]
    exact sum_lagrangeIdem hchi_inj hs
  have hA_mul : ∀ n ∈ s, A * e n = chi q n • e n := fun n hn => by
    simp only [e, hn, ↓reduceIte]; exact mul_lagrangeIdem hchi_inj hspecA
  have he_mul_A : ∀ n ∈ s, e n * A = chi q n • e n := fun n hn => by
    simp only [e, hn, ↓reduceIte]; exact lagrangeIdem_mul hchi_inj hspecA
  have h3a := aw_elim_3a hq (awB0 q t t tj₃ 0) (awC0 q t t tj₃ 0) A B D h17 h18
  have hB_off0 : ∀ n ∈ s, n ≠ 0 → n ≠ 2 → e 0 * B * e n = 0 := by
    intro n hn h0 h2
    have hproj := congrArg (fun x => e 0 * x * e n) h3a
    have hABA : e 0 * (A * B * A) * e n = (chi q 0 * chi q n) • (e 0 * B * e n) := by
      calc
        e 0 * (A * B * A) * e n = (e 0 * A) * B * (A * e n) := by simp only [mul_assoc]
        _ = (chi q 0 * chi q n) • (e 0 * B * e n) := by
          rw [he_mul_A 0 h0s, hA_mul n hn, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
          congr 1; ring
    have hBA2 : e 0 * (B * (A * A)) * e n = (chi q n * chi q n) • (e 0 * B * e n) := by
      calc
        e 0 * (B * (A * A)) * e n = e 0 * B * (A * (A * e n)) := by simp only [mul_assoc]
        _ = (chi q n * chi q n) • (e 0 * B * e n) := by
          rw [hA_mul n hn, mul_smul_comm, hA_mul n hn, mul_smul_comm, mul_smul_comm, smul_smul]
    have hA2B : e 0 * (A * A * B) * e n = (chi q 0 * chi q 0) • (e 0 * B * e n) := by
      calc
        e 0 * (A * A * B) * e n = ((e 0 * A) * A) * B * e n := by simp only [mul_assoc]
        _ = (chi q 0 * chi q 0) • (e 0 * B * e n) := by
          simp only [he_mul_A 0 h0s, smul_mul_assoc, smul_smul]
    have hAe : e 0 * A * e n = 0 := by
      rw [he_mul_A 0 h0s, smul_mul_assoc, he_ne 0 n h0.symm, smul_zero]
    have h1e : e 0 * (1 : R) * e n = 0 := by rw [mul_one, he_ne 0 n h0.symm]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hABA, hBA2, hA2B,
      hAe, h1e, smul_zero, add_zero, sub_zero] at hproj
    have hcoeff : (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * (chi q 0 * chi q n) -
        chi q n ^ 2 - chi q 0 ^ 2 - tq q ^ 2 * T q ^ 2) • (e 0 * B * e n) = 0 := by
      have hsub := sub_eq_zero.mpr hproj
      simp only [smul_smul, ← sub_smul] at hsub
      convert hsub using 2; ring
    have hc_ne : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * (chi q 0 * chi q n) -
        chi q n ^ 2 - chi q 0 ^ 2 - tq q ^ 2 * T q ^ 2 ≠ 0 := by
      have hne' := aw_tridiag_coeff_ne_zero hq (a := 0) (b := n) h0.symm h2.symm (by omega)
      intro hc; apply hne'; linear_combination hc
    exact (smul_eq_zero.mp hcoeff).resolve_left hc_ne
  -- Corner projections of `D` from `(2.18)`.
  have hD_eq : D = (awC0 q t t tj₃ 0 / T q) • 1 - (Delta q)⁻¹ • qComm q A B := by
    rw [← h18]; abel
  have hD_proj : ∀ n₁ ∈ s, ∀ n₂ ∈ s,
      e n₁ * D * e n₂ = (if n₁ = n₂ then (awC0 q t t tj₃ 0 / T q) • e n₁ else 0) -
        ((Delta q)⁻¹ * ((q : K) * chi q n₁ - (q : K)⁻¹ * chi q n₂)) • (e n₁ * B * e n₂) := by
    intro n₁ hn₁ n₂ hn₂
    have hqC : e n₁ * qComm q A B * e n₂ =
        ((q : K) * chi q n₁ - (q : K)⁻¹ * chi q n₂) • (e n₁ * B * e n₂) := by
      simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      have h1 : e n₁ * (A * B) * e n₂ = chi q n₁ • (e n₁ * B * e n₂) := by
        rw [← mul_assoc (e n₁), he_mul_A n₁ hn₁, smul_mul_assoc, smul_mul_assoc]
      have h2 : e n₁ * (B * A) * e n₂ = chi q n₂ • (e n₁ * B * e n₂) := by
        rw [mul_assoc (e n₁), mul_assoc B, hA_mul n₂ hn₂, mul_smul_comm, mul_smul_comm, ← mul_assoc]
      rw [h1, h2, smul_smul, smul_smul, ← sub_smul]
    rw [hD_eq]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hqC, smul_smul]
    congr 1
    by_cases h12 : n₁ = n₂
    · subst h12; rw [ite_eq_left rfl, he_self n₁ hn₁]
    · rw [ite_eq_right h12, he_ne n₁ n₂ h12, smul_zero]
  have hq2_ne : -1 + (q : K) ^ 2 ≠ 0 := by
    intro h; exact hq 2 (by omega) (by linear_combination h)
  have hq4_ne : -1 + (q : K) ^ 4 ≠ 0 := by
    intro h; exact hq 4 (by omega) (by linear_combination h)
  have hD_02 : 2 ∈ s → e 0 * D * e 2 = -(((q : K) ^ 2)⁻¹) • (e 0 * B * e 2) := fun h2s => by
    rw [hD_proj 0 h0s 2 h2s, ite_eq_right (by omega), zero_sub, ← neg_smul]; congr 1
    have hc0 : chi q 0 = (q : K) + (q : K)⁻¹ := by simp [chi, mu]
    have hc2 : chi q 2 = (q : K) ^ 3 + ((q : K) ^ 3)⁻¹ := by simp [chi, mu, zpow_neg]
    rw [hc0, hc2]; field_simp [hD, hq0]; rw [Delta_eq]; field_simp [hq0]; ring
  have hD_20 : 2 ∈ s → e 2 * D * e 0 = -((q : K) ^ 2) • (e 2 * B * e 0) := fun h2s => by
    rw [hD_proj 2 h2s 0 h0s, ite_eq_right (by omega), zero_sub, ← neg_smul]; congr 1
    have hc0 : chi q 0 = (q : K) + (q : K)⁻¹ := by simp [chi, mu]
    have hc2 : chi q 2 = (q : K) ^ 3 + ((q : K) ^ 3)⁻¹ := by simp [chi, mu, zpow_neg]
    rw [hc0, hc2]; field_simp [hD, hq0]; rw [Delta_eq]; field_simp [hq0]; ring
  have hB0_sum : ∀ f : ℕ → R, (∀ n ∈ s, n ≠ 0 → n ≠ 2 → f n = 0) →
      ∑ n ∈ s, f n = f 0 + if 2 ∈ s then f 2 else 0 := by
    intro f hf
    let s2 : Finset ℕ := s.filter (fun n => n = 0 ∨ n = 2)
    have hsub : ∑ n ∈ s, f n = ∑ n ∈ s2, f n := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ s) fun n hn hnot => ?_
      simp only [s2, Finset.mem_filter, not_and, not_or] at hnot
      exact hf n hn (hnot hn).1 (hnot hn).2
    rw [hsub]
    by_cases h2s : 2 ∈ s
    · have hs2 : s2 = {0, 2} := by
        ext n; simp only [s2, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (rfl | rfl) <;> [exact ⟨h0s, Or.inl rfl⟩; exact ⟨h2s, Or.inr rfl⟩]
      rw [hs2, Finset.sum_pair (by omega), ite_eq_left h2s]
    · have hs2 : s2 = {0} := by
        ext n; simp only [s2, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hn, rfl | rfl⟩; rfl; exact (h2s hn).elim
        · rintro rfl; exact ⟨h0s, Or.inl rfl⟩
      rw [hs2, Finset.sum_singleton, ite_eq_right h2s, add_zero]
  -- Define `β`, `N0`, `U0` and express `B00`, `D00`.
  have hB0C0 : awB0 q t t tj₃ 0 = awC0 q t t tj₃ 0 := by simp [awB0, awC0]
  set β : K := awC0 q t t tj₃ 0 / (2 * T q)
  let B00 : R := e 0 * B * e 0
  let D00 : R := e 0 * D * e 0
  let N0 : R := B00 - β • e 0
  let U0 : R := e 0 * B * e 2 * B * e 0
  have hBD_sum : B00 + D00 = (awC0 q t t tj₃ 0 / T q) • e 0 := by
    have hD0 := hD_proj 0 h0s 0 h0s
    rw [ite_eq_left rfl] at hD0
    have hsc : (Delta q)⁻¹ * ((q : K) * chi q 0 - (q : K)⁻¹ * chi q 0) = 1 := by
      have hc0 : chi q 0 = T q := rfl
      rw [hc0, Delta_eq_tq_mul_T]; field_simp [hT, htq]; rw [tq_eq]; field_simp [hq0]
    rw [hsc, one_smul] at hD0
    change e 0 * B * e 0 + e 0 * D * e 0 = _
    rw [hD0]; abel
  have hB00_eq : B00 = β • e 0 + N0 := by simp [N0]
  have hD00_eq : D00 = β • e 0 - N0 := by
    have h2β : 2 * β = awC0 q t t tj₃ 0 / T q := by simp only [β]; field_simp [h2_ne, hT]
    have hsub : D00 = (2 * β) • e 0 - B00 := by rw [h2β, ← hBD_sum]; abel
    rw [hsub, hB00_eq, two_mul, add_smul]; abel
  have heN : e 0 * N0 = N0 := by
    simp only [N0, B00, mul_sub, mul_smul_comm, ← mul_assoc, he_self 0 h0s]
  have hNe : N0 * e 0 = N0 := by
    simp only [N0, B00, sub_mul, smul_mul_assoc, mul_assoc, he_self 0 h0s]
  -- Equation (I) from `(2.16)` projected to `e 0`: `N0^2 + qBr 3 • U0 = (β^2 + T^2 - a0) • e 0`.
  have hBD_0 : e 0 * (B * D) * e 0 = (β ^ 2 • e 0 - N0 * N0) - ((q : K) ^ 2) • U0 := by
    have h1 : e 0 * (B * D) * e 0 = ∑ n ∈ s, (e 0 * B * e n) * (e n * D * e 0) := by
      calc
        e 0 * (B * D) * e 0 = e 0 * B * (∑ n ∈ s, e n) * D * e 0 := by
          rw [hsum_e, mul_one]; simp only [mul_assoc]
        _ = ∑ n ∈ s, (e 0 * B * e n) * (e n * D * e 0) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n hn => ?_
          calc
            e 0 * B * e n * D * e 0 = e 0 * B * (e n * e n) * D * e 0 := by rw [he_self n hn]
            _ = (e 0 * B * e n) * (e n * D * e 0) := by simp only [mul_assoc]
    rw [h1, hB0_sum _ (fun n hn h0 h2 => by rw [hB_off0 n hn h0 h2, zero_mul])]
    have hself : B00 * D00 = β ^ 2 • e 0 - N0 * N0 := by
      calc
        B00 * D00 = (β • e 0 + N0) * (β • e 0 - N0) := by rw [hB00_eq, hD00_eq]
        _ = (β • e 0) * (β • e 0) - (β • e 0) * N0 + (N0 * (β • e 0) - N0 * N0) := by
            rw [add_mul, mul_sub (β • e 0), mul_sub N0]
        _ = β ^ 2 • e 0 - N0 * N0 := by
            rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, he_self 0 h0s,
              heN, hNe, smul_smul, pow_two]; abel
    have hnext : (if 2 ∈ s then (e 0 * B * e 2) * (e 2 * D * e 0) else 0) = -((q : K) ^ 2) • U0 := by
      split_ifs with h2s
      · rw [hD_20 h2s, mul_smul_comm]; congr 1
        have h2 : (e 0 * B * e 2) * (e 2 * B * e 0) = U0 := by
          calc
            (e 0 * B * e 2) * (e 2 * B * e 0) = e 0 * B * (e 2 * e 2) * B * e 0 := by simp only [mul_assoc]
            _ = U0 := by rw [he_self 2 h2s]
        rw [h2]
      · simp [U0, e, h2s]
    change B00 * D00 + _ = _
    rw [hself, hnext, neg_smul, ← sub_eq_add_neg]
  have hDB_0 : e 0 * (D * B) * e 0 = (β ^ 2 • e 0 - N0 * N0) - (((q : K) ^ 2)⁻¹) • U0 := by
    have h1 : e 0 * (D * B) * e 0 = ∑ n ∈ s, (e 0 * D * e n) * (e n * B * e 0) := by
      calc
        e 0 * (D * B) * e 0 = e 0 * D * (∑ n ∈ s, e n) * B * e 0 := by
          rw [hsum_e, mul_one]; simp only [mul_assoc]
        _ = ∑ n ∈ s, (e 0 * D * e n) * (e n * B * e 0) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n hn => ?_
          calc
            e 0 * D * e n * B * e 0 = e 0 * D * (e n * e n) * B * e 0 := by rw [he_self n hn]
            _ = (e 0 * D * e n) * (e n * B * e 0) := by simp only [mul_assoc]
    rw [h1, hB0_sum _ (fun n hn h0 h2 => by
      rw [hD_proj 0 h0s n hn, ite_eq_right h0.symm, hB_off0 n hn h0 h2, smul_zero, sub_zero, zero_mul])]
    have hself : D00 * B00 = β ^ 2 • e 0 - N0 * N0 := by
      calc
        D00 * B00 = (β • e 0 - N0) * (β • e 0 + N0) := by rw [hB00_eq, hD00_eq]
        _ = (β • e 0) * (β • e 0) + (β • e 0) * N0 - (N0 * (β • e 0) + N0 * N0) := by
            rw [sub_mul, mul_add (β • e 0), mul_add N0]
        _ = β ^ 2 • e 0 - N0 * N0 := by
            rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, he_self 0 h0s,
              heN, hNe, smul_smul, pow_two]; abel
    have hnext : (if 2 ∈ s then (e 0 * D * e 2) * (e 2 * B * e 0) else 0) = -(((q : K) ^ 2)⁻¹) • U0 := by
      split_ifs with h2s
      · rw [hD_02 h2s, smul_mul_assoc]; congr 1
        have h2 : (e 0 * B * e 2) * (e 2 * B * e 0) = U0 := by
          calc
            (e 0 * B * e 2) * (e 2 * B * e 0) = e 0 * B * (e 2 * e 2) * B * e 0 := by simp only [mul_assoc]
            _ = U0 := by rw [he_self 2 h2s]
        rw [h2]
      · simp [U0, e, h2s]
    change D00 * B00 + _ = _
    rw [hself, hnext, neg_smul, ← sub_eq_add_neg]
  have hBB_0 : e 0 * (B * B) * e 0 = β ^ 2 • e 0 + (2 * β) • N0 + N0 * N0 + U0 := by
    have h1 : e 0 * (B * B) * e 0 = ∑ n ∈ s, (e 0 * B * e n) * (e n * B * e 0) := by
      calc
        e 0 * (B * B) * e 0 = e 0 * B * (∑ n ∈ s, e n) * B * e 0 := by
          rw [hsum_e, mul_one]; simp only [mul_assoc]
        _ = ∑ n ∈ s, (e 0 * B * e n) * (e n * B * e 0) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n hn => ?_
          calc
            e 0 * B * e n * B * e 0 = e 0 * B * (e n * e n) * B * e 0 := by rw [he_self n hn]
            _ = (e 0 * B * e n) * (e n * B * e 0) := by simp only [mul_assoc]
    rw [h1, hB0_sum _ (fun n hn h0 h2 => by rw [hB_off0 n hn h0 h2, zero_mul])]
    have hself : B00 * B00 = β ^ 2 • e 0 + (2 * β) • N0 + N0 * N0 := by
      rw [hB00_eq, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, he_self 0 h0s, heN, hNe, smul_smul, pow_two, two_mul, add_smul]; abel
    have hnext : (if 2 ∈ s then (e 0 * B * e 2) * (e 2 * B * e 0) else 0) = U0 := by
      split_ifs with h2s
      · calc
          (e 0 * B * e 2) * (e 2 * B * e 0) = e 0 * B * (e 2 * e 2) * B * e 0 := by simp only [mul_assoc]
          _ = U0 := by rw [he_self 2 h2s]
      · simp [U0, e, h2s]
    change B00 * B00 + _ = _
    rw [hself, hnext]
  have hDD_0 : e 0 * (D * D) * e 0 = β ^ 2 • e 0 - (2 * β) • N0 + N0 * N0 + U0 := by
    have h1 : e 0 * (D * D) * e 0 = ∑ n ∈ s, (e 0 * D * e n) * (e n * D * e 0) := by
      calc
        e 0 * (D * D) * e 0 = e 0 * D * (∑ n ∈ s, e n) * D * e 0 := by
          rw [hsum_e, mul_one]; simp only [mul_assoc]
        _ = ∑ n ∈ s, (e 0 * D * e n) * (e n * D * e 0) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n hn => ?_
          calc
            e 0 * D * e n * D * e 0 = e 0 * D * (e n * e n) * D * e 0 := by rw [he_self n hn]
            _ = (e 0 * D * e n) * (e n * D * e 0) := by simp only [mul_assoc]
    rw [h1, hB0_sum _ (fun n hn h0 h2 => by
      rw [hD_proj 0 h0s n hn, ite_eq_right h0.symm, hB_off0 n hn h0 h2, smul_zero, sub_zero, zero_mul])]
    have hself : D00 * D00 = β ^ 2 • e 0 - (2 * β) • N0 + N0 * N0 := by
      calc
        D00 * D00 = (β • e 0 - N0) * (β • e 0 - N0) := by rw [hD00_eq]
        _ = (β • e 0) * (β • e 0) - (β • e 0) * N0 - (N0 * (β • e 0) - N0 * N0) := by
            rw [sub_mul, mul_sub (β • e 0), mul_sub N0]
        _ = β ^ 2 • e 0 - (2 * β) • N0 + N0 * N0 := by
            rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, he_self 0 h0s,
              heN, hNe, smul_smul, pow_two, two_mul, add_smul]; abel
    have hnext : (if 2 ∈ s then (e 0 * D * e 2) * (e 2 * D * e 0) else 0) = U0 := by
      split_ifs with h2s
      · rw [hD_02 h2s, hD_20 h2s, smul_mul_assoc, mul_smul_comm, smul_smul]
        have hc : -(((q : K) ^ 2)⁻¹) * -((q : K) ^ 2) = 1 := by
          rw [neg_mul_neg, inv_mul_cancel₀ (pow_ne_zero 2 hq0)]
        rw [hc, one_smul]
        calc
          (e 0 * B * e 2) * (e 2 * B * e 0) = e 0 * B * (e 2 * e 2) * B * e 0 := by simp only [mul_assoc]
          _ = U0 := by rw [he_self 2 h2s]
      · simp [U0, e, h2s]
    change D00 * D00 + _ = _
    rw [hself, hnext]
  -- Extract Equation (I): `N0^2 + (qBr 3 / tq) • U0 = (β^2 + T^2 - awA0) • e 0`.
  have hEqI : N0 * N0 + (qBr q 3 / tq q) • U0 = (β ^ 2 + T q ^ 2 - awA0 q t t tj₃ 0) • e 0 := by
    have h16_0 := congrArg (fun x => e 0 * x * e 0) h16
    have hA00 : e 0 * A * e 0 = T q • e 0 := by
      rw [he_mul_A 0 h0s, smul_mul_assoc, he_self 0 h0s]; rfl
    set X0 : R := β ^ 2 • e 0 - N0 * N0
    have hBD_0' : e 0 * (B * D) * e 0 = X0 - ((q : K) ^ 2) • U0 := hBD_0
    have hDB_0' : e 0 * (D * B) * e 0 = X0 - (((q : K) ^ 2)⁻¹) • U0 := hDB_0
    simp only [qComm, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      he_self 0 h0s, hA00, hBD_0', hDB_0'] at h16_0
    have hmulT := congrArg (T q • ·) h16_0
    have hT_invD : T q * (Delta q)⁻¹ = (tq q)⁻¹ := by
      rw [Delta_eq_tq_mul_T]; field_simp [hT, htq]
    have hcoeff_U : (tq q)⁻¹ * ((q : K) * (q : K) ^ 2 - (q : K)⁻¹ * ((q : K) ^ 2)⁻¹) =
        qBr q 3 / tq q := by
      have hq3 : (q : K) * (q : K) ^ 2 - (q : K)⁻¹ * ((q : K) ^ 2)⁻¹ = qBr q 3 := by
        simp only [qBr, qBrZ, zpow_neg]
        change (q : K) * (q : K) ^ 2 - (q : K)⁻¹ * ((q : K) ^ 2)⁻¹ = (q : K) ^ 3 - ((q : K) ^ 3)⁻¹
        field_simp [hq0]
      rw [hq3, div_eq_inv_mul]
    have hcoeff_N : (tq q)⁻¹ * ((q : K) - (q : K)⁻¹) = 1 := by
      rw [← tq_eq, inv_mul_cancel₀ htq]
    have hT_div : T q * (awA0 q t t tj₃ 0 / T q) = awA0 q t t tj₃ 0 := mul_div_cancel₀ _ hT
    simp only [smul_add, smul_sub, smul_smul, hT_div] at hmulT
    have hmulT' : (T q ^ 2 + β ^ 2) • e 0 - N0 * N0 - (qBr q 3 / tq q) • U0 =
        awA0 q t t tj₃ 0 • e 0 := by
      have hL : (T q * T q) • e 0 +
          ((T q * ((Delta q)⁻¹ * (q : K))) • X0 - (T q * ((Delta q)⁻¹ * (q : K)) * (q : K) ^ 2) • U0 -
            ((T q * ((Delta q)⁻¹ * (q : K)⁻¹)) • X0 -
              (T q * ((Delta q)⁻¹ * (q : K)⁻¹) * ((q : K) ^ 2)⁻¹) • U0)) =
          (T q ^ 2 + β ^ 2) • e 0 - N0 * N0 - (qBr q 3 / tq q) • U0 := by
        have c1 : T q * ((Delta q)⁻¹ * (q : K)) = (tq q)⁻¹ * (q : K) := by rw [← mul_assoc, hT_invD]
        have c3 : T q * ((Delta q)⁻¹ * (q : K)⁻¹) = (tq q)⁻¹ * (q : K)⁻¹ := by rw [← mul_assoc, hT_invD]
        have hcN : (tq q)⁻¹ * (q : K) - (tq q)⁻¹ * (q : K)⁻¹ = 1 := by
          rw [← mul_sub, hcoeff_N]
        have hcU : (tq q)⁻¹ * (q : K) * (q : K) ^ 2 - (tq q)⁻¹ * (q : K)⁻¹ * ((q : K) ^ 2)⁻¹ =
            qBr q 3 / tq q := by
          rw [← hcoeff_U]; ring
        rw [c1, c3]
        have hstep1 : (T q * T q) • e 0 +
            (((tq q)⁻¹ * (q : K)) • X0 - ((tq q)⁻¹ * (q : K) * (q : K) ^ 2) • U0 -
              (((tq q)⁻¹ * (q : K)⁻¹) • X0 - ((tq q)⁻¹ * (q : K)⁻¹ * ((q : K) ^ 2)⁻¹) • U0)) =
            (T q ^ 2) • e 0 + ((tq q)⁻¹ * (q : K) - (tq q)⁻¹ * (q : K)⁻¹) • X0 -
              ((tq q)⁻¹ * (q : K) * (q : K) ^ 2 - (tq q)⁻¹ * (q : K)⁻¹ * ((q : K) ^ 2)⁻¹) • U0 := by
          module
        rw [hstep1, hcN, hcU, one_smul]
        simp only [X0]; module
      rw [← hL]
      simpa only [mul_assoc] using hmulT
    calc
      N0 * N0 + (qBr q 3 / tq q) • U0
          = ((T q ^ 2 + β ^ 2) • e 0 - ((T q ^ 2 + β ^ 2) • e 0 - N0 * N0 - (qBr q 3 / tq q) • U0)) := by abel
      _ = (T q ^ 2 + β ^ 2) • e 0 - awA0 q t t tj₃ 0 • e 0 := by rw [hmulT']
      _ = (β ^ 2 + T q ^ 2 - awA0 q t t tj₃ 0) • e 0 := by module
  -- Project `(4.17)` to `e 0` and substitute `N0 * N0` from `hEqI`.
  have hU0_eq : (tq q * qBr q 3) • U0 =
      -(((chi q t ^ 2 - T q ^ 2) / T q ^ 2) * (chi q tj₃ - chi q 2) * (chi q tj₃ - chi q 0)) • e 0 := by
    have h417_0 := congrArg (fun x => e 0 * x * e 0) h417
    have hA00 : e 0 * A * e 0 = T q • e 0 := by
      rw [he_mul_A 0 h0s, smul_mul_assoc, he_self 0 h0s]; rfl
    have hAA0 : e 0 * (A * A) * e 0 = T q ^ 2 • e 0 := by
      rw [← mul_assoc (e 0), he_mul_A 0 h0s, smul_mul_assoc, he_mul_A 0 h0s, smul_mul_assoc,
        smul_mul_assoc, he_self 0 h0s, smul_smul, pow_two]; rfl
    have hABD0 : e 0 * (A * B * D) * e 0 = T q • ((β ^ 2 • e 0 - N0 * N0) - ((q : K) ^ 2) • U0) := by
      calc
        e 0 * (A * B * D) * e 0 = (e 0 * A) * (B * D) * e 0 := by simp only [mul_assoc]
        _ = T q • (e 0 * (B * D) * e 0) := by
          rw [he_mul_A 0 h0s]; simp only [smul_mul_assoc, mul_assoc]; rfl
        _ = _ := by rw [hBD_0]
    simp only [awOmega, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      he_self 0 h0s, hA00, hAA0, hBB_0, hDD_0, hABD0, hB0C0] at h417_0
    rw [show e 0 * B * e 0 = B00 from rfl, show e 0 * D * e 0 = D00 from rfl, hB00_eq, hD00_eq] at h417_0
    have hN1_cancel : (q : K)⁻¹ * awC0 q t t tj₃ 0 - (q : K) * awC0 q t t tj₃ 0 -
        ((q : K) ^ 2)⁻¹ * (2 * β) + (q : K) ^ 2 * (2 * β) = 0 := by
      simp only [β]; field_simp [h2_ne, hT]; rw [T_eq]; field_simp [hq0]; ring
    have hN0_eq : N0 * N0 = (β ^ 2 + T q ^ 2 - awA0 q t t tj₃ 0) • e 0 - (qBr q 3 / tq q) • U0 := by
      rw [← hEqI]; abel
    have hLHS_col : ((q : K) * awA0 q t t tj₃ 0) • (T q • e 0) +
          ((q : K)⁻¹ * awC0 q t t tj₃ 0) • (β • e 0 + N0) +
          ((q : K) * awC0 q t t tj₃ 0) • (β • e 0 - N0) -
          (q : K) ^ 2 • (T q ^ 2 • e 0) -
          ((q : K) ^ 2)⁻¹ • (β ^ 2 • e 0 + (2 * β) • N0 + N0 * N0 + U0) -
          (q : K) ^ 2 • (β ^ 2 • e 0 - (2 * β) • N0 + N0 * N0 + U0) -
          (q : K) • (T q • (β ^ 2 • e 0 - N0 * N0 - (q : K) ^ 2 • U0)) =
        ((q : K) * awA0 q t t tj₃ 0 * T q + ((q : K)⁻¹ + (q : K)) * awC0 q t t tj₃ 0 * β -
          (q : K) ^ 2 * T q ^ 2 - (((q : K) ^ 2)⁻¹ + (q : K) ^ 2 + (q : K) * T q) * β ^ 2) • e 0 +
        (-(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 + (q : K) * T q) • (N0 * N0) +
        (-(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 + (q : K) * T q * (q : K) ^ 2) • U0 := by
      have h0N : ((q : K)⁻¹ * awC0 q t t tj₃ 0 - (q : K) * awC0 q t t tj₃ 0 -
          ((q : K) ^ 2)⁻¹ * (2 * β) + (q : K) ^ 2 * (2 * β)) • N0 = 0 := by
        rw [hN1_cancel, zero_smul]
      have hgen : ∀ (vE vN vN2 vU : R),
          ((q : K)⁻¹ * awC0 q t t tj₃ 0 - (q : K) * awC0 q t t tj₃ 0 -
            ((q : K) ^ 2)⁻¹ * (2 * β) + (q : K) ^ 2 * (2 * β)) • vN = 0 →
          ((q : K) * awA0 q t t tj₃ 0) • (T q • vE) +
            ((q : K)⁻¹ * awC0 q t t tj₃ 0) • (β • vE + vN) +
            ((q : K) * awC0 q t t tj₃ 0) • (β • vE - vN) -
            (q : K) ^ 2 • (T q ^ 2 • vE) -
            ((q : K) ^ 2)⁻¹ • (β ^ 2 • vE + (2 * β) • vN + vN2 + vU) -
            (q : K) ^ 2 • (β ^ 2 • vE - (2 * β) • vN + vN2 + vU) -
            (q : K) • (T q • (β ^ 2 • vE - vN2 - (q : K) ^ 2 • vU)) =
          ((q : K) * awA0 q t t tj₃ 0 * T q + ((q : K)⁻¹ + (q : K)) * awC0 q t t tj₃ 0 * β -
            (q : K) ^ 2 * T q ^ 2 - (((q : K) ^ 2)⁻¹ + (q : K) ^ 2 + (q : K) * T q) * β ^ 2) • vE +
          (-(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 + (q : K) * T q) • vN2 +
          (-(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 + (q : K) * T q * (q : K) ^ 2) • vU := by
        intro vE vN vN2 vU hv0
        conv_rhs => rw [← add_zero (_ + _ + _), ← hv0]
        module
      exact hgen (e 0) N0 (N0 * N0) U0 h0N
    rw [hLHS_col, hN0_eq] at h417_0
    have hwU : -(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 + (q : K) * T q * (q : K) ^ 2 -
        (-(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 + (q : K) * T q) * (qBr q 3 / tq q) =
        tq q * qBr q 3 := by
      have hq3 : qBr q 3 = (q : K) ^ 3 - ((q : K) ^ 3)⁻¹ := by simp [qBr, qBrZ, zpow_neg]
      field_simp [htq]; rw [hq3, T_eq, tq_eq]; field_simp [hq0]; ring
    have hconst : (q : K) * awA0 q t t tj₃ 0 * T q + ((q : K)⁻¹ + (q : K)) * awC0 q t t tj₃ 0 * β -
        (q : K) ^ 2 * T q ^ 2 - (((q : K) ^ 2)⁻¹ + (q : K) ^ 2 + (q : K) * T q) * β ^ 2 +
        (-(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 + (q : K) * T q) * (β ^ 2 + T q ^ 2 - awA0 q t t tj₃ 0) -
        awOmegaVal q t t tj₃ 0 =
        ((chi q t ^ 2 - T q ^ 2) / T q ^ 2) * (chi q tj₃ - chi q 2) * (chi q tj₃ - chi q 0) := by
      have hA0 : awA0 q t t tj₃ 0 = chi q t ^ 2 + chi q tj₃ * T q := by
        simp only [awA0]; change _ = chi q t ^ 2 + chi q tj₃ * chi q 0; ring
      have hC0 : awC0 q t t tj₃ 0 = chi q t * (chi q tj₃ + T q) := by
        simp only [awC0]; change _ = chi q t * (chi q tj₃ + chi q 0); ring
      have hOmV : awOmegaVal q t t tj₃ 0 =
          2 * chi q t ^ 2 + chi q tj₃ ^ 2 + chi q t ^ 2 * chi q tj₃ * T q := by
        simp only [awOmegaVal]; rw [show chi q 0 = T q from rfl]; ring
      have hchi2 : chi q 2 = (q : K) ^ 3 + ((q : K) ^ 3)⁻¹ := by simp [chi, mu, zpow_neg]
      have hchi0 : chi q 0 = T q := rfl
      simp only [β, hA0, hC0, hOmV, hchi2, hchi0]
      generalize chi q t = A1
      generalize chi q tj₃ = A3
      field_simp [h2_ne, hT]
      rw [T_eq]; field_simp [hq0]; ring
    have hsub := sub_eq_zero.mpr h417_0
    have hrew : ((q : K) * awA0 q t t tj₃ 0 * T q + ((q : K)⁻¹ + (q : K)) * awC0 q t t tj₃ 0 * β -
          (q : K) ^ 2 * T q ^ 2 - (((q : K) ^ 2)⁻¹ + (q : K) ^ 2 + (q : K) * T q) * β ^ 2) • e 0 +
        (-(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 + (q : K) * T q) •
          ((β ^ 2 + T q ^ 2 - awA0 q t t tj₃ 0) • e 0 - (qBr q 3 / tq q) • U0) +
        (-(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 + (q : K) * T q * (q : K) ^ 2) • U0 -
        awOmegaVal q t t tj₃ 0 • e 0 =
        (tq q * qBr q 3) • U0 +
        (((chi q t ^ 2 - T q ^ 2) / T q ^ 2) * (chi q tj₃ - chi q 2) * (chi q tj₃ - chi q 0)) • e 0 := by
      rw [← hwU, ← hconst]
      module
    rw [hrew] at hsub
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hsub
  refine ⟨hU0_eq, fun hs2 => ?_⟩
  subst hs2
  have hU0_zero : U0 = 0 := by
    simp only [sub_self, mul_zero, zero_mul, neg_zero, zero_smul] at hU0_eq
    exact (smul_eq_zero.mp hU0_eq).resolve_left (mul_ne_zero htq (qBr_ne_zero hq (by omega)))
  have hsum_val : awC0 q t t 2 0 / T q = chi q (t + 2) + mu q ((t : ℤ) - 1) := by
    let u : K := (q : K) ^ ((t : ℤ) + 1)
    have hu : u ≠ 0 := zpow_ne_zero _ hq0
    have ht2 : (q : K) ^ (((t + 2 : ℕ) : ℤ) + 1) = (q : K) ^ 2 * u := by
      simp only [u]; rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; omega
    have htm1 : (q : K) ^ ((t : ℤ) - 1) = ((q : K) ^ 2)⁻¹ * u := by
      simp only [u]; rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq0]; congr 1; omega
    have hct : chi q t = u + u⁻¹ := by rw [chi, mu, zpow_neg]
    have hct2 : chi q (t + 2) = (q : K) ^ 2 * u + ((q : K) ^ 2 * u)⁻¹ := by
      rw [chi, mu, zpow_neg, ht2]
    have hmtm1 : mu q ((t : ℤ) - 1) = ((q : K) ^ 2)⁻¹ * u + (((q : K) ^ 2)⁻¹ * u)⁻¹ := by
      rw [mu, zpow_neg, htm1]
    have hc2 : chi q 2 = (q : K) ^ 3 + ((q : K) ^ 3)⁻¹ := by simp [chi, mu, zpow_neg]
    have hc0 : chi q 0 = (q : K) + (q : K)⁻¹ := by simp [chi, mu]
    simp only [awC0, hct, hct2, hmtm1, hc2, hc0, T_eq]
    have hT' : (q : K) + (q : K)⁻¹ ≠ 0 := by rw [← T_eq]; exact hT
    have hq2p1 : (q : K) ^ 2 + 1 ≠ 0 := by
      intro h; apply hT'; field_simp [hq0]; linear_combination h
    field_simp [hq0, hu, hT', hq2p1]; ring
  have hprod_val : awA0 q t t 2 0 - T q ^ 2 = chi q (t + 2) * mu q ((t : ℤ) - 1) := by
    let u : K := (q : K) ^ ((t : ℤ) + 1)
    have hu : u ≠ 0 := zpow_ne_zero _ hq0
    have ht2 : (q : K) ^ (((t + 2 : ℕ) : ℤ) + 1) = (q : K) ^ 2 * u := by
      simp only [u]; rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; omega
    have htm1 : (q : K) ^ ((t : ℤ) - 1) = ((q : K) ^ 2)⁻¹ * u := by
      simp only [u]; rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq0]; congr 1; omega
    have hct : chi q t = u + u⁻¹ := by rw [chi, mu, zpow_neg]
    have hct2 : chi q (t + 2) = (q : K) ^ 2 * u + ((q : K) ^ 2 * u)⁻¹ := by
      rw [chi, mu, zpow_neg, ht2]
    have hmtm1 : mu q ((t : ℤ) - 1) = ((q : K) ^ 2)⁻¹ * u + (((q : K) ^ 2)⁻¹ * u)⁻¹ := by
      rw [mu, zpow_neg, htm1]
    have hc2 : chi q 2 = (q : K) ^ 3 + ((q : K) ^ 3)⁻¹ := by simp [chi, mu, zpow_neg]
    have hc0 : chi q 0 = (q : K) + (q : K)⁻¹ := by simp [chi, mu]
    simp only [awA0, hct, hct2, hmtm1, hc2, hc0, T_eq]
    field_simp [hq0, hu]; ring
  have hBD_sum2 : B00 + D00 = (chi q (t + 2) + mu q ((t : ℤ) - 1)) • e 0 := by
    rw [hBD_sum, hsum_val]
  have hquad : (B00 - chi q (t + 2) • e 0) * (B00 - mu q ((t : ℤ) - 1) • e 0) = 0 := by
    rw [hU0_zero, smul_zero, add_zero] at hEqI
    have h2β : 2 * β = chi q (t + 2) + mu q ((t : ℤ) - 1) := by
      rw [← hsum_val]; simp only [β]; field_simp [h2_ne, hT]
    have hB00_e : B00 * e 0 = B00 := by simp only [B00, mul_assoc, he_self 0 h0s]
    have he_B00 : e 0 * B00 = B00 := by simp only [B00, ← mul_assoc, he_self 0 h0s]
    have hBsq : B00 * B00 = (2 * β) • B00 - (awA0 q t t 2 0 - T q ^ 2) • e 0 := by
      have h1 : B00 * B00 = β ^ 2 • e 0 + (2 * β) • N0 + N0 * N0 := by
        rw [hB00_eq, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
          mul_smul_comm, he_self 0 h0s, heN, hNe, smul_smul, pow_two, two_mul, add_smul]; abel
      rw [h1, hEqI]
      have hN_sub : (2 * β) • N0 = (2 * β) • B00 - (2 * β ^ 2) • e 0 := by
        simp only [N0, smul_sub, smul_smul]; congr 2; ring
      rw [hN_sub]
      simp only [add_smul, sub_smul]
      have h2b : (2 * β ^ 2) • e 0 = β ^ 2 • e 0 + β ^ 2 • e 0 := by rw [two_mul, add_smul]
      rw [h2b]; abel
    rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      he_self 0 h0s, hB00_e, he_B00, smul_smul, hBsq, h2β, ← hprod_val, add_smul]
    abel
  exact ⟨hU0_zero, hBD_sum2, hquad⟩

end CornerElimDZero

/-! ## 3. Abstract Generic Bijectivity of `φ_aw_full` (Conjecture 4.1) -/

section GenericFullBijective

variable {K : Type*} [Field K]

/-- Subcase B2 scalar identities: when `tj₃ = 2 * tk + 2` and `|tj₁ - tj₂| = tk` (`tk > 0`),
either `awDiagB(tk) = chi(tj₂ + 2*tk + 2)` (when `tj₁ = tj₂ + tk`) or the `D`-diagonal scalar
equals `chi(tj₁ + 2*tk + 2)` (when `tj₂ = tj₁ + tk`). -/
private theorem awDiagB_eq_chi_of_B2 {q : Kˣ} (hq : NotRootOfUnity q) (tj₂ tk : ℕ) (htk : 0 < tk) :
    awDiagB q (tj₂ + tk) tj₂ (2 * tk + 2) tk tk = chi q (tj₂ + 2 * tk + 2) := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hne : tk ≠ 0 := by omega
  have hden : chi q tk ^ 2 - T q ^ 2 ≠ 0 := chi_sq_sub_T_sq_ne_zero hq htk
  let u : K := (q : K) ^ ((tk : ℤ) + 1)
  let v : K := (q : K) ^ ((tj₂ : ℤ) + 1)
  have hu : u ≠ 0 := zpow_ne_zero _ hq0
  have hv : v ≠ 0 := zpow_ne_zero _ hq0
  have h1 : (q : K) ^ (((tj₂ + tk : ℕ) : ℤ) + 1) = (q : K)⁻¹ * u * v := by
    simp only [u, v]; rw [← zpow_neg_one, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; omega
  have h2 : (q : K) ^ (((2 * tk + 2 : ℕ) : ℤ) + 1) = (q : K) * u ^ 2 := by
    simp only [u]; rw [sq, show (q : K) * ((q : K) ^ ((tk : ℤ) + 1) * (q : K) ^ ((tk : ℤ) + 1)) =
      (q : K) ^ (1 : ℤ) * ((q : K) ^ ((tk : ℤ) + 1) * (q : K) ^ ((tk : ℤ) + 1)) by rw [zpow_one],
      ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; omega
  have h3 : (q : K) ^ (((tj₂ + 2 * tk + 2 : ℕ) : ℤ) + 1) = u ^ 2 * v := by
    simp only [u, v]; rw [sq, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; omega
  simp only [awDiagB, hne, ↓reduceIte, awB0, awC0]
  rw [div_eq_iff hden]
  have hc_tk : chi q tk = u + u⁻¹ := by rw [chi, mu, zpow_neg]
  have hc_j2 : chi q tj₂ = v + v⁻¹ := by rw [chi, mu, zpow_neg]
  have hc_j1 : chi q (tj₂ + tk) = (q : K)⁻¹ * u * v + ((q : K)⁻¹ * u * v)⁻¹ := by
    rw [chi, mu, zpow_neg, h1]
  have hc_j3 : chi q (2 * tk + 2) = (q : K) * u ^ 2 + ((q : K) * u ^ 2)⁻¹ := by
    rw [chi, mu, zpow_neg, h2]
  have hc_res : chi q (tj₂ + 2 * tk + 2) = u ^ 2 * v + (u ^ 2 * v)⁻¹ := by
    rw [chi, mu, zpow_neg, h3]
  rw [hc_tk, hc_j2, hc_j1, hc_j3, hc_res, T_eq]
  field_simp [hq0, hu, hv]; ring

private theorem awDiagD_eq_chi_of_B2 {q : Kˣ} (hq : NotRootOfUnity q) (tj₁ tk : ℕ) (htk : 0 < tk) :
    (awC0 q tj₁ (tj₁ + tk) (2 * tk + 2) tk -
        chi q tk * awDiagB q tj₁ (tj₁ + tk) (2 * tk + 2) tk tk) / T q =
      chi q (tj₁ + 2 * tk + 2) := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hT : T q ≠ 0 := T_ne_zero hq
  have hne : tk ≠ 0 := by omega
  have hden : chi q tk ^ 2 - T q ^ 2 ≠ 0 := chi_sq_sub_T_sq_ne_zero hq htk
  let u : K := (q : K) ^ ((tk : ℤ) + 1)
  let v : K := (q : K) ^ ((tj₁ : ℤ) + 1)
  have hu : u ≠ 0 := zpow_ne_zero _ hq0
  have hv : v ≠ 0 := zpow_ne_zero _ hq0
  have h1 : (q : K) ^ (((tj₁ + tk : ℕ) : ℤ) + 1) = (q : K)⁻¹ * u * v := by
    simp only [u, v]; rw [← zpow_neg_one, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; omega
  have h2 : (q : K) ^ (((2 * tk + 2 : ℕ) : ℤ) + 1) = (q : K) * u ^ 2 := by
    simp only [u]; rw [sq, show (q : K) * ((q : K) ^ ((tk : ℤ) + 1) * (q : K) ^ ((tk : ℤ) + 1)) =
      (q : K) ^ (1 : ℤ) * ((q : K) ^ ((tk : ℤ) + 1) * (q : K) ^ ((tk : ℤ) + 1)) by rw [zpow_one],
      ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; omega
  have h3 : (q : K) ^ (((tj₁ + 2 * tk + 2 : ℕ) : ℤ) + 1) = u ^ 2 * v := by
    simp only [u, v]; rw [sq, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; omega
  simp only [awDiagB, hne, ↓reduceIte, awB0, awC0]
  have hc_tk : chi q tk = u + u⁻¹ := by rw [chi, mu, zpow_neg]
  have hc_j1 : chi q tj₁ = v + v⁻¹ := by rw [chi, mu, zpow_neg]
  have hc_j2 : chi q (tj₁ + tk) = (q : K)⁻¹ * u * v + ((q : K)⁻¹ * u * v)⁻¹ := by
    rw [chi, mu, zpow_neg, h1]
  have hc_j3 : chi q (2 * tk + 2) = (q : K) * u ^ 2 + ((q : K) * u ^ 2)⁻¹ := by
    rw [chi, mu, zpow_neg, h2]
  have hc_res : chi q (tj₁ + 2 * tk + 2) = u ^ 2 * v + (u ^ 2 * v)⁻¹ := by
    rw [chi, mu, zpow_neg, h3]
  field_simp [hT, hden]
  rw [hc_tk, hc_j1, hc_j2, hc_j3, hc_res, T_eq]
  field_simp [hq0, hu, hv]; ring

/-- Helper: `awP4 q a b M ≠ 0` whenever `0 < M`, `M ≠ a + b + 2`, and `M ≠ absDiff a b`. -/
private theorem awP4_ne_zero_of_ne {q : Kˣ} (hq : NotRootOfUnity q) {a b M : ℕ}
    (hMpos : 0 < M) (hM1 : M ≠ a + b + 2) (hM2 : M ≠ absDiff a b) :
    awP4 q a b (M : ℤ) ≠ 0 := by
  have hmu_ne : ∀ x y : ℕ, x ≠ y → 0 < x + y → mu q (x : ℤ) - mu q (y : ℤ) ≠ 0 := by
    intro x y hne hpos h0
    have hq0 : (q : K) ≠ 0 := q.ne_zero
    have hfac : mu q (x : ℤ) - mu q (y : ℤ) =
        ((q : K) ^ (x : ℤ) - (q : K) ^ (y : ℤ)) * (1 - ((q : K) ^ ((x : ℤ) + (y : ℤ)))⁻¹) := by
      simp only [mu, zpow_neg, zpow_add₀ hq0]; field_simp [hq0]; ring
    rw [hfac, mul_eq_zero] at h0
    rcases h0 with h1 | h2
    · have hsub : (q : K) ^ ((x : ℤ) - (y : ℤ)) = 1 := by
        rw [zpow_sub₀ hq0, div_eq_one_iff_eq (zpow_ne_zero _ hq0)]
        exact sub_eq_zero.mp h1
      exact zpow_ne_one_of_ne_zero hq (by omega) hsub
    · have hinv : (q : K) ^ ((x : ℤ) + (y : ℤ)) = 1 :=
        inv_eq_one.mp (sub_eq_zero.mp h2).symm
      exact zpow_ne_one_of_ne_zero hq (by omega) hinv
  have hab : mu q ((a : ℤ) - (b : ℤ)) = mu q (absDiff a b : ℤ) := by
    simp only [absDiff, Nat.max_def, Nat.min_def]
    split_ifs with h
    · rw [show (a : ℤ) - (b : ℤ) = -((b - a : ℕ) : ℤ) by omega, mu_neg]
    · rw [show (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) by omega]
  simp only [awP4, hab]
  refine mul_ne_zero ?_ (hmu_ne M (absDiff a b) hM2 (by omega))
  simpa only [Nat.cast_add, Nat.cast_ofNat] using hmu_ne (a + b + 2) M hM1.symm (by omega)

/-- Helper: when `tj₃ = 2 * k + 2` and `s1 = insert k (channelA k)` annihilates `A`, construct
a complete family of `d × d` matrix units `U` on `1 - e1 k` with `B` and `D` block-compressed. -/
private theorem build_hi_matrix_units {R : Type*} [Ring R] [Algebra K R]
    {q : Kˣ} (hq : NotRootOfUnity q)
    {tj₁ tj₂ tj₃ k : ℕ} (hk : k ∈ totalSpins tj₁ tj₂ tj₃)
    (hnot : k ∉ channelA tj₁ tj₂ tj₃ k)
    (hlo_eq : lowA tj₁ tj₂ tj₃ k = tj₃ - k) (htj3_eq : tj₃ = 2 * k + 2)
    (Ak Bk Dk : R)
    (h16k : Ak + (Delta q)⁻¹ • qComm q Bk Dk = (awA0 q tj₁ tj₂ tj₃ k / T q) • 1)
    (h17k : Bk + (Delta q)⁻¹ • qComm q Dk Ak = (awB0 q tj₁ tj₂ tj₃ k / T q) • 1)
    (h18k : Dk + (Delta q)⁻¹ • qComm q Ak Bk = (awC0 q tj₁ tj₂ tj₃ k / T q) • 1)
    (h417k : awOmega q (awA0 q tj₁ tj₂ tj₃ k) (awB0 q tj₁ tj₂ tj₃ k) (awC0 q tj₁ tj₂ tj₃ k)
      Ak Bk Dk = awOmegaVal q tj₁ tj₂ tj₃ k • 1)
    (hspecA_s1 : Polynomial.aeval Ak (splitPoly (insert k (channelA tj₁ tj₂ tj₃ k)) (chi q)) = 0) :
    let s1 : Finset ℕ := insert k (channelA tj₁ tj₂ tj₃ k)
    let e1 : ℕ → R := fun n => if n ∈ s1 then lagrangeIdem s1 (chi q) Ak n else 0
    ∃ (U : Fin (blockDim tj₁ tj₂ tj₃ k) → Fin (blockDim tj₁ tj₂ tj₃ k) → R),
      (∀ a b c d, U a b * U c d = if b = c then U a d else 0) ∧
      (∑ i : Fin (blockDim tj₁ tj₂ tj₃ k), U i i = 1 - e1 k) ∧
      U ⟨0, blockDim_pos tj₁ tj₂ tj₃ k⟩ ⟨0, blockDim_pos tj₁ tj₂ tj₃ k⟩ =
        e1 (lowA tj₁ tj₂ tj₃ k) ∧
      (e1 k * Bk * (1 - e1 k) = e1 k * Bk * e1 (lowA tj₁ tj₂ tj₃ k)) ∧
      ((1 - e1 k) * Bk * e1 k = e1 (lowA tj₁ tj₂ tj₃ k) * Bk * e1 k) ∧
      ((1 - e1 k) * Bk * (1 - e1 k) ∈
        Submodule.span K (Set.range (fun p : Fin (blockDim tj₁ tj₂ tj₃ k) ×
          Fin (blockDim tj₁ tj₂ tj₃ k) => U p.1 p.2))) ∧
      (e1 k * Dk * (1 - e1 k) = e1 k * Dk * e1 (lowA tj₁ tj₂ tj₃ k)) ∧
      ((1 - e1 k) * Dk * e1 k = e1 (lowA tj₁ tj₂ tj₃ k) * Dk * e1 k) ∧
      ((1 - e1 k) * Dk * (1 - e1 k) ∈
        Submodule.span K (Set.range (fun p : Fin (blockDim tj₁ tj₂ tj₃ k) ×
          Fin (blockDim tj₁ tj₂ tj₃ k) => U p.1 p.2))) := by
  intro s1 e1
  have hs1_ne : s1.Nonempty := ⟨k, Finset.mem_insert_self _ _⟩
  have hinj_s1 : Set.InjOn (chi q) (s1 : Set ℕ) := Set.injOn_of_injective (chi_injective hq)
  let d := blockDim tj₁ tj₂ tj₃ k
  let lo := lowA tj₁ tj₂ tj₃ k
  have hlo_val : lo = k + 2 := by simp only [lo, hlo_eq, htj3_eq]; omega
  have hd_pos : 0 < d := blockDim_pos tj₁ tj₂ tj₃ k
  have hmem_ch : ∀ i : ℕ, i < d → lo + 2 * i ∈ channelA tj₁ tj₂ tj₃ k := by
    intro i hi
    rw [channelA_eq_image_fin hk]
    exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  have hmem_s1 : ∀ i : ℕ, i < d → lo + 2 * i ∈ s1 := fun i hi =>
    Finset.mem_insert_of_mem (hmem_ch i hi)
  have he1_self : ∀ n ∈ s1, e1 n * e1 n = e1 n := fun n hn => by
    simp only [e1, hn, ↓reduceIte]; exact lagrangeIdem_mul_self hinj_s1 hspecA_s1 hn
  have he1_ne : ∀ n₁ n₂, n₁ ≠ n₂ → e1 n₁ * e1 n₂ = 0 := fun n₁ n₂ hne => by
    by_cases h1 : n₁ ∈ s1 <;> by_cases h2 : n₂ ∈ s1
    · simp only [e1, h1, h2, ↓reduceIte]; exact lagrangeIdem_mul_of_ne hinj_s1 hspecA_s1 h2 hne
    · simp [e1, h1, h2]
    · simp [e1, h1, h2]
    · simp [e1, h1, h2]
  have hsum_s1 : ∑ n ∈ s1, e1 n = 1 := by
    rw [Finset.sum_congr rfl fun n hn => ite_eq_left hn]
    exact sum_lagrangeIdem hinj_s1 hs1_ne
  have hsum_ch : ∑ i : Fin d, e1 (lo + 2 * i.val) = 1 - e1 k := by
    have hs1_sum : ∑ n ∈ s1, e1 n = e1 k + ∑ n ∈ channelA tj₁ tj₂ tj₃ k, e1 n :=
      Finset.sum_insert hnot
    have hsum_img : ∑ n ∈ channelA tj₁ tj₂ tj₃ k, e1 n = ∑ i : Fin d, e1 (lo + 2 * i.val) := by
      rw [channelA_eq_image_fin hk, Finset.sum_image (fun a _ b _ h => Fin.ext (by omega))]
    rw [← hsum_img, ← eq_sub_iff_add_eq'.mpr (hs1_sum.symm.trans hsum_s1)]
  -- Build `PathData` inside `PeirceCorner (1 - e1 k)`!
  let Phi : R := 1 - e1 k
  have hPhi_idem : Phi * Phi = Phi := by
    simp only [Phi, mul_sub, sub_mul, mul_one, one_mul, he1_self k (Finset.mem_insert_self _ _),
      sub_self, sub_zero]
  let Rhi := PeirceCorner Phi hPhi_idem
  have he_in_Phi : ∀ i : ℕ, i < d → Phi * e1 (lo + 2 * i) = e1 (lo + 2 * i) ∧
      e1 (lo + 2 * i) * Phi = e1 (lo + 2 * i) := fun i hi => by
    have hne : k ≠ lo + 2 * i := by omega
    refine ⟨by simp [Phi, sub_mul, he1_ne k (lo + 2 * i) hne],
      by simp [Phi, mul_sub, he1_ne (lo + 2 * i) k hne.symm]⟩
  let eh : ℕ → Rhi := fun i =>
    if hi : i < d then ⟨e1 (lo + 2 * i), (he_in_Phi i hi).1, (he_in_Phi i hi).2⟩ else 0
  let ph : ℕ → Rhi := fun i =>
    if hi : i + 1 < d then
      ⟨e1 (lo + 2 * i) * Bk * e1 (lo + 2 * (i + 1)),
        by rw [← mul_assoc, ← mul_assoc, (he_in_Phi i (by omega)).1],
        by rw [mul_assoc, (he_in_Phi (i + 1) hi).2]⟩
    else 0
  let qh : ℕ → Rhi := fun i =>
    if hi : i + 1 < d then
      ⟨(qBr q (lo + 2 * i + 1) * qBr q (lo + 2 * i + 3)) •
          (e1 (lo + 2 * (i + 1)) * Bk * e1 (lo + 2 * i)),
        by rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, (he_in_Phi (i + 1) hi).1],
        by rw [smul_mul_assoc, mul_assoc, (he_in_Phi i (by omega)).2]⟩
    else 0
  let sVal_hi : ℕ → K := fun r =>
    qBr q (lo + 2 * r + 1) * qBr q (lo + 2 * r + 3) * awRho q tj₁ tj₂ tj₃ k (lo + 2 * r)
  let hP_hi : PathData K Rhi d :=
    { e := eh
      e_mul := fun i j => by
        apply PeirceCorner.ext
        by_cases hi : i < d <;> by_cases hj : j < d
        · simp only [eh, hi, hj, ↓reduceDIte]
          by_cases hij : i = j
          · subst hij; rw [ite_eq_left rfl]; exact he1_self (lo + 2 * i) (hmem_s1 i hi)
          · rw [ite_eq_right hij]; exact he1_ne (lo + 2 * i) (lo + 2 * j) (by omega)
        · have hij : i ≠ j := by omega
          simp [eh, hi, hj, hij]
        · have hij : i ≠ j := by omega
          simp [eh, hi, hj, hij]
        · simp only [eh, hi, hj, ↓reduceDIte, mul_zero]; split_ifs <;> rfl
      sum_e := by
        apply PeirceCorner.ext
        dsimp only [Rhi]
        rw [PeirceCorner.val_sum, PeirceCorner.val_one]
        have h1 : ∀ i : Fin d, (eh i.val).val = e1 (lo + 2 * i.val) := fun i => by
          simp [eh, i.isLt]
        simp_rw [h1]
        exact hsum_ch
      p := ph
      q := qh
      e_mul_p := fun r hr => by
        apply PeirceCorner.ext; dsimp only [Rhi]
        simp only [eh, ph, hr, show r < d by omega, ↓reduceDIte, PeirceCorner.val_mul]
        rw [← mul_assoc, ← mul_assoc, he1_self (lo + 2 * r) (hmem_s1 r (by omega))]
      p_mul_e := fun r hr => by
        apply PeirceCorner.ext; dsimp only [Rhi]
        simp only [eh, ph, hr, ↓reduceDIte, PeirceCorner.val_mul]
        rw [mul_assoc, he1_self (lo + 2 * (r + 1)) (hmem_s1 (r + 1) hr)]
      e_mul_q := fun r hr => by
        apply PeirceCorner.ext; dsimp only [Rhi]
        simp only [eh, qh, hr, ↓reduceDIte, PeirceCorner.val_mul]
        rw [mul_smul_comm, ← mul_assoc, ← mul_assoc,
          he1_self (lo + 2 * (r + 1)) (hmem_s1 (r + 1) hr)]
      q_mul_e := fun r hr => by
        apply PeirceCorner.ext; dsimp only [Rhi]
        simp only [eh, qh, hr, show r < d by omega, ↓reduceDIte, PeirceCorner.val_mul]
        rw [smul_mul_assoc, mul_assoc, he1_self (lo + 2 * r) (hmem_s1 r (by omega))]
      d := 0
      d_comm := fun _ => by simp
      s := sVal_hi
      pq_eq := fun r hr => by
        apply PeirceCorner.ext; dsimp only [Rhi]
        simp only [eh, ph, qh, hr, show r < d by omega, ↓reduceDIte, sub_zero, sVal_hi,
          PeirceCorner.val_mul, PeirceCorner.val_smul, PeirceCorner.val_one]
        rw [smul_mul_assoc, (he_in_Phi r (by omega)).1, mul_smul_comm]
        have h2 := (aw_corner_elim_pos_of_d'_zero hq tj₁ tj₂ tj₃ k Ak Bk Dk h16k h17k h18k
          h417k s1 hs1_ne hspecA_s1 (hmem_s1 r (by omega)) (by omega)).1
        have heq : lo + 2 * (r + 1) = lo + 2 * r + 2 := by omega
        rw [heq]
        have hassoc : (e1 (lo + 2 * r) * Bk * e1 (lo + 2 * r + 2)) *
            (e1 (lo + 2 * r + 2) * Bk * e1 (lo + 2 * r)) =
            e1 (lo + 2 * r) * Bk * e1 (lo + 2 * r + 2) * Bk * e1 (lo + 2 * r) := by
          calc
            _ = e1 (lo + 2 * r) * Bk * (e1 (lo + 2 * r + 2) * e1 (lo + 2 * r + 2)) *
                Bk * e1 (lo + 2 * r) := by simp only [mul_assoc]
            _ = _ := by rw [he1_self (lo + 2 * r + 2) (by rw [← heq]; exact hmem_s1 (r + 1) hr)]
        rw [hassoc, h2, smul_smul]
      qp_eq := fun r hr => by
        apply PeirceCorner.ext; dsimp only [Rhi]
        simp only [eh, ph, qh, hr, ↓reduceDIte, sub_zero, sVal_hi,
          PeirceCorner.val_mul, PeirceCorner.val_smul, PeirceCorner.val_one]
        rw [smul_mul_assoc, smul_mul_assoc, (he_in_Phi (r + 1) hr).1]
        have h2 := (aw_corner_elim_pos_of_d'_zero hq tj₁ tj₂ tj₃ k Ak Bk Dk h16k h17k h18k
          h417k s1 hs1_ne hspecA_s1 (hmem_s1 (r + 1) hr) (by omega)).2
        have h2ge : 2 ≤ lo + 2 * (r + 1) := by omega
        have hm2 : lo + 2 * (r + 1) - 2 = lo + 2 * r := by omega
        have hm1 : lo + 2 * (r + 1) - 1 = lo + 2 * r + 1 := by omega
        have hp1 : lo + 2 * (r + 1) + 1 = lo + 2 * r + 3 := by omega
        simp only [h2ge, ↓reduceIte, hm2, hm1, hp1] at h2
        have hassoc : (e1 (lo + 2 * (r + 1)) * Bk * e1 (lo + 2 * r)) *
            (e1 (lo + 2 * r) * Bk * e1 (lo + 2 * (r + 1))) =
            e1 (lo + 2 * (r + 1)) * Bk * e1 (lo + 2 * r) * Bk * e1 (lo + 2 * (r + 1)) := by
          calc
            _ = e1 (lo + 2 * (r + 1)) * Bk * (e1 (lo + 2 * r) * e1 (lo + 2 * r)) *
                Bk * e1 (lo + 2 * (r + 1)) := by simp only [mul_assoc]
            _ = _ := by rw [he1_self (lo + 2 * r) (hmem_s1 r (by omega))]
        have h2' : qBr q (lo + 2 * r + 1) •
            (e1 (lo + 2 * (r + 1)) * Bk * e1 (lo + 2 * r) * Bk * e1 (lo + 2 * (r + 1))) =
            (awRhoNum q tj₁ tj₂ tj₃ k ↑(lo + 2 * (r + 1)) /
              (qBr q (lo + 2 * (r + 1)) ^ 2 * qBr q (lo + 2 * r + 3))) • e1 (lo + 2 * (r + 1)) := h2
        rw [hassoc, mul_comm (qBr q (lo + 2 * r + 1)), ← smul_smul, h2', smul_smul]
        congr 1
        have hbr1 : qBr q (lo + 2 * r + 1) ≠ 0 := qBr_ne_zero hq (by omega)
        have hbr2 : qBr q (lo + 2 * r + 2) ≠ 0 := qBr_ne_zero hq (by omega)
        have hbr3 : qBr q (lo + 2 * r + 3) ≠ 0 := qBr_ne_zero hq (by omega)
        have hexp : lo + 2 * (r + 1) = lo + 2 * r + 2 := by omega
        rw [hexp]; simp only [awRho, Nat.cast_add, Nat.cast_ofNat]; field_simp [hbr1, hbr2, hbr3] }
  have hsVal_ne : ∀ r : ℕ, r + 1 < d → sVal_hi r ≠ 0 := fun r hr => by
    have hle := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
    have hev := highA_sub_lowA_even hk
    have hhi : lo + 2 * r + 2 ≤ highA tj₁ tj₂ tj₃ k := by
      simp only [d, blockDim, lo] at hr ⊢; omega
    exact mul_ne_zero (mul_ne_zero (qBr_ne_zero hq (by omega)) (qBr_ne_zero hq (by omega)))
      (awRho_ne_zero hq (by omega) hhi)
  have hd0 : hP_hi.d = (0 : K) • (1 : Rhi) := by simp [hP_hi]
  have hsne_hi : ∀ r : ℕ, r + 1 < d → hP_hi.s r ≠ 0 := hsVal_ne
  let Uhi : MatrixUnits Rhi d := hP_hi.toMatrixUnits 0 hd0 hsne_hi
  let U : Fin d → Fin d → R := fun a b => (Uhi.E a b).val
  have hUdiag : ∀ i : Fin d, U i i = e1 (lo + 2 * i.val) := fun i => by
    have h := hP_hi.toMatrixUnits_diag 0 hd0 hsne_hi i
    have hv := congrArg PeirceCorner.val h
    simpa [U, Uhi, hP_hi, eh, i.isLt] using hv
  have h3a := aw_elim_3a hq (awB0 q tj₁ tj₂ tj₃ k) (awC0 q tj₁ tj₂ tj₃ k) Ak Bk Dk h17k h18k
  have hB_off : ∀ n₁ ∈ s1, ∀ n₂ ∈ s1, n₁ ≠ n₂ → n₁ + 2 ≠ n₂ → n₂ + 2 ≠ n₁ →
      e1 n₁ * Bk * e1 n₂ = 0 := by
    intro n₁ hn₁ n₂ hn₂ h0 h1 h2
    have hproj := congrArg (fun x => e1 n₁ * x * e1 n₂) h3a
    have hA_m : ∀ n ∈ s1, Ak * e1 n = chi q n • e1 n := fun n hn => by
      simp only [e1, hn, ↓reduceIte]; exact mul_lagrangeIdem hinj_s1 hspecA_s1
    have he_m : ∀ n ∈ s1, e1 n * Ak = chi q n • e1 n := fun n hn => by
      simp only [e1, hn, ↓reduceIte]; exact lagrangeIdem_mul hinj_s1 hspecA_s1
    have hABA : e1 n₁ * (Ak * Bk * Ak) * e1 n₂ = (chi q n₁ * chi q n₂) • (e1 n₁ * Bk * e1 n₂) := by
      calc
        e1 n₁ * (Ak * Bk * Ak) * e1 n₂ = (e1 n₁ * Ak) * Bk * (Ak * e1 n₂) := by simp only [mul_assoc]
        _ = (chi q n₁ * chi q n₂) • (e1 n₁ * Bk * e1 n₂) := by
          rw [he_m n₁ hn₁, hA_m n₂ hn₂, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
          congr 1; ring
    have hBA2 : e1 n₁ * (Bk * (Ak * Ak)) * e1 n₂ = (chi q n₂ * chi q n₂) • (e1 n₁ * Bk * e1 n₂) := by
      calc
        e1 n₁ * (Bk * (Ak * Ak)) * e1 n₂ = e1 n₁ * Bk * (Ak * (Ak * e1 n₂)) := by simp only [mul_assoc]
        _ = (chi q n₂ * chi q n₂) • (e1 n₁ * Bk * e1 n₂) := by
          rw [hA_m n₂ hn₂, mul_smul_comm, hA_m n₂ hn₂, mul_smul_comm, mul_smul_comm, smul_smul]
    have hA2B : e1 n₁ * (Ak * Ak * Bk) * e1 n₂ = (chi q n₁ * chi q n₁) • (e1 n₁ * Bk * e1 n₂) := by
      calc
        e1 n₁ * (Ak * Ak * Bk) * e1 n₂ = ((e1 n₁ * Ak) * Ak) * Bk * e1 n₂ := by simp only [mul_assoc]
        _ = (chi q n₁ * chi q n₁) • (e1 n₁ * Bk * e1 n₂) := by
          simp only [he_m n₁ hn₁, smul_mul_assoc, smul_smul]
    have hAe : e1 n₁ * Ak * e1 n₂ = 0 := by
      rw [he_m n₁ hn₁, smul_mul_assoc, he1_ne n₁ n₂ h0, smul_zero]
    have h1e : e1 n₁ * (1 : R) * e1 n₂ = 0 := by rw [mul_one, he1_ne n₁ n₂ h0]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hABA, hBA2,
      hA2B, hAe, h1e, smul_zero, add_zero, sub_zero] at hproj
    have hcoeff : (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * (chi q n₁ * chi q n₂) -
        chi q n₂ ^ 2 - chi q n₁ ^ 2 - tq q ^ 2 * T q ^ 2) • (e1 n₁ * Bk * e1 n₂) = 0 := by
      have hsub := sub_eq_zero.mpr hproj
      simp only [smul_smul, ← sub_smul] at hsub
      convert hsub using 2; ring
    have hc_ne : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * (chi q n₁ * chi q n₂) -
        chi q n₂ ^ 2 - chi q n₁ ^ 2 - tq q ^ 2 * T q ^ 2 ≠ 0 := by
      have hne' := aw_tridiag_coeff_ne_zero hq h0 h1 h2
      intro hc; apply hne'; linear_combination hc
    exact (smul_eq_zero.mp hcoeff).resolve_left hc_ne
  have hB_diag_pos : ∀ i : Fin d,
      e1 (lo + 2 * i.val) * Bk * e1 (lo + 2 * i.val) =
        awDiagB q tj₁ tj₂ tj₃ k (lo + 2 * i.val) • U i i := by
    intro i
    rw [hUdiag i]
    have hn := hmem_s1 i.val i.isLt
    have hpos : 0 < lo + 2 * i.val := by omega
    have hproj := congrArg (fun x => e1 (lo + 2 * i.val) * x * e1 (lo + 2 * i.val)) h3a
    have hA_m : Ak * e1 (lo + 2 * i.val) = chi q (lo + 2 * i.val) • e1 (lo + 2 * i.val) := by
      simp only [e1, hn, ↓reduceIte]; exact mul_lagrangeIdem hinj_s1 hspecA_s1
    have he_m : e1 (lo + 2 * i.val) * Ak = chi q (lo + 2 * i.val) • e1 (lo + 2 * i.val) := by
      simp only [e1, hn, ↓reduceIte]; exact lagrangeIdem_mul hinj_s1 hspecA_s1
    have hABA : e1 (lo + 2 * i.val) * (Ak * Bk * Ak) * e1 (lo + 2 * i.val) =
        chi q (lo + 2 * i.val) ^ 2 • (e1 (lo + 2 * i.val) * Bk * e1 (lo + 2 * i.val)) := by
      calc
        _ = (e1 (lo + 2 * i.val) * Ak) * Bk * (Ak * e1 (lo + 2 * i.val)) := by simp only [mul_assoc]
        _ = _ := by
          rw [he_m, hA_m, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, pow_two]
    have hBA2 : e1 (lo + 2 * i.val) * (Bk * (Ak * Ak)) * e1 (lo + 2 * i.val) =
        chi q (lo + 2 * i.val) ^ 2 • (e1 (lo + 2 * i.val) * Bk * e1 (lo + 2 * i.val)) := by
      calc
        _ = e1 (lo + 2 * i.val) * Bk * (Ak * (Ak * e1 (lo + 2 * i.val))) := by simp only [mul_assoc]
        _ = _ := by rw [hA_m, mul_smul_comm, hA_m, mul_smul_comm, mul_smul_comm, smul_smul, pow_two]
    have hA2B : e1 (lo + 2 * i.val) * (Ak * Ak * Bk) * e1 (lo + 2 * i.val) =
        chi q (lo + 2 * i.val) ^ 2 • (e1 (lo + 2 * i.val) * Bk * e1 (lo + 2 * i.val)) := by
      calc
        _ = ((e1 (lo + 2 * i.val) * Ak) * Ak) * Bk * e1 (lo + 2 * i.val) := by simp only [mul_assoc]
        _ = _ := by simp only [he_m, smul_mul_assoc, smul_smul, pow_two]
    have hAe : e1 (lo + 2 * i.val) * Ak * e1 (lo + 2 * i.val) =
        chi q (lo + 2 * i.val) • e1 (lo + 2 * i.val) := by
      rw [he_m, smul_mul_assoc, he1_self _ hn]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      he1_self _ hn, hABA, hBA2, hA2B, hAe] at hproj
    have hqt : (q : K) ^ 2 + ((q : K) ^ 2)⁻¹ - 2 = tq q ^ 2 := by
      rw [tq_eq]; field_simp [q.ne_zero]; ring
    have hEq : (tq q ^ 2 * (chi q (lo + 2 * i.val) ^ 2 - T q ^ 2)) •
          (e1 (lo + 2 * i.val) * Bk * e1 (lo + 2 * i.val)) =
        (tq q ^ 2 * (awC0 q tj₁ tj₂ tj₃ k * chi q (lo + 2 * i.val) -
          T q * awB0 q tj₁ tj₂ tj₃ k)) • e1 (lo + 2 * i.val) := by
      have hsub := congrArg (fun x => x - (tq q ^ 2 * T q ^ 2) •
        (e1 (lo + 2 * i.val) * Bk * e1 (lo + 2 * i.val))) hproj
      have hL : (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) •
            (chi q (lo + 2 * i.val) ^ 2 • (e1 (lo + 2 * i.val) * Bk * e1 (lo + 2 * i.val))) -
          chi q (lo + 2 * i.val) ^ 2 • (e1 (lo + 2 * i.val) * Bk * e1 (lo + 2 * i.val)) -
          chi q (lo + 2 * i.val) ^ 2 • (e1 (lo + 2 * i.val) * Bk * e1 (lo + 2 * i.val))) -
          (tq q ^ 2 * T q ^ 2) • (e1 (lo + 2 * i.val) * Bk * e1 (lo + 2 * i.val)) =
          (tq q ^ 2 * (chi q (lo + 2 * i.val) ^ 2 - T q ^ 2)) •
            (e1 (lo + 2 * i.val) * Bk * e1 (lo + 2 * i.val)) := by
        simp only [smul_smul, ← sub_smul]; congr 1
        linear_combination chi q (lo + 2 * i.val) ^ 2 * hqt
      have hR : (tq q ^ 2 • (T q ^ 2 • (e1 (lo + 2 * i.val) * Bk * e1 (lo + 2 * i.val)) +
          awC0 q tj₁ tj₂ tj₃ k • (chi q (lo + 2 * i.val) • e1 (lo + 2 * i.val)) -
          (T q * awB0 q tj₁ tj₂ tj₃ k) • e1 (lo + 2 * i.val))) -
          (tq q ^ 2 * T q ^ 2) • (e1 (lo + 2 * i.val) * Bk * e1 (lo + 2 * i.val)) =
          (tq q ^ 2 * (awC0 q tj₁ tj₂ tj₃ k * chi q (lo + 2 * i.val) -
            T q * awB0 q tj₁ tj₂ tj₃ k)) • e1 (lo + 2 * i.val) := by
        simp only [smul_sub, smul_add, smul_smul]
        rw [add_sub_assoc, add_sub_cancel_left, ← sub_smul]; congr 1; ring
      rw [← hL, ← hR]; exact hsub
    have hden_ne : tq q ^ 2 * (chi q (lo + 2 * i.val) ^ 2 - T q ^ 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (tq_ne_zero hq)) (chi_sq_sub_T_sq_ne_zero hq hpos)
    have hdiv := congrArg ((tq q ^ 2 * (chi q (lo + 2 * i.val) ^ 2 - T q ^ 2))⁻¹ • ·) hEq
    rw [smul_smul, inv_mul_cancel₀ hden_ne, one_smul, smul_smul] at hdiv
    rw [hdiv]; congr 1
    have hne0 : lo + 2 * i.val ≠ 0 := by omega
    simp only [awDiagB, hne0, ↓reduceIte]
    field_simp [tq_ne_zero hq, chi_sq_sub_T_sq_ne_zero hq hpos]
  have hB_PP : Phi * Bk * Phi ∈ Submodule.span K (Set.range (fun p : Fin d × Fin d => U p.1 p.2)) := by
    let spanU := Submodule.span K (Set.range (fun p : Fin d × Fin d => U p.1 p.2))
    have hU_mem : ∀ i j : Fin d, U i j ∈ spanU := fun i j => Submodule.subset_span ⟨(i, j), rfl⟩
    have hdecomp : Phi * Bk * Phi =
        ∑ i : Fin d, ∑ j : Fin d, e1 (lo + 2 * i.val) * Bk * e1 (lo + 2 * j.val) := by
      dsimp only [Phi]; rw [← hsum_ch, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hdecomp]
    refine spanU.sum_mem fun i _ => spanU.sum_mem fun j _ => ?_
    by_cases hij : i.val = j.val
    · have : i = j := Fin.ext hij
      subst this; rw [hB_diag_pos i]; exact spanU.smul_mem _ (hU_mem i i)
    · by_cases hup : i.val + 1 = j.val
      · have hstep := congrArg PeirceCorner.val
          (hP_hi.toMatrixUnits_step_up 0 hd0 hsne_hi i.val (by omega))
        have hstep' : U i j = e1 (lo + 2 * i.val) * Bk * e1 (lo + 2 * j.val) := by
          rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩; dsimp only at hup ⊢; subst hup
          simpa [U, Uhi, hP_hi, ph, hj] using hstep
        rw [← hstep']; exact hU_mem i j
      · by_cases hdn : j.val + 1 = i.val
        · have hstep := congrArg PeirceCorner.val
            (hP_hi.toMatrixUnits_step_down 0 hd0 hsne_hi j.val (by omega))
          have hsc_ne : (sVal_hi j.val)⁻¹ *
              (qBr q (lo + 2 * j.val + 1) * qBr q (lo + 2 * j.val + 3)) ≠ 0 :=
            mul_ne_zero (inv_ne_zero (hsVal_ne j.val (by omega)))
              (mul_ne_zero (qBr_ne_zero hq (by omega)) (qBr_ne_zero hq (by omega)))
          have hstep' : U i j = ((sVal_hi j.val)⁻¹ *
              (qBr q (lo + 2 * j.val + 1) * qBr q (lo + 2 * j.val + 3))) •
              (e1 (lo + 2 * i.val) * Bk * e1 (lo + 2 * j.val)) := by
            rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩; dsimp only at hdn ⊢; subst hdn
            change ((hP_hi.toMatrixUnits 0 hd0 hsne_hi).E ⟨jv + 1, hi⟩ ⟨jv, hj⟩).val = _
            have hstep2 : ((hP_hi.toMatrixUnits 0 hd0 hsne_hi).E ⟨jv + 1, hi⟩ ⟨jv, hj⟩).val =
                (sVal_hi jv)⁻¹ • (qh jv).val := by
              have hstep' : ((hP_hi.toMatrixUnits 0 hd0 hsne_hi).E ⟨jv + 1, hi⟩ ⟨jv, hj⟩).val =
                  ((sVal_hi jv - 0)⁻¹ • (qh jv : PeirceCorner Phi hPhi_idem)).val := hstep
              rw [hstep', sub_zero, PeirceCorner.val_smul]
            rw [hstep2]
            simp only [qh, hi, ↓reduceDIte, smul_smul]
          have hinv : e1 (lo + 2 * i.val) * Bk * e1 (lo + 2 * j.val) =
              ((sVal_hi j.val)⁻¹ *
                (qBr q (lo + 2 * j.val + 1) * qBr q (lo + 2 * j.val + 3)))⁻¹ • U i j := by
            rw [hstep', smul_smul, inv_mul_cancel₀ hsc_ne, one_smul]
          rw [hinv]; exact spanU.smul_mem _ (hU_mem i j)
        · rw [hB_off _ (hmem_s1 i.val i.isLt) _ (hmem_s1 j.val j.isLt) (by omega) (by omega)
            (by omega)]
          exact spanU.zero_mem
  have hD_proj : ∀ n₁ ∈ s1, ∀ n₂ ∈ s1,
      e1 n₁ * Dk * e1 n₂ = (if n₁ = n₂ then (awC0 q tj₁ tj₂ tj₃ k / T q) • e1 n₁ else 0) -
        ((Delta q)⁻¹ * ((q : K) * chi q n₁ - (q : K)⁻¹ * chi q n₂)) • (e1 n₁ * Bk * e1 n₂) := by
    intro n₁ hn₁ n₂ hn₂
    have hD_eq : Dk = (awC0 q tj₁ tj₂ tj₃ k / T q) • 1 - (Delta q)⁻¹ • qComm q Ak Bk := by
      rw [← h18k]; abel
    have hA_m : Ak * e1 n₂ = chi q n₂ • e1 n₂ := by
      simp only [e1, hn₂, ↓reduceIte]; exact mul_lagrangeIdem hinj_s1 hspecA_s1
    have he_m : e1 n₁ * Ak = chi q n₁ • e1 n₁ := by
      simp only [e1, hn₁, ↓reduceIte]; exact lagrangeIdem_mul hinj_s1 hspecA_s1
    have hqC : e1 n₁ * qComm q Ak Bk * e1 n₂ =
        ((q : K) * chi q n₁ - (q : K)⁻¹ * chi q n₂) • (e1 n₁ * Bk * e1 n₂) := by
      simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      have h1 : e1 n₁ * (Ak * Bk) * e1 n₂ = chi q n₁ • (e1 n₁ * Bk * e1 n₂) := by
        rw [← mul_assoc (e1 n₁), he_m, smul_mul_assoc, smul_mul_assoc]
      have h2 : e1 n₁ * (Bk * Ak) * e1 n₂ = chi q n₂ • (e1 n₁ * Bk * e1 n₂) := by
        rw [mul_assoc (e1 n₁), mul_assoc Bk, hA_m, mul_smul_comm, mul_smul_comm, ← mul_assoc]
      rw [h1, h2, smul_smul, smul_smul, ← sub_smul]
    rw [hD_eq]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hqC, smul_smul]
    congr 1
    by_cases h12 : n₁ = n₂
    · subst h12; rw [ite_eq_left rfl, he1_self n₁ hn₁]
    · rw [ite_eq_right h12, he1_ne n₁ n₂ h12, smul_zero]
  have hD_PP : Phi * Dk * Phi ∈ Submodule.span K (Set.range (fun p : Fin d × Fin d => U p.1 p.2)) := by
    let spanU := Submodule.span K (Set.range (fun p : Fin d × Fin d => U p.1 p.2))
    have hU_mem : ∀ i j : Fin d, U i j ∈ spanU := fun i j => Submodule.subset_span ⟨(i, j), rfl⟩
    have hdecomp : Phi * Dk * Phi =
        ∑ i : Fin d, ∑ j : Fin d, e1 (lo + 2 * i.val) * Dk * e1 (lo + 2 * j.val) := by
      dsimp only [Phi]; rw [← hsum_ch, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hdecomp]
    refine spanU.sum_mem fun i _ => spanU.sum_mem fun j _ => ?_
    rw [hD_proj _ (hmem_s1 i.val i.isLt) _ (hmem_s1 j.val j.isLt)]
    refine spanU.sub_mem ?_ ?_
    · split_ifs with h12
      · rw [← hUdiag i]; exact spanU.smul_mem _ (hU_mem i i)
      · exact spanU.zero_mem
    · refine spanU.smul_mem _ ?_
      have hB_ij : e1 (lo + 2 * i.val) * Bk * e1 (lo + 2 * j.val) =
          U i i * (Phi * Bk * Phi) * U j j := by
        rw [hUdiag i, hUdiag j]
        calc
          e1 (lo + 2 * i.val) * Bk * e1 (lo + 2 * j.val)
              = (e1 (lo + 2 * i.val) * Phi) * Bk * (Phi * e1 (lo + 2 * j.val)) := by
                rw [(he_in_Phi i.val i.isLt).2, (he_in_Phi j.val j.isLt).1]
          _ = e1 (lo + 2 * i.val) * (Phi * Bk * Phi) * e1 (lo + 2 * j.val) := by
                simp only [mul_assoc]
      rw [hB_ij]
      have hmul_U : ∀ x ∈ spanU, U i i * x * U j j ∈ spanU := by
        intro x hx
        induction hx using Submodule.span_induction with
        | zero => simp [spanU.zero_mem]
        | add a b _ _ ha hb => rw [mul_add, add_mul]; exact spanU.add_mem ha hb
        | smul s a _ ha => rw [mul_smul_comm, smul_mul_assoc]; exact spanU.smul_mem s ha
        | mem a ha =>
          rcases ha with ⟨⟨p, q'⟩, rfl⟩
          have h1 : U i i * U p q' * U j j =
              ((Uhi.E i i * Uhi.E p q') * Uhi.E j j).val := rfl
          rw [h1, Uhi.mul_eq]; split_ifs
          · rw [Uhi.mul_eq]; split_ifs
            · exact hU_mem i j
            · exact spanU.zero_mem
          · simp [spanU.zero_mem]
      exact hmul_U _ hB_PP
  have hB_eP : e1 k * Bk * Phi = e1 k * Bk * e1 lo := by
    dsimp only [Phi]; rw [← hsum_ch, Finset.mul_sum]
    rw [Finset.sum_eq_single ⟨0, hd_pos⟩]
    · simp
    · intro i _ hne
      have hi0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
      exact hB_off k (Finset.mem_insert_self _ _) (lo + 2 * i.val) (hmem_s1 i.val i.isLt)
        (by omega) (by omega) (by omega)
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hB_Pe : Phi * Bk * e1 k = e1 lo * Bk * e1 k := by
    dsimp only [Phi]; rw [← hsum_ch, Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_eq_single ⟨0, hd_pos⟩]
    · simp
    · intro i _ hne
      have hi0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
      exact hB_off (lo + 2 * i.val) (hmem_s1 i.val i.isLt) k (Finset.mem_insert_self _ _)
        (by omega) (by omega) (by omega)
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hD_eP : e1 k * Dk * Phi = e1 k * Dk * e1 lo := by
    dsimp only [Phi]; rw [← hsum_ch, Finset.mul_sum]
    rw [Finset.sum_eq_single ⟨0, hd_pos⟩]
    · simp
    · intro i _ hne
      have hi0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
      rw [hD_proj k (Finset.mem_insert_self _ _) (lo + 2 * i.val) (hmem_s1 i.val i.isLt),
        ite_eq_right (by omega), hB_off k (Finset.mem_insert_self _ _) (lo + 2 * i.val)
          (hmem_s1 i.val i.isLt) (by omega) (by omega) (by omega), smul_zero, sub_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hD_Pe : Phi * Dk * e1 k = e1 lo * Dk * e1 k := by
    dsimp only [Phi]; rw [← hsum_ch, Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_eq_single ⟨0, hd_pos⟩]
    · simp
    · intro i _ hne
      have hi0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
      rw [hD_proj (lo + 2 * i.val) (hmem_s1 i.val i.isLt) k (Finset.mem_insert_self _ _),
        ite_eq_right (by omega), hB_off (lo + 2 * i.val) (hmem_s1 i.val i.isLt) k
          (Finset.mem_insert_self _ _) (by omega) (by omega) (by omega), smul_zero, sub_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  refine ⟨U, fun a b c' d' => ?_, ?_, ?_, hB_eP, hB_Pe, hB_PP, hD_eP, hD_Pe, hD_PP⟩
  · change (Uhi.E a b * Uhi.E c' d').val = _
    rw [Uhi.mul_eq]; split_ifs <;> rfl
  · simp_rw [hUdiag]; exact hsum_ch
  · simpa using hUdiag ⟨0, hd_pos⟩

/-- Helper: kill the extra root `j = 0` when `k = 0 ∈ couple tj₁ tj₂ \ channelA`. -/
private theorem kill_extra_root_zero {R : Type*} [Ring R] [Algebra K R]
    {q : Kˣ} (hq : NotRootOfUnity q) (h2_ne : (2 : K) ≠ 0)
    {tj₁ tj₂ tj₃ : ℕ} (hk : 0 ∈ totalSpins tj₁ tj₂ tj₃)
    (h0_cpl : 0 ∈ couple tj₁ tj₂) (hnot : 0 ∉ channelA tj₁ tj₂ tj₃ 0)
    (hlo_eq : lowA tj₁ tj₂ tj₃ 0 = tj₃) (htj3_ge : 2 ≤ tj₃)
    (Ak Bk Dk : R)
    (h16k : Ak + (Delta q)⁻¹ • qComm q Bk Dk = (awA0 q tj₁ tj₂ tj₃ 0 / T q) • 1)
    (h17k : Bk + (Delta q)⁻¹ • qComm q Dk Ak = (awB0 q tj₁ tj₂ tj₃ 0 / T q) • 1)
    (h18k : Dk + (Delta q)⁻¹ • qComm q Ak Bk = (awC0 q tj₁ tj₂ tj₃ 0 / T q) • 1)
    (h417k : awOmega q (awA0 q tj₁ tj₂ tj₃ 0) (awB0 q tj₁ tj₂ tj₃ 0) (awC0 q tj₁ tj₂ tj₃ 0)
      Ak Bk Dk = awOmegaVal q tj₁ tj₂ tj₃ 0 • 1)
    (hspecA_s1 : Polynomial.aeval Ak (splitPoly (insert 0 (channelA tj₁ tj₂ tj₃ 0)) (chi q)) = 0)
    (hdiffB_k : Polynomial.aeval (chi q 0 • (1 : R) - Bk)
      (splitPoly (awDiffSet q tj₂ tj₃ tj₁) id) = 0)
    (hdiffD_k : Polynomial.aeval (chi q 0 • (1 : R) - Dk)
      (splitPoly (awDiffSet q tj₁ tj₃ tj₂) id) = 0)
    (hdiff_eval_ne : ∀ (a b c_sp k m : ℕ), a + b + c_sp = tj₁ + tj₂ + tj₃ →
      k ≤ tj₁ + tj₂ + tj₃ → m ≤ tj₁ + tj₂ + tj₃ → k ≠ m → (m, k) ∉ admissiblePairs a b c_sp →
      (splitPoly (awDiffSet q a b c_sp) id).eval (chi q k - chi q m) ≠ 0) :
    lagrangeIdem (insert 0 (channelA tj₁ tj₂ tj₃ 0)) (chi q) Ak 0 = 0 := by
  let s1 : Finset ℕ := insert 0 (channelA tj₁ tj₂ tj₃ 0)
  have hs1_ne : s1.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have h0s1 : 0 ∈ s1 := Finset.mem_insert_self _ _
  have hinj_s1 : Set.InjOn (chi q) (s1 : Set ℕ) := Set.injOn_of_injective (chi_injective hq)
  let e1 : ℕ → R := fun n => if n ∈ s1 then lagrangeIdem s1 (chi q) Ak n else 0
  suffices he0 : e1 0 = 0 by simpa [e1, h0s1] using he0
  have h12 : tj₁ = tj₂ := by
    have := (mem_couple_iff.mp h0_cpl).1; simp only [absDiff] at this; omega
  have ht1_pos : 0 < tj₁ := by
    have := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
    simp only [lowA, highA, absDiff, h12] at this htj3_ge ⊢; omega
  have helim0 := aw_corner_elim_zero_tk0_of_d'_zero hq h2_ne tj₁ tj₃ Ak Bk Dk
    (by simpa [h12] using h16k)
    (by simpa [h12] using h17k)
    (by simpa [h12] using h18k)
    (by simpa [h12] using h417k)
    s1 hs1_ne hspecA_s1 h0s1
  dsimp only at helim0
  by_cases htj3_2 : tj₃ = 2
  · obtain ⟨hU0_z, hBD_s, hquad⟩ := helim0.2 htj3_2
    obtain ⟨U, hUmul, hUsum, hU0_eq, hB_eP, hB_Pe, hB_PP, hD_eP, hD_Pe, hD_PP⟩ :=
      build_hi_matrix_units hq hk hnot (by simpa using hlo_eq) (by omega) Ak Bk Dk
        h16k h17k h18k h417k hspecA_s1
    have he0_idem : e1 0 * e1 0 = e1 0 := by
      simp only [e1, h0s1, ↓reduceIte]; exact lagrangeIdem_mul_self hinj_s1 hspecA_s1 h0s1
    have hlo_2 : lowA tj₁ tj₂ tj₃ 0 = 2 := by rw [hlo_eq, htj3_2]
    have hU0_is_e2 : U ⟨0, blockDim_pos tj₁ tj₂ tj₃ 0⟩ ⟨0, blockDim_pos tj₁ tj₂ tj₃ 0⟩ =
        e1 2 := by rw [hU0_eq, hlo_2]
    have h2s1 : 2 ∈ s1 := by
      rw [← hlo_2]
      refine Finset.mem_insert_of_mem ?_
      rw [channelA_eq_image_fin hk]
      exact Finset.mem_image.mpr ⟨⟨0, blockDim_pos tj₁ tj₂ tj₃ 0⟩, Finset.mem_univ _, by simp⟩
    have he2_idem : e1 2 * e1 2 = e1 2 := by
      simp only [e1, h2s1, ↓reduceIte]; exact lagrangeIdem_mul_self hinj_s1 hspecA_s1 h2s1
    have hB_pq0 : (e1 0 * Bk * e1 2) * (e1 2 * Bk * e1 0) = 0 := by
      calc
        (e1 0 * Bk * e1 2) * (e1 2 * Bk * e1 0)
            = e1 0 * Bk * (e1 2 * e1 2) * Bk * e1 0 := by simp only [mul_assoc]
        _ = e1 0 * Bk * e1 2 * Bk * e1 0 := by rw [he2_idem]
        _ = 0 := hU0_z
    have hD_pq0 : (e1 0 * Dk * e1 2) * (e1 2 * Dk * e1 0) = 0 := by
      have hD_eq : Dk = (awC0 q tj₁ tj₂ tj₃ 0 / T q) • 1 - (Delta q)⁻¹ • qComm q Ak Bk := by
        rw [← h18k]; abel
      have hA_m : ∀ n ∈ s1, Ak * e1 n = chi q n • e1 n := fun n hn => by
        simp only [e1, hn, ↓reduceIte]; exact mul_lagrangeIdem hinj_s1 hspecA_s1
      have he_m : ∀ n ∈ s1, e1 n * Ak = chi q n • e1 n := fun n hn => by
        simp only [e1, hn, ↓reduceIte]; exact lagrangeIdem_mul hinj_s1 hspecA_s1
      have hne02 : e1 0 * e1 2 = 0 := by
        simp only [e1, h0s1, h2s1, ↓reduceIte]
        exact lagrangeIdem_mul_of_ne hinj_s1 hspecA_s1 h2s1 (by omega)
      have hne20 : e1 2 * e1 0 = 0 := by
        simp only [e1, h0s1, h2s1, ↓reduceIte]
        exact lagrangeIdem_mul_of_ne hinj_s1 hspecA_s1 h0s1 (by omega)
      have h02 : ∃ c₁ : K, e1 0 * Dk * e1 2 = c₁ • (e1 0 * Bk * e1 2) := by
        refine ⟨-((Delta q)⁻¹ * ((q : K) * chi q 0 - (q : K)⁻¹ * chi q 2)), ?_⟩
        have h1 : e1 0 * (Ak * Bk) * e1 2 = chi q 0 • (e1 0 * Bk * e1 2) := by
          rw [← mul_assoc (e1 0), he_m 0 h0s1, smul_mul_assoc, smul_mul_assoc]
        have h2 : e1 0 * (Bk * Ak) * e1 2 = chi q 2 • (e1 0 * Bk * e1 2) := by
          rw [mul_assoc (e1 0), mul_assoc Bk, hA_m 2 h2s1, mul_smul_comm, mul_smul_comm, ← mul_assoc]
        rw [hD_eq]; simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
          mul_one, hne02, smul_zero, zero_sub, h1, h2]
        module
      have h20 : ∃ c₂ : K, e1 2 * Dk * e1 0 = c₂ • (e1 2 * Bk * e1 0) := by
        refine ⟨-((Delta q)⁻¹ * ((q : K) * chi q 2 - (q : K)⁻¹ * chi q 0)), ?_⟩
        have h1 : e1 2 * (Ak * Bk) * e1 0 = chi q 2 • (e1 2 * Bk * e1 0) := by
          rw [← mul_assoc (e1 2), he_m 2 h2s1, smul_mul_assoc, smul_mul_assoc]
        have h2 : e1 2 * (Bk * Ak) * e1 0 = chi q 0 • (e1 2 * Bk * e1 0) := by
          rw [mul_assoc (e1 2), mul_assoc Bk, hA_m 0 h0s1, mul_smul_comm, mul_smul_comm, ← mul_assoc]
        rw [hD_eq]; simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
          mul_one, hne20, smul_zero, zero_sub, h1, h2]
        module
      rcases h02 with ⟨c₁, hc₁⟩; rcases h20 with ⟨c₂, hc₂⟩
      rw [hc₁, hc₂, smul_mul_assoc, mul_smul_comm, hB_pq0, smul_zero, smul_zero]
    let B00 := e1 0 * Bk * e1 0
    let D00 := e1 0 * Dk * e1 0
    let rP := chi q (tj₁ + 2)
    let rM := mu q ((tj₁ : ℤ) - 1)
    have hr_ne : rP - rM ≠ 0 := by
      intro h0
      have hq0 : (q : K) ≠ 0 := q.ne_zero
      have hfac : mu q (((tj₁ + 2 : ℕ) : ℤ) + 1) - mu q ((tj₁ : ℤ) - 1) =
          ((q : K) ^ (((tj₁ + 2 : ℕ) : ℤ) + 1) - (q : K) ^ ((tj₁ : ℤ) - 1)) *
            (1 - ((q : K) ^ ((((tj₁ + 2 : ℕ) : ℤ) + 1) + ((tj₁ : ℤ) - 1)))⁻¹) := by
        simp only [mu, zpow_neg, zpow_add₀ hq0]; field_simp [hq0]; ring
      change mu q (((tj₁ + 2 : ℕ) : ℤ) + 1) - mu q ((tj₁ : ℤ) - 1) = 0 at h0
      rw [hfac, mul_eq_zero] at h0
      rcases h0 with h1 | h2
      · have : (q : K) ^ (4 : ℤ) = 1 := by
          have hsub : (q : K) ^ ((((tj₁ + 2 : ℕ) : ℤ) + 1) - ((tj₁ : ℤ) - 1)) = 1 := by
            rw [zpow_sub₀ hq0, div_eq_one_iff_eq (zpow_ne_zero _ hq0)]
            exact sub_eq_zero.mp h1
          convert hsub using 2; omega
        exact zpow_ne_one_of_ne_zero hq (by omega) this
      · have hinv : (q : K) ^ ((((tj₁ + 2 : ℕ) : ℤ) + 1) + ((tj₁ : ℤ) - 1)) = 1 :=
          inv_eq_one.mp (sub_eq_zero.mp h2).symm
        exact zpow_ne_one_of_ne_zero hq (by omega) hinv
    let ep : R := (rP - rM)⁻¹ • (B00 - rM • e1 0)
    let em : R := e1 0 - ep
    have he0_ep : e1 0 * ep = ep := by
      simp only [ep, B00, mul_smul_comm, mul_sub, ← mul_assoc, he0_idem]
    have he0_em : e1 0 * em = em := by
      simp only [em, mul_sub, he0_idem, he0_ep]
    have hB_ep : B00 * ep = rP • ep := by
      have hquad' : (B00 - rP • e1 0) * (B00 - rM • e1 0) = 0 := hquad
      have h1 : (B00 - rP • e1 0) * ep = 0 := by
        dsimp only [ep]; rw [mul_smul_comm, hquad', smul_zero]
      rw [sub_mul, smul_mul_assoc, he0_ep, sub_eq_zero] at h1
      exact h1
    have hD_em : D00 * em = rP • em := by
      have hB_em : B00 * em = rM • em := by
        have h1 : (B00 - rM • e1 0) * (B00 - rP • e1 0) = 0 := by
          have hcomm : (B00 - rM • e1 0) * (B00 - rP • e1 0) =
              (B00 - rP • e1 0) * (B00 - rM • e1 0) := by
            have hBe : B00 * e1 0 = B00 := by simp only [B00, mul_assoc, he0_idem]
            have heB : e1 0 * B00 = B00 := by simp only [B00, ← mul_assoc, he0_idem]
            rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
              mul_smul_comm, hBe, heB, he0_idem]
            rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
              mul_smul_comm, hBe, heB, he0_idem]
            module
          rw [hcomm]; exact hquad
        have hem_eq : em = -((rP - rM)⁻¹ • (B00 - rP • e1 0)) := by
          have hsc : 1 - (rP - rM)⁻¹ * (-rM) = -((rP - rM)⁻¹ * (-rP)) := by
            field_simp [hr_ne]; ring
          dsimp only [em, ep]
          calc
            e1 0 - (rP - rM)⁻¹ • (B00 - rM • e1 0)
                = (1 - (rP - rM)⁻¹ * (-rM)) • e1 0 - (rP - rM)⁻¹ • B00 := by module
            _ = (-((rP - rM)⁻¹ * (-rP))) • e1 0 - (rP - rM)⁻¹ • B00 := by rw [hsc]
            _ = -((rP - rM)⁻¹ • (B00 - rP • e1 0)) := by module
        have h2 : (B00 - rM • e1 0) * em = 0 := by
          rw [hem_eq, mul_neg, mul_smul_comm, h1, smul_zero, neg_zero]
        rw [sub_mul, smul_mul_assoc, he0_em, sub_eq_zero] at h2
        exact h2
      have hD_eq : D00 = (rP + rM) • e1 0 - B00 := by
        rw [← hBD_s]; abel
      rw [hD_eq, sub_mul, smul_mul_assoc, he0_em, hB_em, add_smul]; abel
    have hB_eP' : e1 0 * Bk * (1 - e1 0) = e1 0 * Bk * U ⟨0, blockDim_pos tj₁ tj₂ tj₃ 0⟩ ⟨0, blockDim_pos tj₁ tj₂ tj₃ 0⟩ := by
      rw [hU0_is_e2, ← hlo_2]; exact hB_eP
    have hB_Pe' : (1 - e1 0) * Bk * e1 0 = U ⟨0, blockDim_pos tj₁ tj₂ tj₃ 0⟩ ⟨0, blockDim_pos tj₁ tj₂ tj₃ 0⟩ * Bk * e1 0 := by
      rw [hU0_is_e2, ← hlo_2]; exact hB_Pe
    have hD_eP' : e1 0 * Dk * (1 - e1 0) = e1 0 * Dk * U ⟨0, blockDim_pos tj₁ tj₂ tj₃ 0⟩ ⟨0, blockDim_pos tj₁ tj₂ tj₃ 0⟩ := by
      rw [hU0_is_e2, ← hlo_2]; exact hD_eP
    have hD_Pe' : (1 - e1 0) * Dk * e1 0 = U ⟨0, blockDim_pos tj₁ tj₂ tj₃ 0⟩ ⟨0, blockDim_pos tj₁ tj₂ tj₃ 0⟩ * Dk * e1 0 := by
      rw [hU0_is_e2, ← hlo_2]; exact hD_Pe
    have hep_zero : ep = 0 := by
      have haev := corner_aeval_sub_mul_eq_smul (blockDim_pos tj₁ tj₂ tj₃ 0) (e1 0)
        he0_idem U hUmul hUsum Bk hB_eP' hB_Pe'
        (by rw [hU0_is_e2]; exact hB_pq0) hB_PP
        (chi q 0) rP ep he0_ep hB_ep (splitPoly (awDiffSet q tj₂ tj₃ tj₁) id)
      rw [hdiffB_k, mul_zero, zero_mul] at haev
      have hnotB : (tj₁ + 2, 0) ∉ admissiblePairs tj₂ tj₃ tj₁ := by
        intro hp
        have hm := (mem_admissiblePairs_iff.mp hp).2
        have := (mem_couple_iff.mp hm).1
        simp only [absDiff] at this; omega
      have hne_ev := hdiff_eval_ne tj₂ tj₃ tj₁ 0 (tj₁ + 2) (by omega) (by omega)
        (by omega) (by omega) hnotB
      exact (smul_eq_zero.mp haev.symm).resolve_left hne_ev
    have hem_zero : em = 0 := by
      have haev := corner_aeval_sub_mul_eq_smul (blockDim_pos tj₁ tj₂ tj₃ 0) (e1 0)
        he0_idem U hUmul hUsum Dk hD_eP' hD_Pe'
        (by rw [hU0_is_e2]; exact hD_pq0) hD_PP
        (chi q 0) rP em he0_em hD_em (splitPoly (awDiffSet q tj₁ tj₃ tj₂) id)
      rw [hdiffD_k, mul_zero, zero_mul] at haev
      have hnotD : (tj₁ + 2, 0) ∉ admissiblePairs tj₁ tj₃ tj₂ := by
        intro hp
        have hm := (mem_admissiblePairs_iff.mp hp).2
        have := (mem_couple_iff.mp hm).1
        simp only [absDiff, h12] at this; omega
      have hne_ev := hdiff_eval_ne tj₁ tj₃ tj₂ 0 (tj₁ + 2) (by omega) (by omega)
        (by omega) (by omega) hnotD
      exact (smul_eq_zero.mp haev.symm).resolve_left hne_ev
    calc
      e1 0 = ep + em := by simp [em]
      _ = 0 := by rw [hep_zero, hem_zero, add_zero]
  · have h2not : 2 ∉ s1 := by
      simp only [s1, Finset.mem_insert, mem_channelA_iff, hlo_eq]; omega
    have hU0_z : e1 0 * Bk * e1 2 * Bk * e1 0 = 0 := by simp [e1, h2not]
    have h0eq := helim0.1
    rw [hU0_z, smul_zero] at h0eq
    have hsc_ne : -(((chi q tj₁ ^ 2 - T q ^ 2) / T q ^ 2) *
        (chi q tj₃ - chi q 2) * (chi q tj₃ - chi q 0)) ≠ 0 := by
      refine neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
      · exact div_ne_zero (chi_sq_sub_T_sq_ne_zero hq ht1_pos) (pow_ne_zero 2 (T_ne_zero hq))
      · exact sub_ne_zero.mpr fun h => htj3_2 (chi_injective hq h)
      · exact sub_ne_zero.mpr fun h => by have := chi_injective hq h; omega
    exact (smul_eq_zero.mp h0eq.symm).resolve_left hsc_ne

/-- Helper: kill the extra root `j = k > 0` when `k ∈ couple tj₁ tj₂ \ channelA`. -/
private theorem kill_extra_root_pos {R : Type*} [Ring R] [Algebra K R]
    {q : Kˣ} (hq : NotRootOfUnity q)
    {tj₁ tj₂ tj₃ k : ℕ} (hk : k ∈ totalSpins tj₁ tj₂ tj₃) (hkpos : 0 < k)
    (hk_cpl : k ∈ couple tj₁ tj₂) (hnot : k ∉ channelA tj₁ tj₂ tj₃ k)
    (hk_lt_lo : k < lowA tj₁ tj₂ tj₃ k) (hlo_eq : lowA tj₁ tj₂ tj₃ k = tj₃ - k)
    (htj3_ge : 2 * k + 2 ≤ tj₃) (hk_le : k ≤ tj₁ + tj₂ + tj₃)
    (Ak Bk Dk : R)
    (h16k : Ak + (Delta q)⁻¹ • qComm q Bk Dk = (awA0 q tj₁ tj₂ tj₃ k / T q) • 1)
    (h17k : Bk + (Delta q)⁻¹ • qComm q Dk Ak = (awB0 q tj₁ tj₂ tj₃ k / T q) • 1)
    (h18k : Dk + (Delta q)⁻¹ • qComm q Ak Bk = (awC0 q tj₁ tj₂ tj₃ k / T q) • 1)
    (h417k : awOmega q (awA0 q tj₁ tj₂ tj₃ k) (awB0 q tj₁ tj₂ tj₃ k) (awC0 q tj₁ tj₂ tj₃ k)
      Ak Bk Dk = awOmegaVal q tj₁ tj₂ tj₃ k • 1)
    (hspecA_s1 : Polynomial.aeval Ak (splitPoly (insert k (channelA tj₁ tj₂ tj₃ k)) (chi q)) = 0)
    (hdiffB_k : Polynomial.aeval (chi q k • (1 : R) - Bk)
      (splitPoly (awDiffSet q tj₂ tj₃ tj₁) id) = 0)
    (hdiffD_k : Polynomial.aeval (chi q k • (1 : R) - Dk)
      (splitPoly (awDiffSet q tj₁ tj₃ tj₂) id) = 0)
    (hdiff_eval_ne : ∀ (a b c_sp k m : ℕ), a + b + c_sp = tj₁ + tj₂ + tj₃ →
      k ≤ tj₁ + tj₂ + tj₃ → m ≤ tj₁ + tj₂ + tj₃ → k ≠ m → (m, k) ∉ admissiblePairs a b c_sp →
      (splitPoly (awDiffSet q a b c_sp) id).eval (chi q k - chi q m) ≠ 0) :
    lagrangeIdem (insert k (channelA tj₁ tj₂ tj₃ k)) (chi q) Ak k = 0 := by
  let s1 : Finset ℕ := insert k (channelA tj₁ tj₂ tj₃ k)
  have hs1_ne : s1.Nonempty := ⟨k, Finset.mem_insert_self _ _⟩
  have hks1 : k ∈ s1 := Finset.mem_insert_self _ _
  have hinj_s1 : Set.InjOn (chi q) (s1 : Set ℕ) := Set.injOn_of_injective (chi_injective hq)
  let e1 : ℕ → R := fun n => if n ∈ s1 then lagrangeIdem s1 (chi q) Ak n else 0
  suffices he0 : e1 k = 0 by simpa [e1, hks1] using he0
  have hk_cpl' := mem_couple_iff.mp hk_cpl
  have hk0 : k ≠ 0 := by omega
  have helim := aw_corner_elim_pos_of_d'_zero hq tj₁ tj₂ tj₃ k Ak Bk Dk
    h16k h17k h18k h417k s1 hs1_ne hspecA_s1 hks1 hkpos
  dsimp only at helim
  by_cases htj3_eq : tj₃ = 2 * k + 2
  · have hL0 : (if 2 ≤ k then e1 k * Bk * e1 (k - 2) * Bk * e1 k else 0) = 0 := by
      split_ifs with h2k
      · have hnot_m2 : k - 2 ∉ s1 := by
          simp only [s1, Finset.mem_insert, mem_channelA_iff]; omega
        simp [e1, hnot_m2]
      · rfl
    by_cases hdiff_lt : absDiff tj₁ tj₂ < k
    · have hL_eq := helim.2
      rw [hL0, smul_zero] at hL_eq
      have hnum_ne : awRhoNum q tj₁ tj₂ tj₃ k (k : ℤ) ≠ 0 := by
        simp only [awRhoNum]
        refine mul_ne_zero ?_ ?_
        · exact awP4_ne_zero_of_ne hq hkpos (by omega) (by omega)
        · exact awP4_ne_zero_of_ne hq hkpos (by omega) (by simp only [absDiff]; omega)
      have hsc_ne : awRhoNum q tj₁ tj₂ tj₃ k (k : ℤ) /
          (qBr q k ^ 2 * qBr q (k + 1)) ≠ 0 :=
        div_ne_zero hnum_ne
          (mul_ne_zero (pow_ne_zero 2 (qBr_ne_zero hq hkpos)) (qBr_ne_zero hq (by omega)))
      exact (smul_eq_zero.mp hL_eq.symm).resolve_left hsc_ne
    · have hdiff_eq : absDiff tj₁ tj₂ = k := le_antisymm hk_cpl'.1 (by omega)
      obtain ⟨U, hUmul, hUsum, hU0_eq, hB_eP, hB_Pe, hB_PP, hD_eP, hD_Pe, hD_PP⟩ :=
        build_hi_matrix_units hq hk hnot hlo_eq htj3_eq Ak Bk Dk h16k h17k h18k h417k hspecA_s1
      have hlo_val : lowA tj₁ tj₂ tj₃ k = k + 2 := by rw [hlo_eq, htj3_eq]; omega
      have hU0_is : U ⟨0, blockDim_pos tj₁ tj₂ tj₃ k⟩ ⟨0, blockDim_pos tj₁ tj₂ tj₃ k⟩ =
          e1 (k + 2) := by rw [hU0_eq, hlo_val]
      have hk2_s1 : k + 2 ∈ s1 := by
        rw [← hlo_val]
        refine Finset.mem_insert_of_mem ?_
        rw [channelA_eq_image_fin hk]
        exact Finset.mem_image.mpr ⟨⟨0, blockDim_pos tj₁ tj₂ tj₃ k⟩, Finset.mem_univ _, by simp⟩
      have he0_idem : e1 k * e1 k = e1 k := by
        simp only [e1, hks1, ↓reduceIte]; exact lagrangeIdem_mul_self hinj_s1 hspecA_s1 hks1
      have he2_idem : e1 (k + 2) * e1 (k + 2) = e1 (k + 2) := by
        simp only [e1, hk2_s1, ↓reduceIte]; exact lagrangeIdem_mul_self hinj_s1 hspecA_s1 hk2_s1
      have hrho_z : awRho q tj₁ tj₂ tj₃ k k = 0 := by
        simp only [awRho, awRhoNum, awP4]
        have heq : (((k : ℕ) : ℤ) + 2) = (tj₃ : ℤ) - (k : ℤ) := by omega
        rw [heq, sub_self, mul_zero, mul_zero, zero_div]
      have hB_pq0 : (e1 k * Bk * e1 (k + 2)) * (e1 (k + 2) * Bk * e1 k) = 0 := by
        calc
          (e1 k * Bk * e1 (k + 2)) * (e1 (k + 2) * Bk * e1 k)
              = e1 k * Bk * (e1 (k + 2) * e1 (k + 2)) * Bk * e1 k := by simp only [mul_assoc]
          _ = e1 k * Bk * e1 (k + 2) * Bk * e1 k := by rw [he2_idem]
          _ = 0 := by rw [helim.1, hrho_z, zero_smul]
      have hBkk : e1 k * Bk * e1 k = awDiagB q tj₁ tj₂ tj₃ k k • e1 k := by
        have h3a := aw_elim_3a hq (awB0 q tj₁ tj₂ tj₃ k) (awC0 q tj₁ tj₂ tj₃ k) Ak Bk Dk h17k h18k
        have hproj := congrArg (fun x => e1 k * x * e1 k) h3a
        have hA_m : Ak * e1 k = chi q k • e1 k := by
          simp only [e1, hks1, ↓reduceIte]; exact mul_lagrangeIdem hinj_s1 hspecA_s1
        have he_m : e1 k * Ak = chi q k • e1 k := by
          simp only [e1, hks1, ↓reduceIte]; exact lagrangeIdem_mul hinj_s1 hspecA_s1
        have hABA : e1 k * (Ak * Bk * Ak) * e1 k = chi q k ^ 2 • (e1 k * Bk * e1 k) := by
          calc
            _ = (e1 k * Ak) * Bk * (Ak * e1 k) := by simp only [mul_assoc]
            _ = _ := by
              rw [he_m, hA_m, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, pow_two]
        have hBA2 : e1 k * (Bk * (Ak * Ak)) * e1 k = chi q k ^ 2 • (e1 k * Bk * e1 k) := by
          calc
            _ = e1 k * Bk * (Ak * (Ak * e1 k)) := by simp only [mul_assoc]
            _ = _ := by rw [hA_m, mul_smul_comm, hA_m, mul_smul_comm, mul_smul_comm, smul_smul, pow_two]
        have hA2B : e1 k * (Ak * Ak * Bk) * e1 k = chi q k ^ 2 • (e1 k * Bk * e1 k) := by
          calc
            _ = ((e1 k * Ak) * Ak) * Bk * e1 k := by simp only [mul_assoc]
            _ = _ := by simp only [he_m, smul_mul_assoc, smul_smul, pow_two]
        have hAe : e1 k * Ak * e1 k = chi q k • e1 k := by
          rw [he_m, smul_mul_assoc, he0_idem]
        simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          mul_one, he0_idem, hABA, hBA2, hA2B, hAe] at hproj
        have hqt : (q : K) ^ 2 + ((q : K) ^ 2)⁻¹ - 2 = tq q ^ 2 := by
          rw [tq_eq]; field_simp [q.ne_zero]; ring
        have hEq : (tq q ^ 2 * (chi q k ^ 2 - T q ^ 2)) • (e1 k * Bk * e1 k) =
            (tq q ^ 2 * (awC0 q tj₁ tj₂ tj₃ k * chi q k - T q * awB0 q tj₁ tj₂ tj₃ k)) • e1 k := by
          have hsub := congrArg (fun x => x - (tq q ^ 2 * T q ^ 2) • (e1 k * Bk * e1 k)) hproj
          have hL : (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (chi q k ^ 2 • (e1 k * Bk * e1 k)) -
              chi q k ^ 2 • (e1 k * Bk * e1 k) - chi q k ^ 2 • (e1 k * Bk * e1 k)) -
              (tq q ^ 2 * T q ^ 2) • (e1 k * Bk * e1 k) =
              (tq q ^ 2 * (chi q k ^ 2 - T q ^ 2)) • (e1 k * Bk * e1 k) := by
            simp only [smul_smul, ← sub_smul]; congr 1
            linear_combination chi q k ^ 2 * hqt
          have hR : (tq q ^ 2 • (T q ^ 2 • (e1 k * Bk * e1 k) +
              awC0 q tj₁ tj₂ tj₃ k • (chi q k • e1 k) -
              (T q * awB0 q tj₁ tj₂ tj₃ k) • e1 k)) -
              (tq q ^ 2 * T q ^ 2) • (e1 k * Bk * e1 k) =
              (tq q ^ 2 * (awC0 q tj₁ tj₂ tj₃ k * chi q k - T q * awB0 q tj₁ tj₂ tj₃ k)) • e1 k := by
            simp only [smul_sub, smul_add, smul_smul]
            rw [add_sub_assoc, add_sub_cancel_left, ← sub_smul]; congr 1; ring
          rw [← hL, ← hR]; exact hsub
        have hden_ne : tq q ^ 2 * (chi q k ^ 2 - T q ^ 2) ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 (tq_ne_zero hq)) (chi_sq_sub_T_sq_ne_zero hq hkpos)
        have hdiv := congrArg ((tq q ^ 2 * (chi q k ^ 2 - T q ^ 2))⁻¹ • ·) hEq
        rw [smul_smul, inv_mul_cancel₀ hden_ne, one_smul, smul_smul] at hdiv
        rw [hdiv]; congr 1
        simp only [awDiagB, hk0, ↓reduceIte]
        field_simp [tq_ne_zero hq, chi_sq_sub_T_sq_ne_zero hq hkpos]
      by_cases h12 : tj₂ ≤ tj₁
      · have htj1_eq : tj₁ = tj₂ + k := by simp only [absDiff] at hdiff_eq; omega
        have hβ_eq : awDiagB q tj₁ tj₂ tj₃ k k = chi q (tj₂ + 2 * k + 2) := by
          rw [htj1_eq, htj3_eq]; exact awDiagB_eq_chi_of_B2 hq tj₂ k hkpos
        have hBk_e0 : (e1 k * Bk * e1 k) * e1 k = chi q (tj₂ + 2 * k + 2) • e1 k := by
          rw [hBkk, hβ_eq, smul_mul_assoc, he0_idem]
        have haev := corner_aeval_sub_mul_eq_smul (blockDim_pos tj₁ tj₂ tj₃ k) (e1 k)
          he0_idem U hUmul hUsum Bk
          (by rw [hU0_is, ← hlo_val]; exact hB_eP)
          (by rw [hU0_is, ← hlo_val]; exact hB_Pe)
          (by rw [hU0_is]; exact hB_pq0) hB_PP
          (chi q k) (chi q (tj₂ + 2 * k + 2)) (e1 k) he0_idem hBk_e0
          (splitPoly (awDiffSet q tj₂ tj₃ tj₁) id)
        rw [hdiffB_k, mul_zero, zero_mul] at haev
        have hnotB : (tj₂ + 2 * k + 2, k) ∉ admissiblePairs tj₂ tj₃ tj₁ := by
          intro hp
          have hm := (mem_admissiblePairs_iff.mp hp).2
          have := (mem_couple_iff.mp hm).1
          simp only [absDiff] at this; omega
        have hne_ev := hdiff_eval_ne tj₂ tj₃ tj₁ k (tj₂ + 2 * k + 2) (by omega)
          hk_le (by omega) (by omega) hnotB
        exact (smul_eq_zero.mp haev.symm).resolve_left hne_ev
      · have htj2_eq : tj₂ = tj₁ + k := by simp only [absDiff] at hdiff_eq; omega
        have hD_pq0 : (e1 k * Dk * e1 (k + 2)) * (e1 (k + 2) * Dk * e1 k) = 0 := by
          have hD_eq : Dk = (awC0 q tj₁ tj₂ tj₃ k / T q) • 1 - (Delta q)⁻¹ • qComm q Ak Bk := by
            rw [← h18k]; abel
          have hA_m : ∀ n ∈ s1, Ak * e1 n = chi q n • e1 n := fun n hn => by
            simp only [e1, hn, ↓reduceIte]; exact mul_lagrangeIdem hinj_s1 hspecA_s1
          have he_m : ∀ n ∈ s1, e1 n * Ak = chi q n • e1 n := fun n hn => by
            simp only [e1, hn, ↓reduceIte]; exact lagrangeIdem_mul hinj_s1 hspecA_s1
          have hne02 : e1 k * e1 (k + 2) = 0 := by
            simp only [e1, hks1, hk2_s1, ↓reduceIte]
            exact lagrangeIdem_mul_of_ne hinj_s1 hspecA_s1 hk2_s1 (by omega)
          have hne20 : e1 (k + 2) * e1 k = 0 := by
            simp only [e1, hks1, hk2_s1, ↓reduceIte]
            exact lagrangeIdem_mul_of_ne hinj_s1 hspecA_s1 hks1 (by omega)
          have h02 : ∃ c₁ : K, e1 k * Dk * e1 (k + 2) = c₁ • (e1 k * Bk * e1 (k + 2)) := by
            refine ⟨-((Delta q)⁻¹ * ((q : K) * chi q k - (q : K)⁻¹ * chi q (k + 2))), ?_⟩
            have h1 : e1 k * (Ak * Bk) * e1 (k + 2) = chi q k • (e1 k * Bk * e1 (k + 2)) := by
              rw [← mul_assoc (e1 k), he_m k hks1, smul_mul_assoc, smul_mul_assoc]
            have h2 : e1 k * (Bk * Ak) * e1 (k + 2) =
                chi q (k + 2) • (e1 k * Bk * e1 (k + 2)) := by
              rw [mul_assoc (e1 k), mul_assoc Bk, hA_m (k + 2) hk2_s1, mul_smul_comm,
                mul_smul_comm, ← mul_assoc]
            rw [hD_eq]; simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
              mul_one, hne02, smul_zero, zero_sub, h1, h2]
            module
          have h20 : ∃ c₂ : K, e1 (k + 2) * Dk * e1 k = c₂ • (e1 (k + 2) * Bk * e1 k) := by
            refine ⟨-((Delta q)⁻¹ * ((q : K) * chi q (k + 2) - (q : K)⁻¹ * chi q k)), ?_⟩
            have h1 : e1 (k + 2) * (Ak * Bk) * e1 k =
                chi q (k + 2) • (e1 (k + 2) * Bk * e1 k) := by
              rw [← mul_assoc (e1 (k + 2)), he_m (k + 2) hk2_s1, smul_mul_assoc, smul_mul_assoc]
            have h2 : e1 (k + 2) * (Bk * Ak) * e1 k = chi q k • (e1 (k + 2) * Bk * e1 k) := by
              rw [mul_assoc (e1 (k + 2)), mul_assoc Bk, hA_m k hks1,
                mul_smul_comm, mul_smul_comm, ← mul_assoc]
            rw [hD_eq]; simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
              mul_one, hne20, smul_zero, zero_sub, h1, h2]
            module
          rcases h02 with ⟨c₁, hc₁⟩; rcases h20 with ⟨c₂, hc₂⟩
          rw [hc₁, hc₂, smul_mul_assoc, mul_smul_comm, hB_pq0, smul_zero, smul_zero]
        have hDkk : e1 k * Dk * e1 k = chi q (tj₁ + 2 * k + 2) • e1 k := by
          have hD_eq : Dk = (awC0 q tj₁ tj₂ tj₃ k / T q) • 1 - (Delta q)⁻¹ • qComm q Ak Bk := by
            rw [← h18k]; abel
          have hA_m : Ak * e1 k = chi q k • e1 k := by
            simp only [e1, hks1, ↓reduceIte]; exact mul_lagrangeIdem hinj_s1 hspecA_s1
          have he_m : e1 k * Ak = chi q k • e1 k := by
            simp only [e1, hks1, ↓reduceIte]; exact lagrangeIdem_mul hinj_s1 hspecA_s1
          have hqC : e1 k * qComm q Ak Bk * e1 k = (tq q * chi q k) • (e1 k * Bk * e1 k) := by
            simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
            have h1 : e1 k * (Ak * Bk) * e1 k = chi q k • (e1 k * Bk * e1 k) := by
              rw [← mul_assoc (e1 k), he_m, smul_mul_assoc, smul_mul_assoc]
            have h2 : e1 k * (Bk * Ak) * e1 k = chi q k • (e1 k * Bk * e1 k) := by
              rw [mul_assoc (e1 k), mul_assoc Bk, hA_m, mul_smul_comm, mul_smul_comm, ← mul_assoc]
            rw [h1, h2, smul_smul, smul_smul, ← sub_smul, tq_eq]; congr 1; ring
          rw [hD_eq]
          simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, he0_idem,
            hqC, hBkk, smul_smul, ← sub_smul]
          have hsc : awC0 q tj₁ tj₂ tj₃ k / T q -
              (Delta q)⁻¹ * (tq q * chi q k * awDiagB q tj₁ tj₂ tj₃ k k) =
              (awC0 q tj₁ tj₂ tj₃ k - chi q k * awDiagB q tj₁ tj₂ tj₃ k k) / T q := by
            rw [Delta_eq_tq_mul_T]; field_simp [tq_ne_zero hq, T_ne_zero hq]
          rw [hsc, htj2_eq, htj3_eq, awDiagD_eq_chi_of_B2 hq tj₁ k hkpos]
        have hDk_e0 : (e1 k * Dk * e1 k) * e1 k = chi q (tj₁ + 2 * k + 2) • e1 k := by
          rw [hDkk, smul_mul_assoc, he0_idem]
        have haev := corner_aeval_sub_mul_eq_smul (blockDim_pos tj₁ tj₂ tj₃ k) (e1 k)
          he0_idem U hUmul hUsum Dk
          (by rw [hU0_is, ← hlo_val]; exact hD_eP)
          (by rw [hU0_is, ← hlo_val]; exact hD_Pe)
          (by rw [hU0_is]; exact hD_pq0) hD_PP
          (chi q k) (chi q (tj₁ + 2 * k + 2)) (e1 k) he0_idem hDk_e0
          (splitPoly (awDiffSet q tj₁ tj₃ tj₂) id)
        rw [hdiffD_k, mul_zero, zero_mul] at haev
        have hnotD : (tj₁ + 2 * k + 2, k) ∉ admissiblePairs tj₁ tj₃ tj₂ := by
          intro hp
          have hm := (mem_admissiblePairs_iff.mp hp).2
          have := (mem_couple_iff.mp hm).1
          simp only [absDiff] at this; omega
        have hne_ev := hdiff_eval_ne tj₁ tj₃ tj₂ k (tj₁ + 2 * k + 2) (by omega)
          hk_le (by omega) (by omega) hnotD
        exact (smul_eq_zero.mp haev.symm).resolve_left hne_ev
  · have hnot_p2 : k + 2 ∉ s1 := by
      simp only [s1, Finset.mem_insert, mem_channelA_iff]; omega
    have hU0 : e1 k * Bk * e1 (k + 2) * Bk * e1 k = 0 := by simp [e1, hnot_p2]
    have hU_eq := helim.1
    rw [hU0] at hU_eq
    have hrho_ne : awRho q tj₁ tj₂ tj₃ k k ≠ 0 := by
      simp only [awRho, awRhoNum]
      have hcast : ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) := by omega
      rw [hcast]
      refine div_ne_zero (mul_ne_zero ?_ ?_) ?_
      · exact awP4_ne_zero_of_ne hq (M := k + 2) (by omega) (by
          have h1 := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
          have h2 : highA tj₁ tj₂ tj₃ k ≤ tj₁ + tj₂ := Nat.min_le_left _ _
          omega) (by have := hk_cpl'.1; omega)
      · exact awP4_ne_zero_of_ne hq (M := k + 2) (by omega) (by omega)
          (by simp only [absDiff, Nat.max_def, Nat.min_def]; split_ifs <;> omega)
      · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (qBr_ne_zero hq (by omega)))
          (qBr_ne_zero hq (by omega))) (qBr_ne_zero hq (by omega))
    exact (smul_eq_zero.mp hU_eq.symm).resolve_left hrho_ne

/-- **Abstract Generic Bijectivity of `φ_aw_full` (Conjecture 4.1):**
Over any field `K` of characteristic `≠ 2` and non-root of unity `q : Kˣ`, if all nonzero
differences `χ_{k₁} - χ_{j₁}` for spins `≤ tj₁ + tj₂ + tj₃` uniquely determine `(k₁, j₁)`,
then `φ_aw_full` is a `K`-algebra isomorphism onto `∀ k ∈ totalSpins, Mat_{d_k}(K)`. -/
theorem awFull_bijective_of_generic {q : Kˣ} (hq : NotRootOfUnity q) (h2_ne : (2 : K) ≠ 0)
    (tj₁ tj₂ tj₃ : ℕ)
    (hdiff_nz : ∀ k₁ j₁ k₂ j₂ : ℕ,
      k₁ ≤ tj₁ + tj₂ + tj₃ → j₁ ≤ tj₁ + tj₂ + tj₃ →
      k₂ ≤ tj₁ + tj₂ + tj₃ → j₂ ≤ tj₁ + tj₂ + tj₃ →
      k₁ ≠ j₁ → chi q k₁ - chi q j₁ = chi q k₂ - chi q j₂ → k₁ = k₂ ∧ j₁ = j₂) :
    Function.Bijective (φ_aw_full hq tj₁ tj₂ tj₃) := by
  let R := AWFull K q tj₁ tj₂ tj₃
  let ts := totalSpins tj₁ tj₂ tj₃
  have hts_ne : ts.Nonempty := totalSpins_nonempty tj₁ tj₂ tj₃
  have hchi_inj : Set.InjOn (chi q) (ts : Set ℕ) := Set.injOn_of_injective (chi_injective hq)
  let c : {k // k ∈ ts} → R := fun k => lagrangeIdem ts (chi q) (awfK K q tj₁ tj₂ tj₃) k.1
  have hidem : ∀ k : {k // k ∈ ts}, c k * c k = c k := fun k =>
    lagrangeIdem_mul_self hchi_inj (awf_specK q tj₁ tj₂ tj₃) k.2
  have horth : ∀ k₁ k₂ : {k // k ∈ ts}, k₁ ≠ k₂ → c k₁ * c k₂ = 0 := fun k₁ k₂ hne =>
    lagrangeIdem_mul_of_ne hchi_inj (awf_specK q tj₁ tj₂ tj₃) k₂.2 (fun h => hne (Subtype.ext h))
  have hsum : ∑ k : {k // k ∈ ts}, c k = 1 := by
    rw [Finset.sum_coe_sort ts (fun k => lagrangeIdem ts (chi q) (awfK K q tj₁ tj₂ tj₃) k)]
    exact sum_lagrangeIdem hchi_inj hts_ne
  have hcomm : ∀ (k : {k // k ∈ ts}) (x : R), c k * x = x * c k := fun k x =>
    lagrangeIdem_comm (awf_comm_K q tj₁ tj₂ tj₃) k.1 x
  let eBlk := PeirceCorner.centralBlockEquiv (K := K) c hidem horth hsum hcomm
  -- Helper: non-membership of `chi q k - chi q m` in `awDiffSet q a b c` when `k ≠ m` and `(m, k) ∉ admissiblePairs`.
  have hdiff_eval_ne : ∀ (a b c_sp k m : ℕ), a + b + c_sp = tj₁ + tj₂ + tj₃ →
      k ≤ tj₁ + tj₂ + tj₃ → m ≤ tj₁ + tj₂ + tj₃ → k ≠ m → (m, k) ∉ admissiblePairs a b c_sp →
      (splitPoly (awDiffSet q a b c_sp) id).eval (chi q k - chi q m) ≠ 0 := by
    intro a b c_sp k m hsum_abc hk_le hm_le hkm hnot
    simp only [splitPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, id_eq, Finset.prod_ne_zero_iff, sub_ne_zero]
    intro d hd heq
    classical
    rw [awDiffSet, Finset.mem_image] at hd
    rcases hd with ⟨⟨j', k'⟩, hp, rfl⟩
    have hp_mem := mem_admissiblePairs_iff.mp hp
    have hj'_le : j' ≤ tj₁ + tj₂ + tj₃ := by
      have := (mem_couple_iff.mp hp_mem.1).2.1; omega
    have hk'_le : k' ≤ tj₁ + tj₂ + tj₃ := by
      have h1 := (mem_couple_iff.mp hp_mem.1).2.1
      have h2 := (mem_couple_iff.mp hp_mem.2).2.1; omega
    obtain ⟨rfl, rfl⟩ := hdiff_nz k m k' j' hk_le hm_le hk'_le hj'_le hkm heq
    exact hnot hp
  -- For each `k ∈ ts`, prove `PeirceCorner (c k) ≃ₐ[K] Mat_{d_k}(K)`.
  have hblock_bij : ∀ k : {k // k ∈ ts},
      ∃ φk : PeirceCorner (c k) (hidem k) →ₐ[K]
          Matrix (Fin (blockDim tj₁ tj₂ tj₃ k.1)) (Fin (blockDim tj₁ tj₂ tj₃ k.1)) K,
        (∀ x : R, φk (PeirceCorner.centralProj (K := K) (he := hidem k) (hcomm k) x) =
          φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2 x) ∧
        Function.Bijective φk := by
    intro k
    let proj := PeirceCorner.centralProj (K := K) (he := hidem k) (hcomm k)
    let Rk := PeirceCorner (c k) (hidem k)
    let Ak : Rk := proj (awfA K q tj₁ tj₂ tj₃)
    let Bk : Rk := proj (awfB K q tj₁ tj₂ tj₃)
    let Dk : Rk := proj (awfD K q tj₁ tj₂ tj₃)
    have hK_eq : proj (awfK K q tj₁ tj₂ tj₃) = chi q k.1 • (1 : Rk) := by
      ext
      simp only [proj, PeirceCorner.val_centralProj]
      exact lagrangeIdem_mul hchi_inj (awf_specK q tj₁ tj₂ tj₃)
    have h16k : Ak + (Delta q)⁻¹ • qComm q Bk Dk = (awA0 q tj₁ tj₂ tj₃ k.1 / T q) • (1 : Rk) := by
      have h := congrArg proj (awf_rel216 q tj₁ tj₂ tj₃)
      simp only [qComm, map_add, map_sub, map_mul, map_smul, map_one, hK_eq] at h
      dsimp only [Ak, Bk, Dk, qComm]
      rw [h]; simp only [awA0, smul_smul, ← add_smul]; congr 1; ring
    have h17k : Bk + (Delta q)⁻¹ • qComm q Dk Ak = (awB0 q tj₁ tj₂ tj₃ k.1 / T q) • (1 : Rk) := by
      have h := congrArg proj (awf_rel217 q tj₁ tj₂ tj₃)
      simp only [qComm, map_add, map_sub, map_mul, map_smul, map_one, hK_eq] at h
      dsimp only [Ak, Bk, Dk, qComm]
      rw [h]; simp only [awB0, smul_smul, ← add_smul]; congr 1; ring
    have h18k : Dk + (Delta q)⁻¹ • qComm q Ak Bk = (awC0 q tj₁ tj₂ tj₃ k.1 / T q) • (1 : Rk) := by
      have h := congrArg proj (awf_rel218 q tj₁ tj₂ tj₃)
      simp only [qComm, map_add, map_sub, map_mul, map_smul, map_one, hK_eq] at h
      dsimp only [Ak, Bk, Dk, qComm]
      rw [h]; simp only [awC0, smul_smul, ← add_smul]; congr 1; ring
    have h417k : awOmega q (awA0 q tj₁ tj₂ tj₃ k.1) (awB0 q tj₁ tj₂ tj₃ k.1) (awC0 q tj₁ tj₂ tj₃ k.1)
        Ak Bk Dk = awOmegaVal q tj₁ tj₂ tj₃ k.1 • (1 : Rk) := by
      have h := congrArg proj (awf_rel417 q tj₁ tj₂ tj₃)
      simp only [map_add, map_sub, map_mul, map_smul, map_one, hK_eq] at h
      have hLHS : awOmega q (awA0 q tj₁ tj₂ tj₃ k.1) (awB0 q tj₁ tj₂ tj₃ k.1) (awC0 q tj₁ tj₂ tj₃ k.1)
          Ak Bk Dk =
          (q : K) • (((chi q tj₁ * chi q tj₂) • (1 : Rk) + chi q tj₃ • (chi q k.1 • (1 : Rk))) * Ak) +
          (q : K)⁻¹ • (((chi q tj₂ * chi q tj₃) • (1 : Rk) + chi q tj₁ • (chi q k.1 • (1 : Rk))) * Bk) +
          (q : K) • (((chi q tj₁ * chi q tj₃) • (1 : Rk) + chi q tj₂ • (chi q k.1 • (1 : Rk))) * Dk) -
          ((q : K) ^ 2) • (Ak * Ak) - (((q : K) ^ 2)⁻¹) • (Bk * Bk) -
          ((q : K) ^ 2) • (Dk * Dk) - (q : K) • (Ak * Bk * Dk) := by
        simp only [awOmega, awA0, awB0, awC0, smul_smul, ← add_smul, smul_mul_assoc, one_mul]
      have hRHS : (chi q tj₁ ^ 2 + chi q tj₂ ^ 2 + chi q tj₃ ^ 2 - T q ^ 2) • (1 : Rk) +
          chi q k.1 • (1 : Rk) * (chi q k.1 • (1 : Rk)) +
          (chi q tj₁ * chi q tj₂ * chi q tj₃) • (chi q k.1 • (1 : Rk)) =
          awOmegaVal q tj₁ tj₂ tj₃ k.1 • (1 : Rk) := by
        simp only [awOmegaVal, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, ← add_smul]
        congr 1; ring
      rw [hLHS, h, hRHS]
    have hspecA_big : Polynomial.aeval Ak (splitPoly (couple tj₁ tj₂) (chi q)) = 0 := by
      rw [Polynomial.aeval_algHom_apply, awf_specA, map_zero]
    have hdiffA_k : Polynomial.aeval (chi q k.1 • (1 : Rk) - Ak)
        (splitPoly (awDiffSet q tj₁ tj₂ tj₃) id) = 0 := by
      rw [← hK_eq, ← map_sub, Polynomial.aeval_algHom_apply, awf_diffA, map_zero]
    have hdiffB_k : Polynomial.aeval (chi q k.1 • (1 : Rk) - Bk)
        (splitPoly (awDiffSet q tj₂ tj₃ tj₁) id) = 0 := by
      rw [← hK_eq, ← map_sub, Polynomial.aeval_algHom_apply, awf_diffB, map_zero]
    have hdiffD_k : Polynomial.aeval (chi q k.1 • (1 : Rk) - Dk)
        (splitPoly (awDiffSet q tj₁ tj₃ tj₂) id) = 0 := by
      rw [← hK_eq, ← map_sub, Polynomial.aeval_algHom_apply, awf_diffD, map_zero]
    have hk_le : k.1 ≤ tj₁ + tj₂ + tj₃ := by
      rcases mem_totalSpins_iff.mp k.2 with ⟨r, hr, hkr⟩
      have h1 := (mem_couple_iff.mp hr).2.1
      have h2 := (mem_couple_iff.mp hkr).2.1; omega
    have hcpl_ne : (couple tj₁ tj₂).Nonempty := ⟨tj₁ + tj₂, by
      rw [mem_couple_iff]; simp only [absDiff]; omega⟩
    have hinjA : Set.InjOn (chi q) (couple tj₁ tj₂ : Set ℕ) :=
      Set.injOn_of_injective (chi_injective hq)
    -- Step 1: `awf_diffA` kills every Lagrange idempotent `j ∈ couple tj₁ tj₂ \ channelA` with `j ≠ k.1`.
    have hkill_ne : ∀ j ∈ couple tj₁ tj₂, j ∉ channelA tj₁ tj₂ tj₃ k.1 → j ≠ k.1 →
        lagrangeIdem (couple tj₁ tj₂) (chi q) Ak j = 0 := by
      intro j hj hnot hjne
      let ej := lagrangeIdem (couple tj₁ tj₂) (chi q) Ak j
      have hKA_mul : (chi q k.1 • (1 : Rk) - Ak) * ej = (chi q k.1 - chi q j) • ej := by
        rw [sub_mul, smul_mul_assoc, one_mul, mul_lagrangeIdem hinjA hspecA_big, ← sub_smul]
      have hj_le : j ≤ tj₁ + tj₂ + tj₃ := by
        have := (mem_couple_iff.mp hj).2.1; omega
      have hnot_adm : (j, k.1) ∉ admissiblePairs tj₁ tj₂ tj₃ := by
        intro hp
        rcases mem_admissiblePairs_iff.mp hp with ⟨hm1, hm2⟩
        apply hnot
        rw [mem_channelA_iff]; rw [mem_couple_iff] at hm1 hm2
        simp only [lowA, highA, absDiff] at hm1 hm2 ⊢; omega
      have hQ_eval : (splitPoly (awDiffSet q tj₁ tj₂ tj₃) id).eval (chi q k.1 - chi q j) ≠ 0 :=
        hdiff_eval_ne tj₁ tj₂ tj₃ k.1 j rfl hk_le hj_le hjne.symm hnot_adm
      have haeval : Polynomial.aeval (chi q k.1 • (1 : Rk) - Ak)
          (splitPoly (awDiffSet q tj₁ tj₂ tj₃) id) * ej =
          ((splitPoly (awDiffSet q tj₁ tj₂ tj₃) id).eval (chi q k.1 - chi q j)) • ej := by
        have hpow : ∀ n : ℕ, (chi q k.1 • (1 : Rk) - Ak) ^ n * ej =
            (chi q k.1 - chi q j) ^ n • ej := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', mul_assoc, ih, mul_smul_comm, hKA_mul, smul_smul, pow_succ]
        induction (splitPoly (awDiffSet q tj₁ tj₂ tj₃) id) using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ =>
          rw [map_add, add_mul, Polynomial.eval_add, add_smul, hp₁, hp₂]
        | monomial n a =>
          rw [Polynomial.aeval_monomial, Polynomial.eval_monomial,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, hpow n,
            smul_smul]
      rw [hdiffA_k, zero_mul] at haeval
      exact (smul_eq_zero.mp haeval.symm).resolve_left hQ_eval
    -- Step 2: Also kill the extra root `j = k.1` whenever `k.1 ∈ couple tj₁ tj₂ \ channelA`!
    have hkill_all : ∀ j ∈ couple tj₁ tj₂, j ∉ channelA tj₁ tj₂ tj₃ k.1 →
        lagrangeIdem (couple tj₁ tj₂) (chi q) Ak j = 0 := by
      intro j hj hnot
      by_cases hjk : j = k.1
      · subst hjk
        -- Here `k.1 ∈ couple tj₁ tj₂` and `k.1 ∉ channelA tj₁ tj₂ tj₃ k.1`.
        -- This forces `k.1 < lowA tj₁ tj₂ tj₃ k.1`, `lowA = tj₃ - k.1`, `tj₃ ≥ 2 * k.1 + 2`.
        have hk_cpl := mem_couple_iff.mp hj
        have hch_info : k.1 < lowA tj₁ tj₂ tj₃ k.1 ∧ lowA tj₁ tj₂ tj₃ k.1 = tj₃ - k.1 ∧
            2 * k.1 + 2 ≤ tj₃ := by
          have hk_ts := mem_totalSpins_iff_lowA_le_highA.mp k.2
          have hnot' : ¬(lowA tj₁ tj₂ tj₃ k.1 ≤ k.1 ∧ k.1 ≤ highA tj₁ tj₂ tj₃ k.1 ∧
              (k.1 + tj₁ + tj₂) % 2 = 0 ∧ (tj₁ + tj₂ + tj₃ + k.1) % 2 = 0) := by
            rwa [← mem_channelA_iff]
          have hhi_ge : k.1 ≤ highA tj₁ tj₂ tj₃ k.1 := by
            simp only [highA]; omega
          have hlt : k.1 < lowA tj₁ tj₂ tj₃ k.1 := by
            by_contra hge; push Not at hge
            exact hnot' ⟨hge, hhi_ge, hk_cpl.2.2, hk_ts.2⟩
          have hlow_eq : lowA tj₁ tj₂ tj₃ k.1 = tj₃ - k.1 := by
            simp only [lowA, absDiff] at hlt hk_cpl ⊢; omega
          have hge2 : 2 * k.1 + 2 ≤ tj₃ := by
            have hpar3 := hk_ts.2
            have hpar1 := hk_cpl.2.2
            omega
          exact ⟨hlt, hlow_eq, hge2⟩
        rcases hch_info with ⟨hk_lt_lo, hlo_eq, htj3_ge⟩
        -- Build the reduced spectral set `s1 := insert k.1 (channelA tj₁ tj₂ tj₃ k.1)`!
        let s1 : Finset ℕ := insert k.1 (channelA tj₁ tj₂ tj₃ k.1)
        have hs1_ne : s1.Nonempty := ⟨k.1, Finset.mem_insert_self _ _⟩
        have hs1_sub : s1 ⊆ couple tj₁ tj₂ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxA
          · exact hj
          · rw [mem_channelA_iff] at hxA; rw [mem_couple_iff]
            simp only [lowA, highA] at hxA; omega
        have hspecA_s1 : Polynomial.aeval Ak (splitPoly s1 (chi q)) = 0 := by
          calc
            Polynomial.aeval Ak (splitPoly s1 (chi q))
                = Polynomial.aeval Ak (splitPoly s1 (chi q)) *
                    ∑ x ∈ couple tj₁ tj₂, lagrangeIdem (couple tj₁ tj₂) (chi q) Ak x := by
                  rw [sum_lagrangeIdem hinjA hcpl_ne, mul_one]
            _ = ∑ x ∈ couple tj₁ tj₂,
                  Polynomial.aeval Ak (splitPoly s1 (chi q)) *
                    lagrangeIdem (couple tj₁ tj₂) (chi q) Ak x := Finset.mul_sum _ _ _
            _ = 0 := by
                refine Finset.sum_eq_zero fun x hx => ?_
                by_cases hxs1 : x ∈ s1
                · rw [aeval_mul_lagrangeIdem hinjA hspecA_big]
                  have hev : (splitPoly s1 (chi q)).eval (chi q x) = 0 := by
                    simp only [splitPoly, Polynomial.eval_prod, Polynomial.eval_sub,
                      Polynomial.eval_X, Polynomial.eval_C]
                    exact Finset.prod_eq_zero hxs1 (sub_self _)
                  rw [hev, zero_smul]
                · have hx_ch : x ∉ channelA tj₁ tj₂ tj₃ k.1 := fun h => hxs1 (Finset.mem_insert_of_mem h)
                  have hx_ne : x ≠ k.1 := fun h => hxs1 (h ▸ Finset.mem_insert_self _ _)
                  rw [hkill_ne x hx hx_ch hx_ne, mul_zero]
        -- Note `lagrangeIdem (couple tj₁ tj₂) (chi q) Ak x = lagrangeIdem s1 (chi q) Ak x` for `x ∈ s1`!
        have hinj_s1 : Set.InjOn (chi q) (s1 : Set ℕ) := Set.injOn_of_injective (chi_injective hq)
        let e1 : ℕ → Rk := fun n => if n ∈ s1 then lagrangeIdem s1 (chi q) Ak n else 0
        have he1_eq_big : ∀ x ∈ s1, lagrangeIdem (couple tj₁ tj₂) (chi q) Ak x = e1 x := by
          intro x hx
          simp only [e1, hx, ↓reduceIte]
          calc
            lagrangeIdem (couple tj₁ tj₂) (chi q) Ak x
                = lagrangeIdem (couple tj₁ tj₂) (chi q) Ak x *
                    ∑ y ∈ s1, lagrangeIdem s1 (chi q) Ak y := by
                  rw [sum_lagrangeIdem hinj_s1 hs1_ne, mul_one]
            _ = ∑ y ∈ s1, lagrangeIdem (couple tj₁ tj₂) (chi q) Ak x *
                  lagrangeIdem s1 (chi q) Ak y := Finset.mul_sum _ _ _
            _ = lagrangeIdem (couple tj₁ tj₂) (chi q) Ak x * lagrangeIdem s1 (chi q) Ak x := by
                refine Finset.sum_eq_single x (fun y hy hne => ?_) (fun h => (h hx).elim)
                change Polynomial.aeval Ak (Lagrange.basis (couple tj₁ tj₂) (chi q) x) *
                  lagrangeIdem s1 (chi q) Ak y = 0
                rw [aeval_mul_lagrangeIdem hinj_s1 hspecA_s1,
                  Lagrange.eval_basis_of_ne hne.symm (hs1_sub hy), zero_smul]
            _ = lagrangeIdem s1 (chi q) Ak x := by
                have h1 : lagrangeIdem (couple tj₁ tj₂) (chi q) Ak x * lagrangeIdem s1 (chi q) Ak x =
                    ((Lagrange.basis (couple tj₁ tj₂) (chi q) x).eval (chi q x)) •
                      lagrangeIdem s1 (chi q) Ak x := by
                  change Polynomial.aeval Ak (Lagrange.basis (couple tj₁ tj₂) (chi q) x) *
                    lagrangeIdem s1 (chi q) Ak x = _
                  exact aeval_mul_lagrangeIdem hinj_s1 hspecA_s1 _
                rw [h1, Lagrange.eval_basis_self hinjA (hs1_sub hx), one_smul]
        rw [he1_eq_big k.1 (Finset.mem_insert_self _ _)]
        simp only [e1, s1, Finset.mem_insert_self, ↓reduceIte]
        by_cases hk0 : k.1 = 0
        · rcases k with ⟨kv, hkm⟩
          dsimp only at *
          subst hk0
          exact kill_extra_root_zero hq h2_ne hkm hj hnot (by simpa using hlo_eq) (by omega)
            Ak Bk Dk h16k h17k h18k h417k hspecA_s1 hdiffB_k hdiffD_k hdiff_eval_ne
        · exact kill_extra_root_pos hq k.2 (Nat.pos_of_ne_zero hk0) hj hnot hk_lt_lo hlo_eq
            htj3_ge hk_le Ak Bk Dk h16k h17k h18k h417k hspecA_s1 hdiffB_k hdiffD_k hdiff_eval_ne
      · exact hkill_ne j hj hnot hjk
    -- Step 3: Conclude `aeval Ak (splitPoly (channelA k.1) (chi q)) = 0` and apply `bijective_of_d'_zero`!
    have hspecA_k : Polynomial.aeval Ak (splitPoly (channelA tj₁ tj₂ tj₃ k.1) (chi q)) = 0 := by
      calc
        Polynomial.aeval Ak (splitPoly (channelA tj₁ tj₂ tj₃ k.1) (chi q))
            = Polynomial.aeval Ak (splitPoly (channelA tj₁ tj₂ tj₃ k.1) (chi q)) *
                ∑ j ∈ couple tj₁ tj₂, lagrangeIdem (couple tj₁ tj₂) (chi q) Ak j := by
              rw [sum_lagrangeIdem hinjA hcpl_ne, mul_one]
        _ = ∑ j ∈ couple tj₁ tj₂,
              Polynomial.aeval Ak (splitPoly (channelA tj₁ tj₂ tj₃ k.1) (chi q)) *
                lagrangeIdem (couple tj₁ tj₂) (chi q) Ak j := Finset.mul_sum _ _ _
        _ = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            by_cases hmem : j ∈ channelA tj₁ tj₂ tj₃ k.1
            · rw [aeval_mul_lagrangeIdem hinjA hspecA_big]
              have hev : (splitPoly (channelA tj₁ tj₂ tj₃ k.1) (chi q)).eval (chi q j) = 0 := by
                simp only [splitPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
                  Polynomial.eval_C]
                exact Finset.prod_eq_zero hmem (sub_self _)
              rw [hev, zero_smul]
            · rw [hkill_all j hj hmem, mul_zero]
    have hgenk : ∀ U : Subalgebra K Rk, Ak ∈ U → Bk ∈ U → U = ⊤ := by
      intro U hA hB
      have hpre : U.comap proj = ⊤ := by
        refine awf_subalgebra_eq_top q tj₁ tj₂ tj₃ (U.comap proj) hA hB ?_
        show proj (awfK K q tj₁ tj₂ tj₃) ∈ U
        rw [hK_eq]; exact U.smul_mem U.one_mem _
      rw [eq_top_iff]; intro y _
      obtain ⟨x, rfl⟩ := PeirceCorner.centralProj_surjective (K := K) (he := hidem k) (hcomm k) y
      have : x ∈ U.comap proj := by rw [hpre]; trivial
      exact this
    let Sk : AWSectorData K Rk q tj₁ tj₂ tj₃ k.1 :=
      { hq := hq, hk := k.2, A := Ak, B := Bk, D := Dk,
        h16 := h16k, h17 := h17k, h18 := h18k, hspecA := hspecA_k, hgen := hgenk }
    have hd'_zero : Sk.d' = 0 := by
      simp only [AWSectorData.d', Sk, h417k, sub_self]
    have hφ_ck_one : φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2 (c k) = 1 := by
      have hK_sec : φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2 (awfK K q tj₁ tj₂ tj₃) =
          algebraMap K (Matrix (Fin (blockDim tj₁ tj₂ tj₃ k.1)) (Fin (blockDim tj₁ tj₂ tj₃ k.1)) K)
            (chi q k.1) := by
        rw [Algebra.algebraMap_eq_smul_one]
        change FreeAlgebra.lift K _ (awfGenK K) = _
        simp [awfGenK]
      have haev_alg : ∀ (p : K[X]) (x : K),
          Polynomial.aeval
            (algebraMap K (Matrix (Fin (blockDim tj₁ tj₂ tj₃ k.1)) (Fin (blockDim tj₁ tj₂ tj₃ k.1)) K) x) p =
          algebraMap K (Matrix (Fin (blockDim tj₁ tj₂ tj₃ k.1)) (Fin (blockDim tj₁ tj₂ tj₃ k.1)) K)
            (p.eval x) := fun p x => by
        have h1 := Polynomial.aeval_algHom_apply
          (Algebra.ofId K (Matrix (Fin (blockDim tj₁ tj₂ tj₃ k.1)) (Fin (blockDim tj₁ tj₂ tj₃ k.1)) K))
          x p
        simpa using h1
      simp only [c, lagrangeIdem, ← Polynomial.aeval_algHom_apply, hK_sec, haev_alg,
        Lagrange.eval_basis_self hchi_inj k.2, map_one]
    let φk : Rk →ₐ[K] Matrix (Fin (blockDim tj₁ tj₂ tj₃ k.1)) (Fin (blockDim tj₁ tj₂ tj₃ k.1)) K :=
      { toFun := fun y => φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2 y.val
        map_one' := hφ_ck_one
        map_mul' := fun x y => map_mul (φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2) x.val y.val
        map_zero' := map_zero (φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2)
        map_add' := fun x y => map_add (φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2) x.val y.val
        commutes' := fun a => by
          show φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2 (a • c k) = algebraMap K _ a
          rw [map_smul, hφ_ck_one, Algebra.algebraMap_eq_smul_one] }
    have hφk_proj : ∀ x : R, φk (proj x) = φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2 x := fun x => by
      show φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2 (c k * x) = _
      rw [map_mul, hφ_ck_one, one_mul]
    have hφk_surj : Function.Surjective φk := by
      intro M
      obtain ⟨x, hx⟩ := φ_aw_sector_surjective hq tj₁ tj₂ tj₃ k.1 k.2 M
      exact ⟨proj x, by rw [hφk_proj, hx]⟩
    have hspecB_k : Polynomial.aeval Bk (splitPoly (couple tj₂ tj₃) (chi q)) = 0 := by
      rw [Polynomial.aeval_algHom_apply, awf_specB, map_zero]
    have hcplB_ne : (couple tj₂ tj₃).Nonempty := ⟨tj₂ + tj₃, by
      rw [mem_couple_iff]; simp only [absDiff]; omega⟩
    exact ⟨φk, hφk_proj, Sk.bijective_of_d'_zero hd'_zero (couple tj₂ tj₃) hcplB_ne hspecB_k φk hφk_surj⟩
  choose φk hφk_proj hφk_bij using hblock_bij
  have hcomp : (φ_aw_full hq tj₁ tj₂ tj₃ : R → _) =
      (fun (f : ∀ k : {k // k ∈ ts}, PeirceCorner (c k) (hidem k)) k => φk k (f k)) ∘ eBlk := by
    funext x k
    exact (hφk_proj k x).symm
  rw [hcomp]
  refine Function.Bijective.comp ?_ eBlk.bijective
  exact ⟨fun f g hfg => funext fun k => (hφk_bij k).1 (congrFun hfg k),
    fun g => ⟨fun k => (hφk_bij k).2 (g k) |>.choose,
      funext fun k => (hφk_bij k).2 (g k) |>.choose_spec⟩⟩

end GenericFullBijective

end CrampeVinetZaimi

