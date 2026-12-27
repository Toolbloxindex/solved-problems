module

public import CrampeVinetZaimi.AskeyWilsonDef

@[expose] public section

/-!
# BlockStructure: Abstract `AW(3)` Path Algebra, Finiteness, and Theorem 4 Repair

This module develops the unified structural theory for any `K`-algebra `R` equipped with an
`AW(3)` sector `(A, B, D)` over a field `K` with a non-root-of-unity unit `q : Kˣ`:

1. **Literal quotient extraction lemmas** for `AWBlock`, `AWBlockRepaired`, and `AWFull`.
2. **`AWSectorData` spectral decomposition & 2×2 corner elimination:**
   - Lagrange idempotents `e r`, tridiagonality of `B` and `D`, diagonal formula for `j > 0`,
   - Scalar corner identities extracted directly from the explicit matrix verification
     `awAB_rel3b` and `awABD_rel417` in `AskeyWilsonDef.lean`,
   - Exact 2×2 elimination yielding universal backtrack formulas `p r * q r = (s r • 1 - d') * e r`
     and `q r * p r = (s r • 1 - d') * e (r + 1)` plus `tq^2 • N^2 = d' * e 0` at `lowA = 0`,
   - Monic annihilator polynomials `Rpoly r` and `Lpoly r`, `AlgebraCore.PathData`, and
     unconditional finite-dimensionality `Module.Finite K R` (including `finite_awBlock`).
3. **Theorem 4 (Exact Casimir Repair at all non-roots of unity):**
   - `AWSectorData.equivMatrix_of_d'_zero`: whenever `d' = 0`, `B` satisfies a split square-free
     polynomial, and `φ : R →ₐ[K] Mat_m(K)` is surjective, `φ` is a `K`-algebra isomorphism
     (via `AlgebraCore.PathData.toMatrixUnits`, `cornerMatrixEquiv`, and
     `eq_zero_of_sq_zero_of_matrix_splitPoly`).
   - Instantiated to `awBlockRepairedEquiv : AWBlockRepaired K q tj₁ tj₂ tj₃ tk ≃ₐ[K] Mat_{d_k}(K)`.
4. **Quadratic corner trace obstruction (`subsingleton_of_sq_eq_smul_of_matrix_splitPoly`):**
   - Used in `GenericTheorem.lean` to kill spurious `d' = s r` blocks when `lowA = 0` over both
     `RatFunc ℂ` and co-finite complex non-roots of unity.
-/

namespace CrampeVinetZaimi

open Polynomial
open CrampeVinetZaimi.AlgebraCore

/-! ## 1. Literal Quotient Extraction Lemmas -/

section QuotientExtraction

variable {K : Type*} [Field K]

private theorem mk_span_eq_zero {A : Type*} [Ring A] [Algebra K A] {S : Set A} (r : A) (hr : r ∈ S) :
    Ideal.Quotient.mkₐ K (TwoSidedIdeal.span S).asIdeal r = 0 := by
  change Ideal.Quotient.mk (TwoSidedIdeal.span S).asIdeal r = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span hr)

private theorem freeAlg_subalgebra_eq_top_of_gens {α : Type*} {S : Set (FreeAlgebra K α)}
    (U : Subalgebra K (FreeAlgebra K α ⧸ (TwoSidedIdeal.span S).asIdeal))
    (hgen : ∀ i : α, Ideal.Quotient.mkₐ K (TwoSidedIdeal.span S).asIdeal (FreeAlgebra.ι K i) ∈ U) :
    U = ⊤ := by
  let mk := Ideal.Quotient.mkₐ K (TwoSidedIdeal.span S).asIdeal
  have hmem : ∀ y : FreeAlgebra K α, mk y ∈ U := by
    intro y
    induction y using FreeAlgebra.induction with
    | grade0 c => rw [AlgHom.commutes]; exact U.algebraMap_mem c
    | grade1 i => exact hgen i
    | mul a b ha hb => rw [map_mul]; exact U.mul_mem ha hb
    | add a b ha hb => rw [map_add]; exact U.add_mem ha hb
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact hmem y

theorem awb_rel216 (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    awbA K q tj₁ tj₂ tj₃ tk + (Delta q)⁻¹ • qComm q (awbB K q tj₁ tj₂ tj₃ tk) (awbD K q tj₁ tj₂ tj₃ tk) =
      (awA0 q tj₁ tj₂ tj₃ tk / T q) • 1 := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWBlock K q tj₁ tj₂ tj₃ tk)
    (awGenA K + (Delta q)⁻¹ • qComm q (awGenB K) (awGenD K) - (awA0 q tj₁ tj₂ tj₃ tk / T q) • 1)
    (by simp [relSetAWBlock])
  simpa only [awbA, awbB, awbD, mkAWBlock, qComm, map_sub, map_add, map_mul, map_smul, map_one,
    sub_eq_zero] using h

theorem awb_rel217 (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    awbB K q tj₁ tj₂ tj₃ tk + (Delta q)⁻¹ • qComm q (awbD K q tj₁ tj₂ tj₃ tk) (awbA K q tj₁ tj₂ tj₃ tk) =
      (awB0 q tj₁ tj₂ tj₃ tk / T q) • 1 := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWBlock K q tj₁ tj₂ tj₃ tk)
    (awGenB K + (Delta q)⁻¹ • qComm q (awGenD K) (awGenA K) - (awB0 q tj₁ tj₂ tj₃ tk / T q) • 1)
    (by simp [relSetAWBlock])
  simpa only [awbA, awbB, awbD, mkAWBlock, qComm, map_sub, map_add, map_mul, map_smul, map_one,
    sub_eq_zero] using h

theorem awb_rel218 (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    awbD K q tj₁ tj₂ tj₃ tk + (Delta q)⁻¹ • qComm q (awbA K q tj₁ tj₂ tj₃ tk) (awbB K q tj₁ tj₂ tj₃ tk) =
      (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWBlock K q tj₁ tj₂ tj₃ tk)
    (awGenD K + (Delta q)⁻¹ • qComm q (awGenA K) (awGenB K) - (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1)
    (by simp [relSetAWBlock])
  simpa only [awbA, awbB, awbD, mkAWBlock, qComm, map_sub, map_add, map_mul, map_smul, map_one,
    sub_eq_zero] using h

theorem awb_rel219 (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    awbDp K q tj₁ tj₂ tj₃ tk + (Delta q)⁻¹ • qComm q (awbB K q tj₁ tj₂ tj₃ tk) (awbA K q tj₁ tj₂ tj₃ tk) =
      (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWBlock K q tj₁ tj₂ tj₃ tk)
    (awGenDp K + (Delta q)⁻¹ • qComm q (awGenB K) (awGenA K) - (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1)
    (by simp [relSetAWBlock])
  simpa only [awbA, awbB, awbDp, mkAWBlock, qComm, map_sub, map_add, map_mul, map_smul, map_one,
    sub_eq_zero] using h

theorem awb_specA (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    Polynomial.aeval (awbA K q tj₁ tj₂ tj₃ tk) (splitPoly (channelA tj₁ tj₂ tj₃ tk) (chi q)) = 0 := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWBlock K q tj₁ tj₂ tj₃ tk)
    (Polynomial.aeval (awGenA K) (splitPoly (channelA tj₁ tj₂ tj₃ tk) (chi q)))
    (by simp [relSetAWBlock])
  simpa only [awbA, mkAWBlock, Polynomial.aeval_algHom_apply] using h

theorem awb_specB (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    Polynomial.aeval (awbB K q tj₁ tj₂ tj₃ tk) (splitPoly (channelB tj₁ tj₂ tj₃ tk) (chi q)) = 0 := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWBlock K q tj₁ tj₂ tj₃ tk)
    (Polynomial.aeval (awGenB K) (splitPoly (channelB tj₁ tj₂ tj₃ tk) (chi q)))
    (by simp [relSetAWBlock])
  simpa only [awbB, mkAWBlock, Polynomial.aeval_algHom_apply] using h

theorem awb_subalgebra_eq_top (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ)
    (U : Subalgebra K (AWBlock K q tj₁ tj₂ tj₃ tk))
    (hA : awbA K q tj₁ tj₂ tj₃ tk ∈ U) (hB : awbB K q tj₁ tj₂ tj₃ tk ∈ U) : U = ⊤ := by
  have hD : awbD K q tj₁ tj₂ tj₃ tk ∈ U := by
    have h18 : awbD K q tj₁ tj₂ tj₃ tk = (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 -
        (Delta q)⁻¹ • qComm q (awbA K q tj₁ tj₂ tj₃ tk) (awbB K q tj₁ tj₂ tj₃ tk) := by
      rw [← awb_rel218]; abel
    rw [h18]
    exact U.sub_mem (U.smul_mem U.one_mem _)
      (U.smul_mem (U.sub_mem (U.smul_mem (U.mul_mem hA hB) _) (U.smul_mem (U.mul_mem hB hA) _)) _)
  have hDp : awbDp K q tj₁ tj₂ tj₃ tk ∈ U := by
    have h19 : awbDp K q tj₁ tj₂ tj₃ tk = (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 -
        (Delta q)⁻¹ • qComm q (awbB K q tj₁ tj₂ tj₃ tk) (awbA K q tj₁ tj₂ tj₃ tk) := by
      rw [← awb_rel219]; abel
    rw [h19]
    exact U.sub_mem (U.smul_mem U.one_mem _)
      (U.smul_mem (U.sub_mem (U.smul_mem (U.mul_mem hB hA) _) (U.smul_mem (U.mul_mem hA hB) _)) _)
  apply freeAlg_subalgebra_eq_top_of_gens U
  intro i
  fin_cases i
  · exact hA
  · exact hB
  · exact hD
  · exact hDp

theorem awr_rel417 (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    awOmega q (awA0 q tj₁ tj₂ tj₃ tk) (awB0 q tj₁ tj₂ tj₃ tk) (awC0 q tj₁ tj₂ tj₃ tk)
      (awrA K q tj₁ tj₂ tj₃ tk) (awrB K q tj₁ tj₂ tj₃ tk) (awrD K q tj₁ tj₂ tj₃ tk) =
      awOmegaVal q tj₁ tj₂ tj₃ tk • 1 := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWBlockRepaired K q tj₁ tj₂ tj₃ tk)
    (awOmega q (awA0 q tj₁ tj₂ tj₃ tk) (awB0 q tj₁ tj₂ tj₃ tk) (awC0 q tj₁ tj₂ tj₃ tk)
      (awGenA K) (awGenB K) (awGenD K) - awOmegaVal q tj₁ tj₂ tj₃ tk • 1)
    (by simp [relSetAWBlockRepaired])
  simpa only [awrA, awrB, awrD, mkAWBlockRepaired, awOmega, map_sub, map_add, map_mul, map_smul,
    map_one, sub_eq_zero] using h

theorem awr_rel216 (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    awrA K q tj₁ tj₂ tj₃ tk + (Delta q)⁻¹ • qComm q (awrB K q tj₁ tj₂ tj₃ tk) (awrD K q tj₁ tj₂ tj₃ tk) =
      (awA0 q tj₁ tj₂ tj₃ tk / T q) • 1 := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWBlockRepaired K q tj₁ tj₂ tj₃ tk)
    (awGenA K + (Delta q)⁻¹ • qComm q (awGenB K) (awGenD K) - (awA0 q tj₁ tj₂ tj₃ tk / T q) • 1)
    (by simp [relSetAWBlockRepaired, relSetAWBlock])
  simpa only [awrA, awrB, awrD, mkAWBlockRepaired, qComm, map_sub, map_add, map_mul, map_smul,
    map_one, sub_eq_zero] using h

theorem awr_rel217 (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    awrB K q tj₁ tj₂ tj₃ tk + (Delta q)⁻¹ • qComm q (awrD K q tj₁ tj₂ tj₃ tk) (awrA K q tj₁ tj₂ tj₃ tk) =
      (awB0 q tj₁ tj₂ tj₃ tk / T q) • 1 := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWBlockRepaired K q tj₁ tj₂ tj₃ tk)
    (awGenB K + (Delta q)⁻¹ • qComm q (awGenD K) (awGenA K) - (awB0 q tj₁ tj₂ tj₃ tk / T q) • 1)
    (by simp [relSetAWBlockRepaired, relSetAWBlock])
  simpa only [awrA, awrB, awrD, mkAWBlockRepaired, qComm, map_sub, map_add, map_mul, map_smul,
    map_one, sub_eq_zero] using h

theorem awr_rel218 (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    awrD K q tj₁ tj₂ tj₃ tk + (Delta q)⁻¹ • qComm q (awrA K q tj₁ tj₂ tj₃ tk) (awrB K q tj₁ tj₂ tj₃ tk) =
      (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWBlockRepaired K q tj₁ tj₂ tj₃ tk)
    (awGenD K + (Delta q)⁻¹ • qComm q (awGenA K) (awGenB K) - (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1)
    (by simp [relSetAWBlockRepaired, relSetAWBlock])
  simpa only [awrA, awrB, awrD, mkAWBlockRepaired, qComm, map_sub, map_add, map_mul, map_smul,
    map_one, sub_eq_zero] using h

theorem awr_rel219 (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    awrDp K q tj₁ tj₂ tj₃ tk + (Delta q)⁻¹ • qComm q (awrB K q tj₁ tj₂ tj₃ tk) (awrA K q tj₁ tj₂ tj₃ tk) =
      (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWBlockRepaired K q tj₁ tj₂ tj₃ tk)
    (awGenDp K + (Delta q)⁻¹ • qComm q (awGenB K) (awGenA K) - (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1)
    (by simp [relSetAWBlockRepaired, relSetAWBlock])
  simpa only [awrA, awrB, awrDp, mkAWBlockRepaired, qComm, map_sub, map_add, map_mul, map_smul,
    map_one, sub_eq_zero] using h

theorem awr_specA (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    Polynomial.aeval (awrA K q tj₁ tj₂ tj₃ tk) (splitPoly (channelA tj₁ tj₂ tj₃ tk) (chi q)) = 0 := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWBlockRepaired K q tj₁ tj₂ tj₃ tk)
    (Polynomial.aeval (awGenA K) (splitPoly (channelA tj₁ tj₂ tj₃ tk) (chi q)))
    (by simp [relSetAWBlockRepaired, relSetAWBlock])
  simpa only [awrA, mkAWBlockRepaired, Polynomial.aeval_algHom_apply] using h

theorem awr_specB (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    Polynomial.aeval (awrB K q tj₁ tj₂ tj₃ tk) (splitPoly (channelB tj₁ tj₂ tj₃ tk) (chi q)) = 0 := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWBlockRepaired K q tj₁ tj₂ tj₃ tk)
    (Polynomial.aeval (awGenB K) (splitPoly (channelB tj₁ tj₂ tj₃ tk) (chi q)))
    (by simp [relSetAWBlockRepaired, relSetAWBlock])
  simpa only [awrB, mkAWBlockRepaired, Polynomial.aeval_algHom_apply] using h

theorem awr_subalgebra_eq_top (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ)
    (U : Subalgebra K (AWBlockRepaired K q tj₁ tj₂ tj₃ tk))
    (hA : awrA K q tj₁ tj₂ tj₃ tk ∈ U) (hB : awrB K q tj₁ tj₂ tj₃ tk ∈ U) : U = ⊤ := by
  have hD : awrD K q tj₁ tj₂ tj₃ tk ∈ U := by
    have h18 : awrD K q tj₁ tj₂ tj₃ tk = (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 -
        (Delta q)⁻¹ • qComm q (awrA K q tj₁ tj₂ tj₃ tk) (awrB K q tj₁ tj₂ tj₃ tk) := by
      rw [← awr_rel218]; abel
    rw [h18]
    exact U.sub_mem (U.smul_mem U.one_mem _)
      (U.smul_mem (U.sub_mem (U.smul_mem (U.mul_mem hA hB) _) (U.smul_mem (U.mul_mem hB hA) _)) _)
  have hDp : awrDp K q tj₁ tj₂ tj₃ tk ∈ U := by
    have h19 : awrDp K q tj₁ tj₂ tj₃ tk = (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 -
        (Delta q)⁻¹ • qComm q (awrB K q tj₁ tj₂ tj₃ tk) (awrA K q tj₁ tj₂ tj₃ tk) := by
      rw [← awr_rel219]; abel
    rw [h19]
    exact U.sub_mem (U.smul_mem U.one_mem _)
      (U.smul_mem (U.sub_mem (U.smul_mem (U.mul_mem hB hA) _) (U.smul_mem (U.mul_mem hA hB) _)) _)
  apply freeAlg_subalgebra_eq_top_of_gens U
  intro i
  fin_cases i
  · exact hA
  · exact hB
  · exact hD
  · exact hDp

theorem awf_comm_K (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) (x : AWFull K q tj₁ tj₂ tj₃) :
    awfK K q tj₁ tj₂ tj₃ * x = x * awfK K q tj₁ tj₂ tj₃ := by
  let Csub : Subalgebra K (AWFull K q tj₁ tj₂ tj₃) :=
    { carrier := {y | awfK K q tj₁ tj₂ tj₃ * y = y * awfK K q tj₁ tj₂ tj₃}
      mul_mem' := fun {a b} ha hb => by
        show awfK K q tj₁ tj₂ tj₃ * (a * b) = a * b * awfK K q tj₁ tj₂ tj₃
        rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
      one_mem' := by show awfK K q tj₁ tj₂ tj₃ * 1 = 1 * awfK K q tj₁ tj₂ tj₃; simp
      add_mem' := fun {a b} ha hb => by
        show awfK K q tj₁ tj₂ tj₃ * (a + b) = (a + b) * awfK K q tj₁ tj₂ tj₃
        rw [mul_add, add_mul, ha, hb]
      zero_mem' := by show awfK K q tj₁ tj₂ tj₃ * 0 = 0 * awfK K q tj₁ tj₂ tj₃; simp
      algebraMap_mem' := fun c => by
        show awfK K q tj₁ tj₂ tj₃ * algebraMap K _ c = algebraMap K _ c * awfK K q tj₁ tj₂ tj₃
        rw [Algebra.commutes] }
  have htop : Csub = ⊤ := by
    apply freeAlg_subalgebra_eq_top_of_gens Csub
    intro i
    fin_cases i
    · have h := mk_span_eq_zero (K := K) (S := relSetAWFull K q tj₁ tj₂ tj₃)
        (awfGenK K * awfGenA K - awfGenA K * awfGenK K) (by simp [relSetAWFull])
      show awfK K q tj₁ tj₂ tj₃ * awfA K q tj₁ tj₂ tj₃ = awfA K q tj₁ tj₂ tj₃ * awfK K q tj₁ tj₂ tj₃
      simpa only [awfA, awfK, mkAWFull, map_sub, map_mul, sub_eq_zero] using h
    · have h := mk_span_eq_zero (K := K) (S := relSetAWFull K q tj₁ tj₂ tj₃)
        (awfGenK K * awfGenB K - awfGenB K * awfGenK K) (by simp [relSetAWFull])
      show awfK K q tj₁ tj₂ tj₃ * awfB K q tj₁ tj₂ tj₃ = awfB K q tj₁ tj₂ tj₃ * awfK K q tj₁ tj₂ tj₃
      simpa only [awfB, awfK, mkAWFull, map_sub, map_mul, sub_eq_zero] using h
    · have h := mk_span_eq_zero (K := K) (S := relSetAWFull K q tj₁ tj₂ tj₃)
        (awfGenK K * awfGenD K - awfGenD K * awfGenK K) (by simp [relSetAWFull])
      show awfK K q tj₁ tj₂ tj₃ * awfD K q tj₁ tj₂ tj₃ = awfD K q tj₁ tj₂ tj₃ * awfK K q tj₁ tj₂ tj₃
      simpa only [awfD, awfK, mkAWFull, map_sub, map_mul, sub_eq_zero] using h
    · have h := mk_span_eq_zero (K := K) (S := relSetAWFull K q tj₁ tj₂ tj₃)
        (awfGenK K * awfGenDp K - awfGenDp K * awfGenK K) (by simp [relSetAWFull])
      show awfK K q tj₁ tj₂ tj₃ * awfDp K q tj₁ tj₂ tj₃ = awfDp K q tj₁ tj₂ tj₃ * awfK K q tj₁ tj₂ tj₃
      simpa only [awfDp, awfK, mkAWFull, map_sub, map_mul, sub_eq_zero] using h
    · rfl
  have hx : x ∈ Csub := by rw [htop]; trivial
  exact hx

theorem awf_rel216 (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) :
    awfA K q tj₁ tj₂ tj₃ + (Delta q)⁻¹ • qComm q (awfB K q tj₁ tj₂ tj₃) (awfD K q tj₁ tj₂ tj₃) =
      (T q)⁻¹ • ((chi q tj₁ * chi q tj₂) • 1 + chi q tj₃ • awfK K q tj₁ tj₂ tj₃) := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWFull K q tj₁ tj₂ tj₃)
    (awfGenA K + (Delta q)⁻¹ • qComm q (awfGenB K) (awfGenD K) -
      (T q)⁻¹ • ((chi q tj₁ * chi q tj₂) • 1 + chi q tj₃ • awfGenK K))
    (by simp [relSetAWFull])
  simpa only [awfA, awfB, awfD, awfK, mkAWFull, qComm, map_sub, map_add, map_mul, map_smul,
    map_one, sub_eq_zero] using h

theorem awf_rel217 (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) :
    awfB K q tj₁ tj₂ tj₃ + (Delta q)⁻¹ • qComm q (awfD K q tj₁ tj₂ tj₃) (awfA K q tj₁ tj₂ tj₃) =
      (T q)⁻¹ • ((chi q tj₂ * chi q tj₃) • 1 + chi q tj₁ • awfK K q tj₁ tj₂ tj₃) := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWFull K q tj₁ tj₂ tj₃)
    (awfGenB K + (Delta q)⁻¹ • qComm q (awfGenD K) (awfGenA K) -
      (T q)⁻¹ • ((chi q tj₂ * chi q tj₃) • 1 + chi q tj₁ • awfGenK K))
    (by simp [relSetAWFull])
  simpa only [awfA, awfB, awfD, awfK, mkAWFull, qComm, map_sub, map_add, map_mul, map_smul,
    map_one, sub_eq_zero] using h

theorem awf_rel218 (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) :
    awfD K q tj₁ tj₂ tj₃ + (Delta q)⁻¹ • qComm q (awfA K q tj₁ tj₂ tj₃) (awfB K q tj₁ tj₂ tj₃) =
      (T q)⁻¹ • ((chi q tj₁ * chi q tj₃) • 1 + chi q tj₂ • awfK K q tj₁ tj₂ tj₃) := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWFull K q tj₁ tj₂ tj₃)
    (awfGenD K + (Delta q)⁻¹ • qComm q (awfGenA K) (awfGenB K) -
      (T q)⁻¹ • ((chi q tj₁ * chi q tj₃) • 1 + chi q tj₂ • awfGenK K))
    (by simp [relSetAWFull])
  simpa only [awfA, awfB, awfD, awfK, mkAWFull, qComm, map_sub, map_add, map_mul, map_smul,
    map_one, sub_eq_zero] using h

theorem awf_rel219 (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) :
    awfDp K q tj₁ tj₂ tj₃ + (Delta q)⁻¹ • qComm q (awfB K q tj₁ tj₂ tj₃) (awfA K q tj₁ tj₂ tj₃) =
      (T q)⁻¹ • ((chi q tj₁ * chi q tj₃) • 1 + chi q tj₂ • awfK K q tj₁ tj₂ tj₃) := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWFull K q tj₁ tj₂ tj₃)
    (awfGenDp K + (Delta q)⁻¹ • qComm q (awfGenB K) (awfGenA K) -
      (T q)⁻¹ • ((chi q tj₁ * chi q tj₃) • 1 + chi q tj₂ • awfGenK K))
    (by simp [relSetAWFull])
  simpa only [awfA, awfB, awfDp, awfK, mkAWFull, qComm, map_sub, map_add, map_mul, map_smul,
    map_one, sub_eq_zero] using h

theorem awf_rel417 (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) :
    (q : K) • (((chi q tj₁ * chi q tj₂) • 1 + chi q tj₃ • awfK K q tj₁ tj₂ tj₃) * awfA K q tj₁ tj₂ tj₃) +
      (q : K)⁻¹ • (((chi q tj₂ * chi q tj₃) • 1 + chi q tj₁ • awfK K q tj₁ tj₂ tj₃) * awfB K q tj₁ tj₂ tj₃) +
      (q : K) • (((chi q tj₁ * chi q tj₃) • 1 + chi q tj₂ • awfK K q tj₁ tj₂ tj₃) * awfD K q tj₁ tj₂ tj₃) -
      ((q : K) ^ 2) • (awfA K q tj₁ tj₂ tj₃ * awfA K q tj₁ tj₂ tj₃) -
      (((q : K) ^ 2)⁻¹) • (awfB K q tj₁ tj₂ tj₃ * awfB K q tj₁ tj₂ tj₃) -
      ((q : K) ^ 2) • (awfD K q tj₁ tj₂ tj₃ * awfD K q tj₁ tj₂ tj₃) -
      (q : K) • (awfA K q tj₁ tj₂ tj₃ * awfB K q tj₁ tj₂ tj₃ * awfD K q tj₁ tj₂ tj₃) =
    (chi q tj₁ ^ 2 + chi q tj₂ ^ 2 + chi q tj₃ ^ 2 - T q ^ 2) • 1 +
      awfK K q tj₁ tj₂ tj₃ * awfK K q tj₁ tj₂ tj₃ +
      (chi q tj₁ * chi q tj₂ * chi q tj₃) • awfK K q tj₁ tj₂ tj₃ := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWFull K q tj₁ tj₂ tj₃)
    ((q : K) • (((chi q tj₁ * chi q tj₂) • 1 + chi q tj₃ • awfGenK K) * awfGenA K) +
      (q : K)⁻¹ • (((chi q tj₂ * chi q tj₃) • 1 + chi q tj₁ • awfGenK K) * awfGenB K) +
      (q : K) • (((chi q tj₁ * chi q tj₃) • 1 + chi q tj₂ • awfGenK K) * awfGenD K) -
      ((q : K) ^ 2) • (awfGenA K * awfGenA K) -
      (((q : K) ^ 2)⁻¹) • (awfGenB K * awfGenB K) -
      ((q : K) ^ 2) • (awfGenD K * awfGenD K) -
      (q : K) • (awfGenA K * awfGenB K * awfGenD K) -
      ((chi q tj₁ ^ 2 + chi q tj₂ ^ 2 + chi q tj₃ ^ 2 - T q ^ 2) • 1 +
        awfGenK K * awfGenK K +
        (chi q tj₁ * chi q tj₂ * chi q tj₃) • awfGenK K))
    (by simp [relSetAWFull])
  simpa only [awfA, awfB, awfD, awfK, mkAWFull, map_sub, map_add, map_mul, map_smul, map_one,
    sub_eq_zero] using h

theorem awf_specK (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) :
    Polynomial.aeval (awfK K q tj₁ tj₂ tj₃) (splitPoly (totalSpins tj₁ tj₂ tj₃) (chi q)) = 0 := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWFull K q tj₁ tj₂ tj₃)
    (Polynomial.aeval (awfGenK K) (splitPoly (totalSpins tj₁ tj₂ tj₃) (chi q)))
    (by simp [relSetAWFull])
  simpa only [awfK, mkAWFull, Polynomial.aeval_algHom_apply] using h

theorem awf_specA (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) :
    Polynomial.aeval (awfA K q tj₁ tj₂ tj₃) (splitPoly (couple tj₁ tj₂) (chi q)) = 0 := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWFull K q tj₁ tj₂ tj₃)
    (Polynomial.aeval (awfGenA K) (splitPoly (couple tj₁ tj₂) (chi q)))
    (by simp [relSetAWFull])
  simpa only [awfA, mkAWFull, Polynomial.aeval_algHom_apply] using h

theorem awf_specB (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) :
    Polynomial.aeval (awfB K q tj₁ tj₂ tj₃) (splitPoly (couple tj₂ tj₃) (chi q)) = 0 := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWFull K q tj₁ tj₂ tj₃)
    (Polynomial.aeval (awfGenB K) (splitPoly (couple tj₂ tj₃) (chi q)))
    (by simp [relSetAWFull])
  simpa only [awfB, mkAWFull, Polynomial.aeval_algHom_apply] using h

theorem awf_specD (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) :
    Polynomial.aeval (awfD K q tj₁ tj₂ tj₃) (splitPoly (couple tj₁ tj₃) (chi q)) = 0 := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWFull K q tj₁ tj₂ tj₃)
    (Polynomial.aeval (awfGenD K) (splitPoly (couple tj₁ tj₃) (chi q)))
    (by simp [relSetAWFull])
  simpa only [awfD, mkAWFull, Polynomial.aeval_algHom_apply] using h

theorem awf_diffA (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) :
    Polynomial.aeval (awfK K q tj₁ tj₂ tj₃ - awfA K q tj₁ tj₂ tj₃)
      (splitPoly (awDiffSet q tj₁ tj₂ tj₃) id) = 0 := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWFull K q tj₁ tj₂ tj₃)
    (Polynomial.aeval (awfGenK K - awfGenA K) (splitPoly (awDiffSet q tj₁ tj₂ tj₃) id))
    (by simp [relSetAWFull])
  rw [awfK, awfA, ← map_sub, Polynomial.aeval_algHom_apply]
  exact h

theorem awf_diffB (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) :
    Polynomial.aeval (awfK K q tj₁ tj₂ tj₃ - awfB K q tj₁ tj₂ tj₃)
      (splitPoly (awDiffSet q tj₂ tj₃ tj₁) id) = 0 := by
  have h := mk_span_eq_zero (K := K) (S := relSetAWFull K q tj₁ tj₂ tj₃)
    (Polynomial.aeval (awfGenK K - awfGenB K) (splitPoly (awDiffSet q tj₂ tj₃ tj₁) id))
    (by simp [relSetAWFull])
  rw [awfK, awfB, ← map_sub, Polynomial.aeval_algHom_apply]
  exact h

theorem awf_subalgebra_eq_top (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ)
    (U : Subalgebra K (AWFull K q tj₁ tj₂ tj₃))
    (hA : awfA K q tj₁ tj₂ tj₃ ∈ U) (hB : awfB K q tj₁ tj₂ tj₃ ∈ U) (hK : awfK K q tj₁ tj₂ tj₃ ∈ U) :
    U = ⊤ := by
  have hC0 : (T q)⁻¹ • ((chi q tj₁ * chi q tj₃) • (1 : AWFull K q tj₁ tj₂ tj₃) +
      chi q tj₂ • awfK K q tj₁ tj₂ tj₃) ∈ U :=
    U.smul_mem (U.add_mem (U.smul_mem U.one_mem _) (U.smul_mem hK _)) _
  have hD : awfD K q tj₁ tj₂ tj₃ ∈ U := by
    have h18 : awfD K q tj₁ tj₂ tj₃ = (T q)⁻¹ • ((chi q tj₁ * chi q tj₃) • 1 +
        chi q tj₂ • awfK K q tj₁ tj₂ tj₃) -
        (Delta q)⁻¹ • qComm q (awfA K q tj₁ tj₂ tj₃) (awfB K q tj₁ tj₂ tj₃) := by
      rw [← awf_rel218]; abel
    rw [h18]
    exact U.sub_mem hC0
      (U.smul_mem (U.sub_mem (U.smul_mem (U.mul_mem hA hB) _) (U.smul_mem (U.mul_mem hB hA) _)) _)
  have hDp : awfDp K q tj₁ tj₂ tj₃ ∈ U := by
    have h19 : awfDp K q tj₁ tj₂ tj₃ = (T q)⁻¹ • ((chi q tj₁ * chi q tj₃) • 1 +
        chi q tj₂ • awfK K q tj₁ tj₂ tj₃) -
        (Delta q)⁻¹ • qComm q (awfB K q tj₁ tj₂ tj₃) (awfA K q tj₁ tj₂ tj₃) := by
      rw [← awf_rel219]; abel
    rw [h19]
    exact U.sub_mem hC0
      (U.smul_mem (U.sub_mem (U.smul_mem (U.mul_mem hB hA) _) (U.smul_mem (U.mul_mem hA hB) _)) _)
  apply freeAlg_subalgebra_eq_top_of_gens U
  intro i
  fin_cases i
  · exact hA
  · exact hB
  · exact hD
  · exact hDp
  · exact hK

end QuotientExtraction

/-! ## 2. Scalar Corner Identities from Explicit Matrices -/

section ScalarCornerIdentities

variable {K : Type*} [Field K]

/-- Nonvanishing of the `(3a)` off-tridiagonal spectral factor for `|a - b| ∉ {0, 2}`. -/
theorem aw_tridiag_coeff_ne_zero {q : Kˣ} (hq : NotRootOfUnity q) {a b : ℕ}
    (h0 : a ≠ b) (h1 : a + 2 ≠ b) (h2 : b + 2 ≠ a) :
    ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q a * chi q b -
      chi q b ^ 2 - chi q a ^ 2 - tq q ^ 2 * T q ^ 2 ≠ 0 := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hfac : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q a * chi q b -
      chi q b ^ 2 - chi q a ^ 2 - tq q ^ 2 * T q ^ 2 =
      -(mu q (((a : ℤ) + 1) - ((b : ℤ) + 1)) - mu q 2) *
        (mu q (((a : ℤ) + 1) + ((b : ℤ) + 1)) - mu q 2) := by
    have hDT : tq q ^ 2 * T q ^ 2 = Delta q ^ 2 := by rw [Delta_eq_tq_mul_T]; ring
    rw [hDT, Delta_eq]
    simp only [chi, mu]
    have e1 : (q : K) ^ (((a : ℤ) + 1) - ((b : ℤ) + 1)) =
        (q : K) ^ ((a : ℤ) + 1) * ((q : K) ^ ((b : ℤ) + 1))⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hq0, zpow_neg]
    have e2 : (q : K) ^ (-(((a : ℤ) + 1) - ((b : ℤ) + 1))) =
        ((q : K) ^ ((a : ℤ) + 1))⁻¹ * (q : K) ^ ((b : ℤ) + 1) := by
      rw [← zpow_neg, ← zpow_add₀ hq0]; congr 1; omega
    have e3 : (q : K) ^ (((a : ℤ) + 1) + ((b : ℤ) + 1)) =
        (q : K) ^ ((a : ℤ) + 1) * (q : K) ^ ((b : ℤ) + 1) := zpow_add₀ hq0 _ _
    have e4 : (q : K) ^ (-(((a : ℤ) + 1) + ((b : ℤ) + 1))) =
        ((q : K) ^ ((a : ℤ) + 1))⁻¹ * ((q : K) ^ ((b : ℤ) + 1))⁻¹ := by
      rw [← zpow_neg, ← zpow_neg, ← zpow_add₀ hq0]; congr 1; omega
    rw [e1, e2, e3, e4, zpow_neg, zpow_neg, zpow_neg, zpow_ofNat]
    have ha : (q : K) ^ ((a : ℤ) + 1) ≠ 0 := zpow_ne_zero _ hq0
    have hb : (q : K) ^ ((b : ℤ) + 1) ≠ 0 := zpow_ne_zero _ hq0
    field_simp [hq0, ha, hb]; ring
  rw [hfac]
  refine mul_ne_zero (neg_ne_zero.mpr ?_) ?_
  · exact mu_sub_mu_ne_zero hq (by omega) (by omega)
  · exact mu_sub_mu_ne_zero hq (by omega) (by omega)

/-- Helper: sum over `Fin m` of a function supported on `{i, i+1, i-1}`. -/
private theorem tridiag_sum_decomp {M : Type*} [AddCommMonoid M] {m : ℕ}
    (i : ℕ) (hi : i < m) (f : Fin m → M)
    (hf : ∀ j : Fin m, i ≠ j.val → i + 1 ≠ j.val → j.val + 1 ≠ i → f j = 0) :
    ∑ j : Fin m, f j = f ⟨i, hi⟩ +
      (if h : i + 1 < m then f ⟨i + 1, h⟩ else 0) +
      (if h : 0 < i then f ⟨i - 1, by omega⟩ else 0) := by
  let fi : Fin m := ⟨i, hi⟩
  let S : Finset (Fin m) :=
    insert fi ((if h : i + 1 < m then {⟨i + 1, h⟩} else ∅) ∪
      (if h : 0 < i then {⟨i - 1, by omega⟩} else ∅))
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · have hni : fi ∉ ((if h : i + 1 < m then {⟨i + 1, h⟩} else ∅) ∪
        (if h : 0 < i then {⟨i - 1, by omega⟩} else ∅) : Finset (Fin m)) := by
      simp only [Finset.mem_union]; rintro (h | h)
      · split_ifs at h with h1
        · rw [Finset.mem_singleton] at h; have := congrArg Fin.val h; dsimp [fi] at this; omega
        · simp at h
      · split_ifs at h with h2
        · rw [Finset.mem_singleton] at h; have := congrArg Fin.val h; dsimp [fi] at this; omega
        · simp at h
    have hdisj : Disjoint
        (if h : i + 1 < m then ({⟨i + 1, h⟩} : Finset (Fin m)) else ∅)
        (if h : 0 < i then ({⟨i - 1, by omega⟩} : Finset (Fin m)) else ∅) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      split_ifs at hx1 hx2 with h1 h2
      · rw [Finset.mem_singleton] at hx1 hx2; subst hx1
        have := congrArg Fin.val hx2; dsimp at this; omega
      all_goals simp at hx1 hx2
    rw [Finset.sum_insert hni, Finset.sum_union hdisj, ← add_assoc]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  · intro j _ hj
    apply hf j
    · exact fun h => hj (Finset.mem_insert.mpr (Or.inl (Fin.ext h.symm)))
    · intro h; apply hj; apply Finset.mem_insert_of_mem; apply Finset.mem_union_left
      have hlt : i + 1 < m := by omega
      simp only [hlt, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext (by dsimp; omega)
    · intro h; apply hj; apply Finset.mem_insert_of_mem; apply Finset.mem_union_right
      have hpos : 0 < i := by omega
      simp only [hpos, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext (by dsimp; omega)

/-- Exact scalar `(3b)` diagonal identity at every vertex `i < blockDim`, read off from
`awAB_rel3b`. -/
theorem aw_diag_3b_scalar {q : Kˣ} (hq : NotRootOfUnity q) {tj₁ tj₂ tj₃ tk : ℕ}
    (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) (i : Fin (blockDim tj₁ tj₂ tj₃ tk)) :
    let lo := lowA tj₁ tj₂ tj₃ tk
    let j := lo + 2 * i.val
    let termPrev := if 0 < i.val then
      (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * (i.val - 1)) - 2 * chi q j) *
        awRho q tj₁ tj₂ tj₃ tk (lo + 2 * (i.val - 1)) else 0
    let termNext := if i.val + 1 < blockDim tj₁ tj₂ tj₃ tk then
      (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (j + 2) - 2 * chi q j) *
        awRho q tj₁ tj₂ tj₃ tk j else 0
    termPrev + termNext + tq q ^ 2 * chi q j * awDiagB q tj₁ tj₂ tj₃ tk j ^ 2 =
      tq q ^ 2 * (T q ^ 2 * chi q j + awC0 q tj₁ tj₂ tj₃ tk * awDiagB q tj₁ tj₂ tj₃ tk j -
        T q * awA0 q tj₁ tj₂ tj₃ tk) := by
  dsimp only
  have hmat := congrFun (congrFun (awAB_rel3b hq hk) i) i
  let lo := lowA tj₁ tj₂ tj₃ tk
  let m := blockDim tj₁ tj₂ tj₃ tk
  let B := awBmat q tj₁ tj₂ tj₃ tk
  have hlhs : (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (B * awAmat q tj₁ tj₂ tj₃ tk * B) -
      B * B * awAmat q tj₁ tj₂ tj₃ tk - awAmat q tj₁ tj₂ tj₃ tk * (B * B)) i i =
      ∑ r : Fin m, (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * r.val) -
        2 * chi q (lo + 2 * i.val)) * B i r * B r i := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hBAB : (B * awAmat q tj₁ tj₂ tj₃ tk * B) i i =
        ∑ r : Fin m, B i r * chi q (lo + 2 * r.val) * B r i := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [awAmat, Matrix.mul_diagonal, lo]
    have hBBA : (B * B * awAmat q tj₁ tj₂ tj₃ tk) i i =
        ∑ r : Fin m, B i r * B r i * chi q (lo + 2 * i.val) := by
      rw [awAmat, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    have hABB : (awAmat q tj₁ tj₂ tj₃ tk * (B * B)) i i =
        ∑ r : Fin m, chi q (lo + 2 * i.val) * (B i r * B r i) := by
      rw [awAmat, Matrix.diagonal_mul, Matrix.mul_apply, Finset.mul_sum]
    rw [hBAB, hBBA, hABB, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_; ring
  have hrhs : (tq q ^ 2 • (T q ^ 2 • awAmat q tj₁ tj₂ tj₃ tk + awC0 q tj₁ tj₂ tj₃ tk • B -
      (T q * awA0 q tj₁ tj₂ tj₃ tk) • 1)) i i =
      tq q ^ 2 * (T q ^ 2 * chi q (lo + 2 * i.val) +
        awC0 q tj₁ tj₂ tj₃ tk * awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * i.val) -
        T q * awA0 q tj₁ tj₂ tj₃ tk) := by
    simp [awAmat, B, awBmat, tridiagMatrix_apply_diag, lo]
  rw [hlhs, hrhs] at hmat
  rw [← hmat]
  rw [tridiag_sum_decomp i.val i.isLt _ (fun r h0 h1 h2 => by
    have hBir : B i r = 0 := by
      simp only [B, awBmat]; exact tridiagMatrix_apply_zero _ _ _ i r h0 h1 h2
    rw [hBir, mul_zero, zero_mul])]
  have hfi : (⟨i.val, i.isLt⟩ : Fin m) = i := Fin.ext rfl
  rw [hfi]
  have hself : (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * i.val) -
      2 * chi q (lo + 2 * i.val)) * B i i * B i i =
      tq q ^ 2 * chi q (lo + 2 * i.val) * awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * i.val) ^ 2 := by
    have hBii : B i i = awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * i.val) := by
      simp only [B, awBmat, lo]; exact tridiagMatrix_apply_diag _ _ _ i
    have hqt : (q : K) ^ 2 + ((q : K) ^ 2)⁻¹ - 2 = tq q ^ 2 := by
      rw [tq_eq]; field_simp [q.ne_zero]; ring
    rw [hBii]; linear_combination chi q (lo + 2 * i.val) * awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * i.val) ^ 2 * hqt
  have hnext : (if h : i.val + 1 < m then
      (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * (⟨i.val + 1, h⟩ : Fin m).val) -
        2 * chi q (lo + 2 * i.val)) * B i ⟨i.val + 1, h⟩ * B ⟨i.val + 1, h⟩ i else 0) =
      if i.val + 1 < m then
        (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * i.val + 2) - 2 * chi q (lo + 2 * i.val)) *
          awRho q tj₁ tj₂ tj₃ tk (lo + 2 * i.val) else 0 := by
    split_ifs with h2
    · have hBir : B i ⟨i.val + 1, h2⟩ = 1 := by
        simp only [B, awBmat]; exact tridiagMatrix_apply_sup _ _ _ i ⟨i.val + 1, h2⟩ rfl
      have hBri : B ⟨i.val + 1, h2⟩ i = awRho q tj₁ tj₂ tj₃ tk (lo + 2 * i.val) := by
        simp only [B, awBmat, lo]; exact tridiagMatrix_apply_sub _ _ _ ⟨i.val + 1, h2⟩ i rfl
      have heq : lo + 2 * (i.val + 1) = lo + 2 * i.val + 2 := by omega
      dsimp only
      rw [hBir, hBri, mul_one, heq]
    · rfl
  have hprev : (if h : 0 < i.val then
      (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * (⟨i.val - 1, by omega⟩ : Fin m).val) -
        2 * chi q (lo + 2 * i.val)) * B i ⟨i.val - 1, by omega⟩ * B ⟨i.val - 1, by omega⟩ i else 0) =
      if 0 < i.val then
        (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * (i.val - 1)) - 2 * chi q (lo + 2 * i.val)) *
          awRho q tj₁ tj₂ tj₃ tk (lo + 2 * (i.val - 1)) else 0 := by
    split_ifs with h1
    · have hBir : B i ⟨i.val - 1, by omega⟩ = awRho q tj₁ tj₂ tj₃ tk (lo + 2 * (i.val - 1)) := by
        simp only [B, awBmat, lo]
        exact tridiagMatrix_apply_sub _ _ _ i ⟨i.val - 1, by omega⟩ (by dsimp; omega)
      have hBri : B ⟨i.val - 1, by omega⟩ i = 1 := by
        simp only [B, awBmat]
        exact tridiagMatrix_apply_sup _ _ _ ⟨i.val - 1, by omega⟩ i (by dsimp; omega)
      dsimp only
      rw [hBir, hBri, mul_one]
    · rfl
  rw [hself, hnext, hprev]; ring

/-- Exact scalar `(2.20)` diagonal identity at every vertex `i < blockDim`, read off from
`awABD_rel417`. -/
theorem aw_om_diag_scalar {q : Kˣ} (hq : NotRootOfUnity q) {tj₁ tj₂ tj₃ tk : ℕ}
    (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) (i : Fin (blockDim tj₁ tj₂ tj₃ tk)) :
    let lo := lowA tj₁ tj₂ tj₃ tk
    let j := lo + 2 * i.val
    let β := awDiagB q tj₁ tj₂ tj₃ tk j
    let δ := (awC0 q tj₁ tj₂ tj₃ tk - chi q j * β) / T q
    let wPrev := -(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 +
      (q : K) * chi q j * ((q : K) ^ (j : ℤ))⁻¹
    let wNext := -(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 +
      (q : K) * chi q j * ((q : K) ^ ((j : ℤ) + 2))
    let termPrev := if 0 < i.val then wPrev * awRho q tj₁ tj₂ tj₃ tk (lo + 2 * (i.val - 1)) else 0
    let termNext := if i.val + 1 < blockDim tj₁ tj₂ tj₃ tk then
      wNext * awRho q tj₁ tj₂ tj₃ tk j else 0
    (q : K) * awA0 q tj₁ tj₂ tj₃ tk * chi q j +
      (q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk * β +
      (q : K) * awC0 q tj₁ tj₂ tj₃ tk * δ -
      (q : K) ^ 2 * chi q j ^ 2 -
      ((q : K) ^ 2)⁻¹ * β ^ 2 -
      (q : K) ^ 2 * δ ^ 2 -
      (q : K) * chi q j * β * δ + termPrev + termNext =
      awOmegaVal q tj₁ tj₂ tj₃ tk := by
  dsimp only
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hmat := congrFun (congrFun (awABD_rel417 hq hk) i) i
  let lo := lowA tj₁ tj₂ tj₃ tk
  let m := blockDim tj₁ tj₂ tj₃ tk
  let A := awAmat q tj₁ tj₂ tj₃ tk
  let B := awBmat q tj₁ tj₂ tj₃ tk
  let D := awDmat q tj₁ tj₂ tj₃ tk
  have hD_tr := awDmat_eq_tridiag hq tj₁ tj₂ tj₃ tk
  have hAii : A i i = chi q (lo + 2 * i.val) := by simp [A, awAmat, lo]
  have hBii : B i i = awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * i.val) := by
    simp only [B, awBmat, lo]; exact tridiagMatrix_apply_diag _ _ _ i
  have hDii : D i i = (awC0 q tj₁ tj₂ tj₃ tk - chi q (lo + 2 * i.val) * B i i) / T q := by
    simp only [D, awDmat, qComm, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      mul_one, smul_eq_mul, awAmat, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have h1 : (q : K) * (chi q (lo + 2 * i.val) * B i i) -
        (q : K)⁻¹ * (B i i * chi q (lo + 2 * i.val)) =
        tq q * (chi q (lo + 2 * i.val) * B i i) := by rw [tq_eq]; ring
    rw [h1, Delta_eq_tq_mul_T]
    field_simp [tq_ne_zero hq, T_ne_zero hq]
  have hAA : (A * A) i i = chi q (lo + 2 * i.val) ^ 2 := by
    simp [A, awAmat, lo, pow_two]
  have hfi : (⟨i.val, i.isLt⟩ : Fin m) = i := Fin.ext rfl
  have hBB : (B * B) i i = B i i ^ 2 +
      (if i.val + 1 < m then awRho q tj₁ tj₂ tj₃ tk (lo + 2 * i.val) else 0) +
      (if 0 < i.val then awRho q tj₁ tj₂ tj₃ tk (lo + 2 * (i.val - 1)) else 0) := by
    rw [Matrix.mul_apply, tridiag_sum_decomp i.val i.isLt _ (fun r h0 h1 h2 => by
      simp only [B, awBmat]; rw [tridiagMatrix_apply_zero _ _ _ i r h0 h1 h2, zero_mul]), hfi, pow_two]
    congr 1; congr 1
    · split_ifs with h2
      · simp only [B, awBmat, lo]
        rw [tridiagMatrix_apply_sup _ _ _ i ⟨i.val + 1, h2⟩ rfl,
          tridiagMatrix_apply_sub _ _ _ ⟨i.val + 1, h2⟩ i rfl, one_mul]
      · rfl
    · split_ifs with h1
      · simp only [B, awBmat, lo]
        rw [tridiagMatrix_apply_sub _ _ _ i ⟨i.val - 1, by omega⟩ (by dsimp; omega),
          tridiagMatrix_apply_sup _ _ _ ⟨i.val - 1, by omega⟩ i (by dsimp; omega), mul_one]
      · rfl
  have hDD : (D * D) i i = D i i ^ 2 +
      (if i.val + 1 < m then awRho q tj₁ tj₂ tj₃ tk (lo + 2 * i.val) else 0) +
      (if 0 < i.val then awRho q tj₁ tj₂ tj₃ tk (lo + 2 * (i.val - 1)) else 0) := by
    rw [Matrix.mul_apply, tridiag_sum_decomp i.val i.isLt _ (fun r h0 h1 h2 => by
      simp only [D, hD_tr]; rw [tridiagMatrix_apply_zero _ _ _ i r h0 h1 h2, zero_mul]), hfi, pow_two]
    congr 1; congr 1
    · split_ifs with h2
      · simp only [D, hD_tr, lo]
        rw [tridiagMatrix_apply_sup _ _ _ i ⟨i.val + 1, h2⟩ rfl,
          tridiagMatrix_apply_sub _ _ _ ⟨i.val + 1, h2⟩ i rfl]
        have hne : (q : K) ^ (((lowA tj₁ tj₂ tj₃ tk + 2 * i.val : ℕ) : ℤ) + 2) ≠ 0 := zpow_ne_zero _ hq0
        field_simp [hne]
      · rfl
    · split_ifs with h1
      · simp only [D, hD_tr, lo]
        rw [tridiagMatrix_apply_sub _ _ _ i ⟨i.val - 1, by omega⟩ (by dsimp; omega),
          tridiagMatrix_apply_sup _ _ _ ⟨i.val - 1, by omega⟩ i (by dsimp; omega)]
        have hne : (q : K) ^ (((lowA tj₁ tj₂ tj₃ tk + 2 * (i.val - 1) : ℕ) : ℤ) + 2) ≠ 0 := zpow_ne_zero _ hq0
        field_simp [hne]
      · rfl
  have hABD : (A * B * D) i i = chi q (lo + 2 * i.val) * (B i i * D i i +
      (if i.val + 1 < m then -((q : K) ^ (((lo + 2 * i.val : ℕ) : ℤ) + 2)) *
        awRho q tj₁ tj₂ tj₃ tk (lo + 2 * i.val) else 0) +
      (if 0 < i.val then -(((q : K) ^ ((lo + 2 * i.val : ℕ) : ℤ))⁻¹) *
        awRho q tj₁ tj₂ tj₃ tk (lo + 2 * (i.val - 1)) else 0)) := by
    have hAB : (A * B * D) i i = chi q (lo + 2 * i.val) * (B * D) i i := by
      simp [A, awAmat, mul_assoc, Matrix.diagonal_mul, lo]
    rw [hAB]; congr 1
    rw [Matrix.mul_apply, tridiag_sum_decomp i.val i.isLt _ (fun r h0 h1 h2 => by
      simp only [B, awBmat]; rw [tridiagMatrix_apply_zero _ _ _ i r h0 h1 h2, zero_mul]), hfi]
    congr 1; congr 1
    · split_ifs with h2
      · simp only [B, awBmat, D, hD_tr, lo]
        rw [tridiagMatrix_apply_sup _ _ _ i ⟨i.val + 1, h2⟩ rfl,
          tridiagMatrix_apply_sub _ _ _ ⟨i.val + 1, h2⟩ i rfl, one_mul]
      · rfl
    · split_ifs with h1
      · simp only [B, awBmat, D, hD_tr, lo]
        rw [tridiagMatrix_apply_sub _ _ _ i ⟨i.val - 1, by omega⟩ (by dsimp; omega),
          tridiagMatrix_apply_sup _ _ _ ⟨i.val - 1, by omega⟩ i (by dsimp; omega)]
        have hexp : ((lowA tj₁ tj₂ tj₃ tk + 2 * (i.val - 1) : ℕ) : ℤ) + 2 =
            ((lowA tj₁ tj₂ tj₃ tk + 2 * i.val : ℕ) : ℤ) := by omega
        rw [hexp]; ring
      · rfl
  simp only [awOmega, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    ↓reduceIte, mul_one, smul_eq_mul] at hmat
  change (q : K) * awA0 q tj₁ tj₂ tj₃ tk * A i i + (q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk * B i i +
      (q : K) * awC0 q tj₁ tj₂ tj₃ tk * D i i - (q : K) ^ 2 * (A * A) i i -
      ((q : K) ^ 2)⁻¹ * (B * B) i i - (q : K) ^ 2 * (D * D) i i - (q : K) * (A * B * D) i i =
      awOmegaVal q tj₁ tj₂ tj₃ tk at hmat
  rw [hAii, hAA, hBB, hDD, hABD, hDii, hBii] at hmat
  rw [← hmat]
  split_ifs <;> ring

end ScalarCornerIdentities

/-! ## 3. Abstract `AW(3)` Sector Data and Path Algebra Structure -/

/-- Abstract `AW(3)` sector `(A, B, D)` inside an arbitrary `K`-algebra `R`. -/
structure AWSectorData (K R : Type*) [Field K] [Ring R] [Algebra K R]
    (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) where
  hq : NotRootOfUnity q
  hk : tk ∈ totalSpins tj₁ tj₂ tj₃
  A : R
  B : R
  D : R
  h16 : A + (Delta q)⁻¹ • qComm q B D = (awA0 q tj₁ tj₂ tj₃ tk / T q) • 1
  h17 : B + (Delta q)⁻¹ • qComm q D A = (awB0 q tj₁ tj₂ tj₃ tk / T q) • 1
  h18 : D + (Delta q)⁻¹ • qComm q A B = (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1
  hspecA : Polynomial.aeval A (splitPoly (channelA tj₁ tj₂ tj₃ tk) (chi q)) = 0
  hgen : ∀ U : Subalgebra K R, A ∈ U → B ∈ U → U = ⊤

namespace AWSectorData

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]
variable {q : Kˣ} {tj₁ tj₂ tj₃ tk : ℕ}
variable (S : AWSectorData K R q tj₁ tj₂ tj₃ tk)

abbrev dim (_S : AWSectorData K R q tj₁ tj₂ tj₃ tk) : ℕ := blockDim tj₁ tj₂ tj₃ tk
abbrev lo (_S : AWSectorData K R q tj₁ tj₂ tj₃ tk) : ℕ := lowA tj₁ tj₂ tj₃ tk
abbrev hi (_S : AWSectorData K R q tj₁ tj₂ tj₃ tk) : ℕ := highA tj₁ tj₂ tj₃ tk

theorem dim_pos : 0 < S.dim := blockDim_pos tj₁ tj₂ tj₃ tk

theorem mem_channelA_of_lt {r : ℕ} (hr : r < S.dim) :
    S.lo + 2 * r ∈ channelA tj₁ tj₂ tj₃ tk := by
  rw [channelA_eq_image_fin S.hk]
  exact Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩

/-- The `r`-th Lagrange spectral idempotent of `A` (`0 ≤ r < S.dim`). -/
noncomputable def e (r : ℕ) : R :=
  if r < S.dim then lagrangeIdem (channelA tj₁ tj₂ tj₃ tk) (chi q) S.A (S.lo + 2 * r) else 0

theorem e_mul_eq {i j : ℕ} (hi : i < S.dim) (hj : j < S.dim) :
    S.e i * S.e j = if i = j then S.e i else 0 := by
  simp only [e, hi, hj, ↓reduceIte]
  rw [lagrangeIdem_mul_eq (Set.injOn_of_injective (chi_injective S.hq)) S.hspecA
    (S.mem_channelA_of_lt hi) (S.mem_channelA_of_lt hj)]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : S.lo + 2 * i ≠ S.lo + 2 * j := by omega
    rw [ite_eq_right hne, ite_eq_right hij]

theorem e_mul_self {i : ℕ} (hi : i < S.dim) : S.e i * S.e i = S.e i := by
  simpa using S.e_mul_eq hi hi

theorem e_mul_of_ne {i j : ℕ} (hi : i < S.dim) (hj : j < S.dim) (hij : i ≠ j) :
    S.e i * S.e j = 0 := by
  simpa [hij] using S.e_mul_eq hi hj

theorem sum_e : ∑ i : Fin S.dim, S.e i.val = 1 := by
  have hne : (channelA tj₁ tj₂ tj₃ tk).Nonempty := ⟨S.lo, S.mem_channelA_of_lt S.dim_pos⟩
  have hsum := sum_lagrangeIdem (a := S.A) (Set.injOn_of_injective (chi_injective S.hq)) hne
  have hsum' : ∑ j ∈ Finset.univ.image (fun i : Fin S.dim => S.lo + 2 * i.val),
      lagrangeIdem (channelA tj₁ tj₂ tj₃ tk) (chi q) S.A j = 1 := by
    rwa [← channelA_eq_image_fin S.hk]
  rw [Finset.sum_image] at hsum'
  · simpa only [e, Fin.isLt, ↓reduceIte] using hsum'
  · intro i _ j _ hij; dsimp at hij; ext; omega

theorem A_mul_e {i : ℕ} (hi : i < S.dim) : S.A * S.e i = chi q (S.lo + 2 * i) • S.e i := by
  simp only [e, hi, ↓reduceIte]
  exact mul_lagrangeIdem (Set.injOn_of_injective (chi_injective S.hq)) S.hspecA

theorem e_mul_A {i : ℕ} (hi : i < S.dim) : S.e i * S.A = chi q (S.lo + 2 * i) • S.e i := by
  simp only [e, hi, ↓reduceIte]
  exact lagrangeIdem_mul (Set.injOn_of_injective (chi_injective S.hq)) S.hspecA

theorem A_eq_sum : S.A = ∑ i : Fin S.dim, chi q (S.lo + 2 * i.val) • S.e i.val := by
  calc
    S.A = S.A * 1 := (mul_one S.A).symm
    _ = S.A * ∑ i : Fin S.dim, S.e i.val := by rw [S.sum_e]
    _ = ∑ i : Fin S.dim, S.A * S.e i.val := Finset.mul_sum _ _ _
    _ = ∑ i : Fin S.dim, chi q (S.lo + 2 * i.val) • S.e i.val :=
        Finset.sum_congr rfl fun i _ => S.A_mul_e i.isLt

/-- Central Casimir discrepancy `d' = ω_k • 1 - Ω`. -/
def d' : R :=
  awOmegaVal q tj₁ tj₂ tj₃ tk • 1 -
    awOmega q (awA0 q tj₁ tj₂ tj₃ tk) (awB0 q tj₁ tj₂ tj₃ tk) (awC0 q tj₁ tj₂ tj₃ tk) S.A S.B S.D

theorem d'_comm (x : R) : S.d' * x = x * S.d' := by
  let Csub : Subalgebra K R :=
    { carrier := {y | S.d' * y = y * S.d'}
      mul_mem' := fun {a b} ha hb => by
        show S.d' * (a * b) = a * b * S.d'
        rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
      one_mem' := by show S.d' * 1 = 1 * S.d'; simp
      add_mem' := fun {a b} ha hb => by
        show S.d' * (a + b) = (a + b) * S.d'
        rw [mul_add, add_mul, ha, hb]
      zero_mem' := by show S.d' * 0 = 0 * S.d'; simp
      algebraMap_mem' := fun c => by
        show S.d' * algebraMap K R c = algebraMap K R c * S.d'
        rw [Algebra.commutes] }
  have hA : S.A ∈ Csub := by
    show S.d' * S.A = S.A * S.d'
    have hcomm := awOmega_comm_A S.hq (awA0 q tj₁ tj₂ tj₃ tk) (awB0 q tj₁ tj₂ tj₃ tk)
      (awC0 q tj₁ tj₂ tj₃ tk) S.A S.B S.D S.h17 S.h18
    simp only [d', sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hcomm]
  have hB : S.B ∈ Csub := by
    show S.d' * S.B = S.B * S.d'
    have hcomm := awOmega_comm_B S.hq (awA0 q tj₁ tj₂ tj₃ tk) (awB0 q tj₁ tj₂ tj₃ tk)
      (awC0 q tj₁ tj₂ tj₃ tk) S.A S.B S.D S.h16 S.h17 S.h18
    simp only [d', sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hcomm]
  have htop : Csub = ⊤ := S.hgen Csub hA hB
  have hx : x ∈ Csub := by rw [htop]; trivial
  exact hx

theorem h3a :
    ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (S.A * S.B * S.A) - S.B * (S.A * S.A) - S.A * S.A * S.B =
      (tq q ^ 2) • ((T q ^ 2) • S.B + awC0 q tj₁ tj₂ tj₃ tk • S.A -
        (T q * awB0 q tj₁ tj₂ tj₃ tk) • 1) :=
  aw_elim_3a S.hq _ _ S.A S.B S.D S.h17 S.h18

theorem h3b :
    ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (S.B * S.A * S.B) - S.B * S.B * S.A - S.A * (S.B * S.B) =
      (tq q ^ 2) • ((T q ^ 2) • S.A + awC0 q tj₁ tj₂ tj₃ tk • S.B -
        (T q * awA0 q tj₁ tj₂ tj₃ tk) • 1) :=
  aw_elim_3b S.hq _ _ S.A S.B S.D S.h16 S.h18

/-- Corner projection of `(3a)` onto `e i * _ * e j`. -/
private theorem corner_3a {i j : ℕ} (hi : i < S.dim) (hj : j < S.dim) :
    (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (S.lo + 2 * i) * chi q (S.lo + 2 * j) -
      chi q (S.lo + 2 * j) ^ 2 - chi q (S.lo + 2 * i) ^ 2 - tq q ^ 2 * T q ^ 2) •
        (S.e i * S.B * S.e j) =
      if i = j then
        (tq q ^ 2 * (awC0 q tj₁ tj₂ tj₃ tk * chi q (S.lo + 2 * i) -
          T q * awB0 q tj₁ tj₂ tj₃ tk)) • S.e i
      else 0 := by
  have h := congrArg (fun x => S.e i * x * S.e j) S.h3a
  have h1 : S.e i * (S.A * S.B * S.A) * S.e j =
      (chi q (S.lo + 2 * i) * chi q (S.lo + 2 * j)) • (S.e i * S.B * S.e j) := by
    calc
      S.e i * (S.A * S.B * S.A) * S.e j
          = (S.e i * S.A) * S.B * (S.A * S.e j) := by simp only [mul_assoc]
      _ = (chi q (S.lo + 2 * i) • S.e i) * S.B * (chi q (S.lo + 2 * j) • S.e j) := by
          rw [S.e_mul_A hi, S.A_mul_e hj]
      _ = (chi q (S.lo + 2 * i) * chi q (S.lo + 2 * j)) • (S.e i * S.B * S.e j) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
  have h2 : S.e i * (S.B * (S.A * S.A)) * S.e j =
      (chi q (S.lo + 2 * j) ^ 2) • (S.e i * S.B * S.e j) := by
    calc
      S.e i * (S.B * (S.A * S.A)) * S.e j
          = S.e i * S.B * (S.A * (S.A * S.e j)) := by simp only [mul_assoc]
      _ = S.e i * S.B * (S.A * (chi q (S.lo + 2 * j) • S.e j)) := by rw [S.A_mul_e hj]
      _ = S.e i * S.B * ((chi q (S.lo + 2 * j) * chi q (S.lo + 2 * j)) • S.e j) := by
          rw [mul_smul_comm, S.A_mul_e hj, smul_smul]
      _ = (chi q (S.lo + 2 * j) ^ 2) • (S.e i * S.B * S.e j) := by
          rw [mul_smul_comm, pow_two]
  have h3 : S.e i * (S.A * S.A * S.B) * S.e j =
      (chi q (S.lo + 2 * i) ^ 2) • (S.e i * S.B * S.e j) := by
    calc
      S.e i * (S.A * S.A * S.B) * S.e j
          = ((S.e i * S.A) * S.A) * S.B * S.e j := by simp only [mul_assoc]
      _ = ((chi q (S.lo + 2 * i) • S.e i) * S.A) * S.B * S.e j := by rw [S.e_mul_A hi]
      _ = ((chi q (S.lo + 2 * i) * chi q (S.lo + 2 * i)) • S.e i) * S.B * S.e j := by
          rw [smul_mul_assoc, S.e_mul_A hi, smul_smul]
      _ = (chi q (S.lo + 2 * i) ^ 2) • (S.e i * S.B * S.e j) := by
          rw [smul_mul_assoc, smul_mul_assoc, pow_two]
  have hA : S.e i * S.A * S.e j =
      if i = j then chi q (S.lo + 2 * i) • S.e i else 0 := by
    rw [S.e_mul_A hi, smul_mul_assoc, S.e_mul_eq hi hj]
    split_ifs <;> simp
  have h1e : S.e i * (1 : R) * S.e j = if i = j then S.e i else 0 := by
    rw [mul_one, S.e_mul_eq hi hj]
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h2, h3,
    hA, h1e, smul_add, smul_sub, smul_smul] at h
  have hmove : (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * (chi q (S.lo + 2 * i) * chi q (S.lo + 2 * j)) -
      chi q (S.lo + 2 * j) ^ 2 - chi q (S.lo + 2 * i) ^ 2 - tq q ^ 2 * T q ^ 2) •
        (S.e i * S.B * S.e j) =
      (tq q ^ 2 * awC0 q tj₁ tj₂ tj₃ tk) • (if i = j then chi q (S.lo + 2 * i) • S.e i else 0) -
        (tq q ^ 2 * (T q * awB0 q tj₁ tj₂ tj₃ tk)) • (if i = j then S.e i else 0) := by
    simp only [sub_smul, add_mul]
    rw [h]; abel
  rw [show (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (S.lo + 2 * i) * chi q (S.lo + 2 * j) -
        chi q (S.lo + 2 * j) ^ 2 - chi q (S.lo + 2 * i) ^ 2 - tq q ^ 2 * T q ^ 2) =
      (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * (chi q (S.lo + 2 * i) * chi q (S.lo + 2 * j)) -
        chi q (S.lo + 2 * j) ^ 2 - chi q (S.lo + 2 * i) ^ 2 - tq q ^ 2 * T q ^ 2) by ring, hmove]
  split_ifs with hij
  · simp only [smul_smul, ← sub_smul]; congr 1; ring
  · simp

/-- Tridiagonality of `B`: `e i * B * e j = 0` whenever `|i - j| ≥ 2`. -/
theorem B_off_zero {i j : ℕ} (hi : i < S.dim) (hj : j < S.dim)
    (h0 : i ≠ j) (h1 : i + 1 ≠ j) (h2 : j + 1 ≠ i) :
    S.e i * S.B * S.e j = 0 := by
  have hc := S.corner_3a hi hj
  rw [ite_eq_right h0] at hc
  have hne := aw_tridiag_coeff_ne_zero S.hq (a := S.lo + 2 * i) (b := S.lo + 2 * j)
    (by omega) (by omega) (by omega)
  exact (smul_eq_zero.mp hc).resolve_left hne

/-- Exact diagonal formula for `B` at every positive vertex `lo + 2 * i > 0`. -/
theorem B_diag_pos {i : ℕ} (hi : i < S.dim) (hpos : S.lo + 2 * i ≠ 0) :
    S.e i * S.B * S.e i = awDiagB q tj₁ tj₂ tj₃ tk (S.lo + 2 * i) • S.e i := by
  have hc := S.corner_3a hi hi
  rw [ite_eq_left rfl] at hc
  have hcoeff : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (S.lo + 2 * i) * chi q (S.lo + 2 * i) -
      chi q (S.lo + 2 * i) ^ 2 - chi q (S.lo + 2 * i) ^ 2 - tq q ^ 2 * T q ^ 2 =
      tq q ^ 2 * (chi q (S.lo + 2 * i) ^ 2 - T q ^ 2) := by
    have hqt : (q : K) ^ 2 + ((q : K) ^ 2)⁻¹ - 2 = tq q ^ 2 := by
      rw [tq_eq]; field_simp [q.ne_zero]; ring
    linear_combination chi q (S.lo + 2 * i) ^ 2 * hqt
  rw [hcoeff] at hc
  have hchi_ne : chi q (S.lo + 2 * i) ^ 2 - T q ^ 2 ≠ 0 :=
    chi_sq_sub_T_sq_ne_zero S.hq (Nat.pos_of_ne_zero hpos)
  have hne : tq q ^ 2 * (chi q (S.lo + 2 * i) ^ 2 - T q ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (tq_ne_zero S.hq)) hchi_ne
  have hmul := congrArg ((tq q ^ 2 * (chi q (S.lo + 2 * i) ^ 2 - T q ^ 2))⁻¹ • ·) hc
  simp only [smul_smul, inv_mul_cancel₀ hne, one_smul] at hmul
  rw [hmul]
  simp only [awDiagB, hpos, ↓reduceIte]
  congr 1
  field_simp [tq_ne_zero S.hq, hchi_ne]

/-- Expansion of `e i * B` into at most 3 tridiagonal corners. -/
theorem e_mul_B {i : ℕ} (hi : i < S.dim) :
    S.e i * S.B = S.e i * S.B * S.e i +
      (if i + 1 < S.dim then S.e i * S.B * S.e (i + 1) else 0) +
      (if 0 < i then S.e i * S.B * S.e (i - 1) else 0) := by
  have hsum : S.e i * S.B = ∑ j : Fin S.dim, S.e i * S.B * S.e j.val := by
    rw [← Finset.mul_sum, S.sum_e, mul_one]
  conv_lhs => rw [hsum]
  rw [tridiag_sum_decomp i hi _ (fun j h0 h1 h2 => S.B_off_zero hi j.isLt h0 h1 h2)]
  simp only [dite_eq_ite]

/-- Expansion of `B * e i` into at most 3 tridiagonal corners. -/
theorem B_mul_e {i : ℕ} (hi : i < S.dim) :
    S.B * S.e i = S.e i * S.B * S.e i +
      (if i + 1 < S.dim then S.e (i + 1) * S.B * S.e i else 0) +
      (if 0 < i then S.e (i - 1) * S.B * S.e i else 0) := by
  have hsum : S.B * S.e i = ∑ j : Fin S.dim, S.e j.val * S.B * S.e i := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, S.sum_e, one_mul]
  conv_lhs => rw [hsum]
  rw [tridiag_sum_decomp i hi _ (fun j h0 h1 h2 =>
    S.B_off_zero j.isLt hi h0.symm h2 h1)]
  simp only [dite_eq_ite]

/-- Corner projections of `D` from `(2.18)`. -/
theorem D_diag {i : ℕ} (hi : i < S.dim) :
    S.e i * S.D * S.e i = (awC0 q tj₁ tj₂ tj₃ tk / T q) • S.e i -
      (chi q (S.lo + 2 * i) / T q) • (S.e i * S.B * S.e i) := by
  have hD : S.D = (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 - (Delta q)⁻¹ • qComm q S.A S.B := by
    rw [← S.h18]; abel
  have hqC : S.e i * qComm q S.A S.B * S.e i =
      (tq q * chi q (S.lo + 2 * i)) • (S.e i * S.B * S.e i) := by
    simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    have h1 : S.e i * (S.A * S.B) * S.e i = chi q (S.lo + 2 * i) • (S.e i * S.B * S.e i) := by
      rw [← mul_assoc (S.e i), S.e_mul_A hi, smul_mul_assoc, smul_mul_assoc]
    have h2 : S.e i * (S.B * S.A) * S.e i = chi q (S.lo + 2 * i) • (S.e i * S.B * S.e i) := by
      rw [mul_assoc (S.e i), mul_assoc S.B, S.A_mul_e hi, mul_smul_comm, mul_smul_comm, ← mul_assoc]
    rw [h1, h2, smul_smul, smul_smul, ← sub_smul, tq_eq]; congr 1; ring
  calc
    S.e i * S.D * S.e i
        = S.e i * ((awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 - (Delta q)⁻¹ • qComm q S.A S.B) * S.e i := by
          rw [hD]
    _ = (awC0 q tj₁ tj₂ tj₃ tk / T q) • (S.e i * S.e i) -
          (Delta q)⁻¹ • (S.e i * qComm q S.A S.B * S.e i) := by
          simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
    _ = (awC0 q tj₁ tj₂ tj₃ tk / T q) • S.e i -
          ((Delta q)⁻¹ * (tq q * chi q (S.lo + 2 * i))) • (S.e i * S.B * S.e i) := by
          rw [S.e_mul_self hi, hqC, smul_smul]
    _ = (awC0 q tj₁ tj₂ tj₃ tk / T q) • S.e i -
          (chi q (S.lo + 2 * i) / T q) • (S.e i * S.B * S.e i) := by
          congr 2; rw [Delta_eq_tq_mul_T]; field_simp [tq_ne_zero S.hq, T_ne_zero S.hq]

theorem D_sup {i : ℕ} (hi : i + 1 < S.dim) :
    S.e i * S.D * S.e (i + 1) =
      -((q : K) ^ (((S.lo + 2 * i : ℕ) : ℤ) + 2))⁻¹ • (S.e i * S.B * S.e (i + 1)) := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hD : S.D = (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 - (Delta q)⁻¹ • qComm q S.A S.B := by
    rw [← S.h18]; abel
  have hne : i ≠ i + 1 := by omega
  have hqC : S.e i * qComm q S.A S.B * S.e (i + 1) =
      ((q : K) * chi q (S.lo + 2 * i) - (q : K)⁻¹ * chi q (S.lo + 2 * (i + 1))) •
        (S.e i * S.B * S.e (i + 1)) := by
    simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    have h1 : S.e i * (S.A * S.B) * S.e (i + 1) =
        chi q (S.lo + 2 * i) • (S.e i * S.B * S.e (i + 1)) := by
      rw [← mul_assoc (S.e i), S.e_mul_A (by omega), smul_mul_assoc, smul_mul_assoc]
    have h2 : S.e i * (S.B * S.A) * S.e (i + 1) =
        chi q (S.lo + 2 * (i + 1)) • (S.e i * S.B * S.e (i + 1)) := by
      rw [mul_assoc (S.e i), mul_assoc S.B, S.A_mul_e hi, mul_smul_comm, mul_smul_comm, ← mul_assoc]
    rw [h1, h2, smul_smul, smul_smul, ← sub_smul]
  have hsc : -((Delta q)⁻¹ * ((q : K) * chi q (S.lo + 2 * i) -
      (q : K)⁻¹ * chi q (S.lo + 2 * (i + 1)))) =
      -((q : K) ^ (((S.lo + 2 * i : ℕ) : ℤ) + 2))⁻¹ := by
    let u : K := (q : K) ^ (((S.lo + 2 * i : ℕ) : ℤ) + 1)
    have hu : u ≠ 0 := zpow_ne_zero _ hq0
    have hq2u : (q : K) ^ (((S.lo + 2 * (i + 1) : ℕ) : ℤ) + 1) = (q : K) ^ 2 * u := by
      simp only [u]; rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; omega
    have hqu : (q : K) ^ (((S.lo + 2 * i : ℕ) : ℤ) + 2) = (q : K) * u := by
      simp only [u]
      rw [show ((S.lo + 2 * i : ℕ) : ℤ) + 2 = 1 + (((S.lo + 2 * i : ℕ) : ℤ) + 1) by omega,
        zpow_add₀ hq0, zpow_one]
    have hchi0 : chi q (S.lo + 2 * i) = u + u⁻¹ := by rw [chi, mu, zpow_neg]
    have hchi2 : chi q (S.lo + 2 * (i + 1)) = (q : K) ^ 2 * u + ((q : K) ^ 2 * u)⁻¹ := by
      rw [chi, mu, zpow_neg, hq2u]
    have hq4 : (q : K) ^ 4 - 1 ≠ 0 := by
      have hDn := Delta_ne_zero S.hq
      rw [Delta_eq] at hDn
      intro h; apply hDn; field_simp [hq0]; linear_combination h
    rw [hqu, hchi0, hchi2, Delta_eq]
    have hDn : (q : K) ^ 2 - ((q : K) ^ 2)⁻¹ ≠ 0 := by rw [← Delta_eq]; exact Delta_ne_zero S.hq
    have hq4' : -1 + (q : K) ^ 4 ≠ 0 := by intro h; apply hq4; linear_combination h
    field_simp [hDn, hq0, hu, hq4, hq4']; ring
  calc
    S.e i * S.D * S.e (i + 1)
        = (awC0 q tj₁ tj₂ tj₃ tk / T q) • (S.e i * S.e (i + 1)) -
          (Delta q)⁻¹ • (S.e i * qComm q S.A S.B * S.e (i + 1)) := by
          rw [hD]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
    _ = -((Delta q)⁻¹ * ((q : K) * chi q (S.lo + 2 * i) -
          (q : K)⁻¹ * chi q (S.lo + 2 * (i + 1)))) • (S.e i * S.B * S.e (i + 1)) := by
          rw [S.e_mul_of_ne (by omega) hi hne, smul_zero, zero_sub, hqC, smul_smul, ← neg_smul]
    _ = -((q : K) ^ (((S.lo + 2 * i : ℕ) : ℤ) + 2))⁻¹ • (S.e i * S.B * S.e (i + 1)) := by
          rw [hsc, neg_smul]

theorem D_sub {i : ℕ} (hi : i + 1 < S.dim) :
    S.e (i + 1) * S.D * S.e i =
      -((q : K) ^ (((S.lo + 2 * i : ℕ) : ℤ) + 2)) • (S.e (i + 1) * S.B * S.e i) := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hD : S.D = (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 - (Delta q)⁻¹ • qComm q S.A S.B := by
    rw [← S.h18]; abel
  have hne : i + 1 ≠ i := by omega
  have hqC : S.e (i + 1) * qComm q S.A S.B * S.e i =
      ((q : K) * chi q (S.lo + 2 * (i + 1)) - (q : K)⁻¹ * chi q (S.lo + 2 * i)) •
        (S.e (i + 1) * S.B * S.e i) := by
    simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    have h1 : S.e (i + 1) * (S.A * S.B) * S.e i =
        chi q (S.lo + 2 * (i + 1)) • (S.e (i + 1) * S.B * S.e i) := by
      rw [← mul_assoc (S.e (i + 1)), S.e_mul_A hi, smul_mul_assoc, smul_mul_assoc]
    have h2 : S.e (i + 1) * (S.B * S.A) * S.e i =
        chi q (S.lo + 2 * i) • (S.e (i + 1) * S.B * S.e i) := by
      rw [mul_assoc (S.e (i + 1)), mul_assoc S.B, S.A_mul_e (by omega), mul_smul_comm,
        mul_smul_comm, ← mul_assoc]
    rw [h1, h2, smul_smul, smul_smul, ← sub_smul]
  have hsc : -((Delta q)⁻¹ * ((q : K) * chi q (S.lo + 2 * (i + 1)) -
      (q : K)⁻¹ * chi q (S.lo + 2 * i))) =
      -((q : K) ^ (((S.lo + 2 * i : ℕ) : ℤ) + 2)) := by
    let u : K := (q : K) ^ (((S.lo + 2 * i : ℕ) : ℤ) + 1)
    have hu : u ≠ 0 := zpow_ne_zero _ hq0
    have hq2u : (q : K) ^ (((S.lo + 2 * (i + 1) : ℕ) : ℤ) + 1) = (q : K) ^ 2 * u := by
      simp only [u]; rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; omega
    have hqu : (q : K) ^ (((S.lo + 2 * i : ℕ) : ℤ) + 2) = (q : K) * u := by
      simp only [u]
      rw [show ((S.lo + 2 * i : ℕ) : ℤ) + 2 = 1 + (((S.lo + 2 * i : ℕ) : ℤ) + 1) by omega,
        zpow_add₀ hq0, zpow_one]
    have hchi0 : chi q (S.lo + 2 * i) = u + u⁻¹ := by rw [chi, mu, zpow_neg]
    have hchi2 : chi q (S.lo + 2 * (i + 1)) = (q : K) ^ 2 * u + ((q : K) ^ 2 * u)⁻¹ := by
      rw [chi, mu, zpow_neg, hq2u]
    have hq4 : (q : K) ^ 4 - 1 ≠ 0 := by
      have hDn := Delta_ne_zero S.hq
      rw [Delta_eq] at hDn
      intro h; apply hDn; field_simp [hq0]; linear_combination h
    have hq4' : -1 + (q : K) ^ 4 ≠ 0 := by intro h; apply hq4; linear_combination h
    rw [hqu, hchi0, hchi2, Delta_eq]
    have hDn : (q : K) ^ 2 - ((q : K) ^ 2)⁻¹ ≠ 0 := by rw [← Delta_eq]; exact Delta_ne_zero S.hq
    field_simp [hDn, hq0, hu, hq4, hq4']; ring
  calc
    S.e (i + 1) * S.D * S.e i
        = (awC0 q tj₁ tj₂ tj₃ tk / T q) • (S.e (i + 1) * S.e i) -
          (Delta q)⁻¹ • (S.e (i + 1) * qComm q S.A S.B * S.e i) := by
          rw [hD]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
    _ = -((Delta q)⁻¹ * ((q : K) * chi q (S.lo + 2 * (i + 1)) -
          (q : K)⁻¹ * chi q (S.lo + 2 * i))) • (S.e (i + 1) * S.B * S.e i) := by
          rw [S.e_mul_of_ne hi (by omega) hne, smul_zero, zero_sub, hqC, smul_smul, ← neg_smul]
    _ = -((q : K) ^ (((S.lo + 2 * i : ℕ) : ℤ) + 2)) • (S.e (i + 1) * S.B * S.e i) := by
          rw [hsc, neg_smul]

theorem D_off_zero {i j : ℕ} (hi : i < S.dim) (hj : j < S.dim)
    (h0 : i ≠ j) (h1 : i + 1 ≠ j) (h2 : j + 1 ≠ i) :
    S.e i * S.D * S.e j = 0 := by
  have hD : S.D = (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 - (Delta q)⁻¹ • qComm q S.A S.B := by
    rw [← S.h18]; abel
  have h1' : S.e i * (S.A * S.B) * S.e j = 0 := by
    rw [← mul_assoc (S.e i), S.e_mul_A hi, smul_mul_assoc, smul_mul_assoc,
      S.B_off_zero hi hj h0 h1 h2, smul_zero]
  have h2' : S.e i * (S.B * S.A) * S.e j = 0 := by
    rw [mul_assoc (S.e i), mul_assoc S.B, S.A_mul_e hj, mul_smul_comm, mul_smul_comm, ← mul_assoc,
      S.B_off_zero hi hj h0 h1 h2, smul_zero]
  rw [hD]
  simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    S.e_mul_of_ne hi hj h0, h1', h2', smul_zero, sub_self]

theorem e_mul_D {i : ℕ} (hi : i < S.dim) :
    S.e i * S.D = S.e i * S.D * S.e i +
      (if i + 1 < S.dim then S.e i * S.D * S.e (i + 1) else 0) +
      (if 0 < i then S.e i * S.D * S.e (i - 1) else 0) := by
  have hsum : S.e i * S.D = ∑ j : Fin S.dim, S.e i * S.D * S.e j.val := by
    rw [← Finset.mul_sum, S.sum_e, mul_one]
  conv_lhs => rw [hsum]
  rw [tridiag_sum_decomp i hi _ (fun j h0 h1 h2 => S.D_off_zero hi j.isLt h0 h1 h2)]
  simp only [dite_eq_ite]

theorem D_mul_e {i : ℕ} (hi : i < S.dim) :
    S.D * S.e i = S.e i * S.D * S.e i +
      (if i + 1 < S.dim then S.e (i + 1) * S.D * S.e i else 0) +
      (if 0 < i then S.e (i - 1) * S.D * S.e i else 0) := by
  have hsum : S.D * S.e i = ∑ j : Fin S.dim, S.e j.val * S.D * S.e i := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, S.sum_e, one_mul]
  conv_lhs => rw [hsum]
  rw [tridiag_sum_decomp i hi _ (fun j h0 h1 h2 =>
    S.D_off_zero j.isLt hi h0.symm h2 h1)]
  simp only [dite_eq_ite]

/-- Up-backtrack `U i = B_{i, i+1} B_{i+1, i}` and down-backtrack `L i = B_{i, i-1} B_{i-1, i}`. -/
noncomputable def U (i : ℕ) : R :=
  if i + 1 < S.dim then (S.e i * S.B * S.e (i + 1)) * (S.e (i + 1) * S.B * S.e i) else 0

noncomputable def L (i : ℕ) : R :=
  if 0 < i then (S.e i * S.B * S.e (i - 1)) * (S.e (i - 1) * S.B * S.e i) else 0

/-- Vertex-0 diagonal perturbation `N = e_0 B e_0 - β_0 e_0`. -/
noncomputable def N0 : R :=
  S.e 0 * S.B * S.e 0 - awDiagB q tj₁ tj₂ tj₃ tk 0 • S.e 0

theorem N0_mul_e0 : S.N0 * S.e 0 = S.N0 := by
  simp only [N0, sub_mul, smul_mul_assoc, mul_assoc, S.e_mul_self S.dim_pos]

theorem e0_mul_N0 : S.e 0 * S.N0 = S.N0 := by
  simp only [N0, mul_sub, mul_smul_comm, ← mul_assoc, S.e_mul_self S.dim_pos]

/-- Corner quadratic expansions `e i * (B * B) * e i`, `e i * (B * A * B) * e i`,
`e i * (D * D) * e i`, and `e i * (A * B * D) * e i`. -/
private theorem corner_quads {i : ℕ} (hi : i < S.dim) :
    let Bii := S.e i * S.B * S.e i
    let Dii := S.e i * S.D * S.e i
    let j := S.lo + 2 * i
    S.e i * (S.B * S.B) * S.e i = Bii * Bii + S.U i + S.L i ∧
    S.e i * (S.B * S.A * S.B) * S.e i = chi q j • (Bii * Bii) +
      (if i + 1 < S.dim then chi q (j + 2) • S.U i else 0) +
      (if 0 < i then chi q (S.lo + 2 * (i - 1)) • S.L i else 0) ∧
    S.e i * (S.D * S.D) * S.e i = Dii * Dii + S.U i + S.L i ∧
    S.e i * (S.A * S.B * S.D) * S.e i = chi q j • (Bii * Dii +
      (if i + 1 < S.dim then -((q : K) ^ ((j : ℤ) + 2)) • S.U i else 0) +
      (if 0 < i then -(((q : K) ^ (j : ℤ))⁻¹) • S.L i else 0)) := by
  dsimp only
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  -- Helper for multiplying two tridiagonal sums: cross terms vanish by orthogonality.
  have hmul3 : ∀ (X₀ X₁ X₂ Y₀ Y₁ Y₂ : R),
      X₀ * S.e i = X₀ → S.e i * Y₀ = Y₀ →
      (i + 1 < S.dim → X₁ * S.e (i + 1) = X₁ ∧ S.e (i + 1) * Y₁ = Y₁) →
      (0 < i → X₂ * S.e (i - 1) = X₂ ∧ S.e (i - 1) * Y₂ = Y₂) →
      (X₀ + (if i + 1 < S.dim then X₁ else 0) + (if 0 < i then X₂ else 0)) *
        (Y₀ + (if i + 1 < S.dim then Y₁ else 0) + (if 0 < i then Y₂ else 0)) =
        X₀ * Y₀ + (if i + 1 < S.dim then X₁ * Y₁ else 0) + (if 0 < i then X₂ * Y₂ else 0) := by
    intro X₀ X₁ X₂ Y₀ Y₁ Y₂ hX₀ hY₀ h1 h2
    have horth : ∀ {a b : ℕ} {P Q : R}, a < S.dim → b < S.dim → a ≠ b →
        P * S.e a = P → S.e b * Q = Q → P * Q = 0 := by
      intro a b P Q ha hb hab hP hQ
      calc
        P * Q = (P * S.e a) * (S.e b * Q) := by rw [hP, hQ]
        _ = P * (S.e a * S.e b) * Q := by simp only [mul_assoc]
        _ = 0 := by rw [S.e_mul_of_ne ha hb hab, mul_zero, zero_mul]
    have c01 : X₀ * (if i + 1 < S.dim then Y₁ else 0) = 0 := by
      split_ifs with hlt
      · exact horth hi hlt (by omega) hX₀ (h1 hlt).2
      · simp
    have c02 : X₀ * (if 0 < i then Y₂ else 0) = 0 := by
      split_ifs with hpos
      · exact horth hi (by omega) (by omega) hX₀ (h2 hpos).2
      · simp
    have c10 : (if i + 1 < S.dim then X₁ else 0) * Y₀ = 0 := by
      split_ifs with hlt
      · exact horth hlt hi (by omega) (h1 hlt).1 hY₀
      · simp
    have c20 : (if 0 < i then X₂ else 0) * Y₀ = 0 := by
      split_ifs with hpos
      · exact horth (by omega) hi (by omega) (h2 hpos).1 hY₀
      · simp
    have c12 : (if i + 1 < S.dim then X₁ else 0) * (if 0 < i then Y₂ else 0) = 0 := by
      split_ifs with hlt hpos
      · exact horth hlt (by omega) (by omega) (h1 hlt).1 (h2 hpos).2
      all_goals simp
    have c21 : (if 0 < i then X₂ else 0) * (if i + 1 < S.dim then Y₁ else 0) = 0 := by
      split_ifs with hpos hlt
      · exact horth (by omega) hlt (by omega) (h2 hpos).1 (h1 hlt).2
      all_goals simp
    have c11 : (if i + 1 < S.dim then X₁ else 0) * (if i + 1 < S.dim then Y₁ else 0) =
        if i + 1 < S.dim then X₁ * Y₁ else 0 := by split_ifs <;> simp
    have c22 : (if 0 < i then X₂ else 0) * (if 0 < i then Y₂ else 0) =
        if 0 < i then X₂ * Y₂ else 0 := by split_ifs <;> simp
    simp only [add_mul, mul_add, c01, c02, c10, c20, c12, c21, c11, c22, add_zero, zero_add]
  -- Prepare corner right/left absorption facts.
  have hB0r : (S.e i * S.B * S.e i) * S.e i = S.e i * S.B * S.e i := by
    rw [mul_assoc, S.e_mul_self hi]
  have hB0l : S.e i * (S.e i * S.B * S.e i) = S.e i * S.B * S.e i := by
    rw [← mul_assoc, ← mul_assoc, S.e_mul_self hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `e i * (B * B) * e i`
    have heq : S.e i * (S.B * S.B) * S.e i = (S.e i * S.B) * (S.B * S.e i) := by
      simp only [mul_assoc]
    rw [heq]
    conv_lhs => rw [S.e_mul_B hi, S.B_mul_e hi]
    rw [hmul3 _ _ _ _ _ _ hB0r hB0l
      (fun h => ⟨by rw [mul_assoc, S.e_mul_self h], by rw [← mul_assoc, ← mul_assoc, S.e_mul_self h]⟩)
      (fun h => ⟨by rw [mul_assoc, S.e_mul_self (by omega)], by rw [← mul_assoc, ← mul_assoc, S.e_mul_self (by omega)]⟩)]
    simp only [U, L]
  · -- `e i * (B * A * B) * e i`
    have hBA : S.e i * S.B * S.A = chi q (S.lo + 2 * i) • (S.e i * S.B * S.e i) +
        (if i + 1 < S.dim then chi q (S.lo + 2 * i + 2) • (S.e i * S.B * S.e (i + 1)) else 0) +
        (if 0 < i then chi q (S.lo + 2 * (i - 1)) • (S.e i * S.B * S.e (i - 1)) else 0) := by
      conv_lhs => rw [S.e_mul_B hi]
      rw [add_mul, add_mul, mul_assoc (S.e i * S.B), S.e_mul_A hi, mul_smul_comm]
      congr 1; congr 1
      · split_ifs with h1
        · rw [mul_assoc (S.e i * S.B), S.e_mul_A h1, mul_smul_comm,
            show S.lo + 2 * (i + 1) = S.lo + 2 * i + 2 by omega]
        · simp
      · split_ifs with h2
        · rw [mul_assoc (S.e i * S.B), S.e_mul_A (by omega), mul_smul_comm]
        · simp
    have heq : S.e i * (S.B * S.A * S.B) * S.e i = (S.e i * S.B * S.A) * (S.B * S.e i) := by
      simp only [mul_assoc]
    rw [heq]
    conv_lhs => rw [hBA, S.B_mul_e hi]
    rw [hmul3 _ _ _ _ _ _
      (by rw [smul_mul_assoc, hB0r]) hB0l
      (fun h => ⟨by rw [smul_mul_assoc, mul_assoc, S.e_mul_self h],
        by rw [← mul_assoc, ← mul_assoc, S.e_mul_self h]⟩)
      (fun h => ⟨by rw [smul_mul_assoc, mul_assoc, S.e_mul_self (by omega)],
        by rw [← mul_assoc, ← mul_assoc, S.e_mul_self (by omega)]⟩)]
    simp only [U, L, smul_mul_assoc]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  · -- `e i * (D * D) * e i`
    have heq : S.e i * (S.D * S.D) * S.e i = (S.e i * S.D) * (S.D * S.e i) := by
      simp only [mul_assoc]
    rw [heq]
    conv_lhs => rw [S.e_mul_D hi, S.D_mul_e hi]
    rw [hmul3 _ _ _ _ _ _
      (by rw [mul_assoc, S.e_mul_self hi]) (by rw [← mul_assoc, ← mul_assoc, S.e_mul_self hi])
      (fun h => ⟨by rw [mul_assoc, S.e_mul_self h], by rw [← mul_assoc, ← mul_assoc, S.e_mul_self h]⟩)
      (fun h => ⟨by rw [mul_assoc, S.e_mul_self (by omega)], by rw [← mul_assoc, ← mul_assoc, S.e_mul_self (by omega)]⟩)]
    simp only [U, L]
    have hU : (if i + 1 < S.dim then S.e i * S.D * S.e (i + 1) * (S.e (i + 1) * S.D * S.e i) else 0) =
        if i + 1 < S.dim then S.e i * S.B * S.e (i + 1) * (S.e (i + 1) * S.B * S.e i) else 0 := by
      split_ifs with h1
      · rw [S.D_sup h1, S.D_sub h1, neg_smul, neg_smul, neg_mul_neg, smul_mul_assoc, mul_smul_comm,
          smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ hq0), one_smul]
      · rfl
    have hL : (if 0 < i then S.e i * S.D * S.e (i - 1) * (S.e (i - 1) * S.D * S.e i) else 0) =
        if 0 < i then S.e i * S.B * S.e (i - 1) * (S.e (i - 1) * S.B * S.e i) else 0 := by
      split_ifs with h2
      · have hsub := S.D_sub (i := i - 1) (by omega)
        have hsup := S.D_sup (i := i - 1) (by omega)
        have hi1 : i - 1 + 1 = i := by omega
        rw [hi1] at hsub hsup
        rw [hsub, hsup, neg_smul, neg_smul, neg_mul_neg, smul_mul_assoc, mul_smul_comm,
          smul_smul, mul_inv_cancel₀ (zpow_ne_zero _ hq0), one_smul]
      · rfl
    rw [hU, hL]
  · -- `e i * (A * B * D) * e i`
    have heq : S.e i * (S.A * S.B * S.D) * S.e i =
        chi q (S.lo + 2 * i) • ((S.e i * S.B) * (S.D * S.e i)) := by
      calc
        S.e i * (S.A * S.B * S.D) * S.e i
            = (S.e i * S.A) * S.B * (S.D * S.e i) := by simp only [mul_assoc]
        _ = chi q (S.lo + 2 * i) • ((S.e i * S.B) * (S.D * S.e i)) := by
            rw [S.e_mul_A hi]; simp only [smul_mul_assoc, mul_assoc]
    rw [heq]; congr 1
    conv_lhs => rw [S.e_mul_B hi, S.D_mul_e hi]
    rw [hmul3 _ _ _ _ _ _ hB0r (by rw [← mul_assoc, ← mul_assoc, S.e_mul_self hi])
      (fun h => ⟨by rw [mul_assoc, S.e_mul_self h], by rw [← mul_assoc, ← mul_assoc, S.e_mul_self h]⟩)
      (fun h => ⟨by rw [mul_assoc, S.e_mul_self (by omega)], by rw [← mul_assoc, ← mul_assoc, S.e_mul_self (by omega)]⟩)]
    simp only [U, L]
    have hU : (if i + 1 < S.dim then S.e i * S.B * S.e (i + 1) * (S.e (i + 1) * S.D * S.e i) else 0) =
        if i + 1 < S.dim then -((q : K) ^ (((S.lo + 2 * i : ℕ) : ℤ) + 2)) •
          (if i + 1 < S.dim then S.e i * S.B * S.e (i + 1) * (S.e (i + 1) * S.B * S.e i) else 0) else 0 := by
      split_ifs with h1
      · rw [S.D_sub h1, mul_smul_comm, neg_smul]
      · rfl
    have hL : (if 0 < i then S.e i * S.B * S.e (i - 1) * (S.e (i - 1) * S.D * S.e i) else 0) =
        if 0 < i then -(((q : K) ^ ((S.lo + 2 * i : ℕ) : ℤ))⁻¹) •
          (if 0 < i then S.e i * S.B * S.e (i - 1) * (S.e (i - 1) * S.B * S.e i) else 0) else 0 := by
      split_ifs with h2
      · have hsup := S.D_sup (i := i - 1) (by omega)
        have hi1 : i - 1 + 1 = i := by omega
        rw [hi1] at hsup
        rw [hsup, mul_smul_comm]
        have hexp : ((S.lo + 2 * (i - 1) : ℕ) : ℤ) + 2 = ((S.lo + 2 * i : ℕ) : ℤ) := by omega
        rw [hexp]
      · rfl
    rw [hU, hL]

/-- Exact 2×2 corner elimination at vertex `0` when `lowA = 0` (`j = 0`). -/
theorem zero_corner_elim (hlo0 : S.lo = 0) :
    (tq q ^ 2) • (S.N0 * S.N0) = S.d' * S.e 0 ∧
    (qBr q 1 * qBr q 3) • (S.U 0 - awRho q tj₁ tj₂ tj₃ tk 0 • S.e 0) = -(S.d' * S.e 0) := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hT : T q ≠ 0 := T_ne_zero S.hq
  have hD : Delta q ≠ 0 := Delta_ne_zero S.hq
  have h12 : tj₁ = tj₂ := by
    have := le_max_left (absDiff tj₁ tj₂) (absDiff tj₃ tk)
    change absDiff tj₁ tj₂ ≤ S.lo at this; simp only [absDiff] at this; omega
  have h3k : tj₃ = tk := by
    have := le_max_right (absDiff tj₁ tj₂) (absDiff tj₃ tk)
    change absDiff tj₃ tk ≤ S.lo at this; simp only [absDiff] at this; omega
  have h0lt : 0 < S.dim := S.dim_pos
  have hB0 : S.e 0 * S.B * S.e 0 = awDiagB q tj₁ tj₂ tj₃ tk 0 • S.e 0 + S.N0 := by
    simp only [N0]; abel
  have hβ0_eq : awC0 q tj₁ tj₂ tj₃ tk = 2 * T q * awDiagB q tj₁ tj₂ tj₃ tk 0 := by
    simp only [awC0, awDiagB, ↓reduceIte, h12, h3k]; field_simp [hT]; ring
  have hD0 : S.e 0 * S.D * S.e 0 = awDiagB q tj₁ tj₂ tj₃ tk 0 • S.e 0 - S.N0 := by
    have hD := S.D_diag h0lt
    simp only [hlo0, mul_zero, add_zero, hB0] at hD
    rw [hD, hβ0_eq]
    have hchi0 : chi q 0 = T q := rfl
    rw [hchi0, smul_add, smul_smul]
    have hc1 : 2 * T q * awDiagB q tj₁ tj₂ tj₃ tk 0 / T q = 2 * awDiagB q tj₁ tj₂ tj₃ tk 0 := by
      field_simp [hT]
    have hc2 : T q / T q = 1 := div_self hT
    rw [hc1, hc2, one_mul, one_smul, sub_add_eq_sub_sub, ← sub_smul]
    have : 2 * awDiagB q tj₁ tj₂ tj₃ tk 0 - awDiagB q tj₁ tj₂ tj₃ tk 0 =
        awDiagB q tj₁ tj₂ tj₃ tk 0 := by ring
    rw [this]
  have hq := S.corner_quads h0lt
  simp only [hlo0, mul_zero, add_zero, lt_self_iff_false, ↓reduceIte, L, zero_add] at hq
  -- Note `U 0` vanishes if `¬ (1 < S.dim)`, and so does `awRho ... 0`.
  have hrho0 : (if 1 < S.dim then awRho q tj₁ tj₂ tj₃ tk 0 else 0) = awRho q tj₁ tj₂ tj₃ tk 0 := by
    split_ifs with hm1
    · rfl
    · have hle := (mem_totalSpins_iff_lowA_le_highA.mp S.hk).1
      have hev := highA_sub_lowA_even S.hk
      have htop : (0 : ℕ) = highA tj₁ tj₂ tj₃ tk := by
        simp only [dim, blockDim, lo] at hm1 hlo0; omega
      rw [htop, awRho_zero_of_highA]
  set β0 := awDiagB q tj₁ tj₂ tj₃ tk 0
  set dU := S.U 0 - awRho q tj₁ tj₂ tj₃ tk 0 • S.e 0
  have hEp : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q 2 - 2 * chi q 0 = Delta q * qBr q 3 := by
    simp only [chi, mu, Delta, qBr, qBrZ, Nat.cast_zero, Nat.cast_ofNat, zero_add, zpow_neg,
      zpow_ofNat]
    norm_num; field_simp [hq0]; ring
  have hWp : -(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 + (q : K) * chi q 0 * (q : K) ^ (2 : ℤ) =
      (q : K) * qBr q 3 := by
    simp only [chi, mu, qBr, qBrZ, Nat.cast_zero, Nat.cast_ofNat, zero_add, zpow_neg, zpow_ofNat]
    field_simp [hq0]; ring
  -- Equation 1 from `e 0 * (3b) * e 0` minus scalar identity `aw_diag_3b_scalar`.
  have heq1 : (Delta q * qBr q 3) • dU + (tq q ^ 2 * T q) • (S.N0 * S.N0) = 0 := by
    have h3b0 := congrArg (fun x => S.e 0 * x * S.e 0) S.h3b
    have hsc := aw_diag_3b_scalar S.hq S.hk ⟨0, h0lt⟩
    simp only [hlo0, mul_zero, add_zero, lt_self_iff_false, ↓reduceIte, zero_add, hEp] at hsc
    have hsc_e : (Delta q * qBr q 3 * (if 1 < S.dim then awRho q tj₁ tj₂ tj₃ tk 0 else 0) +
        tq q ^ 2 * T q * β0 ^ 2) • S.e 0 =
        (tq q ^ 2 * (T q ^ 2 * T q + awC0 q tj₁ tj₂ tj₃ tk * β0 - T q * awA0 q tj₁ tj₂ tj₃ tk)) •
          S.e 0 := by
      congr 1; simpa [T, β0, mul_ite, mul_zero] using hsc
    rw [hrho0] at hsc_e
    have hUif : (if 1 < S.dim then chi q 2 • S.U 0 else 0) = chi q 2 • S.U 0 := by
      split_ifs with hm1
      · rfl
      · simp [U, hm1]
    have hB0_sq : (S.e 0 * S.B * S.e 0) * (S.e 0 * S.B * S.e 0) =
        β0 ^ 2 • S.e 0 + (2 * β0) • S.N0 + S.N0 * S.N0 := by
      rw [hB0, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, S.e_mul_self h0lt,
        smul_mul_assoc, S.e0_mul_N0, mul_smul_comm, S.N0_mul_e0, smul_smul, pow_two]
      rw [show (2 * β0) • S.N0 = β0 • S.N0 + β0 • S.N0 by rw [← add_smul]; congr 1; ring]
      abel
    have hLHS : S.e 0 * (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (S.B * S.A * S.B) -
        S.B * S.B * S.A - S.A * (S.B * S.B)) * S.e 0 =
        (Delta q * qBr q 3) • S.U 0 + (tq q ^ 2 * T q) • (β0 ^ 2 • S.e 0 + (2 * β0) • S.N0 + S.N0 * S.N0) := by
      have h1 : S.e 0 * (S.B * S.B * S.A) * S.e 0 = T q • (S.e 0 * (S.B * S.B) * S.e 0) := by
        rw [mul_assoc (S.e 0), mul_assoc (S.B * S.B), S.A_mul_e h0lt, mul_smul_comm, mul_smul_comm,
          ← mul_assoc, hlo0, mul_zero, add_zero]; rfl
      have h2 : S.e 0 * (S.A * (S.B * S.B)) * S.e 0 = T q • (S.e 0 * (S.B * S.B) * S.e 0) := by
        rw [← mul_assoc (S.e 0), S.e_mul_A h0lt, smul_mul_assoc, smul_mul_assoc, hlo0,
          mul_zero, add_zero]; rfl
      have h3 : S.e 0 * (S.B * S.A * S.B) * S.e 0 =
          T q • ((S.e 0 * S.B * S.e 0) * (S.e 0 * S.B * S.e 0)) + chi q 2 • S.U 0 := by
        simpa [T, hUif] using hq.2.1
      have hBB : S.e 0 * (S.B * S.B) * S.e 0 =
          (S.e 0 * S.B * S.e 0) * (S.e 0 * S.B * S.e 0) + S.U 0 := by
        simpa using hq.1
      set X : R := β0 ^ 2 • S.e 0 + (2 * β0) • S.N0 + S.N0 * S.N0
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h1, h2, h3, hBB, hB0_sq]
      have hc1 : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * T q - T q - T q = tq q ^ 2 * T q := by
        rw [tq_eq]; field_simp [hq0]; ring
      have hc2 : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q 2 - T q - T q = Delta q * qBr q 3 := by
        rw [← hEp]; simp only [T]; ring
      simp only [smul_add, smul_smul]
      calc
        (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * T q) • X +
            (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q 2) • S.U 0 -
            (T q • X + T q • S.U 0) -
            (T q • X + T q • S.U 0)
            = (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q 2 - T q - T q) • S.U 0 +
              (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * T q - T q - T q) • X := by
              simp only [sub_smul]; abel
        _ = (Delta q * qBr q 3) • S.U 0 + (tq q ^ 2 * T q) • X := by
              rw [hc1, hc2]
    have hRHS : S.e 0 * ((tq q ^ 2) • ((T q ^ 2) • S.A + awC0 q tj₁ tj₂ tj₃ tk • S.B -
        (T q * awA0 q tj₁ tj₂ tj₃ tk) • 1)) * S.e 0 =
        (tq q ^ 2 * (T q ^ 2 * T q + awC0 q tj₁ tj₂ tj₃ tk * β0 - T q * awA0 q tj₁ tj₂ tj₃ tk)) • S.e 0 +
          (tq q ^ 2 * (2 * T q * β0)) • S.N0 := by
      have hA0 : S.e 0 * S.A * S.e 0 = T q • S.e 0 := by
        rw [S.e_mul_A h0lt, smul_mul_assoc, S.e_mul_self h0lt, hlo0, mul_zero, add_zero]; rfl
      simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
        S.e_mul_self h0lt, hA0, hB0, smul_add, smul_sub, smul_smul]
      have hC_N : (tq q ^ 2 * awC0 q tj₁ tj₂ tj₃ tk) • S.N0 = (tq q ^ 2 * (2 * T q * β0)) • S.N0 := by
        rw [hβ0_eq]
      rw [hC_N]
      have hsc_e0 : (tq q ^ 2 * T q ^ 2 * T q) • S.e 0 +
          (tq q ^ 2 * awC0 q tj₁ tj₂ tj₃ tk * β0) • S.e 0 -
          (tq q ^ 2 * (T q * awA0 q tj₁ tj₂ tj₃ tk)) • S.e 0 =
          (tq q ^ 2 * (T q ^ 2 * T q) + tq q ^ 2 * (awC0 q tj₁ tj₂ tj₃ tk * β0) -
            tq q ^ 2 * (T q * awA0 q tj₁ tj₂ tj₃ tk)) • S.e 0 := by
        simp only [← add_smul, ← sub_smul]; congr 1; ring
      rw [← hsc_e0]; abel
    rw [hLHS, hRHS, ← hsc_e] at h3b0
    simp only [dU, smul_sub, smul_add, smul_smul, add_smul] at h3b0 ⊢
    have hlin : (tq q ^ 2 * T q * (2 * β0)) = tq q ^ 2 * (2 * T q * β0) := by ring
    have hdiff := sub_eq_zero.mpr h3b0
    rw [← hdiff, hlin]; abel
  -- Equation 2 from `e 0 * awOmega * e 0` minus scalar identity `aw_om_diag_scalar`.
  have heq2 : ((q : K) * qBr q 3) • dU + (1 - ((q : K) ^ 2)⁻¹) • (S.N0 * S.N0) = -(S.d' * S.e 0) := by
    have hsc := aw_om_diag_scalar S.hq S.hk ⟨0, h0lt⟩
    simp only [hlo0, mul_zero, add_zero, lt_self_iff_false, ↓reduceIte, zero_add, Nat.cast_zero,
      hWp] at hsc
    have hδ0 : (awC0 q tj₁ tj₂ tj₃ tk - chi q 0 * β0) / T q = β0 := by
      rw [hβ0_eq]; change (2 * T q * β0 - T q * β0) / T q = β0; field_simp [hT]; ring
    have hrho0' : (if 1 < blockDim tj₁ tj₂ tj₃ tk then
        (q : K) * qBr q 3 * awRho q tj₁ tj₂ tj₃ tk 0 else 0) =
        (q : K) * qBr q 3 * awRho q tj₁ tj₂ tj₃ tk 0 := by
      split_ifs with hm1
      · rfl
      · have h0 : awRho q tj₁ tj₂ tj₃ tk 0 = 0 := by
          simpa [AWSectorData.dim, hm1] using hrho0.symm
        rw [h0, mul_zero]
    rw [hδ0, hrho0'] at hsc
    have hsc_e : ((q : K) * awA0 q tj₁ tj₂ tj₃ tk * T q + (q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk * β0 +
        (q : K) * awC0 q tj₁ tj₂ tj₃ tk * β0 - (q : K) ^ 2 * T q ^ 2 - ((q : K) ^ 2)⁻¹ * β0 ^ 2 -
        (q : K) ^ 2 * β0 ^ 2 - (q : K) * T q * β0 * β0 +
        (q : K) * qBr q 3 * awRho q tj₁ tj₂ tj₃ tk 0) • S.e 0 =
        awOmegaVal q tj₁ tj₂ tj₃ tk • S.e 0 :=
      congrArg (· • S.e 0) hsc
    have hUif : (if 1 < S.dim then -((q : K) ^ (2 : ℤ)) • S.U 0 else 0) =
        -((q : K) ^ (2 : ℤ)) • S.U 0 := by
      split_ifs with hm1
      · rfl
      · simp [U, hm1]
    have hA0 : S.e 0 * S.A * S.e 0 = T q • S.e 0 := by
      rw [S.e_mul_A h0lt, smul_mul_assoc, S.e_mul_self h0lt, hlo0, mul_zero, add_zero]; rfl
    have hAA0 : S.e 0 * (S.A * S.A) * S.e 0 = T q ^ 2 • S.e 0 := by
      rw [← mul_assoc (S.e 0), S.e_mul_A h0lt, smul_mul_assoc, S.e_mul_A h0lt,
        smul_mul_assoc, smul_mul_assoc, S.e_mul_self h0lt, smul_smul, hlo0, mul_zero, add_zero,
        pow_two]; rfl
    have hBsq : (S.e 0 * S.B * S.e 0) * (S.e 0 * S.B * S.e 0) =
        β0 ^ 2 • S.e 0 + (2 * β0) • S.N0 + S.N0 * S.N0 := by
      rw [hB0, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, S.e_mul_self h0lt,
        smul_mul_assoc, S.e0_mul_N0, mul_smul_comm, S.N0_mul_e0, smul_smul, pow_two]
      rw [show (2 * β0) • S.N0 = β0 • S.N0 + β0 • S.N0 by rw [← add_smul]; congr 1; ring]
      abel
    have hDsq : (S.e 0 * S.D * S.e 0) * (S.e 0 * S.D * S.e 0) =
        β0 ^ 2 • S.e 0 - (2 * β0) • S.N0 + S.N0 * S.N0 := by
      rw [hD0, sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, S.e_mul_self h0lt,
        smul_mul_assoc, S.e0_mul_N0, mul_smul_comm, S.N0_mul_e0, smul_smul, pow_two]
      rw [show (2 * β0) • S.N0 = β0 • S.N0 + β0 • S.N0 by rw [← add_smul]; congr 1; ring]
      abel
    have hBD : (S.e 0 * S.B * S.e 0) * (S.e 0 * S.D * S.e 0) =
        β0 ^ 2 • S.e 0 - S.N0 * S.N0 := by
      rw [hB0, hD0, add_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, S.e_mul_self h0lt,
        smul_mul_assoc, S.e0_mul_N0, mul_smul_comm, S.N0_mul_e0, smul_smul, pow_two]
      abel
    have hd'_eq : -(S.d' * S.e 0) = S.e 0 * awOmega q (awA0 q tj₁ tj₂ tj₃ tk)
        (awB0 q tj₁ tj₂ tj₃ tk) (awC0 q tj₁ tj₂ tj₃ tk) S.A S.B S.D * S.e 0 -
        awOmegaVal q tj₁ tj₂ tj₃ tk • S.e 0 := by
      have hcomm := S.d'_comm (S.e 0)
      have h1 : S.d' * S.e 0 = S.e 0 * S.d' * S.e 0 := by
        rw [← hcomm, mul_assoc, S.e_mul_self h0lt]
      rw [h1, d']
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, S.e_mul_self h0lt]
      abel
    rw [hd'_eq, ← hsc_e]
    simp only [awOmega, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [hA0, hAA0, hq.1, hq.2.2.1, hq.2.2.2]
    simp only [Nat.cast_zero, zero_add]
    rw [hUif, hBsq, hDsq, hBD, hB0, hD0]
    have hbc_eq : awB0 q tj₁ tj₂ tj₃ tk = awC0 q tj₁ tj₂ tj₃ tk := by
      simp only [awB0, awC0, h12, h3k]
    have hlinN : (q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk - (q : K) * awC0 q tj₁ tj₂ tj₃ tk -
        ((q : K) ^ 2)⁻¹ * (2 * β0) + (q : K) ^ 2 * (2 * β0) = 0 := by
      rw [hbc_eq, hβ0_eq, T_eq]; field_simp [hq0]; ring
    have hquadN : -(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 + (q : K) * chi q 0 =
        1 - ((q : K) ^ 2)⁻¹ := by
      simp only [chi, mu, Nat.cast_zero, zero_add, zpow_neg, zpow_one]; field_simp [hq0]; ring
    have hcoeffU : -(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 + (q : K) * (chi q 0 * (q : K) ^ (2 : ℤ)) =
        (q : K) * qBr q 3 := by
      rw [← mul_assoc]; exact hWp
    simp only [dU, smul_sub, smul_add, smul_smul, add_smul, sub_smul, neg_smul, smul_neg]
    have hN0_zero : ((q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk - (q : K) * awC0 q tj₁ tj₂ tj₃ tk -
        ((q : K) ^ 2)⁻¹ * (2 * β0) + (q : K) ^ 2 * (2 * β0)) • S.N0 = 0 := by
      rw [hlinN, zero_smul]
    have hN2_id : (-(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 + (q : K) * chi q 0) • (S.N0 * S.N0) =
        (1 - ((q : K) ^ 2)⁻¹) • (S.N0 * S.N0) := by rw [hquadN]
    have hU_id : (-(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 +
        (q : K) * (chi q 0 * (q : K) ^ (2 : ℤ))) • S.U 0 = ((q : K) * qBr q 3) • S.U 0 := by
      rw [hcoeffU]
    have hβ_id : ((q : K) * (chi q 0 * β0 ^ 2)) • S.e 0 = ((q : K) * T q * β0 * β0) • S.e 0 := by
      congr 1; simp only [T]; ring
    simp only [sub_smul, add_smul, neg_smul, one_smul] at hN0_zero hN2_id hU_id
    simp only [← mul_assoc, one_smul] at hU_id hβ_id ⊢
    rw [← hU_id, ← hN2_id, ← hβ_id]
    have hN0_z' : ((q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk) • S.N0 -
        ((q : K) * awC0 q tj₁ tj₂ tj₃ tk) • S.N0 -
        (((q : K) ^ 2)⁻¹ * 2 * β0) • S.N0 + ((q : K) ^ 2 * 2 * β0) • S.N0 = 0 := by
      simpa only [← mul_assoc] using hN0_zero
    have hgoal : (-(((q : K) ^ 2)⁻¹ • S.U 0) - (q : K) ^ 2 • S.U 0 + ((q : K) * chi q 0 * (q : K) ^ (2 : ℤ)) • S.U 0 -
          ((q : K) * qBr q 3 * awRho q tj₁ tj₂ tj₃ tk 0) • S.e 0 +
          (-(((q : K) ^ 2)⁻¹ • (S.N0 * S.N0)) - (q : K) ^ 2 • (S.N0 * S.N0) + ((q : K) * chi q 0) • (S.N0 * S.N0))) +
        (((q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk) • S.N0 - ((q : K) * awC0 q tj₁ tj₂ tj₃ tk) • S.N0 -
          (((q : K) ^ 2)⁻¹ * 2 * β0) • S.N0 + ((q : K) ^ 2 * 2 * β0) • S.N0) =
        ((q : K) * awA0 q tj₁ tj₂ tj₃ tk * T q) • S.e 0 +
          ((((q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk * β0) • S.e 0 + ((q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk) • S.N0)) +
          ((((q : K) * awC0 q tj₁ tj₂ tj₃ tk * β0) • S.e 0 - ((q : K) * awC0 q tj₁ tj₂ tj₃ tk) • S.N0)) -
          ((q : K) ^ 2 * T q ^ 2) • S.e 0 -
          ((((q : K) ^ 2)⁻¹ * β0 ^ 2) • S.e 0 + (((q : K) ^ 2)⁻¹ * 2 * β0) • S.N0 +
            ((q : K) ^ 2)⁻¹ • (S.N0 * S.N0) + ((q : K) ^ 2)⁻¹ • S.U 0) -
          (((q : K) ^ 2 * β0 ^ 2) • S.e 0 - ((q : K) ^ 2 * 2 * β0) • S.N0 +
            (q : K) ^ 2 • (S.N0 * S.N0) + (q : K) ^ 2 • S.U 0) -
          (((q : K) * chi q 0 * β0 ^ 2) • S.e 0 - ((q : K) * chi q 0) • (S.N0 * S.N0) +
            -(((q : K) * chi q 0 * (q : K) ^ (2 : ℤ)) • S.U 0)) -
          (((q : K) * awA0 q tj₁ tj₂ tj₃ tk * T q) • S.e 0 +
            ((q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk * β0) • S.e 0 +
            ((q : K) * awC0 q tj₁ tj₂ tj₃ tk * β0) • S.e 0 -
            ((q : K) ^ 2 * T q ^ 2) • S.e 0 -
            (((q : K) ^ 2)⁻¹ * β0 ^ 2) • S.e 0 -
            ((q : K) ^ 2 * β0 ^ 2) • S.e 0 -
            ((q : K) * chi q 0 * β0 ^ 2) • S.e 0 +
            ((q : K) * qBr q 3 * awRho q tj₁ tj₂ tj₃ tk 0) • S.e 0) := by
      abel
    rw [hN0_z', add_zero] at hgoal
    exact hgoal
  -- Eliminate `dU` from `heq1` and `heq2`: `q • heq1 - Delta q • heq2`.
  have hN2 : (tq q ^ 2) • (S.N0 * S.N0) = S.d' * S.e 0 := by
    have hcomb := congrArg₂ (· - ·) (congrArg ((q : K) • ·) heq1) (congrArg ((Delta q) • ·) heq2)
    simp only [smul_add, smul_smul, smul_zero, smul_neg, zero_sub, neg_neg] at hcomb
    have hcancel : (q : K) * (Delta q * qBr q 3) = Delta q * ((q : K) * qBr q 3) := by ring
    have hcoeff : (q : K) * (tq q ^ 2 * T q) - Delta q * (1 - ((q : K) ^ 2)⁻¹) =
        Delta q * tq q ^ 2 := by
      rw [Delta_eq, tq_eq, T_eq]; field_simp [hq0]; ring
    have hclean : (Delta q * tq q ^ 2) • (S.N0 * S.N0) = (Delta q) • (S.d' * S.e 0) := by
      rw [← hcoeff, sub_smul]
      calc
        ((q : K) * (tq q ^ 2 * T q)) • (S.N0 * S.N0) -
            (Delta q * (1 - ((q : K) ^ 2)⁻¹)) • (S.N0 * S.N0)
            = ((q : K) * (Delta q * qBr q 3)) • dU + ((q : K) * (tq q ^ 2 * T q)) • (S.N0 * S.N0) -
              ((Delta q * ((q : K) * qBr q 3)) • dU +
                (Delta q * (1 - ((q : K) ^ 2)⁻¹)) • (S.N0 * S.N0)) := by
              rw [hcancel]; abel
        _ = (Delta q) • (S.d' * S.e 0) := hcomb
    have hdiv := congrArg ((Delta q)⁻¹ • ·) hclean
    simp only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hD, one_mul, one_smul] at hdiv
    exact hdiv
  refine ⟨hN2, ?_⟩
  -- Substitute `hN2` into `heq1`: `Delta q * qBr q 3 • dU = - T q • (d' * e 0)`.
  have h1' : (T q * (qBr q 1 * qBr q 3)) • dU = -(T q • (S.d' * S.e 0)) := by
    have hD1 : Delta q * qBr q 3 = T q * (qBr q 1 * qBr q 3) := by
      rw [Delta_eq_tq_mul_T]; simp only [tq]; ring
    have hT1 : (tq q ^ 2 * T q) • (S.N0 * S.N0) = T q • (S.d' * S.e 0) := by
      rw [mul_comm (tq q ^ 2) (T q), mul_smul, hN2]
    rw [hD1, hT1] at heq1
    exact eq_neg_of_add_eq_zero_left heq1
  have hdiv := congrArg ((T q)⁻¹ • ·) h1'
  simp only [smul_smul, smul_neg, ← mul_assoc, inv_mul_cancel₀ hT, one_mul, one_smul] at hdiv
  exact hdiv

/-- Exact 2×2 corner elimination at every positive vertex `j = lo + 2 * i > 0`. -/
theorem pos_corner_elim {i : ℕ} (hi : i < S.dim) (hjpos : 0 < S.lo + 2 * i) :
    let j := S.lo + 2 * i
    (qBr q (j + 1) * qBr q (j + 3)) • (S.U i - awRho q tj₁ tj₂ tj₃ tk j • S.e i) = -(S.d' * S.e i) ∧
    (qBr q (j - 1) * qBr q (j + 1)) •
      (S.L i - (if 0 < i then awRho q tj₁ tj₂ tj₃ tk (S.lo + 2 * (i - 1)) else 0) • S.e i) =
      -(S.d' * S.e i) := by
  dsimp only
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hD : Delta q ≠ 0 := Delta_ne_zero S.hq
  set j := S.lo + 2 * i
  have hj0 : j ≠ 0 := by omega
  let u : K := (q : K) ^ ((j : ℤ) + 1)
  have hu : u ≠ 0 := zpow_ne_zero _ hq0
  set β := awDiagB q tj₁ tj₂ tj₃ tk j
  set δ := (awC0 q tj₁ tj₂ tj₃ tk - chi q j * β) / T q
  set ρPrev := if 0 < i then awRho q tj₁ tj₂ tj₃ tk (S.lo + 2 * (i - 1)) else 0
  set ρNext := awRho q tj₁ tj₂ tj₃ tk j
  set dL := S.L i - ρPrev • S.e i
  set dU := S.U i - ρNext • S.e i
  have hBii : S.e i * S.B * S.e i = β • S.e i := S.B_diag_pos hi hj0
  have hDii : S.e i * S.D * S.e i = δ • S.e i := by
    rw [S.D_diag hi, hBii, smul_smul, ← sub_smul]; congr 1; simp only [δ]; ring
  have hrho_next : (if i + 1 < S.dim then awRho q tj₁ tj₂ tj₃ tk j else 0) = ρNext := by
    split_ifs with hm1
    · rfl
    · have hle := (mem_totalSpins_iff_lowA_le_highA.mp S.hk).1
      have hev := highA_sub_lowA_even S.hk
      have htop : j = highA tj₁ tj₂ tj₃ tk := by
        simp only [j, AWSectorData.dim, blockDim, AWSectorData.lo] at hi hm1 ⊢; omega
      simp only [ρNext, htop, awRho_zero_of_highA]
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
  have hEm : 0 < i → ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (S.lo + 2 * (i - 1)) - 2 * chi q j =
      -(Delta q) * qBr q (j - 1) := fun hpos => by
    have e0 : (q : K) ^ (((S.lo + 2 * (i - 1) : ℕ) : ℤ) + 1) = ((q : K) ^ 2)⁻¹ * u := by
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
      simp only [u]
      rw [show (j : ℤ) + 2 = 1 + ((j : ℤ) + 1) by omega, zpow_add₀ hq0, zpow_one]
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
  have hq := S.corner_quads hi
  dsimp only at hq
  -- Equation 1: `-(Delta q * qBr q (j - 1)) • dL + (Delta q * qBr q (j + 3)) • dU = 0`.
  have heq1 : (-(Delta q) * qBr q (j - 1)) • dL + (Delta q * qBr q (j + 3)) • dU = 0 := by
    have h3bi := congrArg (fun x => S.e i * x * S.e i) S.h3b
    have hsc := aw_diag_3b_scalar S.hq S.hk ⟨i, hi⟩
    dsimp only at hsc
    have hsc_rew : (-(Delta q) * qBr q (j - 1)) * ρPrev + (Delta q * qBr q (j + 3)) * ρNext +
        tq q ^ 2 * chi q j * β ^ 2 =
        tq q ^ 2 * (T q ^ 2 * chi q j + awC0 q tj₁ tj₂ tj₃ tk * β - T q * awA0 q tj₁ tj₂ tj₃ tk) := by
      rw [← hsc]
      congr 1; congr 1
      · split_ifs with hpos
        · simp only [ρPrev, hpos, ↓reduceIte]
          exact congrArg (· * awRho q tj₁ tj₂ tj₃ tk (S.lo + 2 * (i - 1))) (hEm hpos).symm
        · simp [ρPrev, hpos]
      · rw [← hrho_next]; split_ifs with hlt
        · rw [hEp]
        · simp
    have hsc_e := congrArg (· • S.e i) hsc_rew
    have h1 : S.e i * (S.B * S.B * S.A) * S.e i = chi q j • (S.e i * (S.B * S.B) * S.e i) := by
      rw [mul_assoc (S.e i), mul_assoc (S.B * S.B), S.A_mul_e hi, mul_smul_comm, mul_smul_comm,
        ← mul_assoc]
    have h2 : S.e i * (S.A * (S.B * S.B)) * S.e i = chi q j • (S.e i * (S.B * S.B) * S.e i) := by
      rw [← mul_assoc (S.e i), S.e_mul_A hi, smul_mul_assoc, smul_mul_assoc]
    have hAii : S.e i * S.A * S.e i = chi q j • S.e i := by
      rw [S.e_mul_A hi, smul_mul_assoc, S.e_mul_self hi]
    have hBsq : (S.e i * S.B * S.e i) * (S.e i * S.B * S.e i) = β ^ 2 • S.e i := by
      rw [hBii, smul_mul_assoc, mul_smul_comm, S.e_mul_self hi, smul_smul, pow_two]
    have hUif : (if i + 1 < S.dim then chi q (j + 2) • S.U i else 0) = chi q (j + 2) • S.U i := by
      split_ifs with hlt
      · rfl
      · simp [U, hlt]
    have hLif : (if 0 < i then chi q (S.lo + 2 * (i - 1)) • S.L i else 0) =
        (if 0 < i then chi q (S.lo + 2 * (i - 1)) else 0) • S.L i := by
      split_ifs with hpos
      · rfl
      · simp [L, hpos]
    have hLcoeff : ((((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) *
        (if 0 < i then chi q (S.lo + 2 * (i - 1)) else 0)) - chi q j - chi q j) • S.L i =
        (-(Delta q) * qBr q (j - 1)) • S.L i := by
      by_cases hpos : 0 < i
      · simp only [hpos, ↓reduceIte]; congr 1; rw [← hEm hpos]; ring
      · simp [L, hpos]
    have hUcoeff : (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (j + 2) - chi q j - chi q j) =
        Delta q * qBr q (j + 3) := by rw [← hEp]; ring
    have hBcoeff : (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * (chi q j * β ^ 2) -
        chi q j * β ^ 2 - chi q j * β ^ 2) = tq q ^ 2 * chi q j * β ^ 2 := by
      rw [tq_eq]; field_simp [hq0]; ring
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      S.e_mul_self hi] at h3bi
    rw [h1, h2, hAii, hq.1, hq.2.1, hBsq, hBii, hUif, hLif] at h3bi
    have hLHS_eq :
        ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (chi q j • (β ^ 2 • S.e i) + chi q (j + 2) • S.U i +
          (if 0 < i then chi q (S.lo + 2 * (i - 1)) else 0) • S.L i) -
          chi q j • (β ^ 2 • S.e i + S.U i + S.L i) -
          chi q j • (β ^ 2 • S.e i + S.U i + S.L i) =
        (-(Delta q) * qBr q (j - 1)) • S.L i + (Delta q * qBr q (j + 3)) • S.U i +
          (tq q ^ 2 * chi q j * β ^ 2) • S.e i := by
      rw [← hLcoeff, ← hUcoeff, ← hBcoeff]
      simp only [smul_add, smul_smul, sub_smul]
      abel
    have hRHS_eq :
        tq q ^ 2 • (T q ^ 2 • (chi q j • S.e i) + awC0 q tj₁ tj₂ tj₃ tk • (β • S.e i) -
          (T q * awA0 q tj₁ tj₂ tj₃ tk) • S.e i) =
        (tq q ^ 2 * (T q ^ 2 * chi q j + awC0 q tj₁ tj₂ tj₃ tk * β -
          T q * awA0 q tj₁ tj₂ tj₃ tk)) • S.e i := by
      simp only [smul_smul, ← add_smul, ← sub_smul]
    rw [hLHS_eq, hRHS_eq, ← hsc_e] at h3bi
    simp only [dL, dU, smul_sub, smul_smul, add_smul] at h3bi ⊢
    have hdiff := sub_eq_zero.mpr h3bi
    rw [← hdiff]; abel
  -- Equation 2: `(-(u⁻¹) * qBr q (j - 1)) • dL + (u * qBr q (j + 3)) • dU = -(S.d' * S.e i)`.
  have heq2 : (-(u⁻¹) * qBr q (j - 1)) • dL + (u * qBr q (j + 3)) • dU = -(S.d' * S.e i) := by
    have hsc := aw_om_diag_scalar S.hq S.hk ⟨i, hi⟩
    dsimp only at hsc
    have hsc_rew : (q : K) * awA0 q tj₁ tj₂ tj₃ tk * chi q j +
        (q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk * β + (q : K) * awC0 q tj₁ tj₂ tj₃ tk * δ -
        (q : K) ^ 2 * chi q j ^ 2 - ((q : K) ^ 2)⁻¹ * β ^ 2 - (q : K) ^ 2 * δ ^ 2 -
        (q : K) * chi q j * β * δ +
        (-(u⁻¹) * qBr q (j - 1)) * ρPrev + (u * qBr q (j + 3)) * ρNext =
        awOmegaVal q tj₁ tj₂ tj₃ tk := by
      rw [← hsc]
      congr 1; congr 1
      · split_ifs with hpos
        · simp only [ρPrev, hpos, ↓reduceIte]
          exact congrArg (· * awRho q tj₁ tj₂ tj₃ tk (S.lo + 2 * (i - 1))) hWm.symm
        · simp [ρPrev, hpos]
      · rw [← hrho_next]; split_ifs with hlt
        · rw [hWp]
        · simp
    have hsc_e := congrArg (· • S.e i) hsc_rew
    have hd'_eq : -(S.d' * S.e i) = S.e i * awOmega q (awA0 q tj₁ tj₂ tj₃ tk)
        (awB0 q tj₁ tj₂ tj₃ tk) (awC0 q tj₁ tj₂ tj₃ tk) S.A S.B S.D * S.e i -
        awOmegaVal q tj₁ tj₂ tj₃ tk • S.e i := by
      have h1 : S.d' * S.e i = S.e i * S.d' * S.e i := by
        rw [← S.d'_comm (S.e i), mul_assoc, S.e_mul_self hi]
      rw [h1, d']
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, S.e_mul_self hi]
      abel
    rw [hd'_eq, ← hsc_e]
    have hAii : S.e i * S.A * S.e i = chi q j • S.e i := by
      rw [S.e_mul_A hi, smul_mul_assoc, S.e_mul_self hi]
    have hAA : S.e i * (S.A * S.A) * S.e i = chi q j ^ 2 • S.e i := by
      rw [← mul_assoc (S.e i), S.e_mul_A hi, smul_mul_assoc, S.e_mul_A hi,
        smul_mul_assoc, smul_mul_assoc, S.e_mul_self hi, smul_smul, pow_two]
    have hBsq : (S.e i * S.B * S.e i) * (S.e i * S.B * S.e i) = β ^ 2 • S.e i := by
      rw [hBii, smul_mul_assoc, mul_smul_comm, S.e_mul_self hi, smul_smul, pow_two]
    have hDsq : (S.e i * S.D * S.e i) * (S.e i * S.D * S.e i) = δ ^ 2 • S.e i := by
      rw [hDii, smul_mul_assoc, mul_smul_comm, S.e_mul_self hi, smul_smul, pow_two]
    have hBD : (S.e i * S.B * S.e i) * (S.e i * S.D * S.e i) = (β * δ) • S.e i := by
      rw [hBii, hDii, smul_mul_assoc, mul_smul_comm, S.e_mul_self hi, smul_smul]
    have hUif : (if i + 1 < S.dim then -((q : K) ^ ((j : ℤ) + 2)) • S.U i else 0) =
        -((q : K) ^ ((j : ℤ) + 2)) • S.U i := by
      split_ifs with hlt
      · rfl
      · simp [U, hlt]
    have hLif : (if 0 < i then -(((q : K) ^ (j : ℤ))⁻¹) • S.L i else 0) =
        -(((q : K) ^ (j : ℤ))⁻¹) • S.L i := by
      split_ifs with hpos
      · rfl
      · simp [L, hpos]
    simp only [awOmega, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [hAii, hAA, hq.1, hq.2.2.1, hq.2.2.2, hBsq, hDsq, hBD, hBii, hDii, hUif, hLif]
    simp only [dL, dU, smul_sub, smul_add, smul_smul, add_smul, sub_smul, neg_smul, smul_neg]
    have hU_c : -(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 + (q : K) * (chi q j * (q : K) ^ ((j : ℤ) + 2)) =
        u * qBr q (j + 3) := by rw [← hWp]; ring
    have hL_c : -(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 + (q : K) * (chi q j * ((q : K) ^ (j : ℤ))⁻¹) =
        -(u⁻¹) * qBr q (j - 1) := by rw [← hWm]; ring
    have hU_id : (-(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 +
        (q : K) * (chi q j * (q : K) ^ ((j : ℤ) + 2))) • S.U i = (u * qBr q (j + 3)) • S.U i := by
      rw [hU_c]
    have hL_id : (-(((q : K) ^ 2)⁻¹) - (q : K) ^ 2 +
        (q : K) * (chi q j * ((q : K) ^ (j : ℤ))⁻¹)) • S.L i = (-(u⁻¹) * qBr q (j - 1)) • S.L i := by
      rw [hL_c]
    simp only [sub_smul, add_smul, neg_smul] at hU_id hL_id
    rw [← hU_id, ← hL_id]
    have hβδ : ((q : K) * (chi q j * (β * δ))) • S.e i = ((q : K) * chi q j * β * δ) • S.e i := by
      congr 1; ring
    have hchi_j : chi q (S.lo + 2 * i) = chi q j := rfl
    rw [hβδ, hchi_j]
    abel
  -- 2×2 elimination: notice `u - u⁻¹ = qBr q (j + 1)`!
  have hu_br : u - u⁻¹ = qBr q (j + 1) := by
    simp only [u, qBr, qBrZ, Nat.cast_add, Nat.cast_one, zpow_neg]
  refine ⟨?_, ?_⟩
  · -- Eliminate `dL`: `-(u⁻¹) • heq1 + Delta q • heq2`.
    have hcomb := congrArg₂ (· + ·) (congrArg ((-(u⁻¹)) • ·) heq1) (congrArg ((Delta q) • ·) heq2)
    simp only [smul_add, smul_smul, smul_zero, zero_add, smul_neg] at hcomb
    have hL0 : -(u⁻¹) * (-(Delta q) * qBr q (j - 1)) + Delta q * (-(u⁻¹) * qBr q (j - 1)) = 0 := by ring
    have hUc : -(u⁻¹) * (Delta q * qBr q (j + 3)) + Delta q * (u * qBr q (j + 3)) =
        Delta q * (qBr q (j + 1) * qBr q (j + 3)) := by
      rw [← hu_br]; ring
    have hclean : (Delta q * (qBr q (j + 1) * qBr q (j + 3))) • dU = -(Delta q • (S.d' * S.e i)) := by
      rw [← hUc, ← zero_add (((-(u⁻¹) * (Delta q * qBr q (j + 3)) +
        Delta q * (u * qBr q (j + 3))) • dU)), ← zero_smul K dL, ← hL0]
      simp only [add_smul]
      rw [← hcomb]; abel
    have hdiv := congrArg ((Delta q)⁻¹ • ·) hclean
    simp only [smul_smul, smul_neg, ← mul_assoc, inv_mul_cancel₀ hD, one_mul, one_smul] at hdiv
    exact hdiv
  · -- Eliminate `dU`: `u • heq1 - Delta q • heq2`.
    have hcomb := congrArg₂ (· - ·) (congrArg (u • ·) heq1) (congrArg ((Delta q) • ·) heq2)
    simp only [smul_add, smul_smul, smul_zero, zero_sub, smul_neg, neg_neg] at hcomb
    have hU0 : u * (Delta q * qBr q (j + 3)) - Delta q * (u * qBr q (j + 3)) = 0 := by ring
    have hLc : u * (-(Delta q) * qBr q (j - 1)) - Delta q * (-(u⁻¹) * qBr q (j - 1)) =
        -(Delta q * (qBr q (j - 1) * qBr q (j + 1))) := by
      rw [← hu_br]; ring
    have hclean : -(Delta q * (qBr q (j - 1) * qBr q (j + 1))) • dL = Delta q • (S.d' * S.e i) := by
      rw [← hLc, ← add_zero ((u * (-(Delta q) * qBr q (j - 1)) -
        Delta q * (-(u⁻¹) * qBr q (j - 1))) • dL), ← zero_smul K dU, ← hU0]
      simp only [sub_smul]
      rw [← hcomb]; abel
    have hdiv := congrArg ((-(Delta q)⁻¹) • ·) hclean
    have hcL : (-(Delta q)⁻¹) * -(Delta q * (qBr q (j - 1) * qBr q (j + 1))) =
        qBr q (j - 1) * qBr q (j + 1) := by field_simp [hD]
    have hcR : (-(Delta q)⁻¹) * Delta q = -1 := by field_simp [hD]
    rw [smul_smul, smul_smul, hcL, hcR, neg_one_smul] at hdiv
    exact hdiv

/-- Unified upper backtrack formula at EVERY vertex `i < S.dim`. -/
theorem U_eq {i : ℕ} (hi : i < S.dim) :
    let j := S.lo + 2 * i
    (qBr q (j + 1) * qBr q (j + 3)) • (S.U i - awRho q tj₁ tj₂ tj₃ tk j • S.e i) =
      -(S.d' * S.e i) := by
  by_cases hj : S.lo + 2 * i = 0
  · have hlo0 : S.lo = 0 := by omega
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [hlo0] using (S.zero_corner_elim hlo0).2
  · exact (S.pos_corner_elim hi (by omega)).1

/-- Boundary vanishing at the top vertex `S.dim - 1`: `d' * e_{m-1} = 0` unconditionally. -/
theorem d'_mul_last : S.d' * S.e (S.dim - 1) = 0 := by
  have hm : S.dim - 1 < S.dim := by have := S.dim_pos; omega
  have hU := S.U_eq hm
  dsimp only at hU
  have hU0 : S.U (S.dim - 1) = 0 := by simp [U]; omega
  have htop : S.lo + 2 * (S.dim - 1) = highA tj₁ tj₂ tj₃ tk := by
    have hle := (mem_totalSpins_iff_lowA_le_highA.mp S.hk).1
    have hev := highA_sub_lowA_even S.hk
    simp only [lo, dim, blockDim]; omega
  rw [hU0, htop, awRho_zero_of_highA, zero_smul, sub_zero, smul_zero] at hU
  exact neg_eq_zero.mp hU.symm

/-- Boundary vanishing at the bottom vertex `0` whenever `lowA > 0`: `d' * e_0 = 0`. -/
theorem d'_mul_zero_of_lo_pos (hlo : 0 < S.lo) : S.d' * S.e 0 = 0 := by
  have hL := (S.pos_corner_elim S.dim_pos (by omega)).2
  simp only [lt_self_iff_false, ↓reduceIte, L, zero_smul, sub_zero, smul_zero] at hL
  exact neg_eq_zero.mp hL.symm

/-- Rescaled backtrack scalar `s r = [lo + 2*r + 1]_q [lo + 2*r + 3]_q ρ(lo + 2*r)`. -/
def sVal (r : ℕ) : K :=
  qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3) *
    awRho q tj₁ tj₂ tj₃ tk (S.lo + 2 * r)

theorem sVal_eq (r : ℕ) :
    S.sVal r = awRhoNum q tj₁ tj₂ tj₃ tk ((S.lo + 2 * r : ℕ) + 2) /
      qBr q (S.lo + 2 * r + 2) ^ 2 := by
  have h1 : qBr q (S.lo + 2 * r + 1) ≠ 0 := qBr_ne_zero S.hq (by omega)
  have h2 : qBr q (S.lo + 2 * r + 2) ≠ 0 := qBr_ne_zero S.hq (by omega)
  have h3 : qBr q (S.lo + 2 * r + 3) ≠ 0 := qBr_ne_zero S.hq (by omega)
  simp only [sVal, awRho]
  field_simp [h1, h2, h3]

theorem sVal_ne_zero {r : ℕ} (hr : r + 1 < S.dim) : S.sVal r ≠ 0 := by
  have hle := (mem_totalSpins_iff_lowA_le_highA.mp S.hk).1
  have hev := highA_sub_lowA_even S.hk
  have hhi : S.lo + 2 * r + 2 ≤ highA tj₁ tj₂ tj₃ tk := by
    simp only [AWSectorData.dim, blockDim, AWSectorData.lo] at hr ⊢; omega
  have hlo_le : lowA tj₁ tj₂ tj₃ tk ≤ S.lo + 2 * r := by
    change lowA tj₁ tj₂ tj₃ tk ≤ lowA tj₁ tj₂ tj₃ tk + 2 * r; omega
  exact mul_ne_zero (mul_ne_zero (qBr_ne_zero S.hq (by omega)) (qBr_ne_zero S.hq (by omega)))
    (awRho_ne_zero S.hq hlo_le hhi)

/-- Concrete `AlgebraCore.PathData` for any `AW(3)` sector `S`, obtained by rescaling the
downward steps `q r` by `[lo + 2*r + 1]_q [lo + 2*r + 3]_q`. -/
noncomputable def pathData : PathData K R S.dim where
  e := S.e
  e_mul := fun i j => by
    by_cases hi : i < S.dim
    · by_cases hj : j < S.dim
      · exact S.e_mul_eq hi hj
      · have hne : i ≠ j := by omega
        simp [e, hj, hne]
    · simp only [e, hi, ↓reduceIte, zero_mul]
      split_ifs <;> rfl
  sum_e := S.sum_e
  p := fun r => S.e r * S.B * S.e (r + 1)
  q := fun r => (qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
    (S.e (r + 1) * S.B * S.e r)
  e_mul_p := fun r hr => by rw [← mul_assoc, ← mul_assoc, S.e_mul_self (by omega)]
  p_mul_e := fun r hr => by rw [mul_assoc, S.e_mul_self hr]
  e_mul_q := fun r hr => by rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, S.e_mul_self hr]
  q_mul_e := fun r hr => by rw [smul_mul_assoc, mul_assoc, S.e_mul_self (by omega)]
  d := S.d'
  d_comm := S.d'_comm
  s := S.sVal
  pq_eq := fun r hr => by
    have hU := S.U_eq (i := r) (by omega)
    dsimp only at hU
    simp only [U, hr, ↓reduceIte] at hU
    rw [mul_smul_comm]
    have h1 : (qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
        ((S.e r * S.B * S.e (r + 1)) * (S.e (r + 1) * S.B * S.e r)) =
        S.sVal r • S.e r - S.d' * S.e r := by
      rw [smul_sub, smul_smul] at hU
      change (qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
          ((S.e r * S.B * S.e (r + 1)) * (S.e (r + 1) * S.B * S.e r)) -
          S.sVal r • S.e r = -(S.d' * S.e r) at hU
      calc
        (qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
            ((S.e r * S.B * S.e (r + 1)) * (S.e (r + 1) * S.B * S.e r))
            = ((qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
                ((S.e r * S.B * S.e (r + 1)) * (S.e (r + 1) * S.B * S.e r)) -
                S.sVal r • S.e r) + S.sVal r • S.e r := by abel
        _ = -(S.d' * S.e r) + S.sVal r • S.e r := by rw [hU]
        _ = S.sVal r • S.e r - S.d' * S.e r := by abel
    rw [h1, sub_mul, smul_mul_assoc, one_mul]
  qp_eq := fun r hr => by
    have hL := (S.pos_corner_elim (i := r + 1) hr (by omega)).2
    have hpos : 0 < r + 1 := by omega
    simp only [L, hpos, ↓reduceIte, Nat.add_sub_cancel] at hL
    have he1 : S.lo + 2 * (r + 1) - 1 = S.lo + 2 * r + 1 := by omega
    have he3 : S.lo + 2 * (r + 1) + 1 = S.lo + 2 * r + 3 := by omega
    rw [he1, he3] at hL
    rw [smul_mul_assoc]
    have h1 : (qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
        ((S.e (r + 1) * S.B * S.e r) * (S.e r * S.B * S.e (r + 1))) =
        S.sVal r • S.e (r + 1) - S.d' * S.e (r + 1) := by
      rw [smul_sub, smul_smul] at hL
      change (qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
          ((S.e (r + 1) * S.B * S.e r) * (S.e r * S.B * S.e (r + 1))) -
          S.sVal r • S.e (r + 1) = -(S.d' * S.e (r + 1)) at hL
      calc
        (qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
            ((S.e (r + 1) * S.B * S.e r) * (S.e r * S.B * S.e (r + 1)))
            = ((qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
                ((S.e (r + 1) * S.B * S.e r) * (S.e r * S.B * S.e (r + 1))) -
                S.sVal r • S.e (r + 1)) + S.sVal r • S.e (r + 1) := by abel
        _ = -(S.d' * S.e (r + 1)) + S.sVal r • S.e (r + 1) := by rw [hL]
        _ = S.sVal r • S.e (r + 1) - S.d' * S.e (r + 1) := by abel
    rw [h1, sub_mul, smul_mul_assoc, one_mul]

/-- Downward monic annihilator polynomial `R_r(X) = X * ∏_{t=r}^{m-2} (X - s_t)`. -/
noncomputable def Rpoly (r : ℕ) : K[X] :=
  X * ∏ t ∈ Finset.Ico r (S.dim - 1), (X - C (S.sVal t))

/-- Upward monic annihilator polynomial `L_r(X) = X * ∏_{t=0}^{r-1} (X - s_t)`. -/
noncomputable def Lpoly (r : ℕ) : K[X] :=
  X * ∏ t ∈ Finset.range r, (X - C (S.sVal t))

theorem Rpoly_monic (r : ℕ) : (S.Rpoly r).Monic :=
  monic_X.mul (Polynomial.monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)

theorem Rpoly_natDegree {r : ℕ} (hr : r < S.dim) : (S.Rpoly r).natDegree = S.dim - r := by
  have hprod : (∏ t ∈ Finset.Ico r (S.dim - 1), (X - C (S.sVal t))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  rw [Rpoly, monic_X.natDegree_mul hprod, natDegree_X,
    Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico]
  omega

/-- Downward propagation: `R_r(d') * e_r = 0` for every `r < S.dim`. -/
theorem aeval_Rpoly_mul_e : ∀ (r : ℕ), r < S.dim → Polynomial.aeval S.d' (S.Rpoly r) * S.e r = 0 := by
  have hback : ∀ k : ℕ, k < S.dim →
      Polynomial.aeval S.d' (S.Rpoly (S.dim - 1 - k)) * S.e (S.dim - 1 - k) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Rpoly, Finset.Ico_self, Finset.prod_empty, mul_one, aeval_X]
      exact S.d'_mul_last
    | succ k ih =>
      intro hk
      set r := S.dim - 1 - (k + 1)
      have hr1 : r + 1 = S.dim - 1 - k := by omega
      have hr : r + 1 < S.dim := by omega
      have hrec : S.Rpoly r = (X - C (S.sVal r)) * S.Rpoly (r + 1) := by
        simp only [Rpoly]
        have hIco : Finset.Ico r (S.dim - 1) = insert r (Finset.Ico (r + 1) (S.dim - 1)) := by
          ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.prod_insert (by simp)]; ring
      have hih : Polynomial.aeval S.d' (S.Rpoly (r + 1)) * S.e (r + 1) = 0 := by
        rw [hr1]; exact ih (by omega)
      have hlin : Polynomial.aeval S.d' (X - C (S.sVal r)) = -(S.sVal r • (1 : R) - S.d') := by
        simp [Algebra.algebraMap_eq_smul_one]
      have hpq := S.pathData.pq_eq r hr
      dsimp only [pathData] at hpq
      calc
        Polynomial.aeval S.d' (S.Rpoly r) * S.e r
            = Polynomial.aeval S.d' (S.Rpoly (r + 1)) *
                (Polynomial.aeval S.d' (X - C (S.sVal r)) * S.e r) := by
              rw [hrec, mul_comm, map_mul, mul_assoc]
        _ = -(Polynomial.aeval S.d' (S.Rpoly (r + 1)) *
              ((S.sVal r • (1 : R) - S.d') * S.e r)) := by
              rw [hlin, neg_mul, mul_neg]
        _ = -(Polynomial.aeval S.d' (S.Rpoly (r + 1)) *
              ((S.e r * S.B * S.e (r + 1)) *
                ((qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
                  (S.e (r + 1) * S.B * S.e r)))) := by rw [← hpq]
        _ = -((S.e r * S.B) * (Polynomial.aeval S.d' (S.Rpoly (r + 1)) * S.e (r + 1)) *
              ((qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
                (S.e (r + 1) * S.B * S.e r))) := by
              have hcomm := aeval_comm_of_comm S.d'_comm (S.Rpoly (r + 1)) (S.e r * S.B)
              congr 1
              calc
                Polynomial.aeval S.d' (S.Rpoly (r + 1)) *
                    (S.e r * S.B * S.e (r + 1) *
                      ((qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
                        (S.e (r + 1) * S.B * S.e r)))
                    = (Polynomial.aeval S.d' (S.Rpoly (r + 1)) * (S.e r * S.B)) *
                        S.e (r + 1) *
                        ((qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
                          (S.e (r + 1) * S.B * S.e r)) := by simp only [mul_assoc]
                _ = (S.e r * S.B * Polynomial.aeval S.d' (S.Rpoly (r + 1))) *
                        S.e (r + 1) *
                        ((qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
                          (S.e (r + 1) * S.B * S.e r)) := by rw [hcomm]
                _ = S.e r * S.B * (Polynomial.aeval S.d' (S.Rpoly (r + 1)) * S.e (r + 1)) *
                        ((qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
                          (S.e (r + 1) * S.B * S.e r)) := by simp only [mul_assoc]
        _ = 0 := by rw [hih, mul_zero, zero_mul, neg_zero]
  intro r hr
  have hk : S.dim - 1 - r < S.dim := by omega
  have heq : S.dim - 1 - (S.dim - 1 - r) = r := by omega
  simpa [heq] using hback (S.dim - 1 - r) hk

/-- Upward propagation (when `lowA > 0`): `L_r(d') * e_r = 0` for every `r < S.dim`. -/
theorem aeval_Lpoly_mul_e (hlo : 0 < S.lo) :
    ∀ (r : ℕ), r < S.dim → Polynomial.aeval S.d' (S.Lpoly r) * S.e r = 0 := by
  intro r
  induction r with
  | zero =>
    intro _
    simp only [Lpoly, Finset.range_zero, Finset.prod_empty, mul_one, aeval_X]
    exact S.d'_mul_zero_of_lo_pos hlo
  | succ r ih =>
    intro hr
    have hrec : S.Lpoly (r + 1) = (X - C (S.sVal r)) * S.Lpoly r := by
      simp only [Lpoly, Finset.prod_range_succ]; ring
    have hih := ih (by omega)
    have hlin : Polynomial.aeval S.d' (X - C (S.sVal r)) = -(S.sVal r • (1 : R) - S.d') := by
      simp [Algebra.algebraMap_eq_smul_one]
    have hqp := S.pathData.qp_eq r hr
    dsimp only [pathData] at hqp
    calc
      Polynomial.aeval S.d' (S.Lpoly (r + 1)) * S.e (r + 1)
          = Polynomial.aeval S.d' (S.Lpoly r) *
              (Polynomial.aeval S.d' (X - C (S.sVal r)) * S.e (r + 1)) := by
            rw [hrec, mul_comm, map_mul, mul_assoc]
      _ = -(Polynomial.aeval S.d' (S.Lpoly r) * ((S.sVal r • (1 : R) - S.d') * S.e (r + 1))) := by
            rw [hlin, neg_mul, mul_neg]
      _ = -(Polynomial.aeval S.d' (S.Lpoly r) *
            (((qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
              (S.e (r + 1) * S.B * S.e r)) * (S.e r * S.B * S.e (r + 1)))) := by rw [← hqp]
      _ = -(((qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) • (S.e (r + 1) * S.B)) *
            (Polynomial.aeval S.d' (S.Lpoly r) * S.e r) * (S.e r * S.B * S.e (r + 1))) := by
            have hcomm := aeval_comm_of_comm S.d'_comm (S.Lpoly r) (S.e (r + 1) * S.B)
            congr 1
            calc
              Polynomial.aeval S.d' (S.Lpoly r) *
                  ((qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
                    (S.e (r + 1) * S.B * S.e r) * (S.e r * S.B * S.e (r + 1)))
                  = (qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
                      ((Polynomial.aeval S.d' (S.Lpoly r) * (S.e (r + 1) * S.B)) *
                        S.e r * (S.e r * S.B * S.e (r + 1))) := by
                    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
              _ = (qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
                      ((S.e (r + 1) * S.B * Polynomial.aeval S.d' (S.Lpoly r)) *
                        S.e r * (S.e r * S.B * S.e (r + 1))) := by rw [hcomm]
              _ = ((qBr q (S.lo + 2 * r + 1) * qBr q (S.lo + 2 * r + 3)) •
                    (S.e (r + 1) * S.B)) *
                    (Polynomial.aeval S.d' (S.Lpoly r) * S.e r) *
                    (S.e r * S.B * S.e (r + 1)) := by
                    simp only [smul_mul_assoc, mul_assoc]
      _ = 0 := by rw [hih, mul_zero, zero_mul, neg_zero]

/-- Global monic annihilator: `R_0(d') = 0`. -/
theorem aeval_Rpoly0 : Polynomial.aeval S.d' (S.Rpoly 0) = 0 := by
  calc
    Polynomial.aeval S.d' (S.Rpoly 0)
        = Polynomial.aeval S.d' (S.Rpoly 0) * 1 := (mul_one _).symm
    _ = Polynomial.aeval S.d' (S.Rpoly 0) * ∑ r : Fin S.dim, S.e r.val := by rw [S.sum_e]
    _ = ∑ r : Fin S.dim, Polynomial.aeval S.d' (S.Rpoly 0) * S.e r.val := Finset.mul_sum _ _ _
    _ = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have hdvd : S.Rpoly r.val ∣ S.Rpoly 0 := by
        simp only [Rpoly]
        refine mul_dvd_mul_left X (Finset.prod_dvd_prod_of_subset _ _ _ ?_)
        intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
      rcases hdvd with ⟨g, hg⟩
      rw [hg, mul_comm, map_mul, mul_assoc, S.aeval_Rpoly_mul_e r.val r.isLt, mul_zero]

/-- Unconditional finite-dimensionality of any `AW(3)` sector algebra `R`! -/
theorem finite (S : AWSectorData K R q tj₁ tj₂ tj₃ tk) : Module.Finite K R := by
  let δ : R := if S.lo = 0 then S.N0 else 0
  let Qδ : K[X] := if S.lo = 0 then C ((tq q ^ 2)⁻¹) * X else 0
  have hδR : δ * S.pathData.e 0 = δ := by
    simp only [δ, pathData]
    split_ifs
    · exact S.N0_mul_e0
    · simp
  have hδ2 : δ * δ = Polynomial.aeval S.pathData.d Qδ * S.pathData.e 0 := by
    simp only [δ, Qδ, pathData]
    split_ifs with h0
    · have hN2 := (S.zero_corner_elim h0).1
      have hdiv := congrArg ((tq q ^ 2)⁻¹ • ·) hN2
      simp only [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 (tq_ne_zero S.hq)), one_smul] at hdiv
      rw [hdiv, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, smul_mul_assoc]
    · simp
  have hsub := S.pathData.pathSpan_isSubalgebra S.dim_pos (S.Rpoly_monic 0)
    (by simpa using S.Rpoly_natDegree S.dim_pos) S.aeval_Rpoly0 δ hδR Qδ hδ2
  let Smod : Submodule K R :=
    Submodule.span K
      (Set.range (fun t : Fin S.dim × Fin S.dim × Fin S.dim =>
          S.pathData.d ^ t.1.val * S.pathData.monoPath t.2.1.val t.2.2.val) ∪
       Set.range (fun t : Fin S.dim × Fin S.dim × Fin S.dim =>
          S.pathData.d ^ t.1.val *
            (S.pathData.monoPath t.2.1.val 0 * δ * S.pathData.monoPath 0 t.2.2.val)))
  let Salg : Subalgebra K R :=
    { carrier := (Smod : Set R)
      mul_mem' := fun hx hy => hsub.2 _ hx _ hy
      one_mem' := hsub.1
      add_mem' := fun hx hy => Smod.add_mem hx hy
      zero_mem' := Smod.zero_mem
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]; exact Smod.smul_mem c hsub.1 }
  have hmono_mem : ∀ (i j : Fin S.dim), S.pathData.monoPath i.val j.val ∈ Smod := fun i j => by
    let t : Fin S.dim × Fin S.dim × Fin S.dim := (⟨0, S.dim_pos⟩, i, j)
    have h0 : S.pathData.d ^ t.1.val * S.pathData.monoPath t.2.1.val t.2.2.val ∈ Smod :=
      Submodule.subset_span (Or.inl ⟨t, rfl⟩)
    simpa [t, pow_zero, one_mul] using h0
  have he_mem : ∀ (i : Fin S.dim), S.e i.val ∈ Smod := fun i => by
    simpa [PathData.monoPath_self, pathData] using hmono_mem i i
  have hA_mem : S.A ∈ Salg := by
    change S.A ∈ Smod
    rw [S.A_eq_sum]
    exact Smod.sum_mem fun i _ => Smod.smul_mem _ (he_mem i)
  have hB_mem : S.B ∈ Salg := by
    change S.B ∈ Smod
    have hB_sum : S.B = ∑ i : Fin S.dim, S.e i.val * S.B := by
      rw [← Finset.sum_mul, S.sum_e, one_mul]
    rw [hB_sum]
    refine Smod.sum_mem fun i _ => ?_
    rw [S.e_mul_B i.isLt]
    refine Smod.add_mem (Smod.add_mem ?_ ?_) ?_
    · by_cases hj0 : S.lo + 2 * i.val = 0
      · have hlo0 : S.lo = 0 := by omega
        have hi0 : i.val = 0 := by omega
        have hB0 : S.e i.val * S.B * S.e i.val = awDiagB q tj₁ tj₂ tj₃ tk 0 • S.e i.val + δ := by
          simp only [δ, hlo0, ↓reduceIte, N0, hi0]; abel
        rw [hB0]
        refine Smod.add_mem (Smod.smul_mem _ (he_mem i)) ?_
        let t0 : Fin S.dim × Fin S.dim × Fin S.dim :=
          (⟨0, S.dim_pos⟩, ⟨0, S.dim_pos⟩, ⟨0, S.dim_pos⟩)
        have hδ_in : S.pathData.d ^ t0.1.val *
            (S.pathData.monoPath t0.2.1.val 0 * δ * S.pathData.monoPath 0 t0.2.2.val) ∈ Smod :=
          Submodule.subset_span (Or.inr ⟨t0, rfl⟩)
        have hδ_eq : S.pathData.d ^ t0.1.val *
            (S.pathData.monoPath t0.2.1.val 0 * δ * S.pathData.monoPath 0 t0.2.2.val) = δ := by
          simp only [t0, pow_zero, one_mul, PathData.monoPath_self]
          simp only [pathData, δ, hlo0, ↓reduceIte, S.e0_mul_N0, S.N0_mul_e0]
        rwa [hδ_eq] at hδ_in
      · rw [S.B_diag_pos i.isLt hj0]
        exact Smod.smul_mem _ (he_mem i)
    · split_ifs with hlt
      · have hup := S.pathData.monoPath_step_up i.val hlt
        change S.pathData.monoPath i.val (i.val + 1) = S.e i.val * S.B * S.e (i.val + 1) at hup
        rw [← hup]
        exact hmono_mem i ⟨i.val + 1, hlt⟩
      · exact Smod.zero_mem
    · split_ifs with hpos
      · have hdn := S.pathData.monoPath_step_down (i.val - 1) (by omega)
        change S.pathData.monoPath (i.val - 1 + 1) (i.val - 1) =
          (qBr q (S.lo + 2 * (i.val - 1) + 1) * qBr q (S.lo + 2 * (i.val - 1) + 3)) •
            (S.e (i.val - 1 + 1) * S.B * S.e (i.val - 1)) at hdn
        have hi1 : i.val - 1 + 1 = i.val := by omega
        rw [hi1] at hdn
        have hne : qBr q (S.lo + 2 * (i.val - 1) + 1) * qBr q (S.lo + 2 * (i.val - 1) + 3) ≠ 0 :=
          mul_ne_zero (qBr_ne_zero S.hq (by omega)) (qBr_ne_zero S.hq (by omega))
        have hBdn : S.e i.val * S.B * S.e (i.val - 1) =
            (qBr q (S.lo + 2 * (i.val - 1) + 1) * qBr q (S.lo + 2 * (i.val - 1) + 3))⁻¹ •
              S.pathData.monoPath i.val (i.val - 1) := by
          rw [hdn, smul_smul, inv_mul_cancel₀ hne, one_smul]
        rw [hBdn]
        exact Smod.smul_mem _ (hmono_mem i ⟨i.val - 1, by omega⟩)
      · exact Smod.zero_mem
  have htop : Salg = ⊤ := S.hgen Salg hA_mem hB_mem
  have hSmod_top : Smod = ⊤ := by
    rw [eq_top_iff]; intro x _; change x ∈ Salg; rw [htop]; trivial
  have hfin : (Set.range (fun t : Fin S.dim × Fin S.dim × Fin S.dim =>
        S.pathData.d ^ t.1.val * S.pathData.monoPath t.2.1.val t.2.2.val) ∪
      Set.range (fun t : Fin S.dim × Fin S.dim × Fin S.dim =>
        S.pathData.d ^ t.1.val *
          (S.pathData.monoPath t.2.1.val 0 * δ * S.pathData.monoPath 0 t.2.2.val))).Finite :=
    (Set.finite_range _).union (Set.finite_range _)
  exact Module.Finite.of_fg_top ⟨hfin.toFinset, by simpa [Smod] using hSmod_top⟩

/-! ## 4. Abstract Theorem 4: Exact Matrix Isomorphism when `d' = 0` -/

/-- Whenever `d' = 0`, `B` is annihilated by a split square-free polynomial `splitPoly sB (chi q)`,
and `φ : R →ₐ[K] Matrix (Fin S.dim) (Fin S.dim) K` is surjective, `φ` is bijective! -/
theorem bijective_of_d'_zero (hd' : S.d' = 0)
    (sB : Finset ℕ) (hsB : sB.Nonempty)
    (hspecB : Polynomial.aeval S.B (splitPoly sB (chi q)) = 0)
    (φ : R →ₐ[K] Matrix (Fin S.dim) (Fin S.dim) K) (hsurj : Function.Surjective φ) :
    Function.Bijective φ := by
  have : Module.Finite K R := S.finite
  let U : MatrixUnits R S.dim :=
    S.pathData.toMatrixUnits 0 (by simp [pathData, hd'])
      (fun r hr => S.sVal_ne_zero hr)
  have hUdiag : ∀ i : Fin S.dim, U.E i i = S.e i.val :=
    S.pathData.toMatrixUnits_diag 0 (by simp [pathData, hd']) (fun r hr => S.sVal_ne_zero hr)
  let i0 : Fin S.dim := ⟨0, S.dim_pos⟩
  let eC := U.cornerMatrixEquiv (K := K) S.dim_pos
  -- Show that `PeirceCorner (U.E i0 i0)` is spanned over `K` by `{1, δ_c}` where `δ_c^2 = 0`!
  let δ : R := if S.lo = 0 then S.N0 else 0
  have hδ2 : δ * δ = 0 := by
    simp only [δ]
    split_ifs with h0
    · have hN2 := (S.zero_corner_elim h0).1
      rw [hd', zero_mul] at hN2
      exact (smul_eq_zero.mp hN2).resolve_left (pow_ne_zero 2 (tq_ne_zero S.hq))
    · simp
  have hδL : U.E i0 i0 * δ = δ := by
    rw [hUdiag i0]; simp only [i0, δ]
    split_ifs
    · exact S.e0_mul_N0
    · simp
  have hδR : δ * U.E i0 i0 = δ := by
    rw [hUdiag i0]; simp only [i0, δ]
    split_ifs
    · exact S.N0_mul_e0
    · simp
  let δc : PeirceCorner (U.E i0 i0) (U.diag_idem i0) := ⟨δ, hδL, hδR⟩
  have hδc2 : δc * δc = 0 := by ext; exact hδ2
  -- Show that `span { U.E i j, U.E i i0 * δ * U.E i0 j }` is a subalgebra containing `A, B` (hence `⊤`).
  have hspan_all : ∀ x : R, x ∈ Submodule.span K
      (Set.range (fun p : Fin S.dim × Fin S.dim => U.E p.1 p.2) ∪
       Set.range (fun p : Fin S.dim × Fin S.dim => U.E p.1 i0 * δ * U.E i0 p.2)) := by
    let P0 : Submodule K R := Submodule.span K
      (Set.range (fun p : Fin S.dim × Fin S.dim => U.E p.1 p.2) ∪
       Set.range (fun p : Fin S.dim × Fin S.dim => U.E p.1 i0 * δ * U.E i0 p.2))
    have hE : ∀ i j : Fin S.dim, U.E i j ∈ P0 := fun i j =>
      Submodule.subset_span (Or.inl ⟨(i, j), rfl⟩)
    have hEδ : ∀ i j : Fin S.dim, U.E i i0 * δ * U.E i0 j ∈ P0 := fun i j =>
      Submodule.subset_span (Or.inr ⟨(i, j), rfl⟩)
    have h1 : (1 : R) ∈ P0 := by
      rw [← U.sum_diag]; exact P0.sum_mem fun i _ => hE i i
    have hmul : ∀ x ∈ P0, ∀ y ∈ P0, x * y ∈ P0 := by
      intro x hx y hy
      induction hx using Submodule.span_induction generalizing y with
      | zero => rw [zero_mul]; exact P0.zero_mem
      | add a b _ _ ha hb => rw [add_mul]; exact P0.add_mem (ha y hy) (hb y hy)
      | smul c a _ ha => rw [smul_mul_assoc]; exact P0.smul_mem c (ha y hy)
      | mem a ha =>
        induction hy using Submodule.span_induction with
        | zero => rw [mul_zero]; exact P0.zero_mem
        | add b₁ b₂ _ _ hb₁ hb₂ => rw [mul_add]; exact P0.add_mem hb₁ hb₂
        | smul c b _ hb => rw [mul_smul_comm]; exact P0.smul_mem c hb
        | mem b hb =>
          rcases ha with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩ <;>
          rcases hb with ⟨⟨u, v⟩, rfl⟩ | ⟨⟨u, v⟩, rfl⟩
          · rw [U.mul_eq]
            split_ifs
            · exact hE i v
            · exact P0.zero_mem
          · have hEq : U.E i j * (U.E u i0 * δ * U.E i0 v) =
                (if j = u then U.E i i0 else 0) * δ * U.E i0 v := by
              rw [← mul_assoc, ← mul_assoc, U.mul_eq]
            rw [hEq]
            split_ifs
            · exact hEδ i v
            · simp
          · have hEq : (U.E i i0 * δ * U.E i0 j) * U.E u v =
                U.E i i0 * δ * (if j = u then U.E i0 v else 0) := by
              rw [mul_assoc (U.E i i0 * δ), U.mul_eq]
            rw [hEq]
            split_ifs
            · exact hEδ i v
            · simp
          · have h0 : (U.E i i0 * δ * U.E i0 j) * (U.E u i0 * δ * U.E i0 v) = 0 := by
              calc
                (U.E i i0 * δ * U.E i0 j) * (U.E u i0 * δ * U.E i0 v)
                    = U.E i i0 * (δ * (U.E i0 j * U.E u i0) * δ) * U.E i0 v := by simp only [mul_assoc]
                _ = U.E i i0 * (δ * (if j = u then U.E i0 i0 else 0) * δ) * U.E i0 v := by rw [U.mul_eq]
                _ = 0 := by
                  split_ifs
                  · rw [hδR, hδ2, mul_zero, zero_mul]
                  · simp
            rw [h0]; exact P0.zero_mem
    let Palg : Subalgebra K R :=
      { carrier := (P0 : Set R)
        mul_mem' := fun hx hy => hmul _ hx _ hy
        one_mem' := h1
        add_mem' := fun hx hy => P0.add_mem hx hy
        zero_mem' := P0.zero_mem
        algebraMap_mem' := fun c => by rw [Algebra.algebraMap_eq_smul_one]; exact P0.smul_mem c h1 }
    have hA : S.A ∈ Palg := by
      change S.A ∈ P0; rw [S.A_eq_sum]
      exact P0.sum_mem fun i _ => P0.smul_mem _ (by rw [← hUdiag i]; exact hE i i)
    have hB : S.B ∈ Palg := by
      change S.B ∈ P0
      have hB_sum : S.B = ∑ i : Fin S.dim, S.e i.val * S.B := by
        rw [← Finset.sum_mul, S.sum_e, one_mul]
      rw [hB_sum]
      refine P0.sum_mem fun i _ => ?_
      rw [S.e_mul_B i.isLt]
      refine P0.add_mem (P0.add_mem ?_ ?_) ?_
      · by_cases hj0 : S.lo + 2 * i.val = 0
        · have hlo0 : S.lo = 0 := by omega
          have hi0 : i = i0 := Fin.ext (by dsimp [i0]; omega)
          subst hi0
          have hB0 : S.e i0.val * S.B * S.e i0.val =
              awDiagB q tj₁ tj₂ tj₃ tk 0 • U.E i0 i0 + (U.E i0 i0 * δ * U.E i0 i0) := by
            rw [hδL, hδR, hUdiag i0]; simp only [i0, δ, hlo0, ↓reduceIte, N0]; abel
          rw [hB0]; exact P0.add_mem (P0.smul_mem _ (hE i0 i0)) (hEδ i0 i0)
        · rw [S.B_diag_pos i.isLt hj0, ← hUdiag i]; exact P0.smul_mem _ (hE i i)
      · split_ifs with hlt
        · have hup := S.pathData.toMatrixUnits_step_up 0 (by simp [pathData, hd'])
            (fun r hr => S.sVal_ne_zero hr) i.val hlt
          change U.E ⟨i.val, Nat.lt_of_succ_lt hlt⟩ ⟨i.val + 1, hlt⟩ =
            S.e i.val * S.B * S.e (i.val + 1) at hup
          have hfin : (⟨i.val, Nat.lt_of_succ_lt hlt⟩ : Fin S.dim) = i := Fin.ext rfl
          rw [hfin] at hup
          rw [← hup]; exact hE i ⟨i.val + 1, hlt⟩
        · exact P0.zero_mem
      · split_ifs with hpos
        · have hdn := S.pathData.toMatrixUnits_step_down 0 (by simp [pathData, hd'])
            (fun r hr => S.sVal_ne_zero hr) (i.val - 1) (by omega)
          change U.E ⟨i.val - 1 + 1, by omega⟩ ⟨i.val - 1, by omega⟩ =
            (S.sVal (i.val - 1) - 0)⁻¹ •
              ((qBr q (S.lo + 2 * (i.val - 1) + 1) * qBr q (S.lo + 2 * (i.val - 1) + 3)) •
                (S.e (i.val - 1 + 1) * S.B * S.e (i.val - 1))) at hdn
          have hi1 : i.val - 1 + 1 = i.val := by omega
          have hfin : (⟨i.val - 1 + 1, by omega⟩ : Fin S.dim) = i := Fin.ext hi1
          rw [hfin] at hdn
          have hsc_ne : (S.sVal (i.val - 1) - 0)⁻¹ *
              (qBr q (S.lo + 2 * (i.val - 1) + 1) * qBr q (S.lo + 2 * (i.val - 1) + 3)) ≠ 0 :=
            mul_ne_zero (inv_ne_zero (by simpa using S.sVal_ne_zero (by omega)))
              (mul_ne_zero (qBr_ne_zero S.hq (by omega)) (qBr_ne_zero S.hq (by omega)))
          have hBdn : S.e i.val * S.B * S.e (i.val - 1) =
              ((S.sVal (i.val - 1) - 0)⁻¹ *
                (qBr q (S.lo + 2 * (i.val - 1) + 1) * qBr q (S.lo + 2 * (i.val - 1) + 3)))⁻¹ •
                U.E i ⟨i.val - 1, by omega⟩ := by
            have h1 : ((S.sVal (i.val - 1) - 0)⁻¹ *
                (qBr q (S.lo + 2 * (i.val - 1) + 1) * qBr q (S.lo + 2 * (i.val - 1) + 3)))⁻¹ *
                (S.sVal (i.val - 1) - 0)⁻¹ *
                (qBr q (S.lo + 2 * (i.val - 1) + 1) * qBr q (S.lo + 2 * (i.val - 1) + 3)) = 1 := by
              rw [mul_assoc, inv_mul_cancel₀ hsc_ne]
            rw [hdn, smul_smul, smul_smul, h1, one_smul, hi1]
          rw [hBdn]; exact P0.smul_mem _ (hE i ⟨i.val - 1, by omega⟩)
        · exact P0.zero_mem
    have htop : Palg = ⊤ := S.hgen Palg hA hB
    intro x; change x ∈ Palg; rw [htop]; trivial
  -- Compress to `PeirceCorner (U.E i0 i0)`: every corner element is `a • 1 + b • δc`!
  have hcorner_span : ∀ r : PeirceCorner (U.E i0 i0) (U.diag_idem i0),
      ∃ a b : K, r = a • (1 : PeirceCorner (U.E i0 i0) (U.diag_idem i0)) + b • δc := by
    intro r
    have hr := hspan_all r.val
    suffices h : ∀ y, y ∈ Submodule.span K
        (Set.range (fun p : Fin S.dim × Fin S.dim => U.E p.1 p.2) ∪
         Set.range (fun p : Fin S.dim × Fin S.dim => U.E p.1 i0 * δ * U.E i0 p.2)) →
        ∃ a b : K, U.E i0 i0 * y * U.E i0 i0 = a • U.E i0 i0 + b • δ by
      obtain ⟨a, b, hab⟩ := h r.val hr
      refine ⟨a, b, ?_⟩
      ext
      simpa [r.left_mul, r.right_mul, δc] using hab
    intro y hy
    induction hy using Submodule.span_induction with
    | zero => exact ⟨0, 0, by simp⟩
    | add x₁ x₂ _ _ h₁ h₂ =>
      obtain ⟨a₁, b₁, h₁⟩ := h₁; obtain ⟨a₂, b₂, h₂⟩ := h₂
      refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
      rw [mul_add, add_mul, h₁, h₂, add_smul, add_smul]; abel
    | smul c x _ hx =>
      obtain ⟨a, b, h⟩ := hx
      refine ⟨c * a, c * b, ?_⟩
      rw [mul_smul_comm, smul_mul_assoc, h, smul_add, smul_smul, smul_smul]
    | mem x hx =>
      rcases hx with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
      · by_cases hi : i0 = i
        · subst hi
          by_cases hj : j = i0
          · subst hj
            exact ⟨1, 0, by rw [U.mul_eq, ite_eq_left rfl, U.mul_eq, ite_eq_left rfl]; simp⟩
          · exact ⟨0, 0, by rw [U.mul_eq, ite_eq_left rfl, U.mul_eq, ite_eq_right hj]; simp⟩
        · exact ⟨0, 0, by rw [U.mul_eq, ite_eq_right hi, zero_mul]; simp⟩
      · by_cases hi : i0 = i
        · subst hi
          by_cases hj : j = i0
          · subst hj
            refine ⟨0, 1, ?_⟩
            calc
              U.E i0 i0 * (U.E i0 i0 * δ * U.E i0 i0) * U.E i0 i0
                  = (U.E i0 i0 * U.E i0 i0) * δ * (U.E i0 i0 * U.E i0 i0) := by simp only [mul_assoc]
              _ = δ := by rw [U.diag_idem i0, hδL, hδR]
              _ = (0 : K) • U.E i0 i0 + (1 : K) • δ := by simp
          · refine ⟨0, 0, ?_⟩
            calc
              U.E i0 i0 * (U.E i0 i0 * δ * U.E i0 j) * U.E i0 i0
                  = (U.E i0 i0 * U.E i0 i0) * δ * (U.E i0 j * U.E i0 i0) := by simp only [mul_assoc]
              _ = 0 := by rw [U.diag_idem i0, U.mul_eq, ite_eq_right hj, mul_zero]
              _ = (0 : K) • U.E i0 i0 + (0 : K) • δ := by simp
        · refine ⟨0, 0, ?_⟩
          calc
            U.E i0 i0 * (U.E i i0 * δ * U.E i0 j) * U.E i0 i0
                = (U.E i0 i0 * U.E i i0) * δ * U.E i0 j * U.E i0 i0 := by simp only [mul_assoc]
            _ = 0 := by rw [U.mul_eq, ite_eq_right hi, zero_mul, zero_mul, zero_mul]
            _ = (0 : K) • U.E i0 i0 + (0 : K) • δ := by simp
  -- Force `δc = 0` using `AlgebraCore.eq_zero_of_sq_zero_of_matrix_splitPoly` on `eC S.B`!
  have hδc_zero : δc = 0 := by
    have hMB : Polynomial.aeval (eC S.B) (splitPoly sB (chi q)) = 0 := by
      rw [Polynomial.aeval_algHom_apply, hspecB, map_zero]
    have htr : Matrix.trace (eC S.B) =
        algebraMap K (PeirceCorner (U.E i0 i0) (U.diag_idem i0))
          (∑ i : Fin S.dim, awDiagB q tj₁ tj₂ tj₃ tk (S.lo + 2 * i.val)) + δc := by
      ext
      simp only [PeirceCorner.val_add, PeirceCorner.val_algebraMap, Matrix.trace, Matrix.diag_apply,
        PeirceCorner.val_sum]
      have hterm : ∀ i : Fin S.dim, (eC S.B i i).val =
          awDiagB q tj₁ tj₂ tj₃ tk (S.lo + 2 * i.val) • U.E i0 i0 +
            if i = i0 then δ else 0 := by
        intro i
        change U.E i0 i * S.B * U.E i i0 = _
        have hstep : U.E i0 i * S.B * U.E i i0 =
            U.E i0 i * (S.e i.val * S.B * S.e i.val) * U.E i i0 := by
          rw [← hUdiag i]
          calc
            U.E i0 i * S.B * U.E i i0
                = (U.E i0 i * U.E i i) * S.B * (U.E i i * U.E i i0) := by
                  rw [U.mul_eq, ite_eq_left rfl, U.mul_eq, ite_eq_left rfl]
            _ = U.E i0 i * (U.E i i * S.B * U.E i i) * U.E i i0 := by simp only [mul_assoc]
        rw [hstep]
        by_cases hj0 : S.lo + 2 * i.val = 0
        · have hlo0 : S.lo = 0 := by omega
          have hi0 : i = i0 := Fin.ext (by dsimp [i0]; omega)
          subst hi0
          rw [ite_eq_left rfl]
          have hB0 : S.e i0.val * S.B * S.e i0.val =
              awDiagB q tj₁ tj₂ tj₃ tk (S.lo + 2 * i0.val) • U.E i0 i0 + δ := by
            rw [hUdiag i0]; simp only [i0, δ, hlo0, ↓reduceIte, N0, mul_zero, add_zero]; abel
          rw [hB0, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, U.diag_idem i0, U.diag_idem i0,
            hδL, hδR]
        · rw [S.B_diag_pos i.isLt hj0, mul_smul_comm, smul_mul_assoc, ← hUdiag i]
          have hUi : U.E i0 i * U.E i i * U.E i i0 = U.E i0 i0 := by
            rw [U.mul_eq, ite_eq_left rfl, U.mul_eq, ite_eq_left rfl]
          rw [hUi]
          by_cases hi0 : i = i0
          · subst hi0
            have hlo_ne : S.lo ≠ 0 := by simp only [i0] at hj0; omega
            simp [δ, hlo_ne]
          · simp [hi0]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_ite_eq' Finset.univ i0,
        ite_eq_left (Finset.mem_univ i0)]
    exact eq_zero_of_sq_zero_of_matrix_splitPoly δc hδc2 hcorner_span sB (chi q)
      (Set.injOn_of_injective (chi_injective S.hq)) hsB (eC S.B) hMB
      (∑ i : Fin S.dim, awDiagB q tj₁ tj₂ tj₃ tk (S.lo + 2 * i.val)) htr
  -- Therefore `δ = 0`, so `{ U.E i j }` spans `R`, giving `finrank K R ≤ S.dim ^ 2`!
  have hδ_zero : δ = 0 := congrArg PeirceCorner.val hδc_zero
  classical
  let G : Finset R := Finset.univ.image (fun p : Fin S.dim × Fin S.dim => U.E p.1 p.2)
  have hG_span : Submodule.span K (G : Set R) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx := hspan_all x
    rw [hδ_zero] at hx
    have hsub : (Set.range (fun p : Fin S.dim × Fin S.dim => U.E p.1 p.2) ∪
        Set.range (fun p : Fin S.dim × Fin S.dim => U.E p.1 i0 * 0 * U.E i0 p.2)) ⊆
        (Submodule.span K (G : Set R) : Set R) := by
      rintro y (⟨p, rfl⟩ | ⟨p, rfl⟩)
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩))
      · simp
    exact Submodule.span_le.mpr hsub hx
  have hfin_le := (finite_and_finrank_le_of_finset_span G hG_span).2
  have hcard : G.card ≤ S.dim * S.dim := by
    calc
      G.card ≤ (Finset.univ : Finset (Fin S.dim × Fin S.dim)).card := Finset.card_image_le
      _ = S.dim * S.dim := by simp
  have hle : Module.finrank K R ≤ Module.finrank K (Matrix (Fin S.dim) (Fin S.dim) K) := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin]
    exact le_trans hfin_le hcard
  exact bijective_of_surjective_of_finrank_le φ hsurj hle

end AWSectorData

/-! ## 5. Instantiation to `AWBlock` (Finiteness) and `AWBlockRepaired` (Theorem 4) -/

section ConcreteInstantiations

variable {K : Type*} [Field K]

/-- `AWSectorData` for the literal Definition 4.2 block `AWBlock`. -/
noncomputable def awBlockSectorData {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    AWSectorData K (AWBlock K q tj₁ tj₂ tj₃ tk) q tj₁ tj₂ tj₃ tk where
  hq := hq
  hk := hk
  A := awbA K q tj₁ tj₂ tj₃ tk
  B := awbB K q tj₁ tj₂ tj₃ tk
  D := awbD K q tj₁ tj₂ tj₃ tk
  h16 := awb_rel216 q tj₁ tj₂ tj₃ tk
  h17 := awb_rel217 q tj₁ tj₂ tj₃ tk
  h18 := awb_rel218 q tj₁ tj₂ tj₃ tk
  hspecA := awb_specA q tj₁ tj₂ tj₃ tk
  hgen := awb_subalgebra_eq_top q tj₁ tj₂ tj₃ tk

/-- Unconditional finite-dimensionality of Definition 4.2 block `AWBlock` at all non-roots of unity. -/
theorem finite_awBlock {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    Module.Finite K (AWBlock K q tj₁ tj₂ tj₃ tk) :=
  (awBlockSectorData hq tj₁ tj₂ tj₃ tk hk).finite

/-- `AWSectorData` for the Casimir-repaired block `AWBlockRepaired`. -/
noncomputable def awRepairedSectorData {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    AWSectorData K (AWBlockRepaired K q tj₁ tj₂ tj₃ tk) q tj₁ tj₂ tj₃ tk where
  hq := hq
  hk := hk
  A := awrA K q tj₁ tj₂ tj₃ tk
  B := awrB K q tj₁ tj₂ tj₃ tk
  D := awrD K q tj₁ tj₂ tj₃ tk
  h16 := awr_rel216 q tj₁ tj₂ tj₃ tk
  h17 := awr_rel217 q tj₁ tj₂ tj₃ tk
  h18 := awr_rel218 q tj₁ tj₂ tj₃ tk
  hspecA := awr_specA q tj₁ tj₂ tj₃ tk
  hgen := awr_subalgebra_eq_top q tj₁ tj₂ tj₃ tk

/-- **Theorem 4 (Exact Casimir Repair at ALL non-roots of unity):**
Adjoining the Askey-Wilson Casimir relation `(4.17)` to Definition 4.2 yields an exact
`K`-algebra isomorphism onto `Mat_{d_k}(K)` for every field `K`, every non-root of unity `q : Kˣ`,
and every admissible quadruple of spins `(tj₁, tj₂, tj₃, tk)`. -/
theorem awBlockRepaired_bijective {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    Function.Bijective (φ_aw_repaired hq tj₁ tj₂ tj₃ tk hk) := by
  let S := awRepairedSectorData hq tj₁ tj₂ tj₃ tk hk
  have hd' : S.d' = 0 := by
    simp only [AWSectorData.d', S, awRepairedSectorData, awr_rel417, sub_self]
  have hsB : (channelB tj₁ tj₂ tj₃ tk).Nonempty := by
    have hcard : 0 < (channelB tj₁ tj₂ tj₃ tk).card := by
      rw [card_channelB hk]; exact blockDim_pos tj₁ tj₂ tj₃ tk
    exact Finset.card_pos.mp hcard
  exact S.bijective_of_d'_zero hd' (channelB tj₁ tj₂ tj₃ tk) hsB
    (awr_specB q tj₁ tj₂ tj₃ tk) (φ_aw_repaired hq tj₁ tj₂ tj₃ tk hk)
    (φ_aw_repaired_surjective hq tj₁ tj₂ tj₃ tk hk)

/-- Explicit `AlgEquiv` witnessing Theorem 4 (exact repair of Definition 4.2 via `(4.17)`). -/
noncomputable def awBlockRepairedEquiv {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    AWBlockRepaired K q tj₁ tj₂ tj₃ tk ≃ₐ[K]
      Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) K :=
  AlgEquiv.ofBijective (φ_aw_repaired hq tj₁ tj₂ tj₃ tk hk)
    (awBlockRepaired_bijective hq tj₁ tj₂ tj₃ tk hk)

end ConcreteInstantiations

/-! ## 6. Quadratic Corner Trace Obstruction (for Theorem 1 at `lowA = 0`) -/

section QuadraticCornerObstruction

variable {K : Type*} [Field K]

/-- If `R₀` is a `K`-algebra spanned by `{1, δ}` with `δ * δ = α • 1` (`α ≠ 0`), and
`M : Matrix (Fin n) (Fin n) R₀` is tridiagonal with nonzero scalar superdiagonal entries,
annihilated by a split square-free polynomial `splitPoly s v`, and satisfies
`Matrix.trace M = algebraMap K R₀ c + δ`, while `(∑ b ∈ T, v b - c) ^ 2 ≠ α` for every
subset `T ⊆ s` of cardinality `n`, then `1 = 0` in `R₀` (so `R₀` is trivial). -/
theorem one_eq_zero_of_sq_eq_smul_of_matrix_splitPoly
    {R₀ : Type*} [Ring R₀] [Algebra K R₀] {n : ℕ} {ι : Type*} [DecidableEq ι]
    (δ : R₀) (α : K) (hδ2 : δ * δ = α • (1 : R₀))
    (hspan : ∀ r : R₀, ∃ a b : K, r = a • (1 : R₀) + b • δ)
    (s : Finset ι) (v : ι → K) (hvs : Set.InjOn v s) (hs : s.Nonempty)
    (M : Matrix (Fin n) (Fin n) R₀)
    (htridiag : ∀ i j : Fin n, i.val ≠ j.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val → M i j = 0)
    (hsup : ∀ (i : ℕ) (hi : i + 1 < n), ∃ u : K, u ≠ 0 ∧ M ⟨i, by omega⟩ ⟨i + 1, hi⟩ = u • 1)
    (hM : Polynomial.aeval M (splitPoly s v) = 0)
    (c : K) (htr : Matrix.trace M = algebraMap K R₀ c + δ)
    (hno : ∀ T : Finset ι, T ⊆ s → T.card = n → (∑ b ∈ T, v b - c) ^ 2 ≠ α) :
    (1 : R₀) = 0 := by
  by_contra h1ne
  -- Helper: given any `K`-algebra hom `ψ : R₀ →ₐ[K] K`, get a contradiction with `hno`.
  have hcontra_hom : ∀ (ψ : R₀ →ₐ[K] K), False := by
    intro ψ
    let mapM : Matrix (Fin n) (Fin n) R₀ →ₐ[K] Matrix (Fin n) (Fin n) K :=
      { toFun := fun A => A.map ψ
        map_one' := by ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
        map_mul' := fun A B => by ext i j; simp [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
        map_zero' := by ext i j; simp
        map_add' := fun A B => by ext i j; simp
        commutes' := fun k => by
          ext i j
          simp only [Algebra.algebraMap_eq_smul_one, Matrix.map_apply, Matrix.smul_apply,
            Matrix.one_apply, map_smul]
          split_ifs <;> simp }
    have hM' : Polynomial.aeval (mapM M) (splitPoly s v) = 0 := by
      rw [Polynomial.aeval_algHom_apply, hM, map_zero]
    have htrid' : ∀ i j : Fin n, i.val ≠ j.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val →
        mapM M i j = 0 := fun i j h0 h1 h2 => by
      change ψ (M i j) = 0; rw [htridiag i j h0 h1 h2, map_zero]
    have hsup' : ∀ (i : ℕ) (hi : i + 1 < n), mapM M ⟨i, by omega⟩ ⟨i + 1, hi⟩ ≠ 0 := by
      intro i hi
      obtain ⟨u, hu, heq⟩ := hsup i hi
      change ψ (M ⟨i, by omega⟩ ⟨i + 1, hi⟩) ≠ 0
      rw [heq, map_smul, map_one, smul_eq_mul, mul_one]; exact hu
    obtain ⟨T, hTs, hTcard, hTtr⟩ := tridiag_trace_mem_subset_sum s v hvs hs (mapM M)
      htrid' hsup' hM'
    have htr_map : Matrix.trace (mapM M) = c + ψ δ := by
      have h1 : Matrix.trace (mapM M) = ψ (Matrix.trace M) := by
        simp [Matrix.trace, Matrix.diag, mapM, map_sum]
      rw [h1, htr, map_add, AlgHom.commutes]; rfl
    have hψsq : (ψ δ) ^ 2 = α := by
      have h := congrArg ψ hδ2
      rw [map_mul, map_smul, map_one, smul_eq_mul, mul_one, ← pow_two] at h
      exact h
    have hdiff : ∑ b ∈ T, v b - c = ψ δ := by rw [← hTtr, htr_map]; ring
    exact hno T hTs hTcard (by rw [hdiff, hψsq])
  -- Case 1: `δ` is already a scalar multiple of `1`.
  by_cases hdep : ∃ γ : K, δ = γ • (1 : R₀)
  · obtain ⟨γ, hγ⟩ := hdep
    have hspan1 : ∀ r : R₀, ∃ a : K, r = a • (1 : R₀) := fun r => by
      obtain ⟨a, b, rfl⟩ := hspan r
      exact ⟨a + b * γ, by rw [hγ, smul_smul, add_smul]⟩
    have hinj1 : ∀ a : K, a • (1 : R₀) = 0 → a = 0 := fun a ha =>
      (smul_eq_zero.mp ha).resolve_right h1ne
    let eK : K ≃ₐ[K] R₀ :=
      AlgEquiv.ofBijective (Algebra.ofId K R₀)
        ⟨fun x y hxy => by
          have h : (x - y) • (1 : R₀) = 0 := by
            rw [sub_smul, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
            exact sub_eq_zero.mpr hxy
          exact sub_eq_zero.mp (hinj1 _ h),
        fun r => by
          obtain ⟨a, rfl⟩ := hspan1 r
          exact ⟨a, by simp [Algebra.algebraMap_eq_smul_one]⟩⟩
    exact hcontra_hom eK.symm.toAlgHom
  · -- `{1, δ}` is linearly independent over `K`.
    have hindep : ∀ a b : K, a • (1 : R₀) + b • δ = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      by_cases hb : b = 0
      · subst hb; rw [zero_smul, add_zero] at hab
        exact ⟨(smul_eq_zero.mp hab).resolve_right h1ne, rfl⟩
      · exfalso; apply hdep
        refine ⟨-(b⁻¹ * a), ?_⟩
        have h1 : b • δ = -(a • (1 : R₀)) := eq_neg_of_add_eq_zero_right hab
        have h2 := congrArg (b⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hb, one_smul, smul_neg, smul_smul, ← neg_smul] at h2
        exact h2
    -- Subcase 2a: `α` has a square root `γ` in `K`.
    by_cases hsq : ∃ γ : K, γ ^ 2 = α
    · obtain ⟨γ, hγ⟩ := hsq
      have hrep : ∀ r : R₀, ∃ p : K × K, r = p.1 • (1 : R₀) + p.2 • δ := fun r => by
        obtain ⟨a, b, h⟩ := hspan r; exact ⟨(a, b), h⟩
      choose coeff hcoeff using hrep
      have huniq : ∀ (r : R₀) (a b : K), r = a • (1 : R₀) + b • δ →
          (coeff r).1 = a ∧ (coeff r).2 = b := by
        intro r a b hab
        have hdiff : ((coeff r).1 - a) • (1 : R₀) + ((coeff r).2 - b) • δ = 0 := by
          rw [sub_smul, sub_smul]
          calc
            (coeff r).1 • (1 : R₀) - a • (1 : R₀) + ((coeff r).2 • δ - b • δ)
                = ((coeff r).1 • (1 : R₀) + (coeff r).2 • δ) - (a • (1 : R₀) + b • δ) := by abel
            _ = r - r := by rw [← hcoeff r, ← hab]
            _ = 0 := sub_self r
        obtain ⟨h1, h2⟩ := hindep _ _ hdiff
        exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
      let ψ : R₀ →ₐ[K] K :=
        { toFun := fun r => (coeff r).1 + (coeff r).2 * γ
          map_one' := by
            have h := huniq 1 1 0 (by simp)
            simp [h.1, h.2]
          map_zero' := by
            have h := huniq 0 0 0 (by simp)
            simp [h.1, h.2]
          map_add' := fun x y => by
            have h := huniq (x + y) ((coeff x).1 + (coeff y).1) ((coeff x).2 + (coeff y).2) (by
              conv_lhs => rw [hcoeff x, hcoeff y]
              rw [add_smul, add_smul]; abel)
            rw [h.1, h.2]; ring
          map_mul' := fun x y => by
            have hmul_ab : ∀ (a₁ b₁ a₂ b₂ : K),
                (a₁ • (1 : R₀) + b₁ • δ) * (a₂ • (1 : R₀) + b₂ • δ) =
                  (a₁ * a₂ + α * b₁ * b₂) • (1 : R₀) + (a₁ * b₂ + b₁ * a₂) • δ := by
              intro a₁ b₁ a₂ b₂
              rw [add_mul, mul_add, mul_add]
              simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hδ2, smul_smul, add_smul]
              have c1 : a₂ * a₁ = a₁ * a₂ := mul_comm _ _
              have c2 : b₂ * (b₁ * α) = α * b₁ * b₂ := by ring
              have c3 : b₂ * a₁ = a₁ * b₂ := mul_comm _ _
              have c4 : a₂ * b₁ = b₁ * a₂ := mul_comm _ _
              rw [c1, c2, c3, c4]; abel
            have h := huniq (x * y) ((coeff x).1 * (coeff y).1 + α * (coeff x).2 * (coeff y).2)
                ((coeff x).1 * (coeff y).2 + (coeff x).2 * (coeff y).1) (by
              conv_lhs => rw [hcoeff x, hcoeff y]
              exact hmul_ab _ _ _ _)
            rw [h.1, h.2, ← hγ]; ring
          commutes' := fun c => by
            have h := huniq (algebraMap K R₀ c) c 0 (by simp [Algebra.algebraMap_eq_smul_one])
            simp [h.1, h.2] }
      exact hcontra_hom ψ
    · -- Subcase 2b: `α` is not a square in `K`, so `R₀` itself is a field!
      push Not at hsq
      have hmul_ab : ∀ (a₁ b₁ a₂ b₂ : K),
          (a₁ • (1 : R₀) + b₁ • δ) * (a₂ • (1 : R₀) + b₂ • δ) =
            (a₁ * a₂ + α * b₁ * b₂) • (1 : R₀) + (a₁ * b₂ + b₁ * a₂) • δ := by
        intro a₁ b₁ a₂ b₂
        rw [add_mul, mul_add, mul_add]
        simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hδ2, smul_smul, add_smul]
        have c1 : a₂ * a₁ = a₁ * a₂ := mul_comm _ _
        have c2 : b₂ * (b₁ * α) = α * b₁ * b₂ := by ring
        have c3 : b₂ * a₁ = a₁ * b₂ := mul_comm _ _
        have c4 : a₂ * b₁ = b₁ * a₂ := mul_comm _ _
        rw [c1, c2, c3, c4]; abel
      have hcommR : ∀ x y : R₀, x * y = y * x := fun x y => by
        obtain ⟨a₁, b₁, rfl⟩ := hspan x; obtain ⟨a₂, b₂, rfl⟩ := hspan y
        rw [hmul_ab, hmul_ab]
        congr 2 <;> ring
      have hinvR : ∀ x : R₀, x ≠ 0 → ∃ y : R₀, x * y = 1 := by
        intro x hx
        obtain ⟨a, b, rfl⟩ := hspan x
        have hnorm : a ^ 2 - α * b ^ 2 ≠ 0 := by
          intro h0
          by_cases hb : b = 0
          · subst hb; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              mul_zero, sub_zero, sq_eq_zero_iff] at h0
            subst h0; exact hx (by simp)
          · apply hsq (a / b)
            rw [div_pow, div_eq_iff (pow_ne_zero 2 hb)]
            linear_combination h0
        refine ⟨(a ^ 2 - α * b ^ 2)⁻¹ • (a • (1 : R₀) + (-b) • δ), ?_⟩
        rw [mul_smul_comm, hmul_ab]
        have h1 : a * a + α * b * (-b) = a ^ 2 - α * b ^ 2 := by ring
        have h2 : a * (-b) + b * a = 0 := by ring
        rw [h1, h2, zero_smul, add_zero, smul_smul, inv_mul_cancel₀ hnorm, one_smul]
      let _ : CommRing R₀ := { (inferInstance : Ring R₀) with mul_comm := hcommR }
      let _ : Nontrivial R₀ := ⟨⟨1, 0, h1ne⟩⟩
      let _ : Field R₀ :=
        Field.ofIsUnitOrEqZero fun x => by
          by_cases hx : x = 0
          · exact Or.inr hx
          · left
            obtain ⟨y, hy⟩ := hinvR x hx
            exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩
      -- Apply `tridiag_trace_mem_subset_sum` directly over the field `R₀`!
      have hvsR : Set.InjOn (fun i => algebraMap K R₀ (v i)) s := by
        intro i hi j hj hij
        have heq : v i = v j := by
          have h0 : (v i - v j) • (1 : R₀) = 0 := by
            rw [sub_smul, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
            exact sub_eq_zero.mpr hij
          exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right h1ne)
        exact hvs hi hj heq
      have hM_R : Polynomial.aeval M (splitPoly s (fun i => algebraMap K R₀ (v i))) = 0 := by
        have hmap : splitPoly s (fun i => algebraMap K R₀ (v i)) =
            (splitPoly s v).map (algebraMap K R₀) := by
          simp only [splitPoly, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
        rw [hmap]
        have heval : Polynomial.aeval M ((splitPoly s v).map (algebraMap K R₀)) =
            Polynomial.aeval M (splitPoly s v) := by
          simp only [Polynomial.aeval_def, Polynomial.eval₂_map]
          congr 1
        rw [heval, hM]
      have hsupR : ∀ (i : ℕ) (hi : i + 1 < n), M ⟨i, by omega⟩ ⟨i + 1, hi⟩ ≠ 0 := by
        intro i hi
        obtain ⟨u, hu, heq⟩ := hsup i hi
        rw [heq]; exact smul_ne_zero hu h1ne
      obtain ⟨T, _, _, hTtr⟩ := tridiag_trace_mem_subset_sum (K := R₀) s
        (fun i => algebraMap K R₀ (v i)) hvsR hs M htridiag hsupR hM_R
      rw [htr, ← map_sum] at hTtr
      have hδ_sc : δ = (∑ b ∈ T, v b - c) • (1 : R₀) := by
        rw [sub_smul, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, ← hTtr]
        abel
      exact hdep ⟨∑ b ∈ T, v b - c, hδ_sc⟩

end QuadraticCornerObstruction

end CrampeVinetZaimi
