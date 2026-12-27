module

public import DrumondTerraCunha.Lemma2
public import DrumondTerraCunha.Channel
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

open scoped BigOperators Matrix ComplexOrder Topology
open Matrix

namespace DrumondTerraCunha

/-!
# Lemma 3: Rigidity Near the Identity

Proves the local rigidity theorem (`lemma_3_rigidity_near_id`):
for `dA, dB ≥ 2`, there exists an open neighborhood `U` of `id` in `SuperOp dA dB`
such that every CPTP channel `Φ` with `superOpMatrix Φ ∈ U` that maps no entangled
state into `int(Sep)` must be a local unitary channel `X ↦ (U_A ⊗ U_B) X (U_A ⊗ U_B)ᴴ`.

Proof structure:
1. Discrete shift-and-clock Weyl unitary twirling (`bip_shift_clock_average`).
2. Witness averaging + Lemma 2 forcing `Φ(M_2) ⊆ M_2` (`preserves_M2_of_nhds_id`).
3. Quaternion-Pauli `2 × 2` coordinate rectangles + Kraus purity + two-hop
   rectangle connectivity forcing global unitarity `Φ = unitaryConj V`
   (`unitary_of_preserves_M2`).
4. Product-vector preservation + `> 3/4` computational basis overlap (excluding SWAP)
   + zero `2 × 2` phase minors forcing `V = U_A ⊗ U_B` (`localUnitary_of_unitary_near_id`).
-/

/-! ### 1. Discrete Shift-and-Clock Unitary Twirling -/

/-- Shift unitary `S^a` on `ℂ^n` acting by `S^a |j⟩ = |j + a⟩`. -/
def shiftPow (n : ℕ) [NeZero n] (a : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i = j + a then 1 else 0

/-- Clock unitary `C^b` on `ℂ^n` acting by `C^b |j⟩ = exp(2πi b j / n) |j⟩`. -/
noncomputable def clockPow (n : ℕ) (b : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun j =>
    Complex.exp (((2 : ℕ) : ℂ) * Real.pi * Complex.I * ((b.val * j.val : ℕ) : ℂ) / (n : ℂ))

/-- Weyl shift-and-clock unitary `W_{a, b} = S^a C^b` on `ℂ^n`. -/
noncomputable def weylMat (n : ℕ) [NeZero n] (a b : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  shiftPow n a * clockPow n b

lemma shiftPow_mem_unitary (n : ℕ) [NeZero n] (a : Fin n) :
    shiftPow n a ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext j k
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    shiftPow, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (j + a)]
  · by_cases hjk : j = k
    · subst hjk; simp
    · have hne : j + a ≠ k + a := fun h => hjk (add_right_cancel h)
      simp [hjk, hne]
  · intro i _ hi
    simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma clockPow_mem_unitary (n : ℕ) (b : Fin n) :
    clockPow n b ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext j k
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    clockPow, Nat.cast_ofNat, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single j]
  · by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have harg : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * ↑(b.val * j.val) / ↑n) +
          2 * ↑Real.pi * Complex.I * ↑(b.val * j.val) / ↑n = 0 := by
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          map_natCast]
        ring
      rw [harg, Complex.exp_zero]
    · simp [hjk]
  · intro i _ hi
    simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma weylMat_mem_unitary (n : ℕ) [NeZero n] (a b : Fin n) :
    weylMat n a b ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  Submonoid.mul_mem _ (shiftPow_mem_unitary n a) (clockPow_mem_unitary n b)

/-- Single-party shift-and-clock averaging yields `(trace X / n) • 1`. -/
lemma weyl_average {n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin n) ℂ) :
    haveI : NeZero n := ⟨by omega⟩
    (((n * n : ℕ) : ℂ)⁻¹) •
      ∑ a : Fin n, ∑ b : Fin n, weylMat n a b * X * (weylMat n a b)ᴴ =
    (X.trace / (n : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have : NeZero n := ⟨by omega⟩
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Step 1: Clock average kills all off-diagonal entries of `X`
  have hClock : ∑ b : Fin n, clockPow n b * X * (clockPow n b)ᴴ =
      (n : ℂ) • Matrix.diagonal (fun r => X r r) := by
    ext r s
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      clockPow, Nat.cast_ofNat, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    have hTerm : ∀ b : Fin n,
        ∑ x : Fin n,
          (∑ y : Fin n, (if r = y then
            Complex.exp (2 * Real.pi * Complex.I * ((b.val * r.val : ℕ) : ℂ) / (n : ℂ))
            else 0) * X y x) *
            star (if s = x then
              Complex.exp (2 * Real.pi * Complex.I * ((b.val * s.val : ℕ) : ℂ) / (n : ℂ))
              else 0) =
        X r s *
          (Complex.exp (2 * Real.pi * Complex.I * (((r.val : ℤ) - (s.val : ℤ) : ℤ) : ℂ) /
            (n : ℂ))) ^ b.val := by
      intro b
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single r]
        · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj]
          have hMul :
              Complex.exp (2 * ↑Real.pi * Complex.I * ↑(b.val * r.val) / ↑n) * X r s *
                Complex.exp ((starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * ↑(b.val * s.val) / ↑n)) =
              X r s * Complex.exp (2 * ↑Real.pi * Complex.I * ↑(b.val * r.val) / ↑n +
                (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * ↑(b.val * s.val) / ↑n)) := by
            rw [Complex.exp_add]; ring
          rw [hMul, ← Complex.exp_natCast_mul]
          congr 2
          simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
            map_natCast, Nat.cast_mul, Int.cast_sub, Int.cast_natCast]
          ring
        · intro y _ hy; simp [hy.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hTerm, ← Finset.mul_sum]
    set ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((r.val : ℤ) - (s.val : ℤ) : ℤ) : ℂ) /
      (n : ℂ))
    by_cases hrs : r = s
    · subst hrs
      have hξ1 : ξ = 1 := by simp [ξ]
      simp [hξ1]
      ring
    · have hξn : ξ ^ n = 1 := by
        simp only [ξ, ← Complex.exp_natCast_mul]
        have harg : (n : ℂ) * (2 * ↑Real.pi * Complex.I * ↑((r.val : ℤ) - (s.val : ℤ)) / ↑n) =
            ↑((r.val : ℤ) - (s.val : ℤ)) * (2 * ↑Real.pi * Complex.I) := by
          field_simp [hn_ne]
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I _
      have hξne : ξ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨m, hm⟩
        have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hC : (((r.val : ℤ) - (s.val : ℤ) : ℤ) : ℂ) = ((m * (n : ℤ) : ℤ) : ℂ) := by
          have h1' : (2 * ↑Real.pi * Complex.I) * (((r.val : ℤ) - (s.val : ℤ) : ℤ) : ℂ) =
              (2 * ↑Real.pi * Complex.I) * ((m : ℂ) * (n : ℂ)) := by
            have hmul := congrArg (fun z => z * (n : ℂ)) hm
            have hL : 2 * ↑Real.pi * Complex.I * ↑((r.val : ℤ) - (s.val : ℤ)) / ↑n * ↑n =
                2 * ↑Real.pi * Complex.I * ↑((r.val : ℤ) - (s.val : ℤ)) :=
              div_mul_cancel₀ _ hn_ne
            rw [hL] at hmul
            linear_combination hmul
          have h2' := mul_left_cancel₀ h2piI h1'
          simpa [Int.cast_mul, Int.cast_natCast] using h2'
        have hZ : (r.val : ℤ) - (s.val : ℤ) = m * (n : ℤ) := Int.cast_injective hC
        have hneZ : (r.val : ℤ) - (s.val : ℤ) ≠ 0 := by
          intro h0
          exact hrs (Fin.ext (by omega))
        have hlt : (r.val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr r.isLt
        have hslt : (s.val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr s.isLt
        have hmn : m ≠ 0 := by
          intro hm0; rw [hm0, zero_mul] at hZ; exact hneZ hZ
        rcases lt_or_gt_of_ne hmn with hmlt | hmgt
        · have : m ≤ -1 := by omega
          nlinarith
        · have : 1 ≤ m := by omega
          nlinarith
      have hSum0 : ∑ b : Fin n, ξ ^ b.val = 0 := by
        have hRange : ∑ b : Fin n, ξ ^ b.val = ∑ k ∈ Finset.range n, ξ ^ k := Fin.sum_univ_eq_sum_range _ n
        rw [hRange]
        have hGeom := geom_sum_mul ξ n
        rw [hξn, sub_self] at hGeom
        exact (mul_eq_zero.mp hGeom).resolve_right (sub_ne_zero.mpr hξne)
      simp [hrs, hSum0]
  -- Step 2: Shift average symmetrizes the diagonal to `(trace X) • 1`
  have hFactor :
      ∑ a : Fin n, ∑ b : Fin n, weylMat n a b * X * (weylMat n a b)ᴴ =
      ∑ a : Fin n, shiftPow n a * (∑ b : Fin n, clockPow n b * X * (clockPow n b)ᴴ) *
        (shiftPow n a)ᴴ := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [weylMat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hFactor, hClock]
  ext p q
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, shiftPow, Matrix.of_apply,
    Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
  have hShiftDiag : ∀ a : Fin n,
      ∑ x : Fin n,
        (∑ y : Fin n, (if p = y + a then (1 : ℂ) else 0) * (if y = x then X y y else 0)) *
          star (if q = x + a then (1 : ℂ) else 0) =
      if p = q then X (p - a) (p - a) else 0 := by
    intro a
    rw [Finset.sum_eq_single (p - a)]
    · rw [Finset.sum_eq_single (p - a)]
      · simp only [sub_add_cancel, ↓reduceIte, one_mul]
        by_cases hpq : p = q
        · subst hpq; simp
        · simp [hpq, Ne.symm hpq]
      · intro y _ hy
        have hne : p ≠ y + a := fun h => hy (eq_sub_of_add_eq h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      have hzero : ∀ y : Fin n,
          (if p = y + a then (1 : ℂ) else 0) * (if y = x then X y y else 0) = 0 := by
        intro y
        by_cases hyx : y = x
        · subst hyx
          have hne : p ≠ y + a := fun h => hx (eq_sub_of_add_eq h.symm)
          simp [hne]
        · simp [hyx]
      simp [hzero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hShiftDiag, ← Finset.mul_sum]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, mul_one]
    have hTr : ∑ a : Fin n, X (p - a) (p - a) = X.trace := by
      rw [Matrix.trace]
      exact Equiv.sum_comp (Equiv.subLeft p) (fun r => X r r)
    rw [hTr, Nat.cast_mul]
    field_simp [hn_ne]
  · simp [hpq]

/-- Bipartite shift-and-clock local unitary index type. -/
abbrev BipWeylIdx (dA dB : ℕ) := (Fin dA × Fin dA) × (Fin dB × Fin dB)

/-- Bipartite shift-and-clock local unitary `W_A ⊗ W_B`. -/
noncomputable def bipWeylUnitary {dA dB : ℕ} (hA : 1 ≤ dA) (hB : 1 ≤ dB)
    (g : BipWeylIdx dA dB) : Matrix.unitaryGroup (Bip dA dB) ℂ :=
  have : NeZero dA := ⟨by omega⟩
  have : NeZero dB := ⟨by omega⟩
  ⟨matKron (weylMat dA g.1.1 g.1.2) (weylMat dB g.2.1 g.2.2),
    matKron_mem_unitary
      ⟨weylMat dA g.1.1 g.1.2, weylMat_mem_unitary dA g.1.1 g.1.2⟩
      ⟨weylMat dB g.2.1 g.2.2, weylMat_mem_unitary dB g.2.1 g.2.2⟩⟩

/-- Bipartite shift-and-clock averaging yields `(trace X / (dA * dB)) • 1`. -/
theorem bip_shift_clock_average {dA dB : ℕ} (hA : 1 ≤ dA) (hB : 1 ≤ dB) (X : Op dA dB) :
    ((((dA * dA) * (dB * dB) : ℕ) : ℂ)⁻¹) •
      ∑ g : BipWeylIdx dA dB,
        (bipWeylUnitary hA hB g).1 * X * (bipWeylUnitary hA hB g).1ᴴ =
    (X.trace / ((dA * dB : ℕ) : ℂ)) • (1 : Op dA dB) := by
  have : NeZero dA := ⟨by omega⟩
  have : NeZero dB := ⟨by omega⟩
  -- Prove on tensor-product basis elements `matKron E_A E_B` and extend by linearity
  have hKron : ∀ (EA : Matrix (Fin dA) (Fin dA) ℂ) (EB : Matrix (Fin dB) (Fin dB) ℂ),
      ((((dA * dA) * (dB * dB) : ℕ) : ℂ)⁻¹) •
        ∑ g : BipWeylIdx dA dB,
          (bipWeylUnitary hA hB g).1 * matKron EA EB * (bipWeylUnitary hA hB g).1ᴴ =
      ((matKron EA EB).trace / ((dA * dB : ℕ) : ℂ)) • (1 : Op dA dB) := by
    intro EA EB
    have hAvgA := weyl_average hA EA
    have hAvgB := weyl_average hB EB
    have hFact :
        ((((dA * dA) * (dB * dB) : ℕ) : ℂ)⁻¹) •
          ∑ g : BipWeylIdx dA dB,
            (bipWeylUnitary hA hB g).1 * matKron EA EB * (bipWeylUnitary hA hB g).1ᴴ =
        matKron
          ((((dA * dA : ℕ) : ℂ)⁻¹) •
            ∑ a : Fin dA, ∑ b : Fin dA, weylMat dA a b * EA * (weylMat dA a b)ᴴ)
          ((((dB * dB : ℕ) : ℂ)⁻¹) •
            ∑ c : Fin dB, ∑ d : Fin dB, weylMat dB c d * EB * (weylMat dB c d)ᴴ) := by
      ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      conv_rhs => simp only [matKron, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hTerm : ∀ (a b : Fin dA) (c d : Fin dB),
          ((bipWeylUnitary hA hB ((a, b), (c, d))).1 * matKron EA EB *
            (bipWeylUnitary hA hB ((a, b), (c, d))).1ᴴ) (p₁, p₂) (q₁, q₂) =
          (weylMat dA a b * EA * (weylMat dA a b)ᴴ) p₁ q₁ *
            (weylMat dB c d * EB * (weylMat dB c d)ᴴ) p₂ q₂ := by
        intro a b c d
        have hM : (bipWeylUnitary hA hB ((a, b), (c, d))).1 * matKron EA EB *
            (bipWeylUnitary hA hB ((a, b), (c, d))).1ᴴ =
            matKron (weylMat dA a b * EA * (weylMat dA a b)ᴴ)
              (weylMat dB c d * EB * (weylMat dB c d)ᴴ) := by
          change matKron (weylMat dA a b) (weylMat dB c d) * matKron EA EB *
            (matKron (weylMat dA a b) (weylMat dB c d))ᴴ = _
          rw [matKron_conjTranspose, matKron_mul, matKron_mul]
        rw [hM]; rfl
      simp_rw [hTerm]
      simp_rw [← Finset.mul_sum]
      simp_rw [← Finset.sum_mul]
      rw [Nat.cast_mul, mul_inv]
      ring
    rw [hFact, hAvgA, hAvgB, matKron_smul_left, matKron_smul_right, matKron_one, smul_smul,
      matKron_trace, Nat.cast_mul]
    congr 1
    ring
  -- Decompose `X = ∑ p q, X p q • matKron (single p.1 q.1 1) (single p.2 q.2 1)`
  have hSingle : ∀ p q : Bip dA dB,
      Matrix.single p q (1 : ℂ) =
        matKron (Matrix.single p.1 q.1 (1 : ℂ)) (Matrix.single p.2 q.2 (1 : ℂ)) := by
    intro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    ext ⟨r₁, r₂⟩ ⟨s₁, s₂⟩
    simp only [Matrix.single_apply, matKron, Matrix.of_apply, Prod.mk.injEq]
    by_cases h1 : p₁ = r₁ <;> by_cases h2 : p₂ = r₂ <;>
      by_cases h3 : q₁ = s₁ <;> by_cases h4 : q₂ = s₂ <;> simp [h1, h2, h3, h4]
  conv_lhs => rw [matrix_eq_sum_single X]
  conv_rhs => rw [matrix_eq_sum_single X]
  simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_comm, Finset.smul_sum, Matrix.trace_sum, Finset.sum_div, Finset.sum_smul]
  refine Finset.sum_congr rfl fun pq _ => ?_
  rw [← Finset.smul_sum, smul_comm, hSingle pq.1 pq.2, hKron, Matrix.trace_smul, smul_eq_mul,
    mul_div_assoc, smul_smul]

/-! ### 2. Lemma 3 Part 1: Preservation of `M_2` Near the Identity -/

/-- Every state in `M_2` is entangled (its expectation with the conjugated Bell witness is `-1`). -/
lemma isEntangled_of_isM2 {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    {ω : Op dA dB} (hω : IsM2 hA hB ω) : IsEntangled ω := by
  rcases hω with ⟨UA, UB, rfl⟩
  let K : Op dA dB := matKron UA.1 UB.1
  have hKK : K * Kᴴ = 1 := by
    simpa [K, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (matKron_mem_unitary UA UB)
  have hKstarK : Kᴴ * K = 1 := by
    simpa [K, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (matKron_mem_unitary UA UB)
  have hbell_unit : IsUnitVec (bell0 dA dB hA hB) := by
    unfold IsUnitVec vecNormSq
    let p00 : Bip dA dB := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let p11 : Bip dA dB := (⟨1, by omega⟩, ⟨1, by omega⟩)
    have hne : p00 ≠ p11 := by
      intro h; have := congr_arg (fun p : Bip dA dB => p.1.val) h; norm_num [p00, p11] at this
    rw [← Finset.sum_subset (Finset.subset_univ ({p00, p11} : Finset (Bip dA dB)))]
    · rw [Finset.sum_pair hne]
      simp [bell0, p00, p11, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · intro p _ hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      simp [bell0, p00, p11, hp.1, hp.2]
  have hDens : IsDensityOp (K * projVec (bell0 dA dB hA hB) * Kᴴ) := by
    refine ⟨(projVec_posSemidef _).mul_mul_conjTranspose_same K, ?_⟩
    rw [Matrix.trace_mul_cycle, hKstarK, Matrix.one_mul, projVec_trace, hbell_unit]
    simp
  refine ⟨hDens, ?_⟩
  intro hSep
  -- Conjugate back by `Kᴴ`: `projVec bell0` would be in `SepCone`
  have hBellSep : IsSeparableCone (projVec (bell0 dA dB hA hB)) := by
    have h1 := isSeparableCone_conj_local UA.1ᴴ UB.1ᴴ hSep
    rw [← matKron_conjTranspose] at h1
    change IsSeparableCone (Kᴴ * (K * projVec (bell0 dA dB hA hB) * Kᴴ) * Kᴴᴴ) at h1
    rw [Matrix.conjTranspose_conjTranspose] at h1
    have hEq : Kᴴ * (K * projVec (bell0 dA dB hA hB) * Kᴴ) * K = projVec (bell0 dA dB hA hB) := by
      calc Kᴴ * (K * projVec (bell0 dA dB hA hB) * Kᴴ) * K
          = (Kᴴ * K) * projVec (bell0 dA dB hA hB) * (Kᴴ * K) := by simp only [Matrix.mul_assoc]
        _ = projVec (bell0 dA dB hA hB) := by rw [hKstarK, Matrix.one_mul, Matrix.mul_one]
    rwa [hEq] at h1
  -- Pair with `witnessBell0`: block positivity gives `≥ 0`, exact formula gives `-1`
  have hNonneg : 0 ≤ (witnessBell0 dA dB hA hB * projVec (bell0 dA dB hA hB)).trace.re := by
    rcases hBellSep with ⟨k, x, y, hEq⟩
    rw [hEq, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun r _ => ?_
    rw [trace_mul_projVec]
    exact (witnessBell0_isBlockPositive hA hB).2 (x r) (y r)
  have hNeg1 : (witnessBell0 dA dB hA hB * projVec (bell0 dA dB hA hB)).trace.re = -1 := by
    rw [trace_mul_projVec]
    exact (witnessBell0_quad_eq_neg_one_iff hA hB hbell_unit).mpr rfl
  linarith

/-- Any local unitary conjugation preserves `M_2`. -/
lemma isM2_conj_local {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    (UA : Matrix.unitaryGroup (Fin dA) ℂ) (UB : Matrix.unitaryGroup (Fin dB) ℂ)
    {ω : Op dA dB} (hω : IsM2 hA hB ω) :
    IsM2 hA hB (matKron UA.1 UB.1 * ω * (matKron UA.1 UB.1)ᴴ) := by
  rcases hω with ⟨VA, VB, rfl⟩
  refine ⟨UA * VA, UB * VB, ?_⟩
  have hM : matKron (UA * VA).1 (UB * VB).1 = matKron UA.1 UB.1 * matKron VA.1 VB.1 :=
    (matKron_mul UA.1 VA.1 UB.1 VB.1).symm
  rw [hM, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Convex combination of two density operators is a density operator. -/
lemma isDensityOp_convex {dA dB : ℕ} {ρ σ : Op dA dB}
    (hρ : IsDensityOp ρ) (hσ : IsDensityOp σ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsDensityOp (((1 - q : ℝ) : ℂ) • ρ + (q : ℂ) • σ) := by
  refine ⟨?_, ?_⟩
  · rw [← real_smul_op, ← real_smul_op]
    exact (hρ.1.smul (by linarith)).add (hσ.1.smul hq0)
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ.2, hσ.2]
    simp only [smul_eq_mul, mul_one, Complex.ofReal_sub, Complex.ofReal_one]
    ring

/-- **Lemma 3 (Part 1):** If a CPTP channel `Φ` is invertible with `Φ⁻¹(maxMixed) ∈ int(Sep)`
and maps no entangled state into `int(Sep)`, then `Φ` maps `M_2` into `M_2`. -/
theorem preserves_M2_of_invertible {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    {Φ Φinv : Op dA dB →ₗ[ℂ] Op dA dB}
    (hΦ : IsCPTP Φ)
    (hRinv : Φ ∘ₗ Φinv = LinearMap.id)
    (hσInt : IsInteriorSeparable (Φinv (maxMixed dA dB)))
    (hNoInt : ∀ ρ : Op dA dB, IsEntangled ρ → ¬ IsInteriorSeparable (Φ ρ)) :
    ∀ ω : Op dA dB, IsM2 hA hB ω → IsM2 hA hB (Φ ω) := by
  let σ : Op dA dB := Φinv (maxMixed dA dB)
  have hΦσ : Φ σ = maxMixed dA dB := congrFun (congrArg DFunLike.coe hRinv) (maxMixed dA dB)
  have hσSep : IsSeparable σ := by
    rcases hσInt with ⟨hH, hTr, hMem⟩
    have hCone : IsSeparableCone σ := interior_subset (s := sepStatesSet dA dB) hMem
    exact ⟨⟨isSeparableCone_posSemidef hCone, hTr⟩, hCone⟩
  let D : ℝ := ((dA * dB : ℕ) : ℝ)
  have hD_ge4 : (4 : ℝ) ≤ D := by
    have : 4 ≤ dA * dB := by nlinarith
    change (4 : ℝ) ≤ ((dA * dB : ℕ) : ℝ)
    exact_mod_cast this
  have hD_pos : 0 < D := by linarith
  have hD2_pos : 0 < D + 2 := by linarith
  let q₀ : ℝ := 2 / (D + 2)
  have hq0_pos : 0 < q₀ := div_pos (by norm_num) hD2_pos
  have hq0_lt1 : q₀ < 1 := by
    rw [div_lt_one hD2_pos]; linarith
  have hq0_ratio : 1 - q₀ = D / (D + 2) := by
    dsimp only [q₀]; field_simp [ne_of_gt hD2_pos]; ring
  -- Helper: `Φ ((1 - q₀) • σ + q₀ • ω) = whiteNoiseMix (Φ ω)`
  have hΦ_at_q0 : ∀ ω : Op dA dB,
      Φ (((1 - q₀ : ℝ) : ℂ) • σ + (q₀ : ℂ) • ω) = whiteNoiseMix (Φ ω) := by
    intro ω
    rw [map_add, map_smul, map_smul, hΦσ]
    unfold whiteNoiseMix maxMixed
    rw [smul_smul, smul_add, smul_smul]
    congr 1
    · congr 1
      have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hD_pos)
      have hD2c : (D + 2 : ℂ) ≠ 0 := by
        have : ((D + 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hD2_pos)
        simpa using this
      rw [hq0_ratio]
      simp only [D, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast,
        Complex.ofReal_ofNat, Nat.cast_add, Nat.cast_ofNat]
      field_simp [hDc, hD2c]
    · congr 1
      simp only [q₀, D, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast,
        Complex.ofReal_ofNat, Nat.cast_add, Nat.cast_ofNat]
      ring
  -- Claim A: For every `ω ∈ M_2`, `X_ω := (1 - q₀) • σ + q₀ • ω` is separable!
  have hClaimA : ∀ ω : Op dA dB, IsM2 hA hB ω →
      IsSeparable (((1 - q₀ : ℝ) : ℂ) • σ + (q₀ : ℂ) • ω) := by
    intro ω hωM2
    have hωDens : IsDensityOp ω := (isEntangled_of_isM2 hA hB hωM2).1
    have hX_dens : IsDensityOp (((1 - q₀ : ℝ) : ℂ) • σ + (q₀ : ℂ) • ω) :=
      isDensityOp_convex hσSep.1 hωDens (le_of_lt hq0_pos) (le_of_lt hq0_lt1)
    by_contra hNotSep
    have hNotCone : ¬ IsSeparableCone (((1 - q₀ : ℝ) : ℂ) • σ + (q₀ : ℂ) • ω) :=
      fun hc => hNotSep ⟨hX_dens, hc⟩
    -- Define continuous path `γ : ℝ → TraceOneHerm dA dB`
    let γOp : ℝ → Op dA dB := fun q => ((1 - q : ℝ) : ℂ) • σ + (q : ℂ) • ω
    have hγH : ∀ q : ℝ, (γOp q).IsHermitian := fun q => by
      change (((1 - q : ℝ) : ℂ) • σ + (q : ℂ) • ω)ᴴ = ((1 - q : ℝ) : ℂ) • σ + (q : ℂ) • ω
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        hσSep.1.1.isHermitian.eq, hωDens.1.isHermitian.eq]
      simp
    have hγTr : ∀ q : ℝ, (γOp q).trace = 1 := fun q => by
      simp only [γOp, Matrix.trace_add, Matrix.trace_smul, hσSep.1.2, hωDens.2,
        smul_eq_mul, mul_one, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    let γ : ℝ → TraceOneHerm dA dB := fun q => ⟨⟨γOp q, hγH q⟩, hγTr q⟩
    have hγCont : Continuous γ := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      refine continuous_pi fun p₁ => continuous_pi fun p₂ => ?_
      change Continuous fun q : ℝ =>
        ((1 - q : ℝ) : ℂ) * σ p₁ p₂ + (q : ℂ) * ω p₁ p₂
      exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
        continuous_const).add ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
    have hOpenCompl : IsOpen ((sepStatesSet dA dB)ᶜ) := (sepStatesSet_isClosed dA dB).isOpen_compl
    have hq0Mem : γ q₀ ∈ (sepStatesSet dA dB)ᶜ := hNotCone
    have hNhds : γ ⁻¹' (sepStatesSet dA dB)ᶜ ∈ 𝓝 q₀ :=
      (hOpenCompl.preimage hγCont).mem_nhds hq0Mem
    rw [Metric.mem_nhds_iff] at hNhds
    rcases hNhds with ⟨δ, hδ, hBall⟩
    let q' : ℝ := q₀ - min (δ / 2) (q₀ / 2)
    have hq'_pos : 0 < q' := by
      have : min (δ / 2) (q₀ / 2) ≤ q₀ / 2 := min_le_right _ _
      linarith
    have hq'_lt : q' < q₀ := by
      have : 0 < min (δ / 2) (q₀ / 2) := lt_min (by linarith) (by linarith)
      linarith
    have hq'_dist : dist q' q₀ < δ := by
      rw [Real.dist_eq]
      have h1 : q' - q₀ = -min (δ / 2) (q₀ / 2) := by dsimp [q']; ring
      have h2 : 0 ≤ min (δ / 2) (q₀ / 2) := le_min (by linarith) (by linarith)
      have h3 : min (δ / 2) (q₀ / 2) ≤ δ / 2 := min_le_left _ _
      rw [h1, abs_neg, abs_of_nonneg h2]
      linarith
    have hq'_notCone : ¬ IsSeparableCone (γOp q') := hBall hq'_dist
    have hq'_ent : IsEntangled (γOp q') :=
      ⟨isDensityOp_convex hσSep.1 hωDens (le_of_lt hq'_pos) (by linarith), hq'_notCone⟩
    -- Compute `Φ (γOp q') = (1 - q'/q₀) • maxMixed + (q'/q₀) • whiteNoiseMix (Φ ω) ∈ int(Sep)`!
    let α : ℝ := q' / q₀
    have hα0 : 0 < α := div_pos hq'_pos hq0_pos
    have hα1 : α < 1 := (div_lt_one hq0_pos).mpr hq'_lt
    have hBlendEq :
        Φ (γOp q') = ((1 - α : ℝ) : ℂ) • maxMixed dA dB + (α : ℂ) • whiteNoiseMix (Φ ω) := by
      have hXeq : γOp q' = ((1 - α : ℝ) : ℂ) • σ + (α : ℂ) • γOp q₀ := by
        dsimp only [γOp, α]
        rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
        have hq0c : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq0_pos)
        congr 1
        · congr 1
          simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
          field_simp [hq0c]; ring
        · congr 1
          simp only [Complex.ofReal_div]
          field_simp [hq0c]
      rw [hXeq, map_add, map_smul, map_smul, hΦσ, hΦ_at_q0 ω]
    have hΦ_int : IsInteriorSeparable (Φ (γOp q')) := by
      rw [hBlendEq]
      have hComm : ((1 - α : ℝ) : ℂ) • maxMixed dA dB + (α : ℂ) • whiteNoiseMix (Φ ω) =
          (α : ℂ) • whiteNoiseMix (Φ ω) + ((1 - α : ℝ) : ℂ) • maxMixed dA dB := add_comm _ _
      rw [hComm]
      exact blend_interior_sepStates
        (whiteNoiseMix_isSeparable hA hB (hΦ.preserves_densityOp hωDens))
        (maxMixed_isInteriorSeparable (by omega) (by omega))
        (le_of_lt hα0) hα1
    exact hNoInt (γOp q') hq'_ent hΦ_int
  -- Claim B: For every `ω ∈ M_2`, `X_ω := (1 - q₀) • σ + q₀ • ω` is NOT interior separable!
  have hClaimB : ∀ ω : Op dA dB, IsM2 hA hB ω →
      ¬ IsInteriorSeparable (((1 - q₀ : ℝ) : ℂ) • σ + (q₀ : ℂ) • ω) := by
    intro ω hωM2
    rcases hωM2 with ⟨UA, UB, rfl⟩
    let K : Op dA dB := matKron UA.1 UB.1
    have hKK : K * Kᴴ = 1 := by
      simpa [K, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp (matKron_mem_unitary UA UB)
    have hKstarK : Kᴴ * K = 1 := by
      simpa [K, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (matKron_mem_unitary UA UB)
    let ω₀ : Op dA dB := K * projVec (bell0 dA dB hA hB) * Kᴴ
    let W : Op dA dB := K * witnessBell0 dA dB hA hB * Kᴴ
    have hW_bp : IsBlockPositive W := by
      refine ⟨?_, fun x y => ?_⟩
      · change (K * witnessBell0 dA dB hA hB * Kᴴ)ᴴ = K * witnessBell0 dA dB hA hB * Kᴴ
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (witnessBell0_isBlockPositive hA hB).1.eq, Matrix.mul_assoc]
      · have hq : star (vecKron x y) ⬝ᵥ (W *ᵥ vecKron x y) =
            star (vecKron (UA.1ᴴ *ᵥ x) (UB.1ᴴ *ᵥ y)) ⬝ᵥ
              (witnessBell0 dA dB hA hB *ᵥ vecKron (UA.1ᴴ *ᵥ x) (UB.1ᴴ *ᵥ y)) := by
          rw [← matKron_mulVec_vecKron, ← matKron_conjTranspose]
          change star (vecKron x y) ⬝ᵥ ((K * witnessBell0 dA dB hA hB * Kᴴ) *ᵥ vecKron x y) =
            star (Kᴴ *ᵥ vecKron x y) ⬝ᵥ (witnessBell0 dA dB hA hB *ᵥ (Kᴴ *ᵥ vecKron x y))
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hq]; exact (witnessBell0_isBlockPositive hA hB).2 _ _
    have hW_sep_nn : ∀ M : Op dA dB, IsSeparableCone M → 0 ≤ (W * M).trace.re := by
      rintro M ⟨k, x, y, rfl⟩
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_nonneg fun r _ => ?_
      rw [trace_mul_projVec]; exact hW_bp.2 (x r) (y r)
    have hW_tr : (W * (1 : Op dA dB)).trace.re = 2 := by
      rw [Matrix.mul_one]
      change (K * witnessBell0 dA dB hA hB * Kᴴ).trace.re = 2
      rw [Matrix.trace_mul_cycle, hKstarK, Matrix.one_mul, witnessBell0_trace hA hB]
      norm_num
    have hW_ω0 : (W * ω₀).trace.re = -1 := by
      have hbell_unit : IsUnitVec (bell0 dA dB hA hB) := by
        unfold IsUnitVec vecNormSq
        let p00 : Bip dA dB := (⟨0, by omega⟩, ⟨0, by omega⟩)
        let p11 : Bip dA dB := (⟨1, by omega⟩, ⟨1, by omega⟩)
        have hne : p00 ≠ p11 := by
          intro h; have := congr_arg (fun p : Bip dA dB => p.1.val) h; norm_num [p00, p11] at this
        rw [← Finset.sum_subset (Finset.subset_univ ({p00, p11} : Finset (Bip dA dB)))]
        · rw [Finset.sum_pair hne]
          simp [bell0, p00, p11, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        · intro p _ hp
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          simp [bell0, p00, p11, hp.1, hp.2]
      have htr : (W * ω₀).trace = (witnessBell0 dA dB hA hB * projVec (bell0 dA dB hA hB)).trace := by
        change (K * witnessBell0 dA dB hA hB * Kᴴ * (K * projVec (bell0 dA dB hA hB) * Kᴴ)).trace = _
        have hstep : K * witnessBell0 dA dB hA hB * Kᴴ * (K * projVec (bell0 dA dB hA hB) * Kᴴ) =
            K * (witnessBell0 dA dB hA hB * projVec (bell0 dA dB hA hB)) * Kᴴ := by
          calc K * witnessBell0 dA dB hA hB * Kᴴ * (K * projVec (bell0 dA dB hA hB) * Kᴴ)
              = K * witnessBell0 dA dB hA hB * (Kᴴ * K) * projVec (bell0 dA dB hA hB) * Kᴴ := by
                  simp only [Matrix.mul_assoc]
            _ = _ := by rw [hKstarK, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [hstep, Matrix.trace_mul_cycle, hKstarK, Matrix.one_mul]
      rw [htr, trace_mul_projVec]
      exact (witnessBell0_quad_eq_neg_one_iff hA hB hbell_unit).mpr rfl
    -- For every shift-and-clock pair `g`, `2 / D ≤ Re tr(W * U_g σ U_gᴴ)`!
    have : NeZero dA := ⟨by omega⟩
    have : NeZero dB := ⟨by omega⟩
    have hLower : ∀ g : BipWeylIdx dA dB,
        2 / D ≤ (W * ((bipWeylUnitary (by omega) (by omega) g).1 * σ *
          (bipWeylUnitary (by omega) (by omega) g).1ᴴ)).trace.re := by
      intro g
      let UgA : Matrix.unitaryGroup (Fin dA) ℂ :=
        ⟨weylMat dA g.1.1 g.1.2, weylMat_mem_unitary dA g.1.1 g.1.2⟩
      let UgB : Matrix.unitaryGroup (Fin dB) ℂ :=
        ⟨weylMat dB g.2.1 g.2.2, weylMat_mem_unitary dB g.2.1 g.2.2⟩
      have hM2_back : IsM2 hA hB (matKron (UgA⁻¹).1 (UgB⁻¹).1 * ω₀ *
          (matKron (UgA⁻¹).1 (UgB⁻¹).1)ᴴ) :=
        isM2_conj_local hA hB UgA⁻¹ UgB⁻¹ ⟨UA, UB, rfl⟩
      have hSep_back := (hClaimA _ hM2_back).2
      have hSep_fwd := isSeparableCone_conj_local UgA.1 UgB.1 hSep_back
      have hUg : matKron UgA.1 UgB.1 = (bipWeylUnitary (by omega) (by omega) g).1 := rfl
      have hUg_inv : matKron (UgA⁻¹).1 (UgB⁻¹).1 =
          (bipWeylUnitary (by omega) (by omega) g).1ᴴ := by
        change matKron (weylMat dA g.1.1 g.1.2)ᴴ (weylMat dB g.2.1 g.2.2)ᴴ =
          (matKron (weylMat dA g.1.1 g.1.2) (weylMat dB g.2.1 g.2.2))ᴴ
        exact (matKron_conjTranspose _ _).symm
      have hUgU : (bipWeylUnitary (by omega) (by omega) g).1 *
          (bipWeylUnitary (by omega) (by omega) g).1ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp (bipWeylUnitary (by omega) (by omega) g).2
      have hSimpl : matKron UgA.1 UgB.1 *
          (((1 - q₀ : ℝ) : ℂ) • σ +
            (q₀ : ℂ) • (matKron (UgA⁻¹).1 (UgB⁻¹).1 * ω₀ * (matKron (UgA⁻¹).1 (UgB⁻¹).1)ᴴ)) *
          (matKron UgA.1 UgB.1)ᴴ =
          ((1 - q₀ : ℝ) : ℂ) • ((bipWeylUnitary (by omega) (by omega) g).1 * σ *
            (bipWeylUnitary (by omega) (by omega) g).1ᴴ) + (q₀ : ℂ) • ω₀ := by
        rw [hUg, hUg_inv, Matrix.conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        congr 1
        calc (bipWeylUnitary (by omega) (by omega) g).1 *
              ((bipWeylUnitary (by omega) (by omega) g).1ᴴ * ω₀ *
                (bipWeylUnitary (by omega) (by omega) g).1) *
              (bipWeylUnitary (by omega) (by omega) g).1ᴴ
            = ((bipWeylUnitary (by omega) (by omega) g).1 *
                (bipWeylUnitary (by omega) (by omega) g).1ᴴ) * ω₀ *
              ((bipWeylUnitary (by omega) (by omega) g).1 *
                (bipWeylUnitary (by omega) (by omega) g).1ᴴ) := by simp only [Matrix.mul_assoc]
          _ = ω₀ := by rw [hUgU, Matrix.one_mul, Matrix.mul_one]
      rw [hSimpl] at hSep_fwd
      have hnn := hW_sep_nn _ hSep_fwd
      rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re,
        Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_mul, sub_zero, sub_zero, hW_ω0] at hnn
      have h1mq0_pos : 0 < 1 - q₀ := by linarith
      have hRatio : q₀ / (1 - q₀) = 2 / D := by
        rw [hq0_ratio]
        dsimp only [q₀]
        field_simp [ne_of_gt hD_pos, ne_of_gt hD2_pos]
      rw [← hRatio, div_le_iff₀ h1mq0_pos]
      linarith
    -- Average over all `g` equals `2 / D` by `bip_shift_clock_average`!
    have hAvgEq :
        ∑ g : BipWeylIdx dA dB,
          ((W * ((bipWeylUnitary (by omega) (by omega) g).1 * σ *
            (bipWeylUnitary (by omega) (by omega) g).1ᴴ)).trace.re - 2 / D) = 0 := by
      have hCard : (Fintype.card (BipWeylIdx dA dB) : ℝ) = ((dA * dA) * (dB * dB) : ℕ) := by
        simp [BipWeylIdx]
      have hSumW :
          ∑ g : BipWeylIdx dA dB,
            (W * ((bipWeylUnitary (by omega) (by omega) g).1 * σ *
              (bipWeylUnitary (by omega) (by omega) g).1ᴴ)).trace.re =
          (((dA * dA) * (dB * dB) : ℕ) : ℝ) * (2 / D) := by
        have hBip := bip_shift_clock_average (by omega : 1 ≤ dA) (by omega : 1 ≤ dB) σ
        rw [hσSep.1.2] at hBip
        have hN_pos : (0 : ℝ) < ((dA * dA) * (dB * dB) : ℕ) := by
          exact_mod_cast (by positivity : 0 < (dA * dA) * (dB * dB))
        have hNc : (((dA * dA) * (dB * dB) : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by positivity)
        have hSumMat :
            ∑ g : BipWeylIdx dA dB,
              (bipWeylUnitary (by omega) (by omega) g).1 * σ *
                (bipWeylUnitary (by omega) (by omega) g).1ᴴ =
            ((((dA * dA) * (dB * dB) : ℕ) : ℂ) * (1 / ((dA * dB : ℕ) : ℂ))) • (1 : Op dA dB) := by
          have h1 := congrArg (fun M : Op dA dB => ((((dA * dA) * (dB * dB) : ℕ) : ℂ)) • M) hBip
          rw [smul_smul, mul_inv_cancel₀ hNc, one_smul, smul_smul] at h1
          exact h1
        have hTr := congrArg (fun M : Op dA dB => (W * M).trace.re) hSumMat
        rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum] at hTr
        rw [hTr, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        have hRealFac : ((((dA * dA) * (dB * dB) : ℕ) : ℂ) * (1 / ((dA * dB : ℕ) : ℂ))) =
            (((((dA * dA) * (dB * dB) : ℕ) : ℝ) * (1 / D) : ℝ) : ℂ) := by
          simp [D]
        rw [hRealFac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          hW_tr]
        ring
      rw [Finset.sum_sub_distrib, hSumW, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard]
      ring
    -- Evaluate at `g₀ = ((0, 0), (0, 0))` where `bipWeylUnitary g₀ = 1`!
    let g₀ : BipWeylIdx dA dB := ((0, 0), (0, 0))
    have hAt0 : (W * ((bipWeylUnitary (by omega) (by omega) g₀).1 * σ *
        (bipWeylUnitary (by omega) (by omega) g₀).1ᴴ)).trace.re = 2 / D := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun g _ =>
        sub_nonneg.mpr (hLower g)).mp hAvgEq g₀ (Finset.mem_univ g₀)
      linarith
    have hWeyl0 : (bipWeylUnitary (by omega) (by omega) g₀).1 = 1 := by
      have h1 : ∀ (n : ℕ) [NeZero n], weylMat n 0 0 = 1 := fun n _ => by
        ext i j
        simp only [weylMat, shiftPow, clockPow, Matrix.mul_apply, Matrix.of_apply,
          Matrix.diagonal_apply, Matrix.one_apply, add_zero, Fin.val_zero, zero_mul,
          Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero]
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j <;> simp [hij]
        · intro k _ hk; simp [hk.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      change matKron (weylMat dA 0 0) (weylMat dB 0 0) = 1
      rw [h1 dA, h1 dB, matKron_one]
    rw [hWeyl0, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at hAt0
    -- Therefore `(W * ((1 - q₀) • σ + q₀ • ω₀)).trace.re = 0`, contradicting interiority!
    have hW_X0 : (W * (((1 - q₀ : ℝ) : ℂ) • σ + (q₀ : ℂ) • ω₀)).trace.re = 0 := by
      rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re,
        Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_mul, sub_zero, sub_zero,
        hAt0, hW_ω0, hq0_ratio]
      dsimp only [q₀]
      field_simp [ne_of_gt hD_pos, ne_of_gt hD2_pos]
      ring
    intro hInt
    rcases hInt with ⟨hH, hTr, hMem⟩
    rw [mem_interior_sepStates_iff_mem_interior_sepCone] at hMem
    rw [mem_interior] at hMem
    rcases hMem with ⟨O, hOsub, hOopen, hXO⟩
    let X : HermOp dA dB := ⟨((1 - q₀ : ℝ) : ℂ) • σ + (q₀ : ℂ) • ω₀, hH⟩
    have hcont : Continuous (fun t : ℝ => X - t • (⟨1, Matrix.isHermitian_one⟩ : HermOp dA dB)) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hnhds : (fun t : ℝ => X - t • (⟨1, Matrix.isHermitian_one⟩ : HermOp dA dB)) ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
      (hOopen.preimage hcont).mem_nhds (by simpa [X] using hXO)
    rw [Metric.mem_nhds_iff] at hnhds
    rcases hnhds with ⟨ε, hε, hball⟩
    have hPert : IsSeparableCone (X - (ε / 2 : ℝ) • (⟨1, Matrix.isHermitian_one⟩ : HermOp dA dB)).1 := by
      apply hOsub
      apply hball
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by linarith)]
      linarith
    have hnn := hW_sep_nn _ hPert
    have hcalc : (W * (X - (ε / 2 : ℝ) • (⟨1, Matrix.isHermitian_one⟩ : HermOp dA dB)).1).trace.re =
        (W * X.1).trace.re - (ε / 2) * (W * (1 : Op dA dB)).trace.re := by
      change (W * (X.1 - (ε / 2 : ℝ) • (1 : Op dA dB))).trace.re = _
      rw [real_smul_op, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hcalc] at hnn
    change (W * (((1 - q₀ : ℝ) : ℂ) • σ + (q₀ : ℂ) • ω₀)).trace.re -
      (ε / 2) * (W * (1 : Op dA dB)).trace.re ≥ 0 at hnn
    rw [hW_X0, hW_tr] at hnn
    linarith
  -- Claim C & D: Suppose `Φ ω ∉ M_2`. By Lemma 2, `Φ(X q₀) ∈ int(Sep)`, so for slightly
  -- larger `q' > q₀`, `X q'` is entangled while `Φ(X q') ∈ int(Sep)`, contradiction!
  intro ω hωM2
  have hωDens : IsDensityOp ω := (isEntangled_of_isM2 hA hB hωM2).1
  by_contra hNotM2
  have hL2 := (lemma_2_white_noise_boundary hA hB (hΦ.preserves_densityOp hωDens)).2
  have hWhiteInt : IsInteriorSeparable (whiteNoiseMix (Φ ω)) := by
    by_contra hNotInt
    exact hNotM2 (hL2.mp hNotInt)
  -- Continuous path `η(q) := Φ ((1 - q) • σ + q • ω) = (1 - q) • maxMixed + q • Φ ω`
  let γOp : ℝ → Op dA dB := fun q => ((1 - q : ℝ) : ℂ) • σ + (q : ℂ) • ω
  have hηH : ∀ q : ℝ, (Φ (γOp q)).IsHermitian := fun q => by
    apply hΦ.1.preserves_isHermitian
    change (((1 - q : ℝ) : ℂ) • σ + (q : ℂ) • ω)ᴴ = ((1 - q : ℝ) : ℂ) • σ + (q : ℂ) • ω
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      hσSep.1.1.isHermitian.eq, hωDens.1.isHermitian.eq]
    simp
  have hηTr : ∀ q : ℝ, (Φ (γOp q)).trace = 1 := fun q => by
    rw [hΦ.2]
    simp only [γOp, Matrix.trace_add, Matrix.trace_smul, hσSep.1.2, hωDens.2,
      smul_eq_mul, mul_one, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  let η : ℝ → TraceOneHerm dA dB := fun q => ⟨⟨Φ (γOp q), hηH q⟩, hηTr q⟩
  have hηCont : Continuous η := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hEq : (fun q : ℝ => Φ (γOp q)) =
        fun q : ℝ => ((1 - q : ℝ) : ℂ) • maxMixed dA dB + (q : ℂ) • Φ ω := by
      funext q
      simp only [γOp, map_add, map_smul, hΦσ]
    rw [hEq]
    refine continuous_pi fun p₁ => continuous_pi fun p₂ => ?_
    change Continuous fun q : ℝ =>
      ((1 - q : ℝ) : ℂ) * maxMixed dA dB p₁ p₂ + (q : ℂ) * Φ ω p₁ p₂
    exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      continuous_const).add ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
  have hηq0 : η q₀ ∈ interior (sepStatesSet dA dB) := by
    rcases hWhiteInt with ⟨hH, hTr, hMem⟩
    have hEq : η q₀ = ⟨⟨whiteNoiseMix (Φ ω), hH⟩, hTr⟩ := by
      apply Subtype.ext; apply Subtype.ext
      exact hΦ_at_q0 ω
    rwa [hEq]
  have hNhds : η ⁻¹' interior (sepStatesSet dA dB) ∈ 𝓝 q₀ :=
    (isOpen_interior.preimage hηCont).mem_nhds hηq0
  rw [Metric.mem_nhds_iff] at hNhds
  rcases hNhds with ⟨δ, hδ, hBall⟩
  let q' : ℝ := q₀ + min (δ / 2) ((1 - q₀) / 2)
  have hq'_gt : q₀ < q' := by
    have : 0 < min (δ / 2) ((1 - q₀) / 2) := lt_min (by linarith) (by linarith)
    linarith
  have hq'_lt1 : q' < 1 := by
    have : min (δ / 2) ((1 - q₀) / 2) ≤ (1 - q₀) / 2 := min_le_right _ _
    linarith
  have hq'_dist : dist q' q₀ < δ := by
    rw [Real.dist_eq]
    have h1 : q' - q₀ = min (δ / 2) ((1 - q₀) / 2) := by dsimp [q']; ring
    have h2 : 0 ≤ min (δ / 2) ((1 - q₀) / 2) := le_min (by linarith) (by linarith)
    have h3 : min (δ / 2) ((1 - q₀) / 2) ≤ δ / 2 := min_le_left _ _
    rw [h1, abs_of_nonneg h2]
    linarith
  have hΦq'_int : IsInteriorSeparable (Φ (γOp q')) :=
    ⟨hηH q', hηTr q', hBall hq'_dist⟩
  -- Show `γOp q'` is entangled (if it were separable, `γOp q₀` would be interior separable!)
  have hq'_ent : IsEntangled (γOp q') := by
    refine ⟨isDensityOp_convex hσSep.1 hωDens (by linarith) (le_of_lt hq'_lt1), ?_⟩
    intro hCone
    have hSep' : IsSeparable (γOp q') :=
      ⟨isDensityOp_convex hσSep.1 hωDens (by linarith) (le_of_lt hq'_lt1), hCone⟩
    let β : ℝ := q₀ / q'
    have hβ0 : 0 < β := div_pos hq0_pos (by linarith)
    have hβ1 : β < 1 := (div_lt_one (by linarith)).mpr hq'_gt
    have hDecomp : γOp q₀ = (β : ℂ) • γOp q' + ((1 - β : ℝ) : ℂ) • σ := by
      ext p q
      simp only [γOp, β, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
      have hq'c : (q' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      field_simp [hq'c]
      ring
    have hq0Int : IsInteriorSeparable (γOp q₀) := by
      rw [hDecomp]
      exact blend_interior_sepStates hSep' hσInt (le_of_lt hβ0) hβ1
    exact hClaimB ω hωM2 hq0Int
  exact hNoInt (γOp q') hq'_ent hΦq'_int

/-! ### 3. Lemma 3 Part 2: Quaternion-Pauli Rectangles and Global Unitarity -/

/-- The four quaternion-Pauli `2 × 2` unitary matrices `I_2, i X, i Y, i Z`. -/
def qPauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => ![![1, 0], ![0, 1]]
  | ⟨1, _⟩ => ![![0, Complex.I], ![Complex.I, 0]]
  | ⟨2, _⟩ => ![![0, 1], ![-1, 0]]
  | ⟨3, _⟩ => ![![Complex.I, 0], ![0, -Complex.I]]

lemma qPauli_mem_unitary (α : Fin 4) : qPauli α ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two]
  fin_cases α <;> fin_cases i <;> fin_cases j <;> simp [qPauli, Complex.conj_I]

lemma qPauli_pair_sum_mem_unitary {α β : Fin 4} (hab : α ≠ β) :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (qPauli α + qPauli β) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [← mul_inv, h]
  have hs2_sq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq]; exact hs2
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul, star_mul', star_add, Complex.star_def]
  fin_cases α <;> fin_cases β
  all_goals first
    | exact absurd rfl hab
    | (fin_cases i <;> fin_cases j <;> simp [qPauli, Complex.conj_I] <;>
        ring_nf <;> simp [Complex.I_sq, hs2_sq] <;> norm_num)

/-- Vector `rectVec i0 i1 j0 j1 W` embedding a `2 × 2` matrix `W / √2` onto the
coordinate rectangle `{i0, i1} × {j0, j1}`. -/
noncomputable def rectVec {dA dB : ℕ} (i0 i1 : Fin dA) (j0 j1 : Fin dB)
    (W : Matrix (Fin 2) (Fin 2) ℂ) : Bip dA dB → ℂ :=
  fun ⟨a, b⟩ =>
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (if a = i0 ∧ b = j0 then W 0 0
       else if a = i0 ∧ b = j1 then W 0 1
       else if a = i1 ∧ b = j0 then W 1 0
       else if a = i1 ∧ b = j1 then W 1 1
       else 0)

/-- Permutation moving `0 ↦ i0` and `1 ↦ i1` for distinct `i0 ≠ i1 : Fin d`. -/
def permPair {d : ℕ} (hd : 2 ≤ d) {i0 i1 : Fin d} (_ : i0 ≠ i1) : Equiv.Perm (Fin d) :=
  let f0 : Fin d := ⟨0, by omega⟩
  let f1 : Fin d := ⟨1, by omega⟩
  let s1 := Equiv.swap f0 i0
  let s2 := Equiv.swap (s1 f1) i1
  s1.trans s2

lemma permPair_zero {d : ℕ} (hd : 2 ≤ d) {i0 i1 : Fin d} (hne : i0 ≠ i1) :
    permPair hd hne ⟨0, by omega⟩ = i0 := by
  dsimp only [permPair, Equiv.trans_apply]
  have h1 : Equiv.swap (⟨0, by omega⟩ : Fin d) i0 ⟨0, by omega⟩ = i0 := Equiv.swap_apply_left _ _
  rw [h1]
  have hf : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by
    intro h; have := congr_arg Fin.val h; norm_num at this
  have hne1 : i0 ≠ Equiv.swap (⟨0, by omega⟩ : Fin d) i0 ⟨1, by omega⟩ := by
    intro heq
    rw [← h1] at heq
    exact hf ((Equiv.swap _ _).injective heq)
  exact Equiv.swap_apply_of_ne_of_ne hne1 hne

lemma permPair_one {d : ℕ} (hd : 2 ≤ d) {i0 i1 : Fin d} (hne : i0 ≠ i1) :
    permPair hd hne ⟨1, by omega⟩ = i1 := by
  dsimp only [permPair, Equiv.trans_apply]
  exact Equiv.swap_apply_left _ _

/-- Permutation matrix associated to `σ : Equiv.Perm (Fin d)`. -/
def permMat {d : ℕ} (σ : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

lemma permMat_mem_unitary {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    permMat σ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext j k
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    permMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ j)]
  · by_cases hjk : j = k
    · subst hjk; simp
    · have hne : σ j ≠ σ k := fun h => hjk (σ.injective h)
      simp [hjk, hne]
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Embedding of `Wᵀ` into the top-left `2 × 2` block of `Matrix (Fin d) (Fin d) ℂ`. -/
def embed2Transpose {d : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun p q =>
    if hp : p.val < 2 then
      if hq : q.val < 2 then W ⟨q.val, hq⟩ ⟨p.val, hp⟩ else 0
    else if p = q then 1 else 0

lemma embed2Transpose_mem_unitary {d : ℕ} (hd : 2 ≤ d) {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    embed2Transpose (d := d) W ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  have hWW : W * Wᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW
  rw [Matrix.mem_unitaryGroup_iff']
  ext p q
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    embed2Transpose, Matrix.of_apply, Matrix.one_apply]
  by_cases hp : p.val < 2
  · by_cases hq : q.val < 2
    · let p2 : Fin 2 := ⟨p.val, hp⟩
      let q2 : Fin 2 := ⟨q.val, hq⟩
      let S2 : Finset (Fin d) := {⟨0, by omega⟩, ⟨1, by omega⟩}
      have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; norm_num at this
      rw [← Finset.sum_subset (Finset.subset_univ S2)]
      · rw [Finset.sum_pair h01]
        simp only [hp, hq, ↓reduceDIte, show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega]
        have hEq := congrFun (congrFun hWW q2) p2
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Matrix.one_apply] at hEq
        have h1 : (if p = q then (1 : ℂ) else 0) = if q2 = p2 then 1 else 0 := by
          by_cases hpq : p = q
          · subst hpq; simp [p2, q2]
          · have hne : q2 ≠ p2 := fun h => hpq (Fin.ext (congr_arg Fin.val h).symm)
            simp [hpq, hne]
        have h0_eq : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
        have h1_eq : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
        rw [h1, ← hEq, h0_eq, h1_eq]
        ring
      · intro r _ hr
        simp only [S2, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have hr2 : ¬ r.val < 2 := by
          intro hlt
          have : r.val = 0 ∨ r.val = 1 := by omega
          rcases this with h0 | h1
          · exact hr.1 (Fin.ext h0)
          · exact hr.2 (Fin.ext h1)
        have hrp : r ≠ p := fun h => hr2 (h ▸ hp)
        simp [hr2, hrp]
    · have hpq : p ≠ q := fun h => hq (h ▸ hp)
      simp only [hpq, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : r.val < 2
      · simp [hr, hq]
      · have hrp : r ≠ p := fun h => hr (h ▸ hp)
        simp [hr, hrp]
  · by_cases hq : q.val < 2
    · have hpq : p ≠ q := fun h => hp (h ▸ hq)
      simp only [hpq, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : r.val < 2
      · simp [hr, hp]
      · have hrq : r ≠ q := fun h => hr (h ▸ hq)
        simp [hr, hrq]
    · rw [Finset.sum_eq_single p]
      · by_cases hpq : p = q
        · subst hpq; simp [hp]
        · simp [hp, hpq]
      · intro r _ hr
        by_cases hr2 : r.val < 2
        · simp [hr2, hp]
        · simp [hr2, hr]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- For any coordinate rectangle `{i0, i1} × {j0, j1}` and any `2 × 2` unitary `W`,
`projVec (rectVec i0 i1 j0 j1 W)` belongs to `M_2`. -/
lemma isM2_of_rect_unitary {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    {i0 i1 : Fin dA} (hi : i0 ≠ i1) {j0 j1 : Fin dB} (hj : j0 ≠ j1)
    {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    IsM2 hA hB (projVec (rectVec i0 i1 j0 j1 W)) := by
  let UA : Matrix.unitaryGroup (Fin dA) ℂ :=
    ⟨permMat (permPair hA hi), permMat_mem_unitary _⟩
  let UB1 : Matrix.unitaryGroup (Fin dB) ℂ :=
    ⟨permMat (permPair hB hj), permMat_mem_unitary _⟩
  let UB2 : Matrix.unitaryGroup (Fin dB) ℂ :=
    ⟨embed2Transpose (d := dB) W, embed2Transpose_mem_unitary hB hW⟩
  refine ⟨UA, UB1 * UB2, ?_⟩
  have hVec : matKron UA.1 (UB1 * UB2).1 *ᵥ bell0 dA dB hA hB = rectVec i0 i1 j0 j1 W := by
    let p00 : Bip dA dB := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let p11 : Bip dA dB := (⟨1, by omega⟩, ⟨1, by omega⟩)
    have hne : p00 ≠ p11 := by
      intro h; have := congr_arg (fun p : Bip dA dB => p.1.val) h; norm_num [p00, p11] at this
    ext ⟨a, b⟩
    simp only [Matrix.mulVec, dotProduct, matKron, Matrix.of_apply]
    rw [← Finset.sum_subset (Finset.subset_univ ({p00, p11} : Finset (Bip dA dB)))]
    · rw [Finset.sum_pair hne]
      have hA0 : UA.1 a ⟨0, by omega⟩ = if a = i0 then 1 else 0 := by
        simp [UA, permMat, permPair_zero hA hi]
      have hA1 : UA.1 a ⟨1, by omega⟩ = if a = i1 then 1 else 0 := by
        simp [UA, permMat, permPair_one hA hi]
      have hB_col : ∀ (k : Fin 2),
          (UB1 * UB2).1 b ⟨k.val, by omega⟩ =
            if b = j0 then W k 0 else if b = j1 then W k 1 else 0 := by
        intro k
        change (permMat (permPair hB hj) * embed2Transpose (d := dB) W) b ⟨k.val, by omega⟩ = _
        simp only [Matrix.mul_apply, permMat, embed2Transpose, Matrix.of_apply]
        have hk2 : k.val < 2 := k.isLt
        let S2 : Finset (Fin dB) := {⟨0, by omega⟩, ⟨1, by omega⟩}
        have h01 : (⟨0, by omega⟩ : Fin dB) ≠ ⟨1, by omega⟩ := by
          intro h; have := congr_arg Fin.val h; norm_num at this
        rw [← Finset.sum_subset (Finset.subset_univ S2)]
        · rw [Finset.sum_pair h01]
          simp only [hk2, ↓reduceDIte, show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega,
            permPair_zero hB hj, permPair_one hB hj]
          by_cases hb0 : b = j0
          · subst hb0
            simp [hj]
          · by_cases hb1 : b = j1
            · subst hb1
              simp [hj.symm]
            · simp [hb0, hb1]
        · intro r _ hr
          simp only [S2, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          have hr2 : ¬ r.val < 2 := by
            intro hlt
            have : r.val = 0 ∨ r.val = 1 := by omega
            rcases this with h0 | h1
            · exact hr.1 (Fin.ext h0)
            · exact hr.2 (Fin.ext h1)
          have hrk : r ≠ ⟨k.val, by omega⟩ := fun h => hr2 (by rw [h]; exact hk2)
          simp [hr2, hrk]
      have hB0 : (UB1 * UB2).1 b ⟨0, by omega⟩ =
          if b = j0 then W 0 0 else if b = j1 then W 0 1 else 0 := hB_col 0
      have hB1 : (UB1 * UB2).1 b ⟨1, by omega⟩ =
          if b = j0 then W 1 0 else if b = j1 then W 1 1 else 0 := hB_col 1
      have hbell0 : bell0 dA dB hA hB p00 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
        simp [bell0, p00]
      have hbell1 : bell0 dA dB hA hB p11 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
        simp [bell0, p11]
      dsimp only [p00, p11]
      rw [hA0, hA1, hB0, hB1, hbell0, hbell1]
      dsimp only [rectVec]
      by_cases ha0 : a = i0 <;> by_cases ha1 : a = i1 <;>
        by_cases hb0 : b = j0 <;> by_cases hb1 : b = j1
      all_goals try (exfalso; exact hi (ha0.symm.trans ha1))
      all_goals try (exfalso; exact hj (hb0.symm.trans hb1))
      all_goals simp [ha0, ha1, hb0, hb1, hi, hi.symm, hj, hj.symm]
      all_goals ring
    · intro p _ hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      simp [bell0, p00, p11, hp.1, hp.2]
  rw [← hVec, mul_projVec_mul_conjTranspose]

/-- **Lemma 3 (Part 2):** If an invertible CPTP channel `Φ` maps `M_2` into `M_2`, then
`Φ` is a unitary conjugation `Φ = unitaryConj V`. -/
theorem unitary_of_preserves_M2 {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    {Φ Φinv : Op dA dB →ₗ[ℂ] Op dA dB}
    (hΦ : IsCPTP Φ)
    (hLinv : Φinv ∘ₗ Φ = LinearMap.id)
    (hM2 : ∀ ω : Op dA dB, IsM2 hA hB ω → IsM2 hA hB (Φ ω)) :
    ∃ V : Matrix.unitaryGroup (Bip dA dB) ℂ, Φ = unitaryConj V := by
  obtain ⟨m, K, hK, hKsum⟩ := hΦ.exists_kraus
  have hΦ_inj : Function.Injective Φ := by
    intro X Y hXY
    have := congrArg Φinv hXY
    have h1 : Φinv (Φ X) = X := congrFun (congrArg DFunLike.coe hLinv) X
    have h2 : Φinv (Φ Y) = Y := congrFun (congrArg DFunLike.coe hLinv) Y
    rwa [h1, h2] at this
  have hM2_pure : ∀ ω : Op dA dB, IsM2 hA hB ω → ∃ u : Bip dA dB → ℂ, IsUnitVec u ∧ ω = projVec u := by
    rintro ω ⟨UA, UB, rfl⟩
    refine ⟨matKron UA.1 UB.1 *ᵥ bell0 dA dB hA hB, ?_, mul_projVec_mul_conjTranspose _ _⟩
    have hbell_unit : IsUnitVec (bell0 dA dB hA hB) := by
      unfold IsUnitVec vecNormSq
      let p00 : Bip dA dB := (⟨0, by omega⟩, ⟨0, by omega⟩)
      let p11 : Bip dA dB := (⟨1, by omega⟩, ⟨1, by omega⟩)
      have hne : p00 ≠ p11 := by
        intro h; have := congr_arg (fun p : Bip dA dB => p.1.val) h; norm_num [p00, p11] at this
      rw [← Finset.sum_subset (Finset.subset_univ ({p00, p11} : Finset (Bip dA dB)))]
      · rw [Finset.sum_pair hne]
        simp [bell0, p00, p11, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      · intro p _ hp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [bell0, p00, p11, hp.1, hp.2]
    have hUstarU : (matKron UA.1 UB.1)ᴴ * matKron UA.1 UB.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (matKron_mem_unitary UA UB)
    have hdot : star (matKron UA.1 UB.1 *ᵥ bell0 dA dB hA hB) ⬝ᵥ
        (matKron UA.1 UB.1 *ᵥ bell0 dA dB hA hB) = 1 := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUstarU,
        Matrix.one_mulVec, star_dotProduct_self, hbell_unit, Complex.ofReal_one]
    rw [star_dotProduct_self] at hdot
    exact Complex.ofReal_eq_one.mp hdot
  -- Step 1: On EVERY `2 × 2` rectangle `R = {i0, i1} × {j0, j1}`, there is a single unit
  -- environment vector `e_R : Fin m → ℂ` for all four corner basis states!
  let eBas : Bip dA dB → (Bip dA dB → ℂ) := fun p => Pi.single (M := fun _ => ℂ) p (1 : ℂ)
  have hRect : ∀ (i0 i1 : Fin dA) (_ : i0 ≠ i1) (j0 j1 : Fin dB) (_ : j0 ≠ j1),
      ∃ (eR : Fin m → ℂ) (w00 w01 w10 w11 : Bip dA dB → ℂ),
        vecNormSq eR = 1 ∧
        IsUnitVec w00 ∧ IsUnitVec w01 ∧ IsUnitVec w10 ∧ IsUnitVec w11 ∧
        (∀ r, K r *ᵥ eBas (i0, j0) = eR r • w00) ∧
        (∀ r, K r *ᵥ eBas (i0, j1) = eR r • w01) ∧
        (∀ r, K r *ᵥ eBas (i1, j0) = eR r • w10) ∧
        (∀ r, K r *ᵥ eBas (i1, j1) = eR r • w11) := by
    intro i0 i1 hi j0 j1 hj
    let v : Fin 4 → (Bip dA dB → ℂ) := fun α => rectVec i0 i1 j0 j1 (qPauli α)
    have hv_M2 : ∀ α : Fin 4, IsM2 hA hB (projVec (v α)) := fun α =>
      isM2_of_rect_unitary hA hB hi hj (qPauli_mem_unitary α)
    have hv_out : ∀ α : Fin 4,
        ∃ (u : Bip dA dB → ℂ) (e : Fin m → ℂ),
          IsUnitVec u ∧ vecNormSq e = 1 ∧
          Φ (projVec (v α)) = projVec u ∧ ∀ r, K r *ᵥ v α = e r • u := by
      intro α
      obtain ⟨u, hu, hΦu⟩ := hM2_pure _ (hM2 _ (hv_M2 α))
      have hSum : ∑ r, projVec (K r *ᵥ v α) = projVec u := by
        rw [← hΦu, hK]
        refine Finset.sum_congr rfl fun r _ => (mul_projVec_mul_conjTranspose (K r) (v α)).symm
      obtain ⟨e, he, hCol⟩ := kraus_purity_eq K hu hSum
      exact ⟨u, e, hu, he, hΦu, hCol⟩
    choose u e hu he hΦu hCol using hv_out
    -- Distinct `v α` and `v β` have distinct projectors, so `u α` and `u β` are linearly independent!
    have hLI : ∀ {α β : Fin 4}, α ≠ β →
        ∀ a b : ℂ, a • u α + b • u β = 0 → a = 0 ∧ b = 0 := by
      intro α β hab a b hcomb
      by_contra hnot
      have hne : a ≠ 0 ∨ b ≠ 0 := by
        by_contra h0; push Not at h0; exact hnot h0
      have hProjEq : projVec (u α) = projVec (u β) := by
        rcases hne with ha | hb
        · have huα : u α = (-(b / a)) • u β := by
            have h1 : a • u α = (-b) • u β := by
              have := eq_neg_of_add_eq_zero_left hcomb
              simpa [neg_smul] using this
            have h2 := congrArg (fun z => a⁻¹ • z) h1
            simp only [smul_smul, inv_mul_cancel₀ ha, one_smul] at h2
            rw [h2]; congr 1; ring
          have hNorm : ‖-(b / a)‖ = 1 := by
            have h1 : vecNormSq (u α) = ‖-(b / a)‖ ^ 2 * vecNormSq (u β) := by
              rw [huα]
              simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
                ← Finset.mul_sum]
            rw [hu α, hu β, mul_one] at h1
            nlinarith [norm_nonneg (-(b / a))]
          rw [huα, projVec_smul, Complex.normSq_eq_norm_sq, hNorm]
          simp
        · have huβ : u β = (-(a / b)) • u α := by
            have h1 : b • u β = (-a) • u α := by
              have := eq_neg_of_add_eq_zero_right hcomb
              simpa [neg_smul] using this
            have h2 := congrArg (fun z => b⁻¹ • z) h1
            simp only [smul_smul, inv_mul_cancel₀ hb, one_smul] at h2
            rw [h2]; congr 1; ring
          have hNorm : ‖-(a / b)‖ = 1 := by
            have h1 : vecNormSq (u β) = ‖-(a / b)‖ ^ 2 * vecNormSq (u α) := by
              rw [huβ]
              simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
                ← Finset.mul_sum]
            rw [hu α, hu β, mul_one] at h1
            nlinarith [norm_nonneg (-(a / b))]
          rw [huβ, projVec_smul, Complex.normSq_eq_norm_sq, hNorm]
          simp
      have hvProjEq : projVec (v α) = projVec (v β) :=
        hΦ_inj (by rw [hΦu α, hΦu β, hProjEq])
      -- Evaluate `projVec (v α) = projVec (v β)` on the four rectangle corners to contradict `α ≠ β`!
      have hCorner : ∀ (p q : Fin 2),
          qPauli α p q * star (qPauli α p q) = qPauli β p q * star (qPauli β p q) ∧
          qPauli α 0 0 * star (qPauli α 1 1) = qPauli β 0 0 * star (qPauli β 1 1) ∧
          qPauli α 0 1 * star (qPauli α 1 0) = qPauli β 0 1 * star (qPauli β 1 0) := by
        have hsqrt_ne : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
          inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))))
        have hEntry : ∀ (r₁ r₂ : Bip dA dB),
            v α r₁ * star (v α r₂) = v β r₁ * star (v β r₂) := fun r₁ r₂ =>
          congrFun (congrFun hvProjEq r₁) r₂
        have h00_00 := hEntry (i0, j0) (i0, j0)
        have h00_11 := hEntry (i0, j0) (i1, j1)
        have h01_10 := hEntry (i0, j1) (i1, j0)
        have h01_01 := hEntry (i0, j1) (i0, j1)
        have h10_10 := hEntry (i1, j0) (i1, j0)
        have h11_11 := hEntry (i1, j1) (i1, j1)
        simp only [v, rectVec, hi.symm, hj, hj.symm, and_self, and_false, false_and,
          ↓reduceIte, star_mul', Complex.star_def] at h00_00 h00_11 h01_10 h01_01 h10_10 h11_11
        have hcancel : ∀ x y : ℂ,
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * x * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * y) =
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (x * y) := fun x y => by ring
        have hfac_ne : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
          mul_ne_zero hsqrt_ne hsqrt_ne
        have hc00 : qPauli α 0 0 * star (qPauli α 0 0) = qPauli β 0 0 * star (qPauli β 0 0) :=
          mul_left_cancel₀ hfac_ne (by simpa [Complex.star_def, hcancel] using h00_00)
        have hc01 : qPauli α 0 1 * star (qPauli α 0 1) = qPauli β 0 1 * star (qPauli β 0 1) :=
          mul_left_cancel₀ hfac_ne (by simpa [Complex.star_def, hcancel] using h01_01)
        have hc10 : qPauli α 1 0 * star (qPauli α 1 0) = qPauli β 1 0 * star (qPauli β 1 0) :=
          mul_left_cancel₀ hfac_ne (by simpa [Complex.star_def, hcancel] using h10_10)
        have hc11 : qPauli α 1 1 * star (qPauli α 1 1) = qPauli β 1 1 * star (qPauli β 1 1) :=
          mul_left_cancel₀ hfac_ne (by simpa [Complex.star_def, hcancel] using h11_11)
        have hc0011 : qPauli α 0 0 * star (qPauli α 1 1) = qPauli β 0 0 * star (qPauli β 1 1) :=
          mul_left_cancel₀ hfac_ne (by simpa [Complex.star_def, hcancel] using h00_11)
        have hc0110 : qPauli α 0 1 * star (qPauli α 1 0) = qPauli β 0 1 * star (qPauli β 1 0) :=
          mul_left_cancel₀ hfac_ne (by simpa [Complex.star_def, hcancel] using h01_10)
        intro p q
        fin_cases p <;> fin_cases q <;> exact ⟨by assumption, hc0011, hc0110⟩
      have h00 := hCorner 0 0
      fin_cases α <;> fin_cases β
      all_goals first
        | exact absurd rfl hab
        | simp [qPauli, Complex.conj_I, Complex.I_mul_I] at h00
      all_goals norm_num at h00
    -- Every `e α` is proportional to `e 0` via the pair sum `(v 0 + v α) / √2`!
    have hProp : ∀ α : Fin 4, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ r, e α r = c * e 0 r := by
      intro α
      by_cases hα0 : α = 0
      · subst hα0; exact ⟨1, by simp, fun r => by simp⟩
      · have hSumVec : rectVec i0 i1 j0 j1
            ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (qPauli 0 + qPauli α)) =
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (v 0 + v α) := by
          ext ⟨a, b⟩
          simp only [v, rectVec, Pi.smul_apply, Pi.add_apply, Matrix.smul_apply,
            Matrix.add_apply, smul_eq_mul]
          by_cases ha0 : a = i0 <;> by_cases ha1 : a = i1 <;>
            by_cases hb0 : b = j0 <;> by_cases hb1 : b = j1
          all_goals try (exfalso; exact hi (ha0.symm.trans ha1))
          all_goals try (exfalso; exact hj (hb0.symm.trans hb1))
          all_goals simp [ha0, ha1, hb0, hb1, hi, hi.symm, hj, hj.symm]
          all_goals ring
        have hSumM2 : IsM2 hA hB (projVec ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (v 0 + v α))) := by
          rw [← hSumVec]
          exact isM2_of_rect_unitary hA hB hi hj (qPauli_pair_sum_mem_unitary (Ne.symm hα0))
        obtain ⟨u0α, hu0α, hΦu0α⟩ := hM2_pure _ (hM2 _ hSumM2)
        have hSumK : ∑ r, projVec (K r *ᵥ ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (v 0 + v α))) =
            projVec u0α := by
          rw [← hΦu0α, hK]
          refine Finset.sum_congr rfl fun r _ => (mul_projVec_mul_conjTranspose _ _).symm
        obtain ⟨e0α, _, hCol0α⟩ := kraus_purity_eq K hu0α hSumK
        have hRel : ∀ r, e 0 r • u 0 + e α r • u α =
            (((Real.sqrt 2 : ℝ) : ℂ) * e0α r) • u0α := by
          intro r
          have h1 := hCol0α r
          rw [Matrix.mulVec_smul, Matrix.mulVec_add, hCol 0 r, hCol α r] at h1
          have h2 := congrArg (fun z => ((Real.sqrt 2 : ℝ) : ℂ) • z) h1
          have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
          simp only [smul_smul, mul_inv_cancel₀ hsq, one_smul] at h2
          exact h2
        exact kraus_pair_sum_proportional (he 0) (he α) (hLI (Ne.symm hα0)) hRel
    choose c hc hc_eq using hProp
    let u' : Fin 4 → (Bip dA dB → ℂ) := fun α => c α • u α
    have hAll : ∀ (α : Fin 4) (r : Fin m), K r *ᵥ v α = e 0 r • u' α := by
      intro α r
      rw [hCol α r, hc_eq α r]
      simp [u', smul_smul, mul_comm]
    -- Expand each of the 4 corner basis vectors in `v 0, v 1, v 2, v 3`!
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      rw [← mul_inv, h]
    have hs2_sq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [sq]; exact hs2
    have h00_exp : eBas (i0, j0) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (v 0 - Complex.I • v 3) := by
      ext ⟨a, b⟩
      simp only [eBas, Pi.single_apply, Prod.mk.injEq, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, v, rectVec, qPauli]
      by_cases ha0 : a = i0 <;> by_cases ha1 : a = i1 <;>
        by_cases hb0 : b = j0 <;> by_cases hb1 : b = j1
      all_goals try (exfalso; exact hi (ha0.symm.trans ha1))
      all_goals try (exfalso; exact hj (hb0.symm.trans hb1))
      all_goals simp [ha0, ha1, hb0, hb1, hi, hi.symm, hj, hj.symm]
      all_goals ring_nf
      all_goals simp [Complex.I_sq, hs2_sq]
      norm_num
    have h11_exp : eBas (i1, j1) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (v 0 + Complex.I • v 3) := by
      ext ⟨a, b⟩
      simp only [eBas, Pi.single_apply, Prod.mk.injEq, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, v, rectVec, qPauli]
      by_cases ha0 : a = i0 <;> by_cases ha1 : a = i1 <;>
        by_cases hb0 : b = j0 <;> by_cases hb1 : b = j1
      all_goals try (exfalso; exact hi (ha0.symm.trans ha1))
      all_goals try (exfalso; exact hj (hb0.symm.trans hb1))
      all_goals simp [ha0, ha1, hb0, hb1, hi, hi.symm, hj, hj.symm]
      all_goals ring_nf
      all_goals simp [Complex.I_sq, hs2_sq]
      norm_num
    have h01_exp : eBas (i0, j1) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ((-Complex.I) • v 1 + v 2) := by
      ext ⟨a, b⟩
      simp only [eBas, Pi.single_apply, Prod.mk.injEq, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, v, rectVec, qPauli]
      by_cases ha0 : a = i0 <;> by_cases ha1 : a = i1 <;>
        by_cases hb0 : b = j0 <;> by_cases hb1 : b = j1
      all_goals try (exfalso; exact hi (ha0.symm.trans ha1))
      all_goals try (exfalso; exact hj (hb0.symm.trans hb1))
      all_goals simp [ha0, ha1, hb0, hb1, hi, hi.symm, hj, hj.symm]
      all_goals ring_nf
      all_goals simp [Complex.I_sq, hs2_sq]
      norm_num
    have h10_exp : eBas (i1, j0) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ((-Complex.I) • v 1 - v 2) := by
      ext ⟨a, b⟩
      simp only [eBas, Pi.single_apply, Prod.mk.injEq, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, v, rectVec, qPauli]
      by_cases ha0 : a = i0 <;> by_cases ha1 : a = i1 <;>
        by_cases hb0 : b = j0 <;> by_cases hb1 : b = j1
      all_goals try (exfalso; exact hi (ha0.symm.trans ha1))
      all_goals try (exfalso; exact hj (hb0.symm.trans hb1))
      all_goals simp [ha0, ha1, hb0, hb1, hi, hi.symm, hj, hj.symm]
      all_goals ring_nf
      all_goals simp [Complex.I_sq, hs2_sq]
      norm_num
    -- Helper: if `∀ r, K r *ᵥ eBas p = e 0 r • w`, then `IsUnitVec w` by trace preservation!
    have hUnitOf : ∀ (p : Bip dA dB) (w : Bip dA dB → ℂ),
        (∀ r, K r *ᵥ eBas p = e 0 r • w) → IsUnitVec w := by
      intro p w hw
      have hΦp : Φ (projVec (eBas p)) = projVec w := by
        rw [hK]
        calc ∑ r, K r * projVec (eBas p) * (K r)ᴴ
            = ∑ r, projVec (K r *ᵥ eBas p) :=
                Finset.sum_congr rfl fun r _ => mul_projVec_mul_conjTranspose (K r) (eBas p)
          _ = ∑ r, ((Complex.normSq (e 0 r) : ℝ) : ℂ) • projVec w :=
                Finset.sum_congr rfl fun r _ => by rw [hw r, projVec_smul]
          _ = ((vecNormSq (e 0) : ℝ) : ℂ) • projVec w := by
                rw [← Finset.sum_smul]
                congr 1
                simp only [vecNormSq, Complex.ofReal_sum]
                refine Finset.sum_congr rfl fun r _ => by rw [Complex.normSq_eq_norm_sq]
          _ = projVec w := by rw [he 0, Complex.ofReal_one, one_smul]
      have hTr := hΦ.2 (projVec (eBas p))
      rw [hΦp, projVec_trace, projVec_trace] at hTr
      have hEp : vecNormSq (eBas p) = 1 := by
        simp only [vecNormSq, eBas]
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hq; simp [Pi.single_eq_of_ne hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hEp] at hTr
      exact Complex.ofReal_injective hTr
    let w00 : Bip dA dB → ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (u' 0 - Complex.I • u' 3)
    let w01 : Bip dA dB → ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ((-Complex.I) • u' 1 + u' 2)
    let w10 : Bip dA dB → ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ((-Complex.I) • u' 1 - u' 2)
    let w11 : Bip dA dB → ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (u' 0 + Complex.I • u' 3)
    have hK00 : ∀ r, K r *ᵥ eBas (i0, j0) = e 0 r • w00 := fun r => by
      rw [h00_exp, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hAll 0 r, hAll 3 r]
      simp only [w00, smul_sub, smul_smul]; ring_nf
    have hK01 : ∀ r, K r *ᵥ eBas (i0, j1) = e 0 r • w01 := fun r => by
      rw [h01_exp, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hAll 1 r, hAll 2 r]
      simp only [w01, smul_add, smul_smul]; ring_nf
    have hK10 : ∀ r, K r *ᵥ eBas (i1, j0) = e 0 r • w10 := fun r => by
      rw [h10_exp, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hAll 1 r, hAll 2 r]
      simp only [w10, smul_sub, smul_smul]; ring_nf
    have hK11 : ∀ r, K r *ᵥ eBas (i1, j1) = e 0 r • w11 := fun r => by
      rw [h11_exp, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hAll 0 r, hAll 3 r]
      simp only [w11, smul_add, smul_smul]; ring_nf
    exact ⟨e 0, w00, w01, w10, w11, he 0, hUnitOf _ _ hK00, hUnitOf _ _ hK01,
      hUnitOf _ _ hK10, hUnitOf _ _ hK11, hK00, hK01, hK10, hK11⟩
  -- Step 2: Anchor at `{0, 1} × {0, 1}` and propagate in 2 rectangle hops to EVERY `(i, j)`!
  let i0A : Fin dA := ⟨0, by omega⟩
  let i1A : Fin dA := ⟨1, by omega⟩
  let j0B : Fin dB := ⟨0, by omega⟩
  let j1B : Fin dB := ⟨1, by omega⟩
  have hA01 : i0A ≠ i1A := fun h => by have := congr_arg Fin.val h; norm_num [i0A, i1A] at this
  have hB01 : j0B ≠ j1B := fun h => by have := congr_arg Fin.val h; norm_num [j0B, j1B] at this
  obtain ⟨eStar, a00, a01, a10, a11, heStar, ha00, ha01, ha10, ha11,
    hKa00, hKa01, hKa10, hKa11⟩ := hRect i0A i1A hA01 j0B j1B hB01
  -- Overlap transfer helper: if `e₁ r • u₁ = e₂ r • u₂` for all `r` with unit `u₁`,
  -- then `e₂` can be transferred to `e₁` on any other vector!
  have hTransfer : ∀ {e₁ e₂ : Fin m → ℂ} {u₁ u₂ v : Bip dA dB → ℂ} {p : Bip dA dB},
      IsUnitVec u₁ → IsUnitVec u₂ →
      (∀ r, e₁ r • u₁ = e₂ r • u₂) →
      (∀ r, K r *ᵥ eBas p = e₂ r • v) →
      ∃ w : Bip dA dB → ℂ, ∀ r, K r *ᵥ eBas p = e₁ r • w := by
    intro e₁ e₂ u₁ u₂ v p hu₁ hu₂ hEq hKv
    let c : ℂ := star u₂ ⬝ᵥ u₁
    have he2 : ∀ r, e₂ r = c * e₁ r := fun r => by
      have h := congrArg (fun z => star u₂ ⬝ᵥ z) (hEq r)
      simp only [dotProduct_smul, smul_eq_mul, star_dotProduct_self] at h
      rw [show vecNormSq u₂ = 1 from hu₂, Complex.ofReal_one, mul_one] at h
      rw [← h]; dsimp [c]; ring
    refine ⟨c • v, fun r => ?_⟩
    rw [hKv r, he2 r, smul_smul, mul_comm]
  have hGlobal : ∀ p : Bip dA dB, ∃ w : Bip dA dB → ℂ, ∀ r, K r *ᵥ eBas p = eStar r • w := by
    intro ⟨i, j⟩
    let i' : Fin dA := if i = i0A then i1A else i0A
    let j' : Fin dB := if j = j0B then j1B else j0B
    have hii' : i ≠ i' := by
      dsimp [i']; split_ifs with h
      · rw [h]; exact hA01
      · exact h
    have hjj' : j ≠ j' := by
      dsimp [j']; split_ifs with h
      · rw [h]; exact hB01
      · exact h
    -- Hop 1: Rectangle `R₁ = {i, i'} × {0, 1}` shares `(i', 0)` with anchor `{0, 1} × {0, 1}`
    obtain ⟨e1, r00, r01, r10, _, _, hr00, hr01, hr10, _,
      hKr1_00, hKr1_01, hKr1_10, _⟩ := hRect i i' hii' j0B j1B hB01
    have hAnchor_i'0 : ∃ a : Bip dA dB → ℂ, IsUnitVec a ∧ ∀ r, K r *ᵥ eBas (i', j0B) = eStar r • a := by
      dsimp [i']; split_ifs
      · exact ⟨a10, ha10, hKa10⟩
      · exact ⟨a00, ha00, hKa00⟩
    rcases hAnchor_i'0 with ⟨a, ha_u, hKa⟩
    have hEq1 : ∀ r, eStar r • a = e1 r • r10 := fun r => (hKa r).symm.trans (hKr1_10 r)
    have hR1_ij' : ∃ w_ij', ∀ r, K r *ᵥ eBas (i, j') = eStar r • w_ij' := by
      dsimp [j']; split_ifs
      · exact hTransfer ha_u hr10 hEq1 hKr1_01
      · exact hTransfer ha_u hr10 hEq1 hKr1_00
    -- Hop 2: Rectangle `R₂ = {i, i'} × {j, j'}` shares `(i, j')` with `R₁` and contains `(i, j)`!
    obtain ⟨e2, _, r2_01, _, _, _, _, hr2_01, _, _, hKr2_00, hKr2_01, _, _⟩ :=
      hRect i i' hii' j j' hjj'
    obtain ⟨w_ij', hw_ij'⟩ := hR1_ij'
    have hw_ij'_u : IsUnitVec w_ij' := by
      have hΦp : Φ (projVec (eBas (i, j'))) = projVec w_ij' := by
        rw [hK]
        calc ∑ r, K r * projVec (eBas (i, j')) * (K r)ᴴ
            = ∑ r, projVec (K r *ᵥ eBas (i, j')) :=
                Finset.sum_congr rfl fun r _ => mul_projVec_mul_conjTranspose _ _
          _ = ∑ r, ((Complex.normSq (eStar r) : ℝ) : ℂ) • projVec w_ij' :=
                Finset.sum_congr rfl fun r _ => by rw [hw_ij' r, projVec_smul]
          _ = ((vecNormSq eStar : ℝ) : ℂ) • projVec w_ij' := by
                rw [← Finset.sum_smul]; congr 1
                simp only [vecNormSq, Complex.ofReal_sum]
                refine Finset.sum_congr rfl fun r _ => by rw [Complex.normSq_eq_norm_sq]
          _ = projVec w_ij' := by rw [heStar, Complex.ofReal_one, one_smul]
      have hTr := hΦ.2 (projVec (eBas (i, j')))
      rw [hΦp, projVec_trace, projVec_trace] at hTr
      have hEp : vecNormSq (eBas (i, j')) = 1 := by
        simp only [vecNormSq, eBas]
        rw [Finset.sum_eq_single (i, j')]
        · simp
        · intro q _ hq; simp [Pi.single_eq_of_ne hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hEp] at hTr
      exact Complex.ofReal_injective hTr
    have hEq2 : ∀ r, eStar r • w_ij' = e2 r • r2_01 := fun r => (hw_ij' r).symm.trans (hKr2_01 r)
    exact hTransfer hw_ij'_u hr2_01 hEq2 hKr2_00
  -- Step 3: Assemble `V` from the columns `w p`, prove `K r = eStar r • V` and `V ∈ unitaryGroup`!
  choose w hw using hGlobal
  let V : Op dA dB := Matrix.of fun q p => w p q
  have hKr_eq : ∀ r : Fin m, K r = eStar r • V := by
    intro r
    ext q p
    have hMul := congrFun (hw p r) q
    have hL : (K r *ᵥ eBas p) q = K r q p := by
      simp only [Matrix.mulVec, dotProduct, eBas, Pi.single_apply]
      rw [Finset.sum_eq_single p]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL] at hMul
    simpa [V, Matrix.smul_apply, smul_eq_mul] using hMul
  have hV_unit : V ∈ Matrix.unitaryGroup (Bip dA dB) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hSum : ∑ r, (K r)ᴴ * K r = ((vecNormSq eStar : ℝ) : ℂ) • (Vᴴ * V) := by
      calc ∑ r, (K r)ᴴ * K r
          = ∑ r, (star (eStar r) * eStar r) • (Vᴴ * V) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [hKr_eq r, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = ((vecNormSq eStar : ℝ) : ℂ) • (Vᴴ * V) := by
              rw [← Finset.sum_smul]
              congr 1
              simp only [vecNormSq, Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [heStar, Complex.ofReal_one, one_smul] at hSum
    simpa [Matrix.star_eq_conjTranspose] using hSum.symm.trans hKsum
  refine ⟨⟨V, hV_unit⟩, ?_⟩
  ext X p q
  rw [hK X]
  change (∑ r, K r * X * (K r)ᴴ) p q = (V * X * Vᴴ) p q
  have hMat : ∑ r, K r * X * (K r)ᴴ = V * X * Vᴴ := by
    calc ∑ r, K r * X * (K r)ᴴ
        = ∑ r, (eStar r * star (eStar r)) • (V * X * Vᴴ) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [hKr_eq r, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
              Matrix.mul_smul, smul_smul]
      _ = ((vecNormSq eStar : ℝ) : ℂ) • (V * X * Vᴴ) := by
            rw [← Finset.sum_smul]
            congr 1
            simp only [vecNormSq, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = V * X * Vᴴ := by rw [heStar, Complex.ofReal_one, one_smul]
  rw [hMat]

/-! ### 4. Lemma 3 Part 3: Product Preservation, Overlap > 3/4, and Tensor Factorization -/

/-- If `vecKron a₁ b₁ + vecKron a₂ b₂ = vecKron u v` with `a₁ ≠ 0` and `b₁, b₂`
linearly independent, then `a₂` is a scalar multiple of `a₁`. -/
lemma sum_vecKron_eq_vecKron_left {dA dB : ℕ}
    {a₁ a₂ u : Fin dA → ℂ} {b₁ b₂ v : Fin dB → ℂ}
    (ha₁ : a₁ ≠ 0)
    (hLI : ∀ c d : ℂ, c • b₁ + d • b₂ = 0 → c = 0 ∧ d = 0)
    (hEq : vecKron a₁ b₁ + vecKron a₂ b₂ = vecKron u v) :
    ∃ c : ℂ, a₂ = c • a₁ := by
  have hex : ∃ k : Fin dA, a₁ k ≠ 0 := by
    by_contra h; push Not at h; exact ha₁ (funext h)
  rcases hex with ⟨k, hk⟩
  have hRow : ∀ p : Fin dA, a₁ p • b₁ + a₂ p • b₂ = u p • v := by
    intro p
    ext j
    have h := congrFun hEq (p, j)
    simpa [vecKron, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
  have huk : u k ≠ 0 := by
    intro h0
    have h := hRow k
    rw [h0, zero_smul] at h
    exact hk (hLI (a₁ k) (a₂ k) h).1
  have hv : v = (u k)⁻¹ • (a₁ k • b₁ + a₂ k • b₂) := by
    have h := congrArg (fun z => (u k)⁻¹ • z) (hRow k)
    simp only [smul_smul, inv_mul_cancel₀ huk, one_smul] at h
    exact h.symm
  refine ⟨a₂ k / a₁ k, ?_⟩
  ext p
  have hp := hRow p
  simp only [hv, smul_add, smul_smul, ← mul_assoc] at hp
  have hZero :
      (a₁ p - u p * (u k)⁻¹ * a₁ k) • b₁ + (a₂ p - u p * (u k)⁻¹ * a₂ k) • b₂ = 0 := by
    simp only [sub_smul]
    have hRe : (a₁ p • b₁ - (u p * (u k)⁻¹ * a₁ k) • b₁) +
        (a₂ p • b₂ - (u p * (u k)⁻¹ * a₂ k) • b₂) =
        (a₁ p • b₁ + a₂ p • b₂) -
        ((u p * (u k)⁻¹ * a₁ k) • b₁ + (u p * (u k)⁻¹ * a₂ k) • b₂) := by abel
    rw [hRe, hp, sub_self]
  obtain ⟨h1, h2⟩ := hLI _ _ hZero
  have h1' : a₁ p = u p * (u k)⁻¹ * a₁ k := sub_eq_zero.mp h1
  have h2' : a₂ p = u p * (u k)⁻¹ * a₂ k := sub_eq_zero.mp h2
  simp only [Pi.smul_apply, smul_eq_mul, h1', h2']
  field_simp [hk]

/-- Symmetric version: if `vecKron a₁ b₁ + vecKron a₂ b₂ = vecKron u v` with `b₁ ≠ 0`
and `a₁, a₂` linearly independent, then `b₂` is a scalar multiple of `b₁`. -/
lemma sum_vecKron_eq_vecKron_right {dA dB : ℕ}
    {a₁ a₂ u : Fin dA → ℂ} {b₁ b₂ v : Fin dB → ℂ}
    (hb₁ : b₁ ≠ 0)
    (hLI : ∀ c d : ℂ, c • a₁ + d • a₂ = 0 → c = 0 ∧ d = 0)
    (hEq : vecKron a₁ b₁ + vecKron a₂ b₂ = vecKron u v) :
    ∃ c : ℂ, b₂ = c • b₁ := by
  have hex : ∃ k : Fin dB, b₁ k ≠ 0 := by
    by_contra h; push Not at h; exact hb₁ (funext h)
  rcases hex with ⟨k, hk⟩
  have hCol : ∀ q : Fin dB, b₁ q • a₁ + b₂ q • a₂ = v q • u := by
    intro q
    ext i
    have h := congrFun hEq (i, q)
    simp only [vecKron, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    linear_combination h
  have hvk : v k ≠ 0 := by
    intro h0
    have h := hCol k
    rw [h0, zero_smul] at h
    exact hk (hLI (b₁ k) (b₂ k) h).1
  have hu : u = (v k)⁻¹ • (b₁ k • a₁ + b₂ k • a₂) := by
    have h := congrArg (fun z => (v k)⁻¹ • z) (hCol k)
    simp only [smul_smul, inv_mul_cancel₀ hvk, one_smul] at h
    exact h.symm
  refine ⟨b₂ k / b₁ k, ?_⟩
  ext q
  have hq := hCol q
  simp only [hu, smul_add, smul_smul, ← mul_assoc] at hq
  have hZero :
      (b₁ q - v q * (v k)⁻¹ * b₁ k) • a₁ + (b₂ q - v q * (v k)⁻¹ * b₂ k) • a₂ = 0 := by
    simp only [sub_smul]
    have hRe : (b₁ q • a₁ - (v q * (v k)⁻¹ * b₁ k) • a₁) +
        (b₂ q • a₂ - (v q * (v k)⁻¹ * b₂ k) • a₂) =
        (b₁ q • a₁ + b₂ q • a₂) -
        ((v q * (v k)⁻¹ * b₁ k) • a₁ + (v q * (v k)⁻¹ * b₂ k) • a₂) := by abel
    rw [hRe, hq, sub_self]
  obtain ⟨h1, h2⟩ := hLI _ _ hZero
  have h1' : b₁ q = v q * (v k)⁻¹ * b₁ k := sub_eq_zero.mp h1
  have h2' : b₂ q = v q * (v k)⁻¹ * b₂ k := sub_eq_zero.mp h2
  simp only [Pi.smul_apply, smul_eq_mul, h1', h2']
  field_simp [hk]

/-- **Lemma 3 (Part 3):** If a unitary conjugation `Φ = unitaryConj V` maps no entangled
state into `int(Sep)` and keeps every computational basis overlap `> 3/4`, then `Φ` is a
local unitary channel (`V = U_A ⊗ U_B`). -/
theorem localUnitary_of_unitary_near_id {dA dB : ℕ} (hA : 1 ≤ dA) (hB : 1 ≤ dB)
    (V : Matrix.unitaryGroup (Bip dA dB) ℂ)
    (hNoInt : ∀ ρ : Op dA dB, IsEntangled ρ → ¬ IsInteriorSeparable (unitaryConj V ρ))
    (hOv : ∀ p : Bip dA dB,
      (3 : ℝ) / 4 <
        (projVec (Pi.single (M := fun _ => ℂ) p (1 : ℂ)) *
          unitaryConj V⁻¹ (projVec (Pi.single (M := fun _ => ℂ) p (1 : ℂ)))).trace.re) :
    IsLocalUnitaryChannel (unitaryConj V) := by
  have hVV : V.1 * V.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.2
  have hVstarV : V.1ᴴ * V.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
  have hV_maxMixed : unitaryConj V (maxMixed dA dB) = maxMixed dA dB := by
    change V.1 * ((((dA * dB : ℕ) : ℂ)⁻¹) • (1 : Op dA dB)) * V.1ᴴ =
      ((((dA * dB : ℕ) : ℂ)⁻¹) • (1 : Op dA dB))
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV]
  -- Step 1: `Vᴴ` sends every product vector `vecKron x y` to a product vector!
  have hProd : ∀ (x : Fin dA → ℂ) (y : Fin dB → ℂ),
      ∃ (a : Fin dA → ℂ) (b : Fin dB → ℂ), V.1ᴴ *ᵥ vecKron x y = vecKron a b := by
    intro x y
    by_cases hx0 : vecNormSq x = 0
    · have hx : x = 0 := (vecNormSq_eq_zero_iff x).mp hx0
      refine ⟨0, 0, ?_⟩
      have h0 : vecKron x y = 0 := by ext p; simp [hx, vecKron]
      rw [h0, Matrix.mulVec_zero]
      ext p; simp [vecKron]
    · by_cases hy0 : vecNormSq y = 0
      · have hy : y = 0 := (vecNormSq_eq_zero_iff y).mp hy0
        refine ⟨0, 0, ?_⟩
        have h0 : vecKron x y = 0 := by ext p; simp [hy, vecKron]
        rw [h0, Matrix.mulVec_zero]
        ext p; simp [vecKron]
      · have hrx : 0 < Real.sqrt (vecNormSq x) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (vecNormSq_nonneg x) (Ne.symm hx0))
        have hry : 0 < Real.sqrt (vecNormSq y) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (vecNormSq_nonneg y) (Ne.symm hy0))
        let x0 : Fin dA → ℂ := ((Real.sqrt (vecNormSq x) : ℝ) : ℂ)⁻¹ • x
        let y0 : Fin dB → ℂ := ((Real.sqrt (vecNormSq y) : ℝ) : ℂ)⁻¹ • y
        have hx0_u : IsUnitVec x0 := by
          change ∑ i : Fin dA, ‖((Real.sqrt (vecNormSq x) : ℝ) : ℂ)⁻¹ * x i‖ ^ 2 = 1
          simp only [norm_mul, mul_pow, ← Finset.mul_sum, norm_inv, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hrx, inv_pow, Real.sq_sqrt (vecNormSq_nonneg x)]
          exact inv_mul_cancel₀ hx0
        have hy0_u : IsUnitVec y0 := by
          change ∑ i : Fin dB, ‖((Real.sqrt (vecNormSq y) : ℝ) : ℂ)⁻¹ * y i‖ ^ 2 = 1
          simp only [norm_mul, mul_pow, ← Finset.mul_sum, norm_inv, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hry, inv_pow, Real.sq_sqrt (vecNormSq_nonneg y)]
          exact inv_mul_cancel₀ hy0
        let v0 : Bip dA dB → ℂ := vecKron x0 y0
        let u : Bip dA dB → ℂ := V.1ᴴ *ᵥ v0
        have hv0_u : IsUnitVec v0 := by
          change vecNormSq (vecKron x0 y0) = 1
          rw [vecKron_normSq, show vecNormSq x0 = 1 from hx0_u, show vecNormSq y0 = 1 from hy0_u,
            mul_one]
        have hu_u : IsUnitVec u := by
          have hdot : star u ⬝ᵥ u = 1 := by
            simp only [u, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
              Matrix.conjTranspose_conjTranspose, hVV, Matrix.one_mulVec, star_dotProduct_self]
            rw [show vecNormSq v0 = 1 from hv0_u, Complex.ofReal_one]
          rw [star_dotProduct_self] at hdot
          exact Complex.ofReal_eq_one.mp hdot
        have hu_sep : IsSeparableCone (projVec u) := by
          by_contra hNotCone
          -- Blend `projVec u` with `maxMixed` slightly: stays entangled, while `Φ` sends it to `int(Sep)`!
          let ρOp : ℝ → Op dA dB := fun ε =>
            ((1 - ε : ℝ) : ℂ) • projVec u + (ε : ℂ) • maxMixed dA dB
          have hρH : ∀ ε : ℝ, (ρOp ε).IsHermitian := fun ε => by
            change (((1 - ε : ℝ) : ℂ) • projVec u + (ε : ℂ) • maxMixed dA dB)ᴴ =
              ((1 - ε : ℝ) : ℂ) • projVec u + (ε : ℂ) • maxMixed dA dB
            rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
              (projVec_isHermitian u).eq, (maxMixed_isHermitian dA dB).eq]
            simp
          have hρTr : ∀ ε : ℝ, (ρOp ε).trace = 1 := fun ε => by
            simp only [ρOp, Matrix.trace_add, Matrix.trace_smul, projVec_trace,
              show vecNormSq u = 1 from hu_u, maxMixed_trace hA hB, smul_eq_mul,
              Complex.ofReal_one, mul_one, Complex.ofReal_sub]
            ring
          let γ : ℝ → TraceOneHerm dA dB := fun ε => ⟨⟨ρOp ε, hρH ε⟩, hρTr ε⟩
          have hγCont : Continuous γ := by
            refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
            refine continuous_pi fun p₁ => continuous_pi fun p₂ => ?_
            change Continuous fun ε : ℝ =>
              ((1 - ε : ℝ) : ℂ) * projVec u p₁ p₂ + (ε : ℂ) * maxMixed dA dB p₁ p₂
            exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
              continuous_const).add ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
          have h0Mem : γ 0 ∈ (sepStatesSet dA dB)ᶜ := by
            change ¬ IsSeparableCone (ρOp 0)
            simpa [ρOp] using hNotCone
          have hNhds : γ ⁻¹' (sepStatesSet dA dB)ᶜ ∈ 𝓝 (0 : ℝ) :=
            ((sepStatesSet_isClosed dA dB).isOpen_compl.preimage hγCont).mem_nhds h0Mem
          rw [Metric.mem_nhds_iff] at hNhds
          rcases hNhds with ⟨δ, hδ, hBall⟩
          let ε : ℝ := min (δ / 2) (1 / 2)
          have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
          have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
          have hεBall : dist ε 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
            exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
          have hεNotCone : ¬ IsSeparableCone (ρOp ε) := hBall hεBall
          have hPuDens : IsDensityOp (projVec u) :=
            ⟨projVec_posSemidef u, by rw [projVec_trace, hu_u, Complex.ofReal_one]⟩
          have hεEnt : IsEntangled (ρOp ε) :=
            ⟨isDensityOp_convex hPuDens (maxMixed_isDensityOp hA hB) (le_of_lt hε0) (le_of_lt hε1),
              hεNotCone⟩
          have hΦρ : unitaryConj V (ρOp ε) =
              ((1 - ε : ℝ) : ℂ) • projVec v0 + (ε : ℂ) • maxMixed dA dB := by
            simp only [ρOp, map_add, map_smul, hV_maxMixed]
            congr 2
            change V.1 * projVec (V.1ᴴ *ᵥ v0) * V.1ᴴ = projVec v0
            rw [mul_projVec_mul_conjTranspose, Matrix.mulVec_mulVec, hVV, Matrix.one_mulVec]
          have hPv0Sep : IsSeparable (projVec v0) :=
            ⟨⟨projVec_posSemidef v0, by rw [projVec_trace, hv0_u, Complex.ofReal_one]⟩,
              isSeparableCone_projVec_kron x0 y0⟩
          have hΦInt : IsInteriorSeparable (unitaryConj V (ρOp ε)) := by
            rw [hΦρ]
            have h1 : (ε : ℂ) = ((1 - (1 - ε) : ℝ) : ℂ) := congrArg Complex.ofReal (by ring)
            rw [h1]
            exact blend_interior_sepStates hPv0Sep (maxMixed_isInteriorSeparable hA hB)
              (by linarith) (by linarith)
          exact hNoInt (ρOp ε) hεEnt hΦInt
        obtain ⟨a0, b0, huEq⟩ := (rankOne_separable_iff hu_u).mp hu_sep
        refine ⟨((Real.sqrt (vecNormSq x) : ℝ) : ℂ) • a0,
          ((Real.sqrt (vecNormSq y) : ℝ) : ℂ) • b0, ?_⟩
        have hScale : vecKron x y =
            (((Real.sqrt (vecNormSq x) : ℝ) : ℂ) * ((Real.sqrt (vecNormSq y) : ℝ) : ℂ)) • v0 := by
          ext ⟨i, j⟩
          simp only [v0, vecKron, x0, y0, Pi.smul_apply, smul_eq_mul]
          have hxne : ((Real.sqrt (vecNormSq x) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt hrx)
          have hyne : ((Real.sqrt (vecNormSq y) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt hry)
          field_simp [hxne, hyne]
        rw [hScale, Matrix.mulVec_smul]
        change (((Real.sqrt (vecNormSq x) : ℝ) : ℂ) * ((Real.sqrt (vecNormSq y) : ℝ) : ℂ)) • u = _
        rw [huEq]
        ext ⟨i, j⟩
        simp only [vecKron, Pi.smul_apply, smul_eq_mul]
        ring
  -- Step 2: Unit-vector factorization on computational basis states `|i, j⟩`
  let eA : Fin dA → (Fin dA → ℂ) := fun i => Pi.single (M := fun _ => ℂ) i (1 : ℂ)
  let eB : Fin dB → (Fin dB → ℂ) := fun j => Pi.single (M := fun _ => ℂ) j (1 : ℂ)
  have heKron : ∀ (i : Fin dA) (j : Fin dB),
      vecKron (eA i) (eB j) = Pi.single (M := fun _ => ℂ) (i, j) (1 : ℂ) := by
    intro i j; ext ⟨r, s⟩
    simp only [vecKron, eA, eB, Pi.single_apply, Prod.mk.injEq]
    by_cases h1 : r = i <;> by_cases h2 : s = j <;> simp [h1, h2]
  have hBasProd : ∀ (i : Fin dA) (j : Fin dB),
      ∃ (α : Fin dA → ℂ) (β : Fin dB → ℂ),
        IsUnitVec α ∧ IsUnitVec β ∧ V.1ᴴ *ᵥ vecKron (eA i) (eB j) = vecKron α β := by
    intro i j
    obtain ⟨a, b, hab⟩ := hProd (eA i) (eB j)
    have hUnit : vecNormSq (vecKron a b) = 1 := by
      rw [← hab]
      have hdot : star (V.1ᴴ *ᵥ vecKron (eA i) (eB j)) ⬝ᵥ (V.1ᴴ *ᵥ vecKron (eA i) (eB j)) = 1 := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          Matrix.conjTranspose_conjTranspose, hVV, Matrix.one_mulVec, star_dotProduct_self,
          heKron]
        have hu : vecNormSq (Pi.single (M := fun _ => ℂ) (i, j) (1 : ℂ)) = 1 := by
          simp only [vecNormSq]
          rw [Finset.sum_eq_single (i, j)]
          · simp
          · intro q _ hq; simp [Pi.single_eq_of_ne hq]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hu, Complex.ofReal_one]
      rw [star_dotProduct_self] at hdot
      exact Complex.ofReal_eq_one.mp hdot
    rw [vecKron_normSq] at hUnit
    have ha_pos : 0 < vecNormSq a := by
      refine lt_of_le_of_ne (vecNormSq_nonneg a) fun h0 => ?_
      rw [← h0, zero_mul] at hUnit; norm_num at hUnit
    have hb_pos : 0 < vecNormSq b := by
      refine lt_of_le_of_ne (vecNormSq_nonneg b) fun h0 => ?_
      rw [← h0, mul_zero] at hUnit; norm_num at hUnit
    let ra := Real.sqrt (vecNormSq a)
    have hra : 0 < ra := Real.sqrt_pos.mpr ha_pos
    refine ⟨((ra : ℝ) : ℂ)⁻¹ • a, (ra : ℂ) • b, ?_, ?_, ?_⟩
    · change ∑ k : Fin dA, ‖((ra : ℝ) : ℂ)⁻¹ * a k‖ ^ 2 = 1
      simp only [norm_mul, mul_pow, ← Finset.mul_sum, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hra, inv_pow, ra, Real.sq_sqrt (le_of_lt ha_pos)]
      exact inv_mul_cancel₀ (ne_of_gt ha_pos)
    · change ∑ k : Fin dB, ‖(ra : ℂ) * b k‖ ^ 2 = 1
      simp only [norm_mul, mul_pow, ← Finset.mul_sum, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hra, ra, Real.sq_sqrt (le_of_lt ha_pos)]
      exact hUnit
    · rw [hab]; ext ⟨r, s⟩
      simp only [vecKron, Pi.smul_apply, smul_eq_mul]
      have hrac : (ra : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hra)
      field_simp [hrac]
  choose α β hα_u hβ_u hV_bas using hBasProd
  -- Step 3: Use `> 3/4` overlap to show `‖α i j i‖^2 > 3/4` and `‖β i j j‖^2 > 3/4`,
  -- ruling out SWAP by proving linear independence for distinct indices!
  have hDiag_gt : ∀ (i : Fin dA) (j : Fin dB),
      (3 : ℝ) / 4 < ‖α i j i‖ ^ 2 ∧ (3 : ℝ) / 4 < ‖β i j j‖ ^ 2 := by
    intro i j
    have hO := hOv (i, j)
    rw [← heKron i j] at hO
    have hConj : unitaryConj V⁻¹ (projVec (vecKron (eA i) (eB j))) = projVec (vecKron (α i j) (β i j)) := by
      change (V⁻¹).1 * projVec (vecKron (eA i) (eB j)) * (V⁻¹).1ᴴ = _
      have hVinv : (V⁻¹).1 = V.1ᴴ := rfl
      rw [hVinv, mul_projVec_mul_conjTranspose, hV_bas i j]
    rw [hConj, trace_mul_projVec, projVec_mulVec, dotProduct_smul, smul_eq_mul] at hO
    have hDot : star (vecKron (eA i) (eB j)) ⬝ᵥ vecKron (α i j) (β i j) = α i j i * β i j j := by
      simp only [dotProduct, vecKron, eA, eB, Pi.star_apply, Pi.single_apply, star_mul']
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro s _ hs; simp [hs]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r _ hr
        refine Finset.sum_eq_zero fun s _ => by simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hDot' : star (vecKron (α i j) (β i j)) ⬝ᵥ vecKron (eA i) (eB j) =
        star (α i j i * β i j j) := by
      rw [← hDot]
      simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
      refine Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [hDot, hDot', Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_mul, mul_pow] at hO
    have hα_le : ‖α i j i‖ ^ 2 ≤ 1 := by
      rw [← hα_u i j]
      exact Finset.single_le_sum (fun k _ => sq_nonneg ‖α i j k‖) (Finset.mem_univ i)
    have hβ_le : ‖β i j j‖ ^ 2 ≤ 1 := by
      rw [← hβ_u i j]
      exact Finset.single_le_sum (fun k _ => sq_nonneg ‖β i j k‖) (Finset.mem_univ j)
    exact ⟨by nlinarith [sq_nonneg ‖α i j i‖, sq_nonneg ‖β i j j‖],
      by nlinarith [sq_nonneg ‖α i j i‖, sq_nonneg ‖β i j j‖]⟩
  have hLI_α : ∀ {i₁ i₂ : Fin dA} (j₁ j₂ : Fin dB), i₁ ≠ i₂ →
      ∀ c d : ℂ, c • α i₁ j₁ + d • α i₂ j₂ = 0 → c = 0 ∧ d = 0 := by
    intro i₁ i₂ j₁ j₂ hi c d hcomb
    by_contra hnot
    have hOff : ‖α i₁ j₁ i₂‖ ^ 2 < 1 / 4 := by
      have hPair : ‖α i₁ j₁ i₁‖ ^ 2 + ‖α i₁ j₁ i₂‖ ^ 2 ≤ vecNormSq (α i₁ j₁) := by
        have hsub : ({i₁, i₂} : Finset (Fin dA)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => ‖α i₁ j₁ k‖ ^ 2) hsub
          (fun _ _ _ => sq_nonneg _)
        rw [Finset.sum_pair hi] at hle
        exact hle
      rw [hα_u i₁ j₁] at hPair
      linarith [(hDiag_gt i₁ j₁).1]
    have hne : c ≠ 0 ∨ d ≠ 0 := by
      by_contra h0; push Not at h0; exact hnot h0
    have hProp : ∃ mu : ℂ, ‖mu‖ = 1 ∧ α i₂ j₂ = mu • α i₁ j₁ := by
      rcases hne with hc | hd
      · have hd' : d ≠ 0 := by
          intro h0
          rw [h0, zero_smul, add_zero] at hcomb
          have : vecNormSq (c • α i₁ j₁) = 0 := by rw [hcomb]; simp [vecNormSq]
          have hN : vecNormSq (c • α i₁ j₁) = ‖c‖ ^ 2 * vecNormSq (α i₁ j₁) := by
            simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
          rw [hN, hα_u i₁ j₁, mul_one] at this
          exact hc (norm_eq_zero.mp (sq_eq_zero_iff.mp this))
        have heq : α i₂ j₂ = (-(c / d)) • α i₁ j₁ := by
          have h1 : d • α i₂ j₂ = (-c) • α i₁ j₁ := by
            simpa [neg_smul] using eq_neg_of_add_eq_zero_right hcomb
          have h2 := congrArg (fun z => d⁻¹ • z) h1
          simp only [smul_smul, inv_mul_cancel₀ hd', one_smul] at h2
          rw [h2]; congr 1; ring
        have hN : ‖-(c / d)‖ = 1 := by
          have h1 : vecNormSq (α i₂ j₂) = ‖-(c / d)‖ ^ 2 * vecNormSq (α i₁ j₁) := by
            rw [heq]
            simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
          rw [hα_u i₁ j₁, hα_u i₂ j₂, mul_one] at h1
          nlinarith [norm_nonneg (-(c / d))]
        exact ⟨-(c / d), hN, heq⟩
      · have heq : α i₂ j₂ = (-(c / d)) • α i₁ j₁ := by
          have h1 : d • α i₂ j₂ = (-c) • α i₁ j₁ := by
            simpa [neg_smul] using eq_neg_of_add_eq_zero_right hcomb
          have h2 := congrArg (fun z => d⁻¹ • z) h1
          simp only [smul_smul, inv_mul_cancel₀ hd, one_smul] at h2
          rw [h2]; congr 1; ring
        have hN : ‖-(c / d)‖ = 1 := by
          have h1 : vecNormSq (α i₂ j₂) = ‖-(c / d)‖ ^ 2 * vecNormSq (α i₁ j₁) := by
            rw [heq]
            simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
          rw [hα_u i₁ j₁, hα_u i₂ j₂, mul_one] at h1
          nlinarith [norm_nonneg (-(c / d))]
        exact ⟨-(c / d), hN, heq⟩
    rcases hProp with ⟨mu, hmu, hEq⟩
    have hVal : ‖α i₂ j₂ i₂‖ ^ 2 = ‖α i₁ j₁ i₂‖ ^ 2 := by
      rw [hEq, Pi.smul_apply, smul_eq_mul, norm_mul, hmu, one_mul]
    linarith [(hDiag_gt i₂ j₂).1, hOff]
  have hLI_β : ∀ (i₁ i₂ : Fin dA) {j₁ j₂ : Fin dB}, j₁ ≠ j₂ →
      ∀ c d : ℂ, c • β i₁ j₁ + d • β i₂ j₂ = 0 → c = 0 ∧ d = 0 := by
    intro i₁ i₂ j₁ j₂ hj c d hcomb
    by_contra hnot
    have hOff : ‖β i₁ j₁ j₂‖ ^ 2 < 1 / 4 := by
      have hPair : ‖β i₁ j₁ j₁‖ ^ 2 + ‖β i₁ j₁ j₂‖ ^ 2 ≤ vecNormSq (β i₁ j₁) := by
        have hsub : ({j₁, j₂} : Finset (Fin dB)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => ‖β i₁ j₁ k‖ ^ 2) hsub
          (fun _ _ _ => sq_nonneg _)
        rw [Finset.sum_pair hj] at hle
        exact hle
      rw [hβ_u i₁ j₁] at hPair
      linarith [(hDiag_gt i₁ j₁).2]
    have hne : c ≠ 0 ∨ d ≠ 0 := by
      by_contra h0; push Not at h0; exact hnot h0
    have hd' : d ≠ 0 := by
      rcases hne with hc | hd
      · intro h0
        rw [h0, zero_smul, add_zero] at hcomb
        have : vecNormSq (c • β i₁ j₁) = 0 := by rw [hcomb]; simp [vecNormSq]
        have hN : vecNormSq (c • β i₁ j₁) = ‖c‖ ^ 2 * vecNormSq (β i₁ j₁) := by
          simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
        rw [hN, hβ_u i₁ j₁, mul_one] at this
        exact hc (norm_eq_zero.mp (sq_eq_zero_iff.mp this))
      · exact hd
    have heq : β i₂ j₂ = (-(c / d)) • β i₁ j₁ := by
      have h1 : d • β i₂ j₂ = (-c) • β i₁ j₁ := by
        simpa [neg_smul] using eq_neg_of_add_eq_zero_right hcomb
      have h2 := congrArg (fun z => d⁻¹ • z) h1
      simp only [smul_smul, inv_mul_cancel₀ hd', one_smul] at h2
      rw [h2]; congr 1; ring
    have hN : ‖-(c / d)‖ = 1 := by
      have h1 : vecNormSq (β i₂ j₂) = ‖-(c / d)‖ ^ 2 * vecNormSq (β i₁ j₁) := by
        rw [heq]
        simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
      rw [hβ_u i₁ j₁, hβ_u i₂ j₂, mul_one] at h1
      nlinarith [norm_nonneg (-(c / d))]
    have hVal : ‖β i₂ j₂ j₂‖ ^ 2 = ‖β i₁ j₁ j₂‖ ^ 2 := by
      rw [heq, Pi.smul_apply, smul_eq_mul, norm_mul, hN, one_mul]
    linarith [(hDiag_gt i₂ j₂).2, hOff]
  -- Step 4: Collapse `α i j` onto `a i := α i 0` and `β i j` onto `b j := β 0 j`!
  let i0 : Fin dA := ⟨0, by omega⟩
  let j0 : Fin dB := ⟨0, by omega⟩
  let a : Fin dA → (Fin dA → ℂ) := fun i => α i j0
  let b : Fin dB → (Fin dB → ℂ) := fun j => β i0 j
  have hα_indep : ∀ (i : Fin dA) (j : Fin dB), ∃ cA : ℂ, ‖cA‖ = 1 ∧ α i j = cA • a i := by
    intro i j
    by_cases hj : j = j0
    · subst hj; exact ⟨1, by simp, by simp [a]⟩
    · obtain ⟨u, v, huv⟩ := hProd (eA i) (eB j0 + eB j)
      have hSum : vecKron (α i j0) (β i j0) + vecKron (α i j) (β i j) = vecKron u v := by
        rw [← hV_bas i j0, ← hV_bas i j, ← Matrix.mulVec_add, ← huv]
        congr 1; ext ⟨r, s⟩; simp [vecKron, mul_add]
      have ha_ne : α i j0 ≠ 0 := fun h0 => by
        have := hα_u i j0; rw [h0] at this; simp [IsUnitVec, vecNormSq] at this
      obtain ⟨cA, hcA⟩ := sum_vecKron_eq_vecKron_left ha_ne (hLI_β i i (Ne.symm hj)) hSum
      have hN : ‖cA‖ = 1 := by
        have h1 : vecNormSq (α i j) = ‖cA‖ ^ 2 * vecNormSq (α i j0) := by
          rw [hcA]
          simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
        rw [hα_u i j, hα_u i j0, mul_one] at h1
        nlinarith [norm_nonneg cA]
      exact ⟨cA, hN, hcA⟩
  have hβ_indep : ∀ (i : Fin dA) (j : Fin dB), ∃ cB : ℂ, ‖cB‖ = 1 ∧ β i j = cB • b j := by
    intro i j
    by_cases hi : i = i0
    · subst hi; exact ⟨1, by simp, by simp [b]⟩
    · obtain ⟨u, v, huv⟩ := hProd (eA i0 + eA i) (eB j)
      have hSum : vecKron (α i0 j) (β i0 j) + vecKron (α i j) (β i j) = vecKron u v := by
        rw [← hV_bas i0 j, ← hV_bas i j, ← Matrix.mulVec_add, ← huv]
        congr 1; ext ⟨r, s⟩; simp [vecKron, add_mul]
      have hb_ne : β i0 j ≠ 0 := fun h0 => by
        have := hβ_u i0 j; rw [h0] at this; simp [IsUnitVec, vecNormSq] at this
      obtain ⟨cB, hcB⟩ := sum_vecKron_eq_vecKron_right hb_ne (hLI_α j j (Ne.symm hi)) hSum
      have hN : ‖cB‖ = 1 := by
        have h1 : vecNormSq (β i j) = ‖cB‖ ^ 2 * vecNormSq (β i0 j) := by
          rw [hcB]
          simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
        rw [hβ_u i j, hβ_u i0 j, mul_one] at h1
        nlinarith [norm_nonneg cB]
      exact ⟨cB, hN, hcB⟩
  choose cA hcA_norm hcA_eq using hα_indep
  choose cB hcB_norm hcB_eq using hβ_indep
  let c : Fin dA → Fin dB → ℂ := fun i j => cA i j * cB i j
  have hc_norm : ∀ i j, ‖c i j‖ = 1 := fun i j => by
    simp [c, hcA_norm i j, hcB_norm i j]
  have hc_ne : ∀ i j, c i j ≠ 0 := fun i j => by
    intro h0; have := hc_norm i j; rw [h0, norm_zero] at this; norm_num at this
  have hV_factor : ∀ i j, V.1ᴴ *ᵥ vecKron (eA i) (eB j) = c i j • vecKron (a i) (b j) := by
    intro i j
    rw [hV_bas i j, hcA_eq i j, hcB_eq i j]
    ext ⟨r, s⟩
    simp only [vecKron, Pi.smul_apply, smul_eq_mul, c]
    ring
  -- Step 5: Orthonormality of `(a i)` and `(b j)` from unitarity of `Vᴴ`!
  have hDotKron : ∀ (u₁ u₂ : Fin dA → ℂ) (v₁ v₂ : Fin dB → ℂ),
      star (vecKron u₁ v₁) ⬝ᵥ vecKron u₂ v₂ = (star u₁ ⬝ᵥ u₂) * (star v₁ ⬝ᵥ v₂) := by
    intro u₁ u₂ v₁ v₂
    simp only [dotProduct, vecKron, Pi.star_apply, star_mul']
    rw [Fintype.sum_prod_type]
    calc ∑ r : Fin dA, ∑ s : Fin dB, star (u₁ r) * star (v₁ s) * (u₂ r * v₂ s)
        = ∑ r : Fin dA, (star (u₁ r) * u₂ r) * ∑ s : Fin dB, (star (v₁ s) * v₂ s) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring
      _ = (∑ r : Fin dA, star (u₁ r) * u₂ r) * ∑ s : Fin dB, star (v₁ s) * v₂ s :=
            (Finset.sum_mul _ _ _).symm
  have ha_ortho : ∀ i₁ i₂ : Fin dA, star (a i₁) ⬝ᵥ a i₂ = if i₁ = i₂ then 1 else 0 := by
    intro i₁ i₂
    by_cases h12 : i₁ = i₂
    · subst h12
      rw [star_dotProduct_self, hα_u i₁ j0]; simp
    · have hDot : star (V.1ᴴ *ᵥ vecKron (eA i₁) (eB j0)) ⬝ᵥ
          (V.1ᴴ *ᵥ vecKron (eA i₂) (eB j0)) = 0 := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          Matrix.conjTranspose_conjTranspose, hVV, Matrix.one_mulVec]
        simp only [dotProduct, vecKron, eA, eB, Pi.star_apply, Pi.single_apply, star_mul']
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
        by_cases hr : r = i₁
        · subst hr; simp [h12]
        · simp [hr]
      rw [hV_factor i₁ j0, hV_factor i₂ j0, star_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, hDotKron, star_dotProduct_self, hβ_u i0 j0,
        Complex.ofReal_one, mul_one] at hDot
      have hsc_ne : star (c i₁ j0) ≠ 0 := star_ne_zero.mpr (hc_ne i₁ j0)
      have hZero : star (a i₁) ⬝ᵥ a i₂ = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hDot).resolve_left hsc_ne)).resolve_left (hc_ne i₂ j0)
      simp [h12, hZero]
  have hb_ortho : ∀ j₁ j₂ : Fin dB, star (b j₁) ⬝ᵥ b j₂ = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    by_cases h12 : j₁ = j₂
    · subst h12
      rw [star_dotProduct_self, hβ_u i0 j₁]; simp
    · have hDot : star (V.1ᴴ *ᵥ vecKron (eA i0) (eB j₁)) ⬝ᵥ
          (V.1ᴴ *ᵥ vecKron (eA i0) (eB j₂)) = 0 := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          Matrix.conjTranspose_conjTranspose, hVV, Matrix.one_mulVec]
        simp only [dotProduct, vecKron, eA, eB, Pi.star_apply, Pi.single_apply, star_mul']
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
        by_cases hs : s = j₁
        · subst hs; simp [h12]
        · simp [hs]
      rw [hV_factor i0 j₁, hV_factor i0 j₂, star_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, hDotKron, star_dotProduct_self, hα_u i0 j0,
        Complex.ofReal_one, one_mul] at hDot
      have hsc_ne : star (c i0 j₁) ≠ 0 := star_ne_zero.mpr (hc_ne i0 j₁)
      have hZero : star (b j₁) ⬝ᵥ b j₂ = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hDot).resolve_left hsc_ne)).resolve_left (hc_ne i0 j₂)
      simp [h12, hZero]
  -- Step 6: Zero `2 × 2` phase minors `c i j * c i0 j0 = c i j0 * c i0 j`!
  have hMinor : ∀ (i : Fin dA) (j : Fin dB), c i j * c i0 j0 = c i j0 * c i0 j := by
    intro i j
    by_cases hi : i = i0
    · subst hi; ring
    · by_cases hj : j = j0
      · subst hj; ring
      · obtain ⟨u, v, huv⟩ := hProd (eA i0 + eA i) (eB j0 + eB j)
        have hSum :
            c i0 j0 • vecKron (a i0) (b j0) + c i0 j • vecKron (a i0) (b j) +
            c i j0 • vecKron (a i) (b j0) + c i j • vecKron (a i) (b j) = vecKron u v := by
          rw [← hV_factor i0 j0, ← hV_factor i0 j, ← hV_factor i j0, ← hV_factor i j,
            ← Matrix.mulVec_add, ← Matrix.mulVec_add, ← Matrix.mulVec_add, ← huv]
          congr 1; ext ⟨r, s⟩; simp [vecKron]; ring
        have hEval : ∀ (p : Fin dA) (q : Fin dB),
            (p = i0 ∨ p = i) → (q = j0 ∨ q = j) →
            star (vecKron (a p) (b q)) ⬝ᵥ vecKron u v = c p q := by
          intro p q hp hq
          rw [← hSum]
          have hKD : ∀ (r : Fin dA) (s : Fin dB),
              star (vecKron (a p) (b q)) ⬝ᵥ vecKron (a r) (b s) =
              (if p = r then 1 else 0) * (if q = s then 1 else 0) := by
            intro r s
            rw [hDotKron, ha_ortho p r, hb_ortho q s]
          have hi' : i0 ≠ i := Ne.symm hi
          have hj' : j0 ≠ j := Ne.symm hj
          simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hKD]
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
            simp [hi, hi', hj, hj']
        have h00 := (hDotKron (a i0) u (b j0) v).symm.trans (hEval i0 j0 (Or.inl rfl) (Or.inl rfl))
        have h0j := (hDotKron (a i0) u (b j) v).symm.trans (hEval i0 j (Or.inl rfl) (Or.inr rfl))
        have hi0 := (hDotKron (a i) u (b j0) v).symm.trans (hEval i j0 (Or.inr rfl) (Or.inl rfl))
        have hij := (hDotKron (a i) u (b j) v).symm.trans (hEval i j (Or.inr rfl) (Or.inr rfl))
        rw [← h00, ← h0j, ← hi0, ← hij]
        ring
  -- Step 7: Build `WA, WB` with `Vᴴ = matKron WA WB`, then set `UA := WAᴴ`, `UB := WBᴴ`!
  let WA : Matrix (Fin dA) (Fin dA) ℂ := Matrix.of fun r i => (c i j0 / c i0 j0) * a i r
  let WB : Matrix (Fin dB) (Fin dB) ℂ := Matrix.of fun s j => c i0 j * b j s
  have hWA_u : WA ∈ Matrix.unitaryGroup (Fin dA) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i₁ i₂
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      WA, Matrix.of_apply, Matrix.one_apply, star_mul']
    have hSum : ∑ r : Fin dA,
        star (c i₁ j0 / c i0 j0) * star (a i₁ r) * (c i₂ j0 / c i0 j0 * a i₂ r) =
        star (c i₁ j0 / c i0 j0) * (c i₂ j0 / c i0 j0) * (star (a i₁) ⬝ᵥ a i₂) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hSum, ha_ortho i₁ i₂]
    by_cases h12 : i₁ = i₂
    · subst h12
      simp only [↓reduceIte, mul_one, Complex.star_def, Complex.conj_mul']
      have hN : ‖c i₁ j0 / c i0 j0‖ = 1 := by
        rw [norm_div, hc_norm, hc_norm, div_one]
      rw [hN]; simp
    · simp [h12]
  have hWB_u : WB ∈ Matrix.unitaryGroup (Fin dB) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext j₁ j₂
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      WB, Matrix.of_apply, Matrix.one_apply, star_mul']
    have hSum : ∑ s : Fin dB,
        star (c i0 j₁) * star (b j₁ s) * (c i0 j₂ * b j₂ s) =
        star (c i0 j₁) * c i0 j₂ * (star (b j₁) ⬝ᵥ b j₂) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hSum, hb_ortho j₁ j₂]
    by_cases h12 : j₁ = j₂
    · subst h12
      simp only [↓reduceIte, mul_one, Complex.star_def, Complex.conj_mul', hc_norm]
      simp
    · simp [h12]
  have hVH_eq : V.1ᴴ = matKron WA WB := by
    ext ⟨r, s⟩ ⟨i, j⟩
    have hMul := congrFun (hV_factor i j) (r, s)
    have hL : (V.1ᴴ *ᵥ vecKron (eA i) (eB j)) (r, s) = V.1ᴴ (r, s) (i, j) := by
      rw [heKron i j]
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [Finset.sum_eq_single (i, j)]
      · simp
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL] at hMul
    rw [hMul]
    simp only [Pi.smul_apply, smul_eq_mul, vecKron, matKron, Matrix.of_apply, WA, WB]
    have hC : c i j = (c i j0 / c i0 j0) * c i0 j := by
      have hm := hMinor i j
      have h00 : c i0 j0 ≠ 0 := hc_ne i0 j0
      field_simp [h00]
      linear_combination hm
    rw [hC]; ring
  have hV_eq : V.1 = matKron WAᴴ WBᴴ := by
    calc V.1 = V.1ᴴᴴ := (Matrix.conjTranspose_conjTranspose V.1).symm
      _ = (matKron WA WB)ᴴ := by rw [hVH_eq]
      _ = matKron WAᴴ WBᴴ := matKron_conjTranspose WA WB
  have hWAH_u : WAᴴ ∈ Matrix.unitaryGroup (Fin dA) ℂ := by
    simpa [Matrix.star_eq_conjTranspose] using (⟨WA, hWA_u⟩ : Matrix.unitaryGroup (Fin dA) ℂ)⁻¹.2
  have hWBH_u : WBᴴ ∈ Matrix.unitaryGroup (Fin dB) ℂ := by
    simpa [Matrix.star_eq_conjTranspose] using (⟨WB, hWB_u⟩ : Matrix.unitaryGroup (Fin dB) ℂ)⁻¹.2
  refine ⟨⟨WAᴴ, hWAH_u⟩, ⟨WBᴴ, hWBH_u⟩, ?_⟩
  congr 1
  exact Subtype.ext hV_eq

/-! ### 5. Full Lemma 3 Assembly -/

/-- **Lemma 3 (Rigidity near the identity):**
For all finite bipartite dimensions `dA, dB ≥ 2`, there exists an open neighborhood
`U` of `1 = superOpMatrix id` in `SuperOp dA dB` such that every CPTP channel `Φ`
with `superOpMatrix Φ ∈ U` that maps no entangled state into `int(Sep)` is a local
unitary channel `X ↦ (U_A ⊗ U_B) X (U_A ⊗ U_B)ᴴ`. -/
theorem lemma_3_rigidity_near_id {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB) :
    ∃ U : Set (SuperOp dA dB),
      IsOpen U ∧ (1 : SuperOp dA dB) ∈ U ∧
      ∀ Φ : Op dA dB →ₗ[ℂ] Op dA dB,
        IsCPTP Φ → superOpMatrix Φ ∈ U →
        (∀ ρ : Op dA dB, IsEntangled ρ → ¬ IsInteriorSeparable (Φ ρ)) →
        IsLocalUnitaryChannel Φ := by
  obtain ⟨U, hUopen, h1U, hProp⟩ := exists_nhds_id_invertible (dA := dA) (dB := dB) (by omega) (by omega)
  refine ⟨U, hUopen, h1U, ?_⟩
  intro Φ hΦ hΦU hNoInt
  obtain ⟨hRinv, hLinv, _, _, hσInt, hOv⟩ := hProp Φ hΦ hΦU
  have hM2 := preserves_M2_of_invertible hA hB hΦ hRinv hσInt hNoInt
  obtain ⟨V, hV⟩ := unitary_of_preserves_M2 hA hB hΦ hLinv hM2
  rw [hV] at hNoInt ⊢
  -- Identify `Φinv = unitaryConj V⁻¹` using uniqueness of two-sided inverse
  have hΦinv_eq : superOpOfMatrix (superOpMatrix Φ)⁻¹ = unitaryConj V⁻¹ := by
    calc superOpOfMatrix (superOpMatrix Φ)⁻¹
        = (superOpOfMatrix (superOpMatrix Φ)⁻¹) ∘ₗ LinearMap.id := (LinearMap.comp_id _).symm
      _ = (superOpOfMatrix (superOpMatrix Φ)⁻¹) ∘ₗ (Φ ∘ₗ unitaryConj V⁻¹) := by
            rw [hV, unitaryConj_comp_inv V]
      _ = ((superOpOfMatrix (superOpMatrix Φ)⁻¹) ∘ₗ Φ) ∘ₗ unitaryConj V⁻¹ := by
            rw [LinearMap.comp_assoc]
      _ = unitaryConj V⁻¹ := by rw [hLinv, LinearMap.id_comp]
  have hOv' : ∀ p : Bip dA dB,
      (3 : ℝ) / 4 <
        (projVec (Pi.single (M := fun _ => ℂ) p (1 : ℂ)) *
          unitaryConj V⁻¹ (projVec (Pi.single (M := fun _ => ℂ) p (1 : ℂ)))).trace.re := by
    intro p
    simpa [hΦinv_eq] using hOv p
  exact localUnitary_of_unitary_near_id (by omega) (by omega) V hNoInt hOv'

end DrumondTerraCunha
