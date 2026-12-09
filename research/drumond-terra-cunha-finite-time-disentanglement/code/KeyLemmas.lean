import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace FTD

/-- The diagonal remainder is nonnegative, with equality only at equal
Schmidt coefficients that exhaust the normalization. -/
theorem schmidt_remainder {s t : ℝ} (h : s ^ 2 + t ^ 2 ≤ 1) :
    0 ≤ 1 - 2 * s * t ∧
      (1 - 2 * s * t = 0 ↔ s = t ∧ s ^ 2 + t ^ 2 = 1) := by
  constructor
  · nlinarith [sq_nonneg (s - t)]
  constructor
  · intro he
    have hz : (s - t) ^ 2 = 0 := by
      nlinarith [sq_nonneg (s - t)]
    have hst : s = t := by
      have hh : (s - t) * (s - t) = 0 := by simpa [pow_two] using hz
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).elim id id)
    exact ⟨hst, by nlinarith [sq_nonneg (s - t)]⟩
  · rintro ⟨rfl, hss⟩
    nlinarith

/-- Modulo three detects zero exactly for the phase exponents in the proof. -/
theorem phase_exponent {e : ℤ} (lo : -2 ≤ e) (hi : e ≤ 2) :
    e % 3 = 0 ↔ e = 0 := by
  omega

/-- The third-root average for each of the nonzero exponents in the proof,
with negative exponents reduced modulo three. -/
theorem third_root_filter {z : ℂ} (hz : z ^ 2 + z + 1 = 0) :
    ∀ e : Fin 3, 1 + z ^ (e : ℕ) + z ^ (2 * (e : ℕ)) = if e = 0 then 3 else 0 := by
  intro e
  have he : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases he with rfl | rfl | rfl
  · norm_num
  · norm_num
    linear_combination hz
  · norm_num [show (2 : Fin 3) ≠ 0 by decide]
    linear_combination (z ^ 2 - z + 1) * hz

/-- At the white-noise coefficient, nonnegative witness expectation forces
the inverse-image threshold. Equality makes any larger weight negative. -/
theorem inverse_threshold {D q p : ℝ} (hD : 0 < D)
    (hq : 0 ≤ -((2 / (D + 2)) / 2) + (1 - 2 / (D + 2)) * q) :
    1 / D ≤ q ∧ (q = 1 / D → 2 / (D + 2) < p →
      -(p / 2) + (1 - p) * q < 0) := by
  have hd : 0 < D + 2 := by linarith
  constructor
  · have hq' := mul_nonneg (le_of_lt hd) hq
    have he : (D + 2) * (-((2 / (D + 2)) / 2) + (1 - 2 / (D + 2)) * q)
        = D * q - 1 := by
      field_simp
      ring
    rw [he] at hq'
    exact (div_le_iff₀ hD).2 (by nlinarith)
  · rintro rfl hp
    have h := (div_lt_iff₀ hd).1 hp
    by_contra! hn
    have hm := mul_nonneg (le_of_lt hD) hn
    have he : D * (-(p / 2) + (1 - p) * (1 / D)) = 1 - p * (D + 2) / 2 := by
      field_simp
      ring
    rw [he] at hm
    linarith

/-- Equality in the finite average used for the translated partners. -/
theorem finite_average_rigid {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → ℝ} {a : ℝ} (hl : ∀ i, a ≤ f i)
    (hs : (∑ i, f i) = (Fintype.card ι : ℝ) * a) :
    ∀ i, f i = a := by
  have hsum : (∑ i, (f i - a)) = 0 := by
    rw [Finset.sum_sub_distrib, hs]
    simp
  intro i
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ (Finset.univ : Finset ι)) => sub_nonneg.mpr (hl j))).1
    hsum i (Finset.mem_univ _)
  exact sub_eq_zero.mp h

/-- Equality at a supporting functional passes to each occupied summand. -/
theorem supporting_terms {ι : Type*} [Fintype ι] [DecidableEq ι] {p f : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i) (hs : (∑ i, p i * f i) = 0) :
    ∀ i, 0 < p i → f i = 0 := by
  intro i hi
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ (Finset.univ : Finset ι)) => mul_nonneg (hp j) (hf j))).1
    hs i (Finset.mem_univ _)
  exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hi)

/-- The minor of the sum of two product tensors, after taking two
coordinate functionals on each factor. -/
theorem pair_sum_minor {K : Type*} [CommRing K] (a b c d x y z w : K) :
    (a*x + c*z) * (b*y + d*w) - (a*y + c*w) * (b*x + d*z) =
      (a*d - b*c) * (x*w - y*z) := by
  ring

open Matrix

/-- The \(2×2\) real quaternion span used for purity on a rectangle. -/
noncomputable def quaternionMatrix (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ) + b*Complex.I, (c : ℂ) + d*Complex.I;
    -(c : ℂ) + d*Complex.I, (a : ℂ) - b*Complex.I]

/-- Every nonzero real quaternion combination has equal singular values. -/
theorem quaternion_gram (a b c d : ℝ) :
    quaternionMatrix a b c d * (quaternionMatrix a b c d).conjTranspose =
      ((a : ℂ)^2 + (b : ℂ)^2 + (c : ℂ)^2 + (d : ℂ)^2) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Mixing a point of a convex set with a positive weight of an interior
point produces an interior point. This is used on the trace-one affine
space after choosing an origin. -/
theorem blend_interior {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {S : Set E} (hs : Convex ℝ S) {x y : E} (hx : x ∈ S)
    (hy : y ∈ interior S) {p : ℝ} (hp : 0 ≤ p) (h1 : p < 1) :
    p • x + (1 - p) • y ∈ interior S := by
  exact hs.combo_self_interior_mem_interior hx hy hp (by linarith) (by ring)

/-- The topological propagation step, expressed on any connected time
domain. -/
theorem propagate {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {L : Set T} (closed : IsClosed L) (open_ : IsOpen L) {t0 : T}
    (initial : t0 ∈ L) : L = Set.univ :=
  IsClopen.eq_univ ⟨closed, open_⟩ ⟨t0, initial⟩

/-- The non-unital correction in the single-jump trace identity, with
both sides multiplied by two. -/
theorem lindblad_jump_trace {n : Type*} [Fintype n] [DecidableEq n]
    (W A : Matrix n n ℂ) {B : Matrix n n ℂ}
    (hW : W.conjTranspose = W) (hB : A.conjTranspose = B) :
    2 * trace (W * (A * W * B)) - trace (W * (B * A * W + W * (B * A))) =
    -trace ((W*A - A*W).conjTranspose * (W*A - A*W)) +
      trace ((W*W) * (A*B - B*A)) := by
  have h₂ : trace (W * (B * A * W)) = trace ((W * W) * (B * A)) := by
    simpa only [mul_assoc] using trace_mul_comm (W * (B * A)) W
  have h₃ : trace (W * (W * (B * A))) = trace ((W * W) * (B * A)) := by
    rw [mul_assoc]
  have h₄ : trace ((B*W) * (W*A)) = trace ((W*W) * (A*B)) := by
    simpa only [mul_assoc] using trace_mul_comm B (W * W * A)
  have h₅ : trace ((B*W) * (A*W)) = trace (W * (A*W*B)) := by
    simpa only [mul_assoc] using trace_mul_comm B (W * A * W)
  have h₆ : trace ((W*B) * (W*A)) = trace (W * (A*W*B)) := by
    simpa only [mul_assoc] using trace_mul_comm (W * B) (W * A)
  have h₇ : trace ((W*B) * (A*W)) = trace ((W * W) * (B * A)) := by
    simpa only [mul_assoc] using h₂
  simp only [conjTranspose_sub, conjTranspose_mul, hW, hB, mul_add, mul_sub, sub_mul,
    trace_add, trace_sub]
  rw [h₂, h₃, h₄, h₅, h₆, h₇]
  ring

end FTD

#print axioms FTD.schmidt_remainder
#print axioms FTD.phase_exponent
#print axioms FTD.third_root_filter
#print axioms FTD.inverse_threshold
#print axioms FTD.finite_average_rigid
#print axioms FTD.supporting_terms
#print axioms FTD.pair_sum_minor
#print axioms FTD.quaternion_gram
#print axioms FTD.blend_interior
#print axioms FTD.propagate
#print axioms FTD.lindblad_jump_trace
