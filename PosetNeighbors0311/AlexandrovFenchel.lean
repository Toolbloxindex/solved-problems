module

public import PosetNeighbors0311.MeasureTools
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Alexandrov-Fenchel Mixed-Volume Log-Concavity for Simple Polytopes

Self-contained derivation of the mixed-volume log-concavity inequality for full-dimensional
simple polytopes sharing a common normal fan, following the elementary hyperbolic-matrix
induction (Shenfeld-van Handel / Appendix A):

1. Hyperbolic symmetric matrix theorem via `Matrix.IsHermitian.eigenvectorBasis` and
   connected positive off-diagonal Perron max-ratio propagation.
2. Symmetric multilinear forms and finite-difference polarization (diagonal uniqueness on
   open sets).
3. Simple polytope families `SimpleSpec m N` in `ℝ^{m+1}`: normal-cone maximization,
   convex-hull representation, Minkowski addition, closedness under passing to facets
   `facetSpec`, first-derivative formula via orthogonal Fubini + FTC, Euler homogeneity
   volume polynomial, translation invariance, simplex-walk connectedness of the
   facet-ridge graph, 2D Brunn-Minkowski base case, and the Alexandrov-Fenchel induction.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter

namespace PosetNeighbors0311
namespace AlexandrovFenchel

open Classical

/-! ## Section 1: Elementary Euclidean Dot Product Helpers -/

/-- Standard Euclidean dot product on `Fin d → ℝ`. -/
def vdot {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ r : Fin d, x r * y r

lemma vdot_comm {d : ℕ} (x y : Fin d → ℝ) : vdot x y = vdot y x := by
  unfold vdot
  refine Finset.sum_congr rfl fun r _ => mul_comm _ _

lemma vdot_add_left {d : ℕ} (x y z : Fin d → ℝ) :
    vdot (x + y) z = vdot x z + vdot y z := by
  unfold vdot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by simp [add_mul]

lemma vdot_add_right {d : ℕ} (x y z : Fin d → ℝ) :
    vdot x (y + z) = vdot x y + vdot x z := by
  rw [vdot_comm, vdot_add_left, vdot_comm y x, vdot_comm z x]

lemma vdot_sub_left {d : ℕ} (x y z : Fin d → ℝ) :
    vdot (x - y) z = vdot x z - vdot y z := by
  unfold vdot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => by simp [sub_mul]

lemma vdot_sub_right {d : ℕ} (x y z : Fin d → ℝ) :
    vdot x (y - z) = vdot x y - vdot x z := by
  rw [vdot_comm, vdot_sub_left, vdot_comm y x, vdot_comm z x]

lemma vdot_smul_left {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    vdot (c • x) y = c * vdot x y := by
  unfold vdot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by simp [mul_assoc]

lemma vdot_smul_right {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    vdot x (c • y) = c * vdot x y := by
  rw [vdot_comm, vdot_smul_left, vdot_comm]

lemma vdot_zero_left {d : ℕ} (y : Fin d → ℝ) : vdot (0 : Fin d → ℝ) y = 0 := by
  simp [vdot]

lemma vdot_zero_right {d : ℕ} (x : Fin d → ℝ) : vdot x (0 : Fin d → ℝ) = 0 := by
  simp [vdot]

lemma vdot_sum_left {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℝ) (y : Fin d → ℝ) :
    vdot (∑ i ∈ s, f i) y = ∑ i ∈ s, vdot (f i) y := by
  induction s using Finset.induction_on with
  | empty => simp [vdot_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, vdot_add_left, ih, Finset.sum_insert ha]

lemma vdot_sum_right {d : ℕ} {ι : Type*} (s : Finset ι) (x : Fin d → ℝ) (f : ι → Fin d → ℝ) :
    vdot x (∑ i ∈ s, f i) = ∑ i ∈ s, vdot x (f i) := by
  rw [vdot_comm, vdot_sum_left]
  exact Finset.sum_congr rfl fun i _ => vdot_comm _ _

lemma vdot_self_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ vdot x x :=
  Finset.sum_nonneg fun r _ => mul_self_nonneg (x r)

lemma vdot_self_eq_zero {d : ℕ} {x : Fin d → ℝ} : vdot x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext r
    have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (x i))).mp h r
      (Finset.mem_univ r)
    exact mul_self_eq_zero.mp hr
  · rintro rfl
    exact vdot_zero_left 0

lemma vdot_eq_dotProduct {d : ℕ} (x y : Fin d → ℝ) : vdot x y = dotProduct x y := rfl

lemma vdot_single_left {d : ℕ} (r : Fin d) (y : Fin d → ℝ) :
    vdot (Pi.single r (1 : ℝ)) y = y r := by
  unfold vdot
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hbr; simp [Pi.single_eq_of_ne hbr]
  · intro h; exact absurd (Finset.mem_univ r) h

lemma vdot_single_right {d : ℕ} (x : Fin d → ℝ) (r : Fin d) :
    vdot x (Pi.single r (1 : ℝ)) = x r := by
  rw [vdot_comm, vdot_single_left]

lemma abs_vdot_le_of_unit {d : ℕ} {u v : Fin d → ℝ}
    (hu : vdot u u = 1) (hv : vdot v v = 1) : |vdot u v| ≤ 1 := by
  have h1 : 0 ≤ vdot (u - v) (u - v) := vdot_self_nonneg _
  have h2 : 0 ≤ vdot (u + v) (u + v) := vdot_self_nonneg _
  rw [vdot_sub_left, vdot_sub_right, vdot_sub_right, vdot_comm v u, hu, hv] at h1
  rw [vdot_add_left, vdot_add_right, vdot_add_right, vdot_comm v u, hu, hv] at h2
  rw [abs_le]
  constructor <;> linarith

lemma abs_vdot_lt_one_of_linIndep {d : ℕ} {u v : Fin d → ℝ}
    (hu : vdot u u = 1) (hv : vdot v v = 1)
    (hli : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0) :
    |vdot u v| < 1 := by
  have hle := abs_vdot_le_of_unit hu hv
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp heq with hpos | hneg
    · have h0 : vdot (u - v) (u - v) = 0 := by
        rw [vdot_sub_left, vdot_sub_right, vdot_sub_right, vdot_comm v u, hu, hv, hpos]
        ring
      have huv : u - v = 0 := vdot_self_eq_zero.mp h0
      have hcomb : (1 : ℝ) • u + (-1 : ℝ) • v = 0 := by
        ext r
        have hr := congr_fun huv r
        simp only [Pi.sub_apply, Pi.zero_apply] at hr
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linarith
      have := (hli 1 (-1) hcomb).1
      norm_num at this
    · have h0 : vdot (u + v) (u + v) = 0 := by
        rw [vdot_add_left, vdot_add_right, vdot_add_right, vdot_comm v u, hu, hv, hneg]
        ring
      have huv : u + v = 0 := vdot_self_eq_zero.mp h0
      have hcomb : (1 : ℝ) • u + (1 : ℝ) • v = 0 := by simpa using huv
      have := (hli 1 1 hcomb).1
      norm_num at this

/-- Continuous linear functional `z ↦ vdot u z`. -/
noncomputable def vdotCLM {d : ℕ} (u : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := vdot u
      map_add' := fun x y => vdot_add_right u x y
      map_smul' := fun c x => by simp [vdot_smul_right] }

@[simp] lemma vdotCLM_apply {d : ℕ} (u z : Fin d → ℝ) : vdotCLM u z = vdot u z := rfl

lemma continuous_vdot_right {d : ℕ} (u : Fin d → ℝ) : Continuous (vdot u) :=
  (vdotCLM u).continuous

/-- Every linear functional on `Fin d → ℝ` is `vdot c` for some `c : Fin d → ℝ`. -/
lemma linearMap_eq_vdot {d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] ℝ) :
    ∃ c : Fin d → ℝ, ∀ z, L z = vdot c z := by
  refine ⟨fun r => L (Pi.single r 1), fun z => ?_⟩
  have hz : z = ∑ r : Fin d, z r • Pi.single r (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz]
  rw [map_sum]
  unfold vdot
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-! ## Section 2: Hyperbolic Symmetric Matrix Theorem -/

/-- A symmetric matrix `A` with nonnegative off-diagonal entries, connected positive
off-diagonal graph, positive eigenvector `w` with eigenvalue `1`, and quadratic bound
`y^T A y ≤ ‖A y‖^2` has at most one positive eigenvalue (in fact, `1` with multiplicity `1`,
and all other eigenvalues `≤ 0`). -/
theorem hyperbolic_symmetric_matrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsHermitian)
    (hoff : ∀ i j : Fin N, i ≠ j → 0 ≤ A i j)
    (hconn : ∀ i j : Fin N, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < A a b) i j)
    (w : Fin N → ℝ) (hw_pos : ∀ i, 0 < w i) (hAw : A *ᵥ w = w)
    (hquad : ∀ y : Fin N → ℝ, dotProduct y (A *ᵥ y) ≤ dotProduct (A *ᵥ y) (A *ᵥ y)) :
    ∀ x y : Fin N → ℝ, 0 < dotProduct y (A *ᵥ y) →
      dotProduct x (A *ᵥ x) * dotProduct y (A *ᵥ y) ≤ (dotProduct x (A *ᵥ y)) ^ 2 := by
  -- Step 1: Any eigenvalue `μ > 0` with nonzero eigenvector `v` must satisfy `μ = 1`
  -- and `v = c • w` for some `c ≠ 0`.
  have heig_char : ∀ (μ : ℝ) (v : Fin N → ℝ),
      A *ᵥ v = μ • v → v ≠ 0 → 0 < μ → μ = 1 ∧ ∃ c : ℝ, v = c • w := by
    intro μ v hAv hvne hμpos
    -- From `hquad`, `μ * (v · v) ≤ μ^2 * (v · v)`, so `1 ≤ μ`.
    have hvv_pos : 0 < dotProduct v v := by
      rcases lt_or_eq_of_le (vdot_self_nonneg v) with hlt | heq
      · exact hlt
      · exact absurd (vdot_self_eq_zero.mp heq.symm) hvne
    have hq := hquad v
    simp only [hAv, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hq
    have hμ_ge1 : 1 ≤ μ := by
      have : μ * dotProduct v v ≤ μ * (μ * dotProduct v v) := hq
      nlinarith [mul_pos hμpos hvv_pos]
    -- Flip sign of `v` so `∃ i, 0 < v i`.
    suffices hpos_case : ∀ (u : Fin N → ℝ), A *ᵥ u = μ • u → (∃ i, 0 < u i) →
        μ = 1 ∧ ∃ c : ℝ, u = c • w by
      by_cases hex : ∃ i, 0 < v i
      · exact hpos_case v hAv hex
      · push Not at hex
        have hex_neg : ∃ i, 0 < (-v) i := by
          by_contra hall
          push Not at hall
          apply hvne
          ext i
          have h1 := hex i
          have h2 := hall i
          simp only [Pi.neg_apply] at h2
          simp only [Pi.zero_apply]
          linarith
        have hAneg : A *ᵥ (-v) = μ • (-v) := by
          rw [Matrix.mulVec_neg, hAv, smul_neg]
        obtain ⟨hμ1, c, hc⟩ := hpos_case (-v) hAneg hex_neg
        refine ⟨hμ1, -c, ?_⟩
        ext i
        have := congr_fun hc i
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        linarith
    intro u hAu ⟨i_pos, hi_pos⟩
    have hNne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i_pos, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => u i / w i) hNne
    set M : ℝ := u i₀ / w i₀
    have hM_pos : 0 < M := lt_of_lt_of_le (div_pos hi_pos (hw_pos i_pos))
      (hi₀_max i_pos (Finset.mem_univ _))
    have hu_le : ∀ j : Fin N, u j ≤ M * w j := fun j =>
      (div_le_iff₀ (hw_pos j)).mp (hi₀_max j (Finset.mem_univ _))
    have hui₀ : u i₀ = M * w i₀ := by
      dsimp only [M]; field_simp [(hw_pos i₀).ne']
    -- Compare `(A *ᵥ u) i₀` with `M * (A *ᵥ w) i₀ = M * w i₀`.
    have hrow_diff :
        M * w i₀ - μ * (M * w i₀) =
          ∑ j ∈ Finset.univ.erase i₀, A i₀ j * (M * w j - u j) := by
      have h1 : (A *ᵥ u) i₀ = μ * (M * w i₀) := by
        have := congr_fun hAu i₀
        simpa [Pi.smul_apply, smul_eq_mul, hui₀] using this
      have h2 : (A *ᵥ w) i₀ = w i₀ := congr_fun hAw i₀
      have h3 : (A *ᵥ u) i₀ = A i₀ i₀ * u i₀ + ∑ j ∈ Finset.univ.erase i₀, A i₀ j * u j := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h4 : (A *ᵥ w) i₀ = A i₀ i₀ * w i₀ + ∑ j ∈ Finset.univ.erase i₀, A i₀ j * w j := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      rw [← h1, ← h2, h3, h4, hui₀, mul_add, Finset.mul_sum]
      rw [show M * (A i₀ i₀ * w i₀) + ∑ x ∈ Finset.univ.erase i₀, M * (A i₀ x * w x) -
          (A i₀ i₀ * (M * w i₀) + ∑ x ∈ Finset.univ.erase i₀, A i₀ x * u x) =
        (∑ x ∈ Finset.univ.erase i₀, M * (A i₀ x * w x)) -
          (∑ x ∈ Finset.univ.erase i₀, A i₀ x * u x) by ring]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, A i₀ j * (M * w j - u j) :=
      Finset.sum_nonneg fun j hj =>
        mul_nonneg (hoff i₀ j (Finset.ne_of_mem_erase hj).symm) (sub_nonneg.mpr (hu_le j))
    have hμ_le1 : μ ≤ 1 := by
      have hmw_pos : 0 < M * w i₀ := mul_pos hM_pos (hw_pos i₀)
      nlinarith
    have hμ1 : μ = 1 := le_antisymm hμ_le1 hμ_ge1
    -- Now propagate `u a = M * w a` along positive off-diagonal edges.
    have hstep : ∀ a b : Fin N, u a = M * w a → a ≠ b → 0 < A a b → u b = M * w b := by
      intro a b hua hab hAab
      have hdiff_a : ∑ j ∈ Finset.univ.erase a, A a j * (M * w j - u j) = 0 := by
        have h1 : (A *ᵥ u) a = M * w a := by
          have := congr_fun hAu a
          simpa [hμ1, hua] using this
        have h2 : (A *ᵥ w) a = w a := congr_fun hAw a
        have h3 : (A *ᵥ u) a = A a a * u a + ∑ j ∈ Finset.univ.erase a, A a j * u j := by
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have h4 : (A *ᵥ w) a = A a a * w a + ∑ j ∈ Finset.univ.erase a, A a j * w j := by
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have h5 : M * (A *ᵥ w) a - (A *ᵥ u) a = 0 := by rw [h1, h2]; ring
        rw [h3, h4, hua, mul_add, Finset.mul_sum] at h5
        have h6 : (∑ j ∈ Finset.univ.erase a, M * (A a j * w j)) -
            (∑ j ∈ Finset.univ.erase a, A a j * u j) = 0 := by linarith
        rw [← Finset.sum_sub_distrib] at h6
        convert h6 using 1
        refine Finset.sum_congr rfl fun j _ => by ring
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
        mul_nonneg (hoff a j (Finset.ne_of_mem_erase hj).symm) (sub_nonneg.mpr (hu_le j)))).mp
        hdiff_a b (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
      rcases mul_eq_zero.mp hterm with hzero | hsub
      · linarith
      · linarith
    have hall_eq : ∀ j : Fin N, u j = M * w j := by
      intro j
      induction hconn i₀ j with
      | refl => exact hui₀
      | @tail b c _ hbc ih => exact hstep b c ih hbc.1 hbc.2
    exact ⟨hμ1, M, funext hall_eq⟩
  -- Step 2: Use the orthonormal eigenbasis of `A` to conclude at most one positive eigenvalue.
  let eb := hA.eigenvectorBasis
  let ev := hA.eigenvalues
  have hev_unique : ∀ r₁ r₂ : Fin N, 0 < ev r₁ → 0 < ev r₂ → r₁ = r₂ := by
    intro r₁ r₂ hr₁ hr₂
    by_contra hne
    have hv₁_ne : (⇑(eb r₁) : Fin N → ℝ) ≠ 0 := by
      intro h0
      have hnorm : ‖eb r₁‖ = 1 := eb.orthonormal.1 r₁
      have : eb r₁ = 0 := by
        ext i; exact congr_fun h0 i
      rw [this, norm_zero] at hnorm
      norm_num at hnorm
    have hv₂_ne : (⇑(eb r₂) : Fin N → ℝ) ≠ 0 := by
      intro h0
      have hnorm : ‖eb r₂‖ = 1 := eb.orthonormal.1 r₂
      have : eb r₂ = 0 := by
        ext i; exact congr_fun h0 i
      rw [this, norm_zero] at hnorm
      norm_num at hnorm
    obtain ⟨_, c₁, hc₁⟩ := heig_char (ev r₁) (⇑(eb r₁)) (hA.mulVec_eigenvectorBasis r₁) hv₁_ne hr₁
    obtain ⟨_, c₂, hc₂⟩ := heig_char (ev r₂) (⇑(eb r₂)) (hA.mulVec_eigenvectorBasis r₂) hv₂_ne hr₂
    have horth : @inner ℝ _ _ (eb r₁) (eb r₂) = 0 := eb.orthonormal.2 hne
    have hinner_eq : @inner ℝ _ _ (eb r₁) (eb r₂) = ∑ i : Fin N, (⇑(eb r₂) i) * (⇑(eb r₁) i) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [hinner_eq] at horth
    have hsum_eq : ∑ i : Fin N, (⇑(eb r₂) i) * (⇑(eb r₁) i) = c₁ * c₂ * ∑ i : Fin N, (w i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := congr_fun hc₁ i
      have h2 := congr_fun hc₂ i
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2]; ring
    rw [hsum_eq] at horth
    have hwsq_pos : 0 < ∑ i : Fin N, (w i) ^ 2 := by
      have : 0 < (w r₁) ^ 2 := sq_pos_of_pos (hw_pos r₁)
      exact lt_of_lt_of_le this
        (Finset.single_le_sum (fun i _ => sq_nonneg (w i)) (Finset.mem_univ r₁))
    have hc1ne : c₁ ≠ 0 := by
      rintro rfl; apply hv₁_ne; simpa using hc₁
    have hc2ne : c₂ ≠ 0 := by
      rintro rfl; apply hv₂_ne; simpa using hc₂
    have hprod_ne : c₁ * c₂ * ∑ i : Fin N, (w i) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc1ne hc2ne) hwsq_pos.ne'
    exact hprod_ne horth
  -- Spectral expansion of `dotProduct v (A *ᵥ v)` in `eb`.
  have hspec_quad : ∀ v : Fin N → ℝ,
      dotProduct v (A *ᵥ v) = ∑ r : Fin N, ev r * (dotProduct (⇑(eb r)) v) ^ 2 := by
    intro v
    let vE : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 v
    have hrepr : vE = ∑ r : Fin N, (@inner ℝ _ _ (eb r) vE) • eb r :=
      (eb.sum_repr' vE).symm
    have hinner_v : ∀ r : Fin N, @inner ℝ _ _ (eb r) vE = dotProduct (⇑(eb r)) v := by
      intro r
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, vE]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hv_eq : v = ∑ r : Fin N, dotProduct (⇑(eb r)) v • (⇑(eb r) : Fin N → ℝ) := by
      ext i
      have := congr_fun (congr_arg WithLp.ofLp hrepr) i
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, hinner_v, vE] at this ⊢
      exact this
    have hAv_eq : A *ᵥ v = ∑ r : Fin N, (ev r * dotProduct (⇑(eb r)) v) • (⇑(eb r) : Fin N → ℝ) := by
      conv_lhs => rw [hv_eq]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis r, smul_smul, mul_comm]
    rw [hAv_eq, dotProduct_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm v (⇑(eb r))]
    ring
  -- Step 3: Prove the hyperbolic inequality for all `x, y` with `y^T A y > 0`.
  intro x y hypos
  set α : ℝ := dotProduct x (A *ᵥ y) / dotProduct y (A *ᵥ y)
  set z : Fin N → ℝ := x - α • y
  have hT : Aᵀ = A := by
    ext i j
    have := congr_fun (congr_fun hA i) j
    simpa [Matrix.conjTranspose_apply] using this
  have hsym : dotProduct y (A *ᵥ x) = dotProduct x (A *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
  have hzy : dotProduct z (A *ᵥ y) = 0 := by
    dsimp only [z, α]
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    field_simp [hypos.ne']
    ring
  have hyz : dotProduct y (A *ᵥ z) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm, hzy]
  have hzz_le : dotProduct z (A *ᵥ z) ≤ 0 := by
    by_contra hzz_pos
    push Not at hzz_pos
    -- Since `y^T A y > 0`, there exists `r₀` with `ev r₀ > 0` and `dot (eb r₀) y ≠ 0`.
    have hy_spec := hspec_quad y
    have hex_r0 : ∃ r₀ : Fin N, 0 < ev r₀ := by
      by_contra hall
      push Not at hall
      have hle : ∑ r : Fin N, ev r * (dotProduct (⇑(eb r)) y) ^ 2 ≤ 0 :=
        Finset.sum_nonpos fun r _ => mul_nonpos_of_nonpos_of_nonneg (hall r) (sq_nonneg _)
      linarith
    obtain ⟨r₀, hr₀_pos⟩ := hex_r0
    have hother_le : ∀ r : Fin N, r ≠ r₀ → ev r ≤ 0 := by
      intro r hr
      by_contra hpos
      push Not at hpos
      exact hr (hev_unique r r₀ hpos hr₀_pos)
    set cy : ℝ := dotProduct (⇑(eb r₀)) y
    set cz : ℝ := dotProduct (⇑(eb r₀)) z
    have hcy_ne : cy ≠ 0 := by
      intro hcy0
      have hle : ∑ r : Fin N, ev r * (dotProduct (⇑(eb r)) y) ^ 2 ≤ 0 := by
        refine Finset.sum_nonpos fun r _ => ?_
        by_cases hr : r = r₀
        · subst hr; simp [cy] at hcy0; simp [hcy0]
        · exact mul_nonpos_of_nonpos_of_nonneg (hother_le r hr) (sq_nonneg _)
      linarith
    set p : Fin N → ℝ := cz • y - cy • z
    have hp_r0 : dotProduct (⇑(eb r₀)) p = 0 := by
      dsimp only [p, cy, cz]
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hp_le : dotProduct p (A *ᵥ p) ≤ 0 := by
      rw [hspec_quad p]
      refine Finset.sum_nonpos fun r _ => ?_
      by_cases hr : r = r₀
      · subst hr; simp [hp_r0]
      · exact mul_nonpos_of_nonpos_of_nonneg (hother_le r hr) (sq_nonneg _)
    have hp_pos : 0 < dotProduct p (A *ᵥ p) := by
      dsimp only [p]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
        sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct]
      simp only [smul_eq_mul, hzy, hyz, mul_zero, sub_zero, zero_sub]
      have h1 : 0 ≤ cz ^ 2 * dotProduct y (A *ᵥ y) := mul_nonneg (sq_nonneg _) (le_of_lt hypos)
      have h2 : 0 < cy ^ 2 * dotProduct z (A *ᵥ z) := mul_pos (sq_pos_of_ne_zero hcy_ne) hzz_pos
      nlinarith
    linarith
  -- Expand `z^T A z = x^T A x - (x^T A y)^2 / (y^T A y) ≤ 0`.
  have hzz_eq : dotProduct z (A *ᵥ z) =
      dotProduct x (A *ᵥ x) - (dotProduct x (A *ᵥ y)) ^ 2 / dotProduct y (A *ᵥ y) := by
    dsimp only [z, α]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsym]
    field_simp [hypos.ne']
    ring
  rw [hzz_eq] at hzz_le
  have hsub : dotProduct x (A *ᵥ x) ≤ (dotProduct x (A *ᵥ y)) ^ 2 / dotProduct y (A *ᵥ y) := by
    linarith
  exact (le_div_iff₀ hypos).mp hsub

/-! ## Section 3: Symmetric Multilinear Forms and Diagonal Uniqueness -/

/-- A symmetric `k`-linear real-valued form on `Fin N → ℝ`. -/
structure SymMultilinear (k N : ℕ) where
  toFun : (Fin k → (Fin N → ℝ)) → ℝ
  map_add : ∀ (i : Fin k) (xs : Fin k → (Fin N → ℝ)) (x y : Fin N → ℝ),
    toFun (Function.update xs i (x + y)) =
      toFun (Function.update xs i x) + toFun (Function.update xs i y)
  map_smul : ∀ (i : Fin k) (xs : Fin k → (Fin N → ℝ)) (c : ℝ) (x : Fin N → ℝ),
    toFun (Function.update xs i (c • x)) = c * toFun (Function.update xs i x)
  symm : ∀ (σ : Equiv.Perm (Fin k)) (xs : Fin k → (Fin N → ℝ)),
    toFun (xs ∘ σ) = toFun xs

namespace SymMultilinear

lemma map_zero {k N : ℕ} (F : SymMultilinear k N) (i : Fin k) (xs : Fin k → (Fin N → ℝ)) :
    F.toFun (Function.update xs i 0) = 0 := by
  have h := F.map_smul i xs 0 0
  simp only [zero_smul, zero_mul] at h
  exact h

lemma map_sub {k N : ℕ} (F : SymMultilinear k N) (i : Fin k) (xs : Fin k → (Fin N → ℝ))
    (x y : Fin N → ℝ) :
    F.toFun (Function.update xs i (x - y)) =
      F.toFun (Function.update xs i x) - F.toFun (Function.update xs i y) := by
  have h1 : x - y = x + (-1 : ℝ) • y := by ext r; simp; ring
  rw [h1, F.map_add, F.map_smul]
  ring

lemma map_sum {k N : ℕ} {ι : Type*} (F : SymMultilinear k N) (i : Fin k)
    (xs : Fin k → (Fin N → ℝ)) (s : Finset ι) (g : ι → (Fin N → ℝ)) :
    F.toFun (Function.update xs i (∑ a ∈ s, g a)) =
      ∑ a ∈ s, F.toFun (Function.update xs i (g a)) := by
  induction s using Finset.induction_on with
  | empty => simp [F.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, F.map_add, ih, Finset.sum_insert ha]

lemma expand_all_sum {k N : ℕ} {ι : Type*} (F : SymMultilinear k N)
    (s : Fin k → Finset ι) (g : Fin k → ι → (Fin N → ℝ)) :
    F.toFun (fun r => ∑ a ∈ s r, g r a) =
      ∑ φ ∈ Fintype.piFinset s, F.toFun (fun r => g r (φ r)) := by
  have hT : ∀ (T : Finset (Fin k)) (xs : Fin k → (Fin N → ℝ)),
      F.toFun (fun r => if r ∈ T then ∑ a ∈ s r, g r a else xs r) =
        ∑ φ ∈ (Fintype.piFinset fun r : T => s r.1),
          F.toFun (fun r => if hr : r ∈ T then g r (φ ⟨r, hr⟩) else xs r) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro xs
      simp
    | @insert i T hi ih =>
      intro xs
      have hupd : (fun r => if r ∈ insert i T then ∑ a ∈ s r, g r a else xs r) =
          Function.update (fun r => if r ∈ T then ∑ a ∈ s r, g r a else xs r) i
            (∑ a ∈ s i, g i a) := by
        ext r
        by_cases hri : r = i
        · subst hri; simp
        · simp [Finset.mem_insert, hri]
      rw [hupd, F.map_sum]
      have hstep : ∀ a ∈ s i,
          F.toFun (Function.update (fun r => if r ∈ T then ∑ b ∈ s r, g r b else xs r) i (g i a)) =
            ∑ ψ ∈ (Fintype.piFinset fun r : T => s r.1),
              F.toFun (fun r => if hr : r ∈ insert i T then
                if hri : r = i then g i a
                else g r (ψ ⟨r, (Finset.mem_insert.mp hr).resolve_left hri⟩)
              else xs r) := by
        intro a _
        have hEq : Function.update (fun r => if r ∈ T then ∑ b ∈ s r, g r b else xs r) i (g i a) =
            (fun r => if r ∈ T then ∑ b ∈ s r, g r b else Function.update xs i (g i a) r) := by
          ext r
          by_cases hri : r = i
          · subst hri; simp [hi]
          · simp [Function.update_of_ne hri]
        rw [hEq, ih (Function.update xs i (g i a))]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        congr 1; ext r
        by_cases hri : r = i
        · subst hri; simp [hi]
        · by_cases hrT : r ∈ T
          · simp [hrT, hri, Finset.mem_insert]
          · simp [hrT, hri, Finset.mem_insert]
      rw [Finset.sum_congr rfl hstep]
      -- Reindex `∑ a ∈ s i, ∑ ψ ∈ piFinset T` to `piFinset (insert i T)`.
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => fun r : ↥(insert i T) =>
          if hri : r.1 = i then p.1
          else p.2 ⟨r.1, (Finset.mem_insert.mp r.2).resolve_left hri⟩)
        ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Fintype.mem_piFinset] at hp ⊢
        intro r
        by_cases hri : r.1 = i
        · simp only [hri, ↓reduceDIte]; exact hp.1
        · simp only [hri, ↓reduceDIte]; exact hp.2 ⟨r.1, (Finset.mem_insert.mp r.2).resolve_left hri⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_sigma, Fintype.mem_piFinset] at hp₁ hp₂
        have h1 : p₁.1 = p₂.1 := by
          have := congr_fun heq ⟨i, Finset.mem_insert_self i T⟩
          simpa using this
        have h2 : p₁.2 = p₂.2 := by
          ext r
          have hri : r.1 ≠ i := fun h => hi (h ▸ r.2)
          have := congr_fun heq ⟨r.1, Finset.mem_insert_of_mem r.2⟩
          simpa [hri] using this
        exact Sigma.ext h1 (heq_of_eq h2)
      · intro φ hφ
        rw [Fintype.mem_piFinset] at hφ
        refine ⟨⟨φ ⟨i, Finset.mem_insert_self i T⟩,
          fun r : T => φ ⟨r.1, Finset.mem_insert_of_mem r.2⟩⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Fintype.mem_piFinset]
          exact ⟨hφ ⟨i, Finset.mem_insert_self i T⟩, fun r => hφ ⟨r.1, Finset.mem_insert_of_mem r.2⟩⟩
        · ext r
          by_cases hri : r.1 = i
          · simp only [hri, ↓reduceDIte]
            congr 1; exact Subtype.ext hri.symm
          · simp only [hri, ↓reduceDIte]
      · intro p _
        congr 1; ext r
        by_cases hr : r ∈ insert i T
        · by_cases hri : r = i
          · subst hri; simp
          · simp [hr, hri]
        · simp [hr]
  have huniv := hT Finset.univ (fun _ => 0)
  simp only [Finset.mem_univ, ↓reduceIte, ↓reduceDIte] at huniv
  rw [huniv]
  refine Finset.sum_bij (fun φ _ r => φ ⟨r, Finset.mem_univ r⟩) ?_ ?_ ?_ ?_
  · intro φ hφ
    rw [Fintype.mem_piFinset] at hφ ⊢
    intro r; exact hφ ⟨r, Finset.mem_univ r⟩
  · intro φ₁ _ φ₂ _ heq
    ext ⟨r, _⟩; exact congr_fun heq r
  · intro φ hφ
    rw [Fintype.mem_piFinset] at hφ
    refine ⟨fun r => φ r.1, ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro r; exact hφ r.1
  · intro _ _; rfl

/-- Binomial expansion of `F(h + t • d, ..., h + t • d)` for a symmetric `k`-linear form. -/
lemma diag_add_smul {k N : ℕ} (F : SymMultilinear k N) (h d : Fin N → ℝ) (t : ℝ) :
    F.toFun (fun _ => h + t • d) =
      ∑ j : Fin (k + 1), ((k.choose j.val : ℝ) * t ^ j.val) *
        F.toFun (fun r => if r.val < j.val then d else h) := by
  -- Expand each of the `k` slots as `∑ b : Bool, if b then t • d else h`.
  have hslot : (fun _ : Fin k => h + t • d) =
      (fun _ : Fin k => ∑ b ∈ (Finset.univ : Finset Bool), if b then t • d else h) := by
    ext r i
    simp [add_comm]
  rw [hslot, F.expand_all_sum]
  -- Group `φ : Fin k → Bool` by the number `j = (Finset.univ.filter (fun r => φ r = true)).card`.
  have hpi : Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset Bool)) = Finset.univ := by
    ext φ; simp [Fintype.mem_piFinset]
  rw [hpi]
  have hpull : ∀ φ : Fin k → Bool,
      F.toFun (fun r => if φ r then t • d else h) =
        t ^ (Finset.univ.filter (fun r => φ r = true)).card *
          F.toFun (fun r => if r.val < (Finset.univ.filter (fun r => φ r = true)).card then d else h) := by
    intro φ
    set S := Finset.univ.filter (fun r => φ r = true)
    set j := S.card
    -- First pull out `t` from each slot `r ∈ S`.
    have hsc : ∀ (T : Finset (Fin k)) (xs : Fin k → (Fin N → ℝ)),
        F.toFun (fun r => if r ∈ T then t • xs r else xs r) = t ^ T.card * F.toFun xs := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro xs; simp
      | @insert a T ha ih =>
        intro xs
        have hupd : (fun r => if r ∈ insert a T then t • xs r else xs r) =
            Function.update (fun r => if r ∈ T then t • xs r else xs r) a (t • xs a) := by
          ext r
          by_cases hra : r = a
          · subst hra; simp
          · simp [Finset.mem_insert, hra]
        rw [hupd, F.map_smul, Finset.card_insert_of_notMem ha, pow_succ']
        have hrest : Function.update (fun r => if r ∈ T then t • xs r else xs r) a (xs a) =
            (fun r => if r ∈ T then t • xs r else xs r) := by
          ext r
          by_cases hra : r = a
          · subst hra; simp [ha]
          · simp [hra]
        rw [hrest, ih, mul_assoc]
    have h1 : (fun r => if φ r then t • d else h) =
        (fun r => if r ∈ S then t • (if r ∈ S then d else h) else (if r ∈ S then d else h)) := by
      ext r
      by_cases hr : φ r = true
      · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
        simp [hr, hrS]
      · have hrS : r ∉ S := by simp [S, hr]
        have hrf : φ r = false := Bool.eq_false_iff.mpr hr
        simp [hrf, hrS]
    rw [h1, hsc S (fun r => if r ∈ S then d else h)]
    congr 1
    -- Permute `S` to `{r : Fin k | r.val < j}`.
    let L : Finset (Fin k) := Finset.univ.filter (fun r => r.val < j)
    have hL_card : L.card = j := by
      have hjle : j ≤ k := by
        simpa [j] using S.card_le_univ
      have : L.card = (Finset.range j).card := by
        refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
        · intro r hr; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact Finset.mem_range.mpr hr
        · intro r₁ _ r₂ _ h; exact Fin.ext h
        · intro n hn
          rw [Finset.mem_range] at hn
          exact ⟨⟨n, lt_of_lt_of_le hn hjle⟩, by simp [L, hn], rfl⟩
      rw [this, Finset.card_range]
    have he1 : Nonempty (S ≃ L) :=
      Fintype.card_eq.mp (by simp [hL_card, j])
    have he2 : Nonempty (↥(Sᶜ : Finset (Fin k)) ≃ ↥(Lᶜ : Finset (Fin k))) :=
      Fintype.card_eq.mp (by simp [hL_card, j])
    obtain ⟨e1⟩ := he1
    obtain ⟨e2⟩ := he2
    let σ : Equiv.Perm (Fin k) :=
      { toFun := fun r => if hr : r ∈ L then (e1.symm ⟨r, hr⟩).1
          else (e2.symm ⟨r, Finset.mem_compl.mpr hr⟩).1
        invFun := fun r => if hr : r ∈ S then (e1 ⟨r, hr⟩).1
          else (e2 ⟨r, Finset.mem_compl.mpr hr⟩).1
        left_inv := fun r => by
          by_cases hr : r ∈ L
          · have hmem : (e1.symm ⟨r, hr⟩).1 ∈ S := (e1.symm ⟨r, hr⟩).2
            simp only [hr, ↓reduceDIte, hmem]
            exact congr_arg Subtype.val (e1.apply_symm_apply ⟨r, hr⟩)
          · have hnot : (e2.symm ⟨r, Finset.mem_compl.mpr hr⟩).1 ∉ S :=
              Finset.mem_compl.mp (e2.symm ⟨r, Finset.mem_compl.mpr hr⟩).2
            simp only [hr, ↓reduceDIte, hnot]
            exact congr_arg Subtype.val (e2.apply_symm_apply ⟨r, Finset.mem_compl.mpr hr⟩)
        right_inv := fun r => by
          by_cases hr : r ∈ S
          · have hmem : (e1 ⟨r, hr⟩).1 ∈ L := (e1 ⟨r, hr⟩).2
            simp only [hr, ↓reduceDIte, hmem]
            exact congr_arg Subtype.val (e1.symm_apply_apply ⟨r, hr⟩)
          · have hnot : (e2 ⟨r, Finset.mem_compl.mpr hr⟩).1 ∉ L :=
              Finset.mem_compl.mp (e2 ⟨r, Finset.mem_compl.mpr hr⟩).2
            simp only [hr, ↓reduceDIte, hnot]
            exact congr_arg Subtype.val (e2.symm_apply_apply ⟨r, Finset.mem_compl.mpr hr⟩) }
    rw [← F.symm σ]
    congr 1; ext r
    by_cases hr : r.val < j
    · have hrL : r ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      have hσ : σ r ∈ S := by
        change (if hr' : r ∈ L then (e1.symm ⟨r, hr'⟩).1 else _) ∈ S
        simp only [hrL, ↓reduceDIte]
        exact (e1.symm ⟨r, hrL⟩).2
      simp [Function.comp, hr, hσ]
    · have hrL : r ∉ L := by simp [L, hr]
      have hσ : σ r ∉ S := by
        change (if hr' : r ∈ L then (e1.symm ⟨r, hr'⟩).1 else _) ∉ S
        simp only [hrL, ↓reduceDIte]
        exact Finset.mem_compl.mp (e2.symm ⟨r, Finset.mem_compl.mpr hrL⟩).2
      simp [Function.comp, hr, hσ]
  simp_rw [hpull]
  -- Now partition `Finset.univ : Finset (Fin k → Bool)` by `j.val = card (filter true)`.
  have hpart : ∀ j : Fin (k + 1),
      ((Finset.univ : Finset (Fin k → Bool)).filter
        (fun φ => (Finset.univ.filter (fun r => φ r = true)).card = j.val)).card =
        k.choose j.val := by
    intro j
    calc ((Finset.univ : Finset (Fin k → Bool)).filter
          (fun φ => (Finset.univ.filter (fun r => φ r = true)).card = j.val)).card
        = (Finset.powersetCard j.val (Finset.univ : Finset (Fin k))).card := by
          refine Finset.card_bij (fun φ _ => Finset.univ.filter (fun r => φ r = true)) ?_ ?_ ?_
          · intro φ hφ
            rw [Finset.mem_filter] at hφ
            exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hφ.2⟩
          · intro φ₁ _ φ₂ _ heq
            ext r
            have hr : r ∈ Finset.univ.filter (fun r => φ₁ r = true) ↔
                r ∈ Finset.univ.filter (fun r => φ₂ r = true) := by rw [heq]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            cases h1 : φ₁ r <;> cases h2 : φ₂ r <;> simp_all
          · intro S hS
            rw [Finset.mem_powersetCard] at hS
            refine ⟨fun r => decide (r ∈ S), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
              convert hS.2 using 2
              ext r; simp
            · ext r; simp
      _ = (Finset.univ : Finset (Fin k)).card.choose j.val := Finset.card_powersetCard _ _
      _ = k.choose j.val := by rw [Finset.card_fin]
  let cnt : (Fin k → Bool) → Fin (k + 1) := fun φ =>
    ⟨(Finset.univ.filter (fun r => φ r = true)).card,
      Nat.lt_succ_of_le (by simpa using (Finset.univ.filter (fun r => φ r = true)).card_le_univ)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := cnt) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcongr : ∑ φ ∈ Finset.univ.filter (fun φ : Fin k → Bool => cnt φ = j),
      t ^ (Finset.univ.filter (fun r => φ r = true)).card *
        F.toFun (fun r => if r.val < (Finset.univ.filter (fun r => φ r = true)).card then d else h) =
      ∑ _φ ∈ Finset.univ.filter (fun φ : Fin k → Bool =>
        (Finset.univ.filter (fun r => φ r = true)).card = j.val),
      t ^ j.val * F.toFun (fun r => if r.val < j.val then d else h) := by
    refine Finset.sum_congr ?_ ?_
    · ext φ; simp [cnt, Fin.ext_iff]
    · intro φ hφ
      rw [Finset.mem_filter] at hφ
      rw [hφ.2]
  rw [hcongr, Finset.sum_const, hpart j, nsmul_eq_mul]
  ring

/-- Derivative of the diagonal `t ↦ F(h + t • d, ..., h + t • d)` at `t = 0`. -/
lemma hasDerivAt_diag_add_smul {k N : ℕ} (F : SymMultilinear (k + 1) N)
    (h d : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ => F.toFun (fun _ => h + t • d))
      (((k + 1 : ℕ) : ℝ) * F.toFun (fun r => if r.val = 0 then d else h)) 0 := by
  have hfn : (fun t : ℝ => F.toFun (fun _ => h + t • d)) =
      (fun t : ℝ => ∑ j : Fin (k + 2),
        ((k + 1).choose j.val : ℝ) * F.toFun (fun r => if r.val < j.val then d else h) * t ^ j.val) := by
    ext t
    rw [F.diag_add_smul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfn]
  have hd : HasDerivAt
      (fun t : ℝ => ∑ j : Fin (k + 2),
        ((k + 1).choose j.val : ℝ) * F.toFun (fun r => if r.val < j.val then d else h) * t ^ j.val)
      (∑ j : Fin (k + 2),
        ((k + 1).choose j.val : ℝ) * F.toFun (fun r => if r.val < j.val then d else h) *
          ((j.val : ℝ) * (0 : ℝ) ^ (j.val - 1))) 0 := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hasDerivAt_pow j.val (0 : ℝ)).const_mul
        (((k + 1).choose j.val : ℝ) * F.toFun (fun r => if r.val < j.val then d else h))
  convert hd using 1
  rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (k + 2))]
  · have hchoose : (k + 1).choose 1 = k + 1 := Nat.choose_one_right (k + 1)
    simp only [hchoose, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
    congr 2; ext r
    have : r.val < 1 ↔ r.val = 0 := by omega
    simp [this]
  · intro j _ hj
    by_cases h0 : j.val = 0
    · simp [h0]
    · have hge2 : 1 ≤ j.val - 1 := by
        have hne1 : j.val ≠ 1 := fun h => hj (Fin.ext h)
        omega
      rw [zero_pow (by omega : j.val - 1 ≠ 0)]
      ring
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Finite-difference polarization identity: for any symmetric `k`-linear form `F`,
`∑_{S ⊆ Fin k} (-1)^{k - |S|} F(h₀ + ∑_{r ∈ S} w r, ...) = k! * F(w 0, ..., w (k-1))`. -/
lemma polarization_identity {k N : ℕ} (F : SymMultilinear k N)
    (h₀ : Fin N → ℝ) (w : Fin k → (Fin N → ℝ)) :
    ∑ S : Finset (Fin k), ((-1 : ℝ) ^ (k - S.card)) *
        F.toFun (fun _ => h₀ + ∑ r ∈ S, w r) =
      (Nat.factorial k : ℝ) * F.toFun w := by
  -- Express `h₀ + ∑ r ∈ S, w r` as a sum over `Option (Fin k)` on `insert none (S.image some)`.
  let g : Option (Fin k) → (Fin N → ℝ) := fun o => match o with
    | none => h₀
    | some r => w r
  have hexp : ∀ S : Finset (Fin k),
      F.toFun (fun _ => h₀ + ∑ r ∈ S, w r) =
        ∑ φ : Fin k → Option (Fin k),
          if (∀ j : Fin k, ∀ r : Fin k, φ j = some r → r ∈ S) then
            F.toFun (fun j => g (φ j))
          else 0 := by
    intro S
    let T : Finset (Option (Fin k)) := insert none (S.image some)
    have hsum_eq : h₀ + ∑ r ∈ S, w r = ∑ o ∈ T, g o := by
      rw [Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
    have hfn : (fun _ : Fin k => h₀ + ∑ r ∈ S, w r) = (fun _ : Fin k => ∑ o ∈ T, g o) := by
      ext _ i; exact congr_fun hsum_eq i
    rw [hfn, F.expand_all_sum]
    rw [← Finset.sum_filter (p := fun φ : Fin k → Option (Fin k) =>
      ∀ j : Fin k, ∀ r : Fin k, φ j = some r → r ∈ S)]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext φ
    simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and, T,
      Finset.mem_insert, Finset.mem_image]
    constructor
    · intro h j r hφ
      rcases h j with hnone | ⟨r', hr', heq⟩
      · rw [hφ] at hnone; exact absurd hnone (by simp)
      · rw [hφ] at heq; exact Option.some.inj heq ▸ hr'
    · intro h j
      cases hφ : φ j with
      | none => exact Or.inl rfl
      | some r => exact Or.inr ⟨r, h j r hφ, rfl⟩
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  -- Swap sums: for each `φ : Fin k → Option (Fin k)`, the inner sum over `S` vanishes unless
  -- `φ` is `some ∘ σ` for a bijection `σ : Equiv.Perm (Fin k)`.
  let img (φ : Fin k → Option (Fin k)) : Finset (Fin k) :=
    Finset.univ.filter (fun r => ∃ j : Fin k, φ j = some r)
  have hinner : ∀ φ : Fin k → Option (Fin k),
      ∑ S : Finset (Fin k),
        (-1 : ℝ) ^ (k - S.card) *
          (if ∀ j r, φ j = some r → r ∈ S then F.toFun (fun j => g (φ j)) else 0) =
        if img φ = Finset.univ then F.toFun (fun j => g (φ j)) else 0 := by
    intro φ
    have hiff : ∀ S : Finset (Fin k),
        (∀ j r, φ j = some r → r ∈ S) ↔ img φ ⊆ S := by
      intro S
      constructor
      · intro h r hr
        obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hr).2
        exact h j r hj
      · intro h j r hj
        exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj⟩)
    simp_rw [hiff]
    by_cases hfull : img φ = Finset.univ
    · simp only [hfull, ↓reduceIte]
      rw [Finset.sum_eq_single (Finset.univ : Finset (Fin k))]
      · simp
      · intro S _ hSne
        have hns : ¬ (Finset.univ ⊆ S) := fun h =>
          hSne (Finset.eq_univ_iff_forall.mpr fun x => h (Finset.mem_univ x))
        simp [hns]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hfull, ↓reduceIte]
      -- Pick `r₀ ∉ img φ`; pair `S` with `symmDiff S {r₀}` (inserting/erasing `r₀`).
      have hex : ∃ r₀ : Fin k, r₀ ∉ img φ := by
        by_contra hall
        push Not at hall
        apply hfull
        ext r; simp [hall r]
      obtain ⟨r₀, hr₀⟩ := hex
      -- Split `Finset.univ` into sets containing `r₀` and sets not containing `r₀`.
      let A := (Finset.univ : Finset (Finset (Fin k))).filter (fun S => r₀ ∉ S)
      let B := (Finset.univ : Finset (Finset (Fin k))).filter (fun S => r₀ ∈ S)
      have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
      have hunion : A ∪ B = Finset.univ := by
        ext S; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; exact (Classical.em (r₀ ∈ S)).symm
      rw [← hunion, Finset.sum_union hdisj]
      have hB_eq : ∑ S ∈ B, (-1 : ℝ) ^ (k - S.card) *
            (if img φ ⊆ S then F.toFun (fun j => g (φ j)) else 0) =
          ∑ S ∈ A, -((-1 : ℝ) ^ (k - S.card) *
            (if img φ ⊆ S then F.toFun (fun j => g (φ j)) else 0)) := by
        refine Finset.sum_bij (fun S _ => S.erase r₀) ?_ ?_ ?_ ?_
        · intro S _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase r₀ S⟩
        · intro S₁ hS₁ S₂ hS₂ heq
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
          rw [← Finset.insert_erase hS₁, ← Finset.insert_erase hS₂, heq]
        · intro S hS
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hS
          refine ⟨insert r₀ S, ?_, Finset.erase_insert hS⟩
          simp [B]
        · intro S hS
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hS
          have hsub : img φ ⊆ S ↔ img φ ⊆ S.erase r₀ := by
            constructor
            · intro h r hr
              exact Finset.mem_erase.mpr ⟨fun hEq => hr₀ (hEq ▸ hr), h hr⟩
            · intro h
              exact h.trans (Finset.erase_subset r₀ S)
          have hcard : S.card = (S.erase r₀).card + 1 :=
            (Finset.card_erase_add_one hS).symm
          have hcard_le : S.card ≤ k := by simpa using S.card_le_univ
          have hexp_sub : k - (S.erase r₀).card = (k - S.card) + 1 := by omega
          simp only [hsub, hexp_sub, pow_succ]
          split_ifs <;> ring
      rw [hB_eq, Finset.sum_neg_distrib, add_neg_cancel]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  -- Biject `{φ | img φ = univ}` with `Equiv.Perm (Fin k)`.
  have hbij : ∑ φ ∈ Finset.univ.filter (fun φ : Fin k → Option (Fin k) => img φ = Finset.univ),
        F.toFun (fun j => g (φ j)) =
      ∑ _σ : Equiv.Perm (Fin k), F.toFun w := by
    have hperm_of : ∀ φ : Fin k → Option (Fin k), img φ = Finset.univ →
        ∃ σ : Equiv.Perm (Fin k), ∀ j : Fin k, φ j = some (σ j) := by
      intro φ hφ
      have hsurj : ∀ r : Fin k, ∃ j : Fin k, φ j = some r := fun r => by
        have hr : r ∈ img φ := by rw [hφ]; exact Finset.mem_univ r
        exact (Finset.mem_filter.mp hr).2
      let f : Fin k → Fin k := fun r => Classical.choose (hsurj r)
      have hfinj : Function.Injective f := fun r₁ r₂ heq => by
        have h1 : φ (f r₁) = some r₁ := Classical.choose_spec (hsurj r₁)
        have h2 : φ (f r₂) = some r₂ := Classical.choose_spec (hsurj r₂)
        rw [heq] at h1
        exact Option.some.inj (h1.symm.trans h2)
      have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
      let e : Equiv.Perm (Fin k) := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
      refine ⟨e.symm, fun j => ?_⟩
      have hspec : φ (f (e.symm j)) = some (e.symm j) := Classical.choose_spec (hsurj (e.symm j))
      have heapp : f (e.symm j) = j := e.apply_symm_apply j
      rw [heapp] at hspec
      exact hspec
    refine Finset.sum_bij (fun φ hφ => Classical.choose (hperm_of φ (Finset.mem_filter.mp hφ).2))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro φ₁ hφ₁ φ₂ hφ₂ heq
      have h1 := Classical.choose_spec (hperm_of φ₁ (Finset.mem_filter.mp hφ₁).2)
      have h2 := Classical.choose_spec (hperm_of φ₂ (Finset.mem_filter.mp hφ₂).2)
      ext j
      rw [h1 j, h2 j, heq]
    · intro σ _
      have hmem : (fun j => some (σ j)) ∈
          Finset.univ.filter (fun φ : Fin k → Option (Fin k) => img φ = Finset.univ) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        ext r
        simp only [img, Finset.mem_filter, Finset.mem_univ, true_and, Option.some.injEq, iff_true]
        exact ⟨σ.symm r, σ.apply_symm_apply r⟩
      refine ⟨fun j => some (σ j), hmem, ?_⟩
      have hspec := Classical.choose_spec (hperm_of _ (Finset.mem_filter.mp hmem).2)
      exact Equiv.ext fun j => (Option.some.inj (hspec j)).symm
    · intro φ hφ
      have hspec := Classical.choose_spec (hperm_of φ (Finset.mem_filter.mp hφ).2)
      let σ : Equiv.Perm (Fin k) := Classical.choose (hperm_of φ (Finset.mem_filter.mp hφ).2)
      have hcomp : (fun j => g (φ j)) = w ∘ σ := by
        ext j; rw [hspec j]; rfl
      rw [hcomp, F.symm]
  rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Diagonal uniqueness: if two symmetric `k`-linear forms agree on the diagonal on a
nonempty open set `Ω`, they are identically equal. -/
theorem eq_of_diag_eq_on_open {k N : ℕ} (F G : SymMultilinear k N)
    {Ω : Set (Fin N → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hdiag : ∀ h ∈ Ω, F.toFun (fun _ => h) = G.toFun (fun _ => h)) :
    ∀ xs, F.toFun xs = G.toFun xs := by
  intro xs
  obtain ⟨h₀, hh₀⟩ := hΩ_ne
  -- Find `ε > 0` such that `h₀ + ∑ r ∈ S, (ε • xs r) ∈ Ω` for every `S : Finset (Fin k)`.
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧
      ∀ S : Finset (Fin k), h₀ + ∑ r ∈ S, ε • xs r ∈ Ω := by
    have hcont : ∀ S : Finset (Fin k),
        Continuous (fun ε : ℝ => h₀ + ∑ r ∈ S, ε • xs r) := fun S => by
      refine continuous_const.add ?_
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a S ha ih =>
        have hrew : (fun ε : ℝ => ∑ r ∈ insert a S, ε • xs r) =
            fun ε => ε • xs a + ∑ r ∈ S, ε • xs r :=
          funext fun ε => Finset.sum_insert (f := fun r => ε • xs r) ha
        rw [hrew]
        exact (continuous_id.smul continuous_const).add ih
    have hopen : ∀ S : Finset (Fin k),
        IsOpen ((fun ε : ℝ => h₀ + ∑ r ∈ S, ε • xs r) ⁻¹' Ω) := fun S =>
      hΩ_open.preimage (hcont S)
    have h0mem : (0 : ℝ) ∈ ⋂ S : Finset (Fin k),
        (fun ε : ℝ => h₀ + ∑ r ∈ S, ε • xs r) ⁻¹' Ω := by
      simp [hh₀]
    have hIopen : IsOpen (⋂ S : Finset (Fin k),
        (fun ε : ℝ => h₀ + ∑ r ∈ S, ε • xs r) ⁻¹' Ω) :=
      isOpen_iInter_of_finite hopen
    rw [Metric.isOpen_iff] at hIopen
    obtain ⟨δ, hδ_pos, hball⟩ := hIopen 0 h0mem
    refine ⟨δ / 2, half_pos hδ_pos, fun S => ?_⟩
    have hmem := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
      linarith)
    exact Set.mem_iInter.mp hmem S
  obtain ⟨ε, hε_pos, hε_mem⟩ := hex_eps
  have hF := F.polarization_identity h₀ (fun r => ε • xs r)
  have hG := G.polarization_identity h₀ (fun r => ε • xs r)
  have hsum_eq :
      ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) * F.toFun (fun _ => h₀ + ∑ r ∈ S, ε • xs r) =
      ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) * G.toFun (fun _ => h₀ + ∑ r ∈ S, ε • xs r) :=
    Finset.sum_congr rfl fun S _ => by rw [hdiag _ (hε_mem S)]
  rw [hF, hG] at hsum_eq
  -- Pull `ε^k` out of `F.toFun (fun r => ε • xs r)` and `G.toFun (fun r => ε • xs r)`.
  have hscale : ∀ (H : SymMultilinear k N),
      H.toFun (fun r => ε • xs r) = ε ^ k * H.toFun xs := by
    intro H
    suffices hs : ∀ (T : Finset (Fin k)),
        H.toFun (fun r => if r ∈ T then ε • xs r else xs r) = ε ^ T.card * H.toFun xs by
      simpa using hs Finset.univ
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      have hupd : (fun r => if r ∈ insert a T then ε • xs r else xs r) =
          Function.update (fun r => if r ∈ T then ε • xs r else xs r) a (ε • xs a) := by
        ext r
        by_cases hra : r = a
        · subst hra; simp
        · simp [Finset.mem_insert, hra]
      rw [hupd, H.map_smul, Finset.card_insert_of_notMem ha, pow_succ']
      have hrest : Function.update (fun r => if r ∈ T then ε • xs r else xs r) a (xs a) =
          (fun r => if r ∈ T then ε • xs r else xs r) := by
        ext r
        by_cases hra : r = a
        · subst hra; simp [ha]
        · simp [Function.update_of_ne hra]
      rw [hrest, ih, mul_assoc]
  rw [hscale F, hscale G] at hsum_eq
  have hfac_ne : (Nat.factorial k : ℝ) * ε ^ k ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) (pow_ne_zero k hε_pos.ne')
  have hmul : ((Nat.factorial k : ℝ) * ε ^ k) * F.toFun xs =
      ((Nat.factorial k : ℝ) * ε ^ k) * G.toFun xs := by linarith
  exact mul_left_cancel₀ hfac_ne hmul

/-- Continuity of a symmetric multilinear form along affine paths `ε ↦ (x_r + ε • s)`. -/
lemma continuous_affine {k N : ℕ} (F : SymMultilinear k N)
    (xs : Fin k → (Fin N → ℝ)) (ys : Fin k → (Fin N → ℝ)) :
    Continuous (fun ε : ℝ => F.toFun (fun r => xs r + ε • ys r)) := by
  have hrew : (fun ε : ℝ => F.toFun (fun r => xs r + ε • ys r)) =
      (fun ε : ℝ => ∑ φ : Fin k → Bool,
        (ε ^ (Finset.univ.filter (fun r => φ r = true)).card) *
          F.toFun (fun r => if φ r then ys r else xs r)) := by
    ext ε
    have hslot : (fun r : Fin k => xs r + ε • ys r) =
        (fun r : Fin k => ∑ b ∈ (Finset.univ : Finset Bool), if b then ε • ys r else xs r) := by
      ext r i; simp [add_comm]
    rw [hslot, F.expand_all_sum]
    have hpi : Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset Bool)) = Finset.univ := by
      ext φ; simp [Fintype.mem_piFinset]
    rw [hpi]
    refine Finset.sum_congr rfl fun φ _ => ?_
    set S := Finset.univ.filter (fun r => φ r = true)
    have hsc : ∀ (T : Finset (Fin k)) (zs : Fin k → (Fin N → ℝ)),
        F.toFun (fun r => if r ∈ T then ε • zs r else zs r) = ε ^ T.card * F.toFun zs := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro zs; simp
      | @insert a T ha ih =>
        intro zs
        have hupd : (fun r => if r ∈ insert a T then ε • zs r else zs r) =
            Function.update (fun r => if r ∈ T then ε • zs r else zs r) a (ε • zs a) := by
          ext r
          by_cases hra : r = a
          · subst hra; simp
          · simp [Finset.mem_insert, hra]
        rw [hupd, F.map_smul, Finset.card_insert_of_notMem ha, pow_succ']
        have hrest : Function.update (fun r => if r ∈ T then ε • zs r else zs r) a (zs a) =
            (fun r => if r ∈ T then ε • zs r else zs r) := by
          ext r
          by_cases hra : r = a
          · subst hra; simp [ha]
          · simp [hra]
        rw [hrest, ih, mul_assoc]
    have h1 : (fun r => if φ r then ε • ys r else xs r) =
        (fun r => if r ∈ S then ε • (if φ r then ys r else xs r) else (if φ r then ys r else xs r)) := by
      ext r
      by_cases hr : φ r = true
      · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
        simp [hr, hrS]
      · have hrS : r ∉ S := by simp [S, hr]
        have hrf : φ r = false := Bool.eq_false_iff.mpr hr
        simp [hrf, hrS]
    rw [h1, hsc]
  rw [hrew]
  have hsum_cont : ∀ (S : Finset (Fin k → Bool)),
      Continuous (fun ε : ℝ => ∑ φ ∈ S,
        ε ^ (Finset.univ.filter (fun r => φ r = true)).card *
          F.toFun (fun r => if φ r then ys r else xs r)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a S ha ih =>
      have hrew2 : (fun ε : ℝ => ∑ φ ∈ insert a S,
          ε ^ (Finset.univ.filter (fun r => φ r = true)).card *
            F.toFun (fun r => if φ r then ys r else xs r)) =
          fun ε => ε ^ (Finset.univ.filter (fun r => a r = true)).card *
            F.toFun (fun r => if a r then ys r else xs r) +
          ∑ φ ∈ S, ε ^ (Finset.univ.filter (fun r => φ r = true)).card *
            F.toFun (fun r => if φ r then ys r else xs r) := by
        ext ε; exact Finset.sum_insert ha
      rw [hrew2]
      exact ((continuous_pow _).mul continuous_const).add ih
  exact hsum_cont Finset.univ

end SymMultilinear

/-! ## Section 4: Orthogonal Frame Completing a Unit Vector -/

/-- Orthonormal basis of the orthogonal complement `(ℝ ∙ u)ᗮ` in `ℝ^{m+2}`. -/
noncomputable def orthoComplBasis {m : ℕ} (u : Fin (m + 2) → ℝ) (hu : vdot u u = 1) :
    OrthonormalBasis (Fin (m + 1)) ℝ (Submodule.span ℝ {WithLp.toLp 2 u})ᗮ :=
  have he₀ : (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin (m + 2))) ≠ 0 := by
    intro h0
    have hu0 : u = 0 := by
      ext r
      have := congr_fun (congr_arg WithLp.ofLp h0) r
      simpa using this
    rw [hu0, vdot_zero_left] at hu
    norm_num at hu
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = (m + 1) + 1) :=
    ⟨by simp⟩
  (stdOrthonormalBasis ℝ (Submodule.span ℝ {WithLp.toLp 2 u})ᗮ).reindex
    (finCongr (Submodule.finrank_orthogonal_span_singleton he₀))

/-- Given a unit vector `u : Fin (m + 2) → ℝ`, construct an orthogonal matrix
`Q : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ` whose 0-th column is `u`. -/
noncomputable def orthoFrame {m : ℕ} (u : Fin (m + 2) → ℝ) (hu : vdot u u = 1) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  fun r c =>
    Fin.cases (u r) (fun k => ((orthoComplBasis u hu k : EuclideanSpace ℝ (Fin (m + 2))) r)) c

lemma orthoFrame_col_zero {m : ℕ} (u : Fin (m + 2) → ℝ) (hu : vdot u u = 1) (r : Fin (m + 2)) :
    orthoFrame u hu r 0 = u r := rfl

lemma orthoFrame_col_succ {m : ℕ} (u : Fin (m + 2) → ℝ) (hu : vdot u u = 1)
    (r : Fin (m + 2)) (k : Fin (m + 1)) :
    orthoFrame u hu r k.succ = (orthoComplBasis u hu k : EuclideanSpace ℝ (Fin (m + 2))) r := rfl

lemma orthoFrame_transpose_mul_self {m : ℕ} (u : Fin (m + 2) → ℝ) (hu : vdot u u = 1) :
    (orthoFrame u hu)ᵀ * orthoFrame u hu = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin (m + 2)) := WithLp.toLp 2 u
  let bW := orthoComplBasis u hu
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
  · -- a = 0, b = 0
    simp only [Matrix.transpose_apply, orthoFrame_col_zero, ↓reduceIte]
    exact hu
  · -- a = 0, b = k.succ
    intro k
    simp only [Matrix.transpose_apply, orthoFrame_col_zero, orthoFrame_col_succ,
      (Fin.succ_ne_zero k).symm, ↓reduceIte]
    have hmem : (bW k : EuclideanSpace ℝ (Fin (m + 2))) ∈ (Submodule.span ℝ {e₀})ᗮ := (bW k).2
    have horth := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_singleton e₀)) hmem
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at horth
    convert horth using 1
    refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  · -- a = j.succ, b = 0
    intro j
    simp only [Matrix.transpose_apply, orthoFrame_col_zero, orthoFrame_col_succ,
      Fin.succ_ne_zero j, ↓reduceIte]
    have hmem : (bW j : EuclideanSpace ℝ (Fin (m + 2))) ∈ (Submodule.span ℝ {e₀})ᗮ := (bW j).2
    have horth := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_singleton e₀)) hmem
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at horth
    exact horth
  · -- a = j.succ, b = k.succ
    intro k j
    simp only [Matrix.transpose_apply, orthoFrame_col_succ, Fin.succ_inj]
    have horth := orthonormal_iff_ite.mp bW.orthonormal j k
    change @inner ℝ _ _ (bW j : EuclideanSpace ℝ (Fin (m + 2)))
      (bW k : EuclideanSpace ℝ (Fin (m + 2))) = if j = k then 1 else 0 at horth
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at horth
    convert horth using 1
    refine Finset.sum_congr rfl fun r _ => mul_comm _ _

lemma orthoFrame_mul_transpose {m : ℕ} (u : Fin (m + 2) → ℝ) (hu : vdot u u = 1) :
    orthoFrame u hu * (orthoFrame u hu)ᵀ = 1 :=
  _root_.mul_eq_one_comm.mp (orthoFrame_transpose_mul_self u hu)

lemma abs_det_orthoFrame {m : ℕ} (u : Fin (m + 2) → ℝ) (hu : vdot u u = 1) :
    |(orthoFrame u hu).det| = 1 := by
  have h1 : (orthoFrame u hu).det ^ 2 = 1 := by
    have h := congr_arg Matrix.det (orthoFrame_transpose_mul_self u hu)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    linarith [sq (orthoFrame u hu).det]
  have h2 := sq_eq_one_iff.mp h1
  rcases h2 with h | h <;> simp [h]

lemma orthoFrame_vdot_pres {m : ℕ} (u : Fin (m + 2) → ℝ) (hu : vdot u u = 1)
    (x y : Fin (m + 2) → ℝ) :
    vdot ((orthoFrame u hu)ᵀ *ᵥ x) ((orthoFrame u hu)ᵀ *ᵥ y) = vdot x y := by
  change dotProduct ((orthoFrame u hu)ᵀ *ᵥ x) ((orthoFrame u hu)ᵀ *ᵥ y) = dotProduct x y
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    orthoFrame_mul_transpose, Matrix.one_mulVec]

lemma orthoFrame_vdot_mulVec {m : ℕ} (u : Fin (m + 2) → ℝ) (hu : vdot u u = 1)
    (x y : Fin (m + 2) → ℝ) :
    vdot x (orthoFrame u hu *ᵥ y) = vdot ((orthoFrame u hu)ᵀ *ᵥ x) y := by
  change dotProduct x (orthoFrame u hu *ᵥ y) = dotProduct ((orthoFrame u hu)ᵀ *ᵥ x) y
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

lemma orthoFrame_mulVec_single_zero {m : ℕ} (u : Fin (m + 2) → ℝ) (hu : vdot u u = 1) :
    orthoFrame u hu *ᵥ Pi.single 0 (1 : ℝ) = u := by
  ext r
  rw [Matrix.mulVec_single_one]
  exact orthoFrame_col_zero u hu r

lemma orthoFrame_transpose_mulVec_u_succ {m : ℕ} (u : Fin (m + 2) → ℝ) (hu : vdot u u = 1)
    (k : Fin (m + 1)) :
    ((orthoFrame u hu)ᵀ *ᵥ u) k.succ = 0 := by
  have h1 : (orthoFrame u hu)ᵀ *ᵥ (orthoFrame u hu *ᵥ Pi.single 0 (1 : ℝ)) = Pi.single 0 (1 : ℝ) := by
    rw [Matrix.mulVec_mulVec, orthoFrame_transpose_mul_self, Matrix.one_mulVec]
  rw [orthoFrame_mulVec_single_zero] at h1
  have := congr_fun h1 k.succ
  simpa [Fin.succ_ne_zero] using this

lemma orthoFrame_transpose_mulVec_zero {m : ℕ} (u : Fin (m + 2) → ℝ) (hu : vdot u u = 1)
    (x : Fin (m + 2) → ℝ) :
    ((orthoFrame u hu)ᵀ *ᵥ x) 0 = vdot u x := by
  simp [Matrix.mulVec, dotProduct, vdot, orthoFrame_col_zero]

lemma orthoFrame_mulVec_cons_vdot_u {m : ℕ} (u : Fin (m + 2) → ℝ) (hu : vdot u u = 1)
    (s : ℝ) (w : Fin (m + 1) → ℝ) :
    vdot u (orthoFrame u hu *ᵥ Fin.cons s w) = s := by
  rw [← orthoFrame_transpose_mulVec_zero u hu, Matrix.mulVec_mulVec,
    orthoFrame_transpose_mul_self, Matrix.one_mulVec, Fin.cons_zero]

lemma orthoFrame_volume_image {m : ℕ} (u : Fin (m + 2) → ℝ) (hu : vdot u u = 1)
    (A : Set (Fin (m + 2) → ℝ)) :
    volume ((orthoFrame u hu).mulVecLin '' A) = volume A := by
  rw [Measure.addHaar_image_linearMap]
  have hdet : LinearMap.det (orthoFrame u hu).mulVecLin = (orthoFrame u hu).det :=
    LinearMap.det_toLin' (orthoFrame u hu)
  rw [hdet, abs_det_orthoFrame, ENNReal.ofReal_one, one_mul]

/-! ## Section 5: Simple Polytope Families (`SimpleSpec`) -/

/-- Solving the `m + 1` linear equations `∀ i ∈ v, vdot (u i) z = h i` at a vertex `v`. -/
noncomputable def vertexMatrix {m N : ℕ} (u : Fin N → (Fin (m + 1) → ℝ))
    (v : Finset (Fin N)) (hv : v.card = m + 1) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  let e : Fin (m + 1) ≃ v := (Fintype.equivFinOfCardEq (by simp [hv])).symm
  fun r c => u (e r).1 c

lemma vertexMatrix_det_ne_zero {m N : ℕ} (u : Fin N → (Fin (m + 1) → ℝ))
    (v : Finset (Fin N)) (hv : v.card = m + 1)
    (hindep : LinearIndependent ℝ (fun i : v => u i.1)) :
    (vertexMatrix u v hv).det ≠ 0 := by
  let e : Fin (m + 1) ≃ v := (Fintype.equivFinOfCardEq (by simp [hv])).symm
  have hli : LinearIndependent ℝ (fun r : Fin (m + 1) => u (e r).1) :=
    hindep.comp e e.injective
  intro hdet0
  have hnd : ¬ IsUnit (vertexMatrix u v hv).det := by simp [hdet0]
  have hnotlin : ¬ LinearIndependent ℝ (fun r : Fin (m + 1) => vertexMatrix u v hv r) := by
    intro hlin
    have hunit : IsUnit (vertexMatrix u v hv).det := by
      have : (vertexMatrix u v hv)ᵀ.det ≠ 0 := by
        intro h0
        obtain ⟨c, hcne, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
        have hcomb : ∑ r : Fin (m + 1), c r • vertexMatrix u v hv r = 0 := by
          ext col
          have := congr_fun hAc col
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at this
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          simpa [mul_comm] using this
        have hc0 := Fintype.linearIndependent_iff.mp hlin c hcomb
        exact hcne (funext hc0)
      rw [Matrix.det_transpose] at this
      exact isUnit_iff_ne_zero.mpr this
    exact hnd hunit
  exact hnotlin hli

/-- Unique vertex vector `vert u v hv h` solving `∀ i ∈ v, vdot (u i) z = h i`. -/
noncomputable def vertOf {m N : ℕ} (u : Fin N → (Fin (m + 1) → ℝ))
    (v : Finset (Fin N)) (hv : v.card = m + 1) (h : Fin N → ℝ) : Fin (m + 1) → ℝ :=
  let e : Fin (m + 1) ≃ v := (Fintype.equivFinOfCardEq (by simp [hv])).symm
  (vertexMatrix u v hv)⁻¹ *ᵥ (fun r => h (e r).1)

lemma vertOf_vdot_mem {m N : ℕ} (u : Fin N → (Fin (m + 1) → ℝ))
    (v : Finset (Fin N)) (hv : v.card = m + 1)
    (hindep : LinearIndependent ℝ (fun i : v => u i.1))
    (h : Fin N → ℝ) {i : Fin N} (hi : i ∈ v) :
    vdot (u i) (vertOf u v hv h) = h i := by
  let e : Fin (m + 1) ≃ v := (Fintype.equivFinOfCardEq (by simp [hv])).symm
  have hunit : IsUnit (vertexMatrix u v hv).det :=
    isUnit_iff_ne_zero.mpr (vertexMatrix_det_ne_zero u v hv hindep)
  have hmul : (vertexMatrix u v hv) *ᵥ vertOf u v hv h = fun r => h (e r).1 := by
    dsimp only [vertOf]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  let r₀ : Fin (m + 1) := e.symm ⟨i, hi⟩
  have hr₀ := congr_fun hmul r₀
  have her₀ : (e r₀).1 = i := by simp [r₀]
  have hr₀' : vdot (u (e r₀).1) (vertOf u v hv h) = h (e r₀).1 := hr₀
  rw [her₀] at hr₀'
  exact hr₀'

lemma vertOf_unique {m N : ℕ} (u : Fin N → (Fin (m + 1) → ℝ))
    (v : Finset (Fin N)) (hv : v.card = m + 1)
    (hindep : LinearIndependent ℝ (fun i : v => u i.1))
    (h : Fin N → ℝ) (z : Fin (m + 1) → ℝ)
    (hz : ∀ i ∈ v, vdot (u i) z = h i) :
    z = vertOf u v hv h := by
  let e : Fin (m + 1) ≃ v := (Fintype.equivFinOfCardEq (by simp [hv])).symm
  have hunit : IsUnit (vertexMatrix u v hv).det :=
    isUnit_iff_ne_zero.mpr (vertexMatrix_det_ne_zero u v hv hindep)
  have hAz : vertexMatrix u v hv *ᵥ z = fun r => h (e r).1 := by
    ext r
    simpa [Matrix.mulVec, dotProduct, vdot, vertexMatrix] using hz (e r).1 (e r).2
  dsimp only [vertOf]
  rw [← hAz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

lemma vertOf_add {m N : ℕ} (u : Fin N → (Fin (m + 1) → ℝ))
    (v : Finset (Fin N)) (hv : v.card = m + 1) (h k : Fin N → ℝ) :
    vertOf u v hv (h + k) = vertOf u v hv h + vertOf u v hv k := by
  dsimp only [vertOf]
  rw [← Matrix.mulVec_add]
  rfl

lemma vertOf_smul {m N : ℕ} (u : Fin N → (Fin (m + 1) → ℝ))
    (v : Finset (Fin N)) (hv : v.card = m + 1) (c : ℝ) (h : Fin N → ℝ) :
    vertOf u v hv (c • h) = c • vertOf u v hv h := by
  dsimp only [vertOf]
  rw [← Matrix.mulVec_smul]
  rfl

lemma continuous_vertOf {m N : ℕ} (u : Fin N → (Fin (m + 1) → ℝ))
    (v : Finset (Fin N)) (hv : v.card = m + 1) :
    Continuous (vertOf u v hv) := by
  let hlin : (Fin N → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := vertOf u v hv
      map_add' := vertOf_add u v hv
      map_smul' := vertOf_smul u v hv }
  exact hlin.continuous_of_finiteDimensional

/-- A strongly isomorphic family of full-dimensional simple `(m + 1)`-polytopes in `ℝ^{m+1}`
with `N` unit outward facet normals `u` and vertex set `V`. -/
structure SimpleSpec (m N : ℕ) where
  u : Fin N → (Fin (m + 1) → ℝ)
  u_unit : ∀ i, vdot (u i) (u i) = 1
  V : Finset (Finset (Fin N))
  V_nonempty : V.Nonempty
  V_card : ∀ v ∈ V, v.card = m + 1
  V_indep : ∀ v ∈ V, LinearIndependent ℝ (fun i : v => u i.1)
  V_cover : ∀ c : Fin (m + 1) → ℝ, ∃ v ∈ V, ∃ α : Fin N → ℝ,
    (∀ i, 0 ≤ α i) ∧ (∀ i, i ∉ v → α i = 0) ∧ c = ∑ i ∈ v, α i • u i
  facet_used : ∀ i : Fin N, ∃ v ∈ V, i ∈ v
  h₀ : Fin N → ℝ
  h₀_cone : ∀ v, ∀ (hv : v ∈ V), ∀ j : Fin N, j ∉ v →
    vdot (u j) (vertOf u v (V_card v hv) h₀) < h₀ j

namespace SimpleSpec

/-- The open cone `Ω` of support vectors realizing the simple combinatorial type `S`. -/
def InCone {m N : ℕ} (S : SimpleSpec m N) (h : Fin N → ℝ) : Prop :=
  ∀ v, ∀ (hv : v ∈ S.V), ∀ j : Fin N, j ∉ v →
    vdot (S.u j) (vertOf S.u v (S.V_card v hv) h) < h j

/-- The H-polytope `P(h) = {z | ∀ i, u_i · z ≤ h_i}`. -/
def polytope {m N : ℕ} (S : SimpleSpec m N) (h : Fin N → ℝ) : Set (Fin (m + 1) → ℝ) :=
  {z | ∀ i : Fin N, vdot (S.u i) z ≤ h i}

lemma inCone_h₀ {m N : ℕ} (S : SimpleSpec m N) : S.InCone S.h₀ := S.h₀_cone

lemma isOpen_inCone {m N : ℕ} (S : SimpleSpec m N) : IsOpen {h | S.InCone h} := by
  have heq : {h | S.InCone h} =
      ⋂ v : S.V, ⋂ j ∈ (Finset.univ \ v.1),
        {h : Fin N → ℝ | vdot (S.u j) (vertOf S.u v.1 (S.V_card v.1 v.2) h) < h j} := by
    ext h
    simp only [InCone, Set.mem_iInter, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Subtype.forall, Set.mem_ofPred_eq]
  rw [heq]
  refine isOpen_iInter_of_finite fun v => isOpen_biInter_finset fun j _ => ?_
  exact isOpen_lt ((continuous_vdot_right (S.u j)).comp (continuous_vertOf _ _ _))
    (continuous_apply j)

lemma inCone_add {m N : ℕ} (S : SimpleSpec m N) {h k : Fin N → ℝ}
    (hh : S.InCone h) (hk : S.InCone k) : S.InCone (h + k) := by
  intro v hv j hj
  rw [vertOf_add, vdot_add_right]
  exact add_lt_add (hh v hv j hj) (hk v hv j hj)

lemma inCone_smul {m N : ℕ} (S : SimpleSpec m N) {c : ℝ} (hc : 0 < c) {h : Fin N → ℝ}
    (hh : S.InCone h) : S.InCone (c • h) := by
  intro v hv j hj
  rw [vertOf_smul, vdot_smul_right]
  exact mul_lt_mul_of_pos_left (hh v hv j hj) hc

lemma vert_mem_polytope {m N : ℕ} (S : SimpleSpec m N) {h : Fin N → ℝ} (hh : S.InCone h)
    {v : Finset (Fin N)} (hv : v ∈ S.V) :
    vertOf S.u v (S.V_card v hv) h ∈ S.polytope h := by
  intro j
  by_cases hj : j ∈ v
  · exact le_of_eq (vertOf_vdot_mem S.u v (S.V_card v hv) (S.V_indep v hv) h hj)
  · exact le_of_lt (hh v hv j hj)

lemma u_injective {m N : ℕ} (S : SimpleSpec m N) : Function.Injective S.u := by
  intro i j hij
  by_contra hne
  obtain ⟨vi, hvi, hivi⟩ := S.facet_used i
  obtain ⟨vj, hvj, hjvj⟩ := S.facet_used j
  have hj_not_vi : j ∉ vi := by
    intro hjvi
    have hli := S.V_indep vi hvi
    have h0 := Fintype.linearIndependent_iff.mp hli
      (fun a : vi => if a.1 = i then (1 : ℝ) else if a.1 = j then -1 else 0)
      (by
        have hsum : ∑ a : vi, (if a.1 = i then (1 : ℝ) else if a.1 = j then -1 else 0) • S.u a.1 =
            S.u i + (-1 : ℝ) • S.u j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, hivi⟩ : vi))]
          have hjmem : (⟨j, hjvi⟩ : vi) ∈ Finset.univ.erase (⟨i, hivi⟩ : vi) :=
            Finset.mem_erase.mpr ⟨fun h => hne (congr_arg Subtype.val h).symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hjmem]
          have hrest : ∑ a ∈ (Finset.univ.erase (⟨i, hivi⟩ : vi)).erase ⟨j, hjvi⟩,
              (if a.1 = i then (1 : ℝ) else if a.1 = j then -1 else 0) • S.u a.1 = 0 :=
            Finset.sum_eq_zero fun a ha => by
              rw [Finset.mem_erase, Finset.mem_erase] at ha
              have h1 : a.1 ≠ j := fun h => ha.1 (Subtype.ext h)
              have h2 : a.1 ≠ i := fun h => ha.2.1 (Subtype.ext h)
              simp [h1, h2]
          rw [hrest, add_zero]
          simp [Ne.symm hne]
        rw [hsum, hij]
        ext r; simp)
    have := h0 ⟨i, hivi⟩
    simp at this
  have hi_not_vj : i ∉ vj := by
    intro hivj
    have hli := S.V_indep vj hvj
    have h0 := Fintype.linearIndependent_iff.mp hli
      (fun a : vj => if a.1 = i then (1 : ℝ) else if a.1 = j then -1 else 0)
      (by
        have hsum : ∑ a : vj, (if a.1 = i then (1 : ℝ) else if a.1 = j then -1 else 0) • S.u a.1 =
            S.u i + (-1 : ℝ) • S.u j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, hivj⟩ : vj))]
          have hjmem : (⟨j, hjvj⟩ : vj) ∈ Finset.univ.erase (⟨i, hivj⟩ : vj) :=
            Finset.mem_erase.mpr ⟨fun h => hne (congr_arg Subtype.val h).symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hjmem]
          have hrest : ∑ a ∈ (Finset.univ.erase (⟨i, hivj⟩ : vj)).erase ⟨j, hjvj⟩,
              (if a.1 = i then (1 : ℝ) else if a.1 = j then -1 else 0) • S.u a.1 = 0 :=
            Finset.sum_eq_zero fun a ha => by
              rw [Finset.mem_erase, Finset.mem_erase] at ha
              have h1 : a.1 ≠ j := fun h => ha.1 (Subtype.ext h)
              have h2 : a.1 ≠ i := fun h => ha.2.1 (Subtype.ext h)
              simp [h1, h2]
          rw [hrest, add_zero]
          simp [Ne.symm hne]
        rw [hsum, hij]
        ext r; simp)
    have := h0 ⟨i, hivj⟩
    simp at this
  have h1 : S.h₀ i < S.h₀ j := by
    have ha := vertOf_vdot_mem S.u vi (S.V_card vi hvi) (S.V_indep vi hvi) S.h₀ hivi
    have hb := S.h₀_cone vi hvi j hj_not_vi
    rw [← hij] at hb
    linarith
  have h2 : S.h₀ j < S.h₀ i := by
    have ha := vertOf_vdot_mem S.u vj (S.V_card vj hvj) (S.V_indep vj hvj) S.h₀ hjvj
    have hb := S.h₀_cone vj hvj i hi_not_vj
    rw [hij] at hb
    linarith
  linarith

/-- Normal-cone maximization: if `c` lies in the normal cone of `v`, then `vert v h` maximizes
`z ↦ vdot c z` over `P(h)`. -/
lemma normal_cone_max {m N : ℕ} (S : SimpleSpec m N) {h : Fin N → ℝ}
    {v : Finset (Fin N)} (hv : v ∈ S.V) {c : Fin (m + 1) → ℝ} {α : Fin N → ℝ}
    (hα_nn : ∀ i, 0 ≤ α i) (hc : c = ∑ i ∈ v, α i • S.u i)
    {z : Fin (m + 1) → ℝ} (hz : z ∈ S.polytope h) :
    vdot c z ≤ vdot c (vertOf S.u v (S.V_card v hv) h) := by
  rw [hc, vdot_sum_left, vdot_sum_left]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [vdot_smul_left, vdot_smul_left,
    vertOf_vdot_mem S.u v (S.V_card v hv) (S.V_indep v hv) h hi]
  exact mul_le_mul_of_nonneg_left (hz i) (hα_nn i)

lemma polytope_isClosed {m N : ℕ} (S : SimpleSpec m N) (h : Fin N → ℝ) :
    IsClosed (S.polytope h) := by
  have heq : S.polytope h = ⋂ i : Fin N, {z | vdot (S.u i) z ≤ h i} := by
    ext z; simp [polytope]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_le (continuous_vdot_right (S.u i)) continuous_const

lemma polytope_convex {m N : ℕ} (S : SimpleSpec m N) (h : Fin N → ℝ) :
    Convex ℝ (S.polytope h) := by
  intro x hx y hy a b ha hb hab i
  rw [vdot_add_right, vdot_smul_right, vdot_smul_right]
  have h1 := mul_le_mul_of_nonneg_left (hx i) ha
  have h2 := mul_le_mul_of_nonneg_left (hy i) hb
  linarith [show a * h i + b * h i = h i by rw [← add_mul, hab, one_mul]]

lemma polytope_isCompact {m N : ℕ} (S : SimpleSpec m N) (h : Fin N → ℝ) :
    IsCompact (S.polytope h) := by
  -- Bound each coordinate `r` above and below via `V_cover` on `± Pi.single r 1`.
  have hcoord_ub : ∀ r : Fin (m + 1), ∃ B : ℝ, ∀ z ∈ S.polytope h, z r ≤ B := by
    intro r
    obtain ⟨v, hv, α, hα_nn, _, hc⟩ := S.V_cover (Pi.single r 1)
    refine ⟨vdot (Pi.single r 1) (vertOf S.u v (S.V_card v hv) h), fun z hz => ?_⟩
    simpa [vdot_single_left] using S.normal_cone_max hv hα_nn hc hz
  have hcoord_lb : ∀ r : Fin (m + 1), ∃ A : ℝ, ∀ z ∈ S.polytope h, A ≤ z r := by
    intro r
    obtain ⟨v, hv, α, hα_nn, _, hc⟩ := S.V_cover (-Pi.single r (1 : ℝ))
    refine ⟨-(vdot (-Pi.single r 1) (vertOf S.u v (S.V_card v hv) h)), fun z hz => ?_⟩
    have hle := S.normal_cone_max hv hα_nn hc hz
    have hneg : vdot (-Pi.single r (1 : ℝ)) z = -z r := by
      have : (-Pi.single r (1 : ℝ)) = (-1 : ℝ) • Pi.single r (1 : ℝ) := by ext k; simp
      rw [this, vdot_smul_left, vdot_single_left]; ring
    rw [hneg] at hle
    linarith
  choose A hA using hcoord_lb
  choose B hB using hcoord_ub
  have hsub : S.polytope h ⊆ Set.univ.pi (fun r => Set.Icc (A r) (B r)) :=
    fun z hz r _ => ⟨hA r z hz, hB r z hz⟩
  exact (isCompact_univ_pi fun r => isCompact_Icc).of_isClosed_subset (S.polytope_isClosed h) hsub

lemma polytope_measurableSet {m N : ℕ} (S : SimpleSpec m N) (h : Fin N → ℝ) :
    MeasurableSet (S.polytope h) :=
  (S.polytope_isClosed h).measurableSet

lemma polytope_volume_lt_top {m N : ℕ} (S : SimpleSpec m N) (h : Fin N → ℝ) :
    volume (S.polytope h) < ⊤ :=
  (S.polytope_isCompact h).measure_lt_top

/-- Convex-hull representation: for `h ∈ Ω`, `P(h) = convexHull {vert v h | v ∈ V}`. -/
lemma polytope_eq_convexHull {m N : ℕ} (S : SimpleSpec m N) {h : Fin N → ℝ} (hh : S.InCone h) :
    S.polytope h = convexHull ℝ {z | ∃ v, ∃ hv : v ∈ S.V, z = vertOf S.u v (S.V_card v hv) h} := by
  let Vset : Set (Fin (m + 1) → ℝ) :=
    {z | ∃ v, ∃ hv : v ∈ S.V, z = vertOf S.u v (S.V_card v hv) h}
  have hVfin : Vset.Finite := by
    have hsub : Vset ⊆ (fun v : S.V => vertOf S.u v.1 (S.V_card v.1 v.2) h) '' Set.univ := by
      rintro z ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, Set.mem_univ _, rfl⟩
    exact (Set.finite_univ.image _).subset hsub
  have hch_closed : IsClosed (convexHull ℝ Vset) :=
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) hVfin).isClosed
  apply Set.Subset.antisymm
  · intro z hz
    by_contra hz_not
    obtain ⟨L, u_sep, hL_lt, hL_gt⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ Vset) hch_closed hz_not
    obtain ⟨c, hcL⟩ := linearMap_eq_vdot (L : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ)
    obtain ⟨v, hv, α, hα_nn, _, hc⟩ := S.V_cover c
    have hmax := S.normal_cone_max hv hα_nn hc hz
    have hv_mem : vertOf S.u v (S.V_card v hv) h ∈ convexHull ℝ Vset :=
      subset_convexHull ℝ Vset ⟨v, hv, rfl⟩
    have hlt := hL_lt _ hv_mem
    change (L : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ) (vertOf S.u v (S.V_card v hv) h) < u_sep at hlt
    change u_sep < (L : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ) z at hL_gt
    rw [hcL] at hlt hL_gt
    linarith
  · exact convexHull_min (by rintro z ⟨v, hv, rfl⟩; exact S.vert_mem_polytope hh hv)
      (S.polytope_convex h)

/-- Minkowski addition matches support-vector addition on `Ω`. -/
lemma polytope_add {m N : ℕ} (S : SimpleSpec m N) {h k : Fin N → ℝ}
    (hh : S.InCone h) (hk : S.InCone k) :
    S.polytope (h + k) = {z | ∃ x ∈ S.polytope h, ∃ y ∈ S.polytope k, z = x + y} := by
  let M : Set (Fin (m + 1) → ℝ) := {z | ∃ x ∈ S.polytope h, ∃ y ∈ S.polytope k, z = x + y}
  have hM_conv : Convex ℝ M := by
    rintro _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ _ ⟨x₂, hx₂, y₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, S.polytope_convex h hx₁ hx₂ ha hb hab,
      a • y₁ + b • y₂, S.polytope_convex k hy₁ hy₂ ha hb hab, ?_⟩
    ext r; simp; ring
  apply Set.Subset.antisymm
  · rw [S.polytope_eq_convexHull (S.inCone_add hh hk)]
    refine convexHull_min ?_ hM_conv
    rintro z ⟨v, hv, rfl⟩
    exact ⟨vertOf S.u v (S.V_card v hv) h, S.vert_mem_polytope hh hv,
      vertOf S.u v (S.V_card v hv) k, S.vert_mem_polytope hk hv, vertOf_add S.u v _ h k⟩
  · rintro z ⟨x, hx, y, hy, rfl⟩ i
    rw [vdot_add_right]
    exact add_le_add (hx i) (hy i)

/-- Positive scaling matches support-vector scaling. -/
lemma polytope_smul {m N : ℕ} (S : SimpleSpec m N) {c : ℝ} (hc : 0 < c) (h : Fin N → ℝ) :
    S.polytope (c • h) = (fun x => c • x) '' S.polytope h := by
  ext z
  constructor
  · intro hz
    refine ⟨c⁻¹ • z, fun i => ?_, ?_⟩
    · rw [vdot_smul_right]
      have h1 := hz i
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      calc c⁻¹ * vdot (S.u i) z ≤ c⁻¹ * (c * h i) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hc))
        _ = h i := by field_simp [hc.ne']
    · ext r; simp [hc.ne']
  · rintro ⟨x, hx, rfl⟩ i
    rw [vdot_smul_right]
    exact mul_le_mul_of_nonneg_left (hx i) (le_of_lt hc)

/-- Volume scaling: `vol(P(c • h)) = c^{m+1} * vol(P(h))` for `c > 0`. -/
lemma volume_polytope_smul {m N : ℕ} (S : SimpleSpec m N) {c : ℝ} (hc : 0 < c) (h : Fin N → ℝ) :
    (volume (S.polytope (c • h))).toReal = c ^ (m + 1) * (volume (S.polytope h)).toReal := by
  rw [S.polytope_smul hc h]
  let L : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) := c • LinearMap.id
  have himg : (fun x : Fin (m + 1) → ℝ => c • x) '' S.polytope h = L '' S.polytope h := rfl
  rw [himg, Measure.addHaar_image_linearMap]
  have hdet : LinearMap.det L = c ^ (m + 1) := by
    simp [L, LinearMap.det_smul]
  rw [hdet, abs_of_pos (pow_pos hc (m + 1)), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (le_of_lt (pow_pos hc (m + 1)))]

/-- Translation vector `τ(a)_i = vdot (u i) a`. -/
def transVec {m N : ℕ} (S : SimpleSpec m N) (a : Fin (m + 1) → ℝ) : Fin N → ℝ :=
  fun i => vdot (S.u i) a

lemma vertOf_add_transVec {m N : ℕ} (S : SimpleSpec m N) {v : Finset (Fin N)} (hv : v ∈ S.V)
    (h : Fin N → ℝ) (a : Fin (m + 1) → ℝ) :
    vertOf S.u v (S.V_card v hv) (h + S.transVec a) = vertOf S.u v (S.V_card v hv) h + a := by
  symm
  refine vertOf_unique S.u v (S.V_card v hv) (S.V_indep v hv) (h + S.transVec a) _ ?_
  intro i hi
  rw [vdot_add_right, vertOf_vdot_mem S.u v (S.V_card v hv) (S.V_indep v hv) h hi]
  rfl

lemma inCone_add_transVec {m N : ℕ} (S : SimpleSpec m N) {h : Fin N → ℝ} (hh : S.InCone h)
    (a : Fin (m + 1) → ℝ) : S.InCone (h + S.transVec a) := by
  intro v hv j hj
  rw [S.vertOf_add_transVec hv h a, vdot_add_right]
  have := hh v hv j hj
  dsimp only [transVec, Pi.add_apply]
  linarith

lemma polytope_add_transVec {m N : ℕ} (S : SimpleSpec m N) (h : Fin N → ℝ)
    (a : Fin (m + 1) → ℝ) :
    S.polytope (h + S.transVec a) = (fun x => a + x) '' S.polytope h := by
  ext z
  constructor
  · intro hz
    refine ⟨z - a, fun i => ?_, by ext r; simp⟩
    have hi := hz i
    dsimp only [Pi.add_apply, transVec] at hi
    rw [vdot_sub_right]; linarith
  · rintro ⟨x, hx, rfl⟩ i
    rw [vdot_add_right]
    dsimp only [Pi.add_apply, transVec]
    linarith [hx i]

lemma volume_polytope_add_transVec {m N : ℕ} (S : SimpleSpec m N) (h : Fin N → ℝ)
    (a : Fin (m + 1) → ℝ) :
    (volume (S.polytope (h + S.transVec a))).toReal = (volume (S.polytope h)).toReal := by
  rw [S.polytope_add_transVec h a]
  simp only [Set.image_add_left, measure_preimage_add]

/-- Every `h ∈ Ω` has a strict interior point `z₀` (`∀ i, vdot (u i) z₀ < h i`), so `vol > 0`
and `h - τ(z₀) ∈ Ω` has all coordinates strictly positive. -/
lemma exists_interior_point {m N : ℕ} (S : SimpleSpec m N) {h : Fin N → ℝ} (hh : S.InCone h) :
    ∃ z₀ : Fin (m + 1) → ℝ, ∀ i : Fin N, vdot (S.u i) z₀ < h i := by
  obtain ⟨v, hv⟩ := S.V_nonempty
  -- Solve `∀ i ∈ v, vdot (u i) d = -1`.
  let d : Fin (m + 1) → ℝ := vertOf S.u v (S.V_card v hv) (fun _ => -1)
  have hd : ∀ i ∈ v, vdot (S.u i) d = -1 := fun i hi =>
    vertOf_vdot_mem S.u v (S.V_card v hv) (S.V_indep v hv) _ hi
  let p := vertOf S.u v (S.V_card v hv) h
  -- Choose `ε > 0` small enough that non-incident strict inequalities remain strict.
  have hopen : IsOpen {ε : ℝ | ∀ j : Fin N, j ∉ v → vdot (S.u j) (p + ε • d) < h j} := by
    have heq : {ε : ℝ | ∀ j : Fin N, j ∉ v → vdot (S.u j) (p + ε • d) < h j} =
        ⋂ j ∈ (Finset.univ \ v), {ε : ℝ | vdot (S.u j) (p + ε • d) < h j} := by
      ext ε; simp
    rw [heq]
    refine isOpen_biInter_finset fun j _ =>
      isOpen_lt ((continuous_vdot_right (S.u j)).comp
        (continuous_const.add (continuous_id.smul continuous_const))) continuous_const
  have h0 : (0 : ℝ) ∈ {ε : ℝ | ∀ j : Fin N, j ∉ v → vdot (S.u j) (p + ε • d) < h j} := by
    intro j hj; simpa using hh v hv j hj
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨δ, hδ_pos, hball⟩ := hopen 0 h0
  set ε := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_mem : ∀ j : Fin N, j ∉ v → vdot (S.u j) (p + ε • d) < h j :=
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      dsimp only [ε]; linarith)
  refine ⟨p + ε • d, fun i => ?_⟩
  by_cases hi : i ∈ v
  · rw [vdot_add_right, vdot_smul_right,
      vertOf_vdot_mem S.u v (S.V_card v hv) (S.V_indep v hv) h hi, hd i hi]
    linarith
  · exact hε_mem i hi

lemma volume_polytope_pos {m N : ℕ} (S : SimpleSpec m N) {h : Fin N → ℝ} (hh : S.InCone h) :
    0 < (volume (S.polytope h)).toReal := by
  obtain ⟨z₀, hz₀⟩ := S.exists_interior_point hh
  have hopen : IsOpen {z : Fin (m + 1) → ℝ | ∀ i : Fin N, vdot (S.u i) z < h i} := by
    have heq : {z : Fin (m + 1) → ℝ | ∀ i : Fin N, vdot (S.u i) z < h i} =
        ⋂ i : Fin N, {z | vdot (S.u i) z < h i} := by ext z; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_vdot_right (S.u i)) continuous_const
  have hsub : {z | ∀ i : Fin N, vdot (S.u i) z < h i} ⊆ S.polytope h :=
    fun z hz i => le_of_lt (hz i)
  have hpos : 0 < volume (S.polytope h) :=
    lt_of_lt_of_le (hopen.measure_pos volume ⟨z₀, hz₀⟩) (measure_mono hsub)
  exact ENNReal.toReal_pos hpos.ne' (S.polytope_volume_lt_top h).ne

/-! ### Section 5.1: Facet Adjacency and Passing to a Facet (`facetSpec`) -/

/-- The finset of facets adjacent to facet `i`. -/
def adjFacets {m N : ℕ} (S : SimpleSpec m N) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => j ≠ i ∧ ∃ v ∈ S.V, i ∈ v ∧ j ∈ v)

lemma adjFacets_symm {m N : ℕ} (S : SimpleSpec m N) {i j : Fin N}
    (hij : j ∈ S.adjFacets i) : i ∈ S.adjFacets j := by
  simp only [adjFacets, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
  obtain ⟨hne, v, hv, hi, hj⟩ := hij
  exact ⟨hne.symm, v, hv, hj, hi⟩

lemma abs_vdot_lt_one_of_adj {m N : ℕ} (S : SimpleSpec m N) {i j : Fin N}
    (hij : j ∈ S.adjFacets i) : |vdot (S.u i) (S.u j)| < 1 := by
  simp only [adjFacets, Finset.mem_filter, Finset.mem_univ, true_and] at hij
  obtain ⟨hne, v, hv, hi, hj⟩ := hij
  refine abs_vdot_lt_one_of_linIndep (S.u_unit i) (S.u_unit j) ?_
  intro a b hab
  have hli := S.V_indep v hv
  have h0 := Fintype.linearIndependent_iff.mp hli
    (fun k : v => if k.1 = i then a else if k.1 = j then b else 0)
    (by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, hi⟩ : v))]
      have hjmem : (⟨j, hj⟩ : v) ∈ Finset.univ.erase (⟨i, hi⟩ : v) :=
        Finset.mem_erase.mpr ⟨fun h => hne (congr_arg Subtype.val h), Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hjmem]
      have hrest : ∑ k ∈ (Finset.univ.erase (⟨i, hi⟩ : v)).erase ⟨j, hj⟩,
          (if k.1 = i then a else if k.1 = j then b else 0) • S.u k.1 = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [Finset.mem_erase, Finset.mem_erase] at hk
          have h1 : k.1 ≠ j := fun h => hk.1 (Subtype.ext h)
          have h2 : k.1 ≠ i := fun h => hk.2.1 (Subtype.ext h)
          simp [h1, h2]
      rw [hrest, add_zero]
      simpa [hne] using hab)
  refine ⟨?_, ?_⟩
  · simpa using h0 ⟨i, hi⟩
  · simpa [hne] using h0 ⟨j, hj⟩

/-- Sine of the angle between adjacent facet normals: `√(1 - (u_i · u_j)^2) > 0`. -/
noncomputable def adjSin {m N : ℕ} (S : SimpleSpec m N) (i j : Fin N) : ℝ :=
  Real.sqrt (1 - (vdot (S.u i) (S.u j)) ^ 2)

lemma adjSin_pos {m N : ℕ} (S : SimpleSpec m N) {i j : Fin N} (hij : j ∈ S.adjFacets i) :
    0 < S.adjSin i j := by
  unfold adjSin
  have h := S.abs_vdot_lt_one_of_adj hij
  have hsq : (vdot (S.u i) (S.u j)) ^ 2 < 1 := by
    nlinarith [sq_abs (vdot (S.u i) (S.u j)), abs_nonneg (vdot (S.u i) (S.u j))]
  exact Real.sqrt_pos.mpr (sub_pos.mpr hsq)

lemma adjSin_sq {m N : ℕ} (S : SimpleSpec m N) {i j : Fin N} (hij : j ∈ S.adjFacets i) :
    (S.adjSin i j) ^ 2 = 1 - (vdot (S.u i) (S.u j)) ^ 2 := by
  unfold adjSin
  have h := S.abs_vdot_lt_one_of_adj hij
  have hsq : (vdot (S.u i) (S.u j)) ^ 2 ≤ 1 := by
    nlinarith [sq_abs (vdot (S.u i) (S.u j)), abs_nonneg (vdot (S.u i) (S.u j))]
  exact Real.sq_sqrt (sub_nonneg.mpr hsq)

/-- Equivalence indexing the adjacent facets of `i` by `Fin (S.adjFacets i).card`. -/
noncomputable def adjEquiv {m N : ℕ} (S : SimpleSpec m N) (i : Fin N) :
    Fin (S.adjFacets i).card ≃ S.adjFacets i :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Projection of a support vector `h : Fin N → ℝ` onto facet `i`. -/
noncomputable def projSupport {m N : ℕ} (S : SimpleSpec (m + 1) N) (i : Fin N)
    (h : Fin N → ℝ) : Fin (S.adjFacets i).card → ℝ :=
  fun k =>
    let j := (S.adjEquiv i k).1
    (h j - h i * vdot (S.u i) (S.u j)) / S.adjSin i j

lemma projSupport_add {m N : ℕ} (S : SimpleSpec (m + 1) N) (i : Fin N) (h k : Fin N → ℝ) :
    S.projSupport i (h + k) = S.projSupport i h + S.projSupport i k := by
  ext r; simp only [projSupport, Pi.add_apply]; ring

lemma projSupport_smul {m N : ℕ} (S : SimpleSpec (m + 1) N) (i : Fin N) (c : ℝ) (h : Fin N → ℝ) :
    S.projSupport i (c • h) = c • S.projSupport i h := by
  ext r; simp only [projSupport, Pi.smul_apply, smul_eq_mul]; ring

/-- Projected outward unit normals on facet `i` in `u_i^⊥ ≃ ℝ^{m+1}`. -/
noncomputable def projNormal {m N : ℕ} (S : SimpleSpec (m + 1) N) (i : Fin N) :
    Fin (S.adjFacets i).card → (Fin (m + 1) → ℝ) :=
  fun k =>
    let j := (S.adjEquiv i k).1
    (S.adjSin i j)⁻¹ • Fin.tail ((orthoFrame (S.u i) (S.u_unit i))ᵀ *ᵥ S.u j)

lemma projNormal_unit {m N : ℕ} (S : SimpleSpec (m + 1) N) (i : Fin N)
    (k : Fin (S.adjFacets i).card) :
    vdot (S.projNormal i k) (S.projNormal i k) = 1 := by
  let j := (S.adjEquiv i k).1
  have hj : j ∈ S.adjFacets i := (S.adjEquiv i k).2
  set w := (orthoFrame (S.u i) (S.u_unit i))ᵀ *ᵥ S.u j
  have hw_norm : vdot w w = 1 := by
    rw [orthoFrame_vdot_pres, S.u_unit j]
  have hw0 : w 0 = vdot (S.u i) (S.u j) := orthoFrame_transpose_mulVec_zero _ _ _
  have htail : vdot (Fin.tail w) (Fin.tail w) = 1 - (vdot (S.u i) (S.u j)) ^ 2 := by
    have hsplit : vdot w w = w 0 * w 0 + vdot (Fin.tail w) (Fin.tail w) := by
      unfold vdot
      rw [Fin.sum_univ_succ]
      rfl
    rw [hw_norm, hw0] at hsplit
    linarith
  dsimp only [projNormal]
  change vdot ((S.adjSin i j)⁻¹ • Fin.tail w) ((S.adjSin i j)⁻¹ • Fin.tail w) = 1
  rw [vdot_smul_left, vdot_smul_right, htail, ← S.adjSin_sq hj]
  have hs := (S.adjSin_pos hj).ne'
  field_simp [hs]

lemma vdot_projNormal_eq {m N : ℕ} (S : SimpleSpec (m + 1) N) (i : Fin N)
    (k : Fin (S.adjFacets i).card) (s : ℝ) (w : Fin (m + 1) → ℝ) :
    vdot (S.u (S.adjEquiv i k).1) (orthoFrame (S.u i) (S.u_unit i) *ᵥ Fin.cons s w) =
      s * vdot (S.u i) (S.u (S.adjEquiv i k).1) +
        S.adjSin i (S.adjEquiv i k).1 * vdot (S.projNormal i k) w := by
  let j := (S.adjEquiv i k).1
  have hj : j ∈ S.adjFacets i := (S.adjEquiv i k).2
  rw [orthoFrame_vdot_mulVec]
  set q := (orthoFrame (S.u i) (S.u_unit i))ᵀ *ᵥ S.u j
  have hq0 : q 0 = vdot (S.u i) (S.u j) := orthoFrame_transpose_mulVec_zero _ _ _
  have hsplit : vdot q (Fin.cons s w) = q 0 * s + vdot (Fin.tail q) w := by
    unfold vdot
    rw [Fin.sum_univ_succ]
    simp [Fin.tail]
  change vdot q (Fin.cons s w) =
    s * vdot (S.u i) (S.u j) + S.adjSin i j * vdot ((S.adjSin i j)⁻¹ • Fin.tail q) w
  rw [hsplit, hq0, vdot_smul_left]
  have hs := (S.adjSin_pos hj).ne'
  field_simp [hs]

/-- Vertex sets of facet `i`: `{v.erase i | v ∈ S.V, i ∈ v}` reindexed via `adjEquiv i`. -/
noncomputable def facetVertices {m N : ℕ} (S : SimpleSpec (m + 1) N) (i : Fin N) :
    Finset (Finset (Fin (S.adjFacets i).card)) :=
  (S.V.filter (fun v => i ∈ v)).image (fun v =>
    Finset.univ.filter (fun k : Fin (S.adjFacets i).card => (S.adjEquiv i k).1 ∈ v))

lemma facetVertices_card {m N : ℕ} (S : SimpleSpec (m + 1) N) (i : Fin N)
    {v : Finset (Fin N)} (hv : v ∈ S.V) (hi : i ∈ v) :
    (Finset.univ.filter (fun k : Fin (S.adjFacets i).card => (S.adjEquiv i k).1 ∈ v)).card =
      m + 1 := by
  have hcard_erase : (v.erase i).card = m + 1 := by
    have := Finset.card_erase_add_one hi
    have hvcard := S.V_card v hv
    omega
  trans (v.erase i).card
  · refine Finset.card_bij (fun k _ => (S.adjEquiv i k).1) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk
      have hne : (S.adjEquiv i k).1 ≠ i := by
        have hmem := (S.adjEquiv i k).2
        simp only [adjFacets, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem.1
      exact Finset.mem_erase.mpr ⟨hne, hk.2⟩
    · intro k₁ _ k₂ _ heq
      exact (S.adjEquiv i).injective (Subtype.ext heq)
    · intro j hj
      rw [Finset.mem_erase] at hj
      have hj_adj : j ∈ S.adjFacets i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1, v, hv, hi, hj.2⟩
      refine ⟨(S.adjEquiv i).symm ⟨j, hj_adj⟩, ?_, by simp⟩
      simp [hj.2]
  · exact hcard_erase

lemma facetVertices_indep {m N : ℕ} (S : SimpleSpec (m + 1) N) (i : Fin N)
    {v : Finset (Fin N)} (hv : v ∈ S.V) (hi : i ∈ v) :
    LinearIndependent ℝ
      (fun k : ↥(Finset.univ.filter (fun k : Fin (S.adjFacets i).card => (S.adjEquiv i k).1 ∈ v)) =>
        S.projNormal i k.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- Lift to a linear combination of `{S.u j | j ∈ v}`: `Qᵀ *ᵥ (∑ c_k / s_{i, j_k} u_{j_k})`
  -- has tail `0`, hence `∑ c_k / s_{i, j_k} u_{j_k} = α • u_i`!
  let T := Finset.univ.filter (fun k : Fin (S.adjFacets i).card => (S.adjEquiv i k).1 ∈ v)
  let Q := orthoFrame (S.u i) (S.u_unit i)
  let wsum : Fin (m + 2) → ℝ :=
    ∑ k : T, (c k / S.adjSin i (S.adjEquiv i k.1).1) • S.u (S.adjEquiv i k.1).1
  have htail0 : Fin.tail (Qᵀ *ᵥ wsum) = 0 := by
    ext r
    have hcr := congr_fun hc r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, projNormal] at hcr
    simp only [Fin.tail, Pi.zero_apply, wsum, Matrix.mulVec_sum, Matrix.mulVec_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    convert hcr using 1
    refine Finset.sum_congr rfl fun k _ => by
      dsimp only [Q, Fin.tail]
      ring
  let α : ℝ := -(Qᵀ *ᵥ wsum) 0
  have hQeq : Qᵀ *ᵥ (wsum + α • S.u i) = 0 := by
    ext r
    refine Fin.cases ?_ ?_ r
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hu0 : (Qᵀ *ᵥ S.u i) 0 = 1 := by
        dsimp only [Q]
        rw [orthoFrame_transpose_mulVec_zero, S.u_unit i]
      rw [hu0]
      dsimp only [α]; simp
    · intro k
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hu_orth : (Qᵀ *ᵥ S.u i) k.succ = 0 := orthoFrame_transpose_mulVec_u_succ (S.u i) (S.u_unit i) k
      have htk := congr_fun htail0 k
      simp only [Fin.tail, Pi.zero_apply] at htk
      rw [htk, hu_orth]; simp
  have hzero : wsum + α • S.u i = 0 := by
    have := congr_arg (Q *ᵥ ·) hQeq
    rw [Matrix.mulVec_mulVec, orthoFrame_mul_transpose, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  -- Express `wsum + α • S.u i` as a sum over `v` and apply `S.V_indep v hv`.
  let coeff : v → ℝ := fun a =>
    if a.1 = i then α
    else if ha : a.1 ∈ S.adjFacets i then
      let k := (S.adjEquiv i).symm ⟨a.1, ha⟩
      if hk : k ∈ T then c ⟨k, hk⟩ / S.adjSin i a.1 else 0
    else 0
  have hsum_v : ∑ a : v, coeff a • S.u a.1 = wsum + α • S.u i := by
    have hsplit : ∑ a : v, coeff a • S.u a.1 =
        coeff ⟨i, hi⟩ • S.u i + ∑ a ∈ Finset.univ.erase (⟨i, hi⟩ : v), coeff a • S.u a.1 :=
      (Finset.add_sum_erase Finset.univ (fun a : v => coeff a • S.u a.1)
        (Finset.mem_univ (⟨i, hi⟩ : v))).symm
    have hi_term : coeff ⟨i, hi⟩ • S.u i = α • S.u i := by simp [coeff]
    rw [hsplit, hi_term, add_comm (α • S.u i)]
    congr 1
    symm
    refine Finset.sum_bij (fun (k : T) _ => (⟨(S.adjEquiv i k.1).1, (Finset.mem_filter.mp k.2).2⟩ : v))
      ?_ ?_ ?_ ?_
    · intro k _
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hne : (S.adjEquiv i k.1).1 ≠ i := by
        have hmem := (S.adjEquiv i k.1).2
        simp only [adjFacets, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem.1
      exact hne (congr_arg Subtype.val heq)
    · intro k₁ _ k₂ _ heq
      have hval : (S.adjEquiv i k₁.1).1 = (S.adjEquiv i k₂.1).1 :=
        congr_arg (Subtype.val : v → Fin N) heq
      exact Subtype.ext ((S.adjEquiv i).injective (Subtype.ext hval))
    · intro a ha
      rw [Finset.mem_erase] at ha
      have hne : a.1 ≠ i := fun h => ha.1 (Subtype.ext h)
      have hadj : a.1 ∈ S.adjFacets i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, v, hv, hi, a.2⟩
      let k := (S.adjEquiv i).symm ⟨a.1, hadj⟩
      have hk : k ∈ T := by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, k, Equiv.apply_symm_apply]
        exact a.2
      refine ⟨⟨k, hk⟩, Finset.mem_univ _, ?_⟩
      ext
      simp [k]
    · intro k _
      have hmem := (S.adjEquiv i k.1).2
      have hne : (S.adjEquiv i k.1).1 ≠ i := by
        simp only [adjFacets, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem.1
      have hsymm : (S.adjEquiv i).symm ⟨(S.adjEquiv i k.1).1, hmem⟩ = k.1 := by
        simp
      have hk2 : k.1 ∈ T := k.2
      simp only [coeff, hne, ↓reduceIte, hmem, ↓reduceDIte, hsymm, hk2, Subtype.coe_eta]
  have hcoeff0 := Fintype.linearIndependent_iff.mp (S.V_indep v hv) coeff (hsum_v.trans hzero)
  intro k
  have hmem := (S.adjEquiv i k.1).2
  have hne : (S.adjEquiv i k.1).1 ≠ i := by
    simp only [adjFacets, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem.1
  have hsymm : (S.adjEquiv i).symm ⟨(S.adjEquiv i k.1).1, hmem⟩ = k.1 := by
    simp
  have hk2 : k.1 ∈ T := k.2
  have ha0 := hcoeff0 ⟨(S.adjEquiv i k.1).1, (Finset.mem_filter.mp k.2).2⟩
  simp only [coeff, hne, ↓reduceIte, hmem, ↓reduceDIte, hsymm, hk2] at ha0
  exact (div_eq_zero_iff.mp ha0).resolve_right (S.adjSin_pos hmem).ne'

lemma facetVert_eq {m N : ℕ} (S : SimpleSpec (m + 1) N) (i : Fin N)
    {v : Finset (Fin N)} (hv : v ∈ S.V) (hi : i ∈ v) (h : Fin N → ℝ) :
    vertOf (S.projNormal i)
        (Finset.univ.filter (fun k : Fin (S.adjFacets i).card => (S.adjEquiv i k).1 ∈ v))
        (S.facetVertices_card i hv hi) (S.projSupport i h) =
      Fin.tail ((orthoFrame (S.u i) (S.u_unit i))ᵀ *ᵥ vertOf S.u v (S.V_card v hv) h) := by
  symm
  refine vertOf_unique (S.projNormal i) _ (S.facetVertices_card i hv hi)
    (S.facetVertices_indep i hv hi) (S.projSupport i h) _ ?_
  intro k hk
  rw [Finset.mem_filter] at hk
  set p := vertOf S.u v (S.V_card v hv) h
  set Q := orthoFrame (S.u i) (S.u_unit i)
  have hp_cons : Q *ᵥ Fin.cons (h i) (Fin.tail (Qᵀ *ᵥ p)) = p := by
    have h0 : (Qᵀ *ᵥ p) 0 = h i := by
      rw [orthoFrame_transpose_mulVec_zero]
      exact vertOf_vdot_mem S.u v (S.V_card v hv) (S.V_indep v hv) h hi
    have hfin : Fin.cons (h i) (Fin.tail (Qᵀ *ᵥ p)) = Qᵀ *ᵥ p := by
      rw [← h0, Fin.cons_self_tail]
    rw [hfin, Matrix.mulVec_mulVec, orthoFrame_mul_transpose, Matrix.one_mulVec]
  have hvdot_j : vdot (S.u (S.adjEquiv i k).1) p = h (S.adjEquiv i k).1 :=
    vertOf_vdot_mem S.u v (S.V_card v hv) (S.V_indep v hv) h hk.2
  have heq := S.vdot_projNormal_eq i k (h i) (Fin.tail (Qᵀ *ᵥ p))
  rw [hp_cons, hvdot_j] at heq
  dsimp only [projSupport]
  have hs := (S.adjSin_pos (S.adjEquiv i k).2).ne'
  rw [eq_div_iff hs]
  linarith

/-- Passing from a simple `(m + 2)`-polytope family `S` to its facet `i` produces a simple
`(m + 1)`-polytope family `S.facetSpec i` in dimension `m + 1`. -/
noncomputable def facetSpec {m N : ℕ} (S : SimpleSpec (m + 1) N) (i : Fin N) :
    SimpleSpec m (S.adjFacets i).card where
  u := S.projNormal i
  u_unit := S.projNormal_unit i
  V := S.facetVertices i
  V_nonempty := by
    obtain ⟨v, hv, hi⟩ := S.facet_used i
    exact ⟨_, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hi⟩, rfl⟩⟩
  V_card := by
    intro v' hv'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
    rw [Finset.mem_filter] at hv
    exact S.facetVertices_card i hv.1 hv.2
  V_indep := by
    intro v' hv'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
    rw [Finset.mem_filter] at hv
    exact S.facetVertices_indep i hv.1 hv.2
  V_cover := by
    intro w
    set Q := orthoFrame (S.u i) (S.u_unit i)
    set c₀ : Fin (m + 2) → ℝ := Q *ᵥ Fin.cons 0 w
    obtain ⟨v_i, hv_i, hi_vi⟩ := S.facet_used i
    set p_i := vertOf S.u v_i (S.V_card v_i hv_i) S.h₀
    -- Choose `M > 0` large enough that `c₀ + M • u_i` beats every vertex not on facet `i`.
    let badV := S.V.filter (fun v => i ∉ v)
    let ratios : Finset ℝ := badV.image (fun v =>
      if hv : v ∈ S.V then
        (vdot c₀ (vertOf S.u v (S.V_card v hv) S.h₀) - vdot c₀ p_i) /
          (S.h₀ i - vdot (S.u i) (vertOf S.u v (S.V_card v hv) S.h₀))
      else 0)
    set M : ℝ := max 1 (ratios.fold max 0 id + 1)
    have hM_gt : ∀ v (hv : v ∈ S.V), i ∉ v →
        (vdot c₀ (vertOf S.u v (S.V_card v hv) S.h₀) - vdot c₀ p_i) /
          (S.h₀ i - vdot (S.u i) (vertOf S.u v (S.V_card v hv) S.h₀)) < M := by
      intro v hv hni
      have hmem : ((vdot c₀ (vertOf S.u v (S.V_card v hv) S.h₀) - vdot c₀ p_i) /
          (S.h₀ i - vdot (S.u i) (vertOf S.u v (S.V_card v hv) S.h₀))) ∈ ratios := by
        refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hni⟩, ?_⟩
        simp only [hv, ↓reduceDIte]
      have hle : (vdot c₀ (vertOf S.u v (S.V_card v hv) S.h₀) - vdot c₀ p_i) /
          (S.h₀ i - vdot (S.u i) (vertOf S.u v (S.V_card v hv) S.h₀)) ≤ ratios.fold max 0 id :=
        (Finset.le_fold_max _).mpr (Or.inr ⟨_, hmem, le_rfl⟩)
      have hM2 : ratios.fold max 0 id + 1 ≤ M := le_max_right _ _
      linarith
    obtain ⟨v, hv, α, hα_nn, hα_supp, hc⟩ := S.V_cover (c₀ + M • S.u i)
    -- Show `i ∈ v`: otherwise `v_i` has strictly higher inner product with `c₀ + M • u_i`.
    have hi_v : i ∈ v := by
      by_contra hni
      have hmax := S.normal_cone_max hv hα_nn hc (S.vert_mem_polytope S.inCone_h₀ hv_i)
      have hpos_den : 0 < S.h₀ i - vdot (S.u i) (vertOf S.u v (S.V_card v hv) S.h₀) :=
        sub_pos.mpr (S.h₀_cone v hv i hni)
      have hlt := (div_lt_iff₀ hpos_den).mp (hM_gt v hv hni)
      have hpi_u : vdot (S.u i) p_i = S.h₀ i :=
        vertOf_vdot_mem S.u v_i (S.V_card v_i hv_i) (S.V_indep v_i hv_i) S.h₀ hi_vi
      rw [vdot_add_left, vdot_smul_left, vdot_add_left, vdot_smul_left, hpi_u] at hmax
      linarith
    let v' := Finset.univ.filter (fun k : Fin (S.adjFacets i).card => (S.adjEquiv i k).1 ∈ v)
    refine ⟨v', Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hi_v⟩, rfl⟩,
      fun k => if k ∈ v' then α (S.adjEquiv i k).1 * S.adjSin i (S.adjEquiv i k).1 else 0,
      ?_, ?_, ?_⟩
    · intro k
      dsimp only
      split_ifs
      · exact mul_nonneg (hα_nn _) (le_of_lt (S.adjSin_pos (S.adjEquiv i k).2))
      · exact le_rfl
    · intro k hk; simp [hk]
    · -- Project `c₀ + M • u_i = ∑ j ∈ v, α j • u_j` via `Fin.tail (Qᵀ *ᵥ ·)`.
      have hQtail_lhs : Fin.tail (Qᵀ *ᵥ (c₀ + M • S.u i)) = w := by
        ext r
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Fin.tail, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        have hc0_t : (Qᵀ *ᵥ c₀) r.succ = w r := by
          dsimp only [c₀]
          rw [Matrix.mulVec_mulVec, orthoFrame_transpose_mul_self, Matrix.one_mulVec, Fin.cons_succ]
        have hui_t : (Qᵀ *ᵥ S.u i) r.succ = 0 :=
          orthoFrame_transpose_mulVec_u_succ (S.u i) (S.u_unit i) r
        rw [hc0_t, hui_t]; ring
      rw [← hQtail_lhs, hc]
      ext r
      simp only [Fin.tail, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [← Finset.add_sum_erase v _ hi_v]
      have hui_t : (Qᵀ *ᵥ S.u i) r.succ = 0 :=
        orthoFrame_transpose_mulVec_u_succ (S.u i) (S.u_unit i) r
      rw [hui_t, mul_zero, zero_add]
      symm
      refine Finset.sum_bij (fun k _ => (S.adjEquiv i k).1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter] at hk
        have hne : (S.adjEquiv i k).1 ≠ i := by
          have hmem := (S.adjEquiv i k).2
          simp only [adjFacets, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact hmem.1
        exact Finset.mem_erase.mpr ⟨hne, hk.2⟩
      · intro k₁ _ k₂ _ heq
        exact (S.adjEquiv i).injective (Subtype.ext heq)
      · intro j hj
        rw [Finset.mem_erase] at hj
        have hadj : j ∈ S.adjFacets i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1, v, hv, hi_v, hj.2⟩
        refine ⟨(S.adjEquiv i).symm ⟨j, hadj⟩, ?_, by simp⟩
        simp [v', hj.2]
      · intro k hk
        have hs := (S.adjSin_pos (S.adjEquiv i k).2).ne'
        simp only [hk, ↓reduceIte, projNormal, Pi.smul_apply, smul_eq_mul, Fin.tail]
        dsimp only [Q]
        field_simp [hs]
  facet_used := by
    intro k
    have hmem := (S.adjEquiv i k).2
    simp only [adjFacets, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨_, v, hv, hi, hj⟩ := hmem
    refine ⟨Finset.univ.filter (fun k' => (S.adjEquiv i k').1 ∈ v),
      Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hi⟩, rfl⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hj
  h₀ := S.projSupport i S.h₀
  h₀_cone := by
    intro v' hv' k hk
    obtain ⟨v, hv_mem, rfl⟩ := Finset.mem_image.mp hv'
    rw [Finset.mem_filter] at hv_mem
    obtain ⟨hv, hi⟩ := hv_mem
    have hj_not : (S.adjEquiv i k).1 ∉ v := by
      intro hmem
      exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    rw [S.facetVert_eq i hv hi S.h₀]
    set p := vertOf S.u v (S.V_card v hv) S.h₀
    set Q := orthoFrame (S.u i) (S.u_unit i)
    have hp_cons : Q *ᵥ Fin.cons (S.h₀ i) (Fin.tail (Qᵀ *ᵥ p)) = p := by
      have h0 : (Qᵀ *ᵥ p) 0 = S.h₀ i := by
        rw [orthoFrame_transpose_mulVec_zero]
        exact vertOf_vdot_mem S.u v (S.V_card v hv) (S.V_indep v hv) S.h₀ hi
      have hfin : Fin.cons (S.h₀ i) (Fin.tail (Qᵀ *ᵥ p)) = Qᵀ *ᵥ p := by
        rw [← h0, Fin.cons_self_tail]
      rw [hfin, Matrix.mulVec_mulVec, orthoFrame_mul_transpose, Matrix.one_mulVec]
    have hstrict := S.h₀_cone v hv (S.adjEquiv i k).1 hj_not
    have heq := S.vdot_projNormal_eq i k (S.h₀ i) (Fin.tail (Qᵀ *ᵥ p))
    rw [hp_cons] at heq
    have hs := S.adjSin_pos (S.adjEquiv i k).2
    dsimp only [projSupport]
    rw [lt_div_iff₀ hs]
    linarith

lemma inCone_facetSpec {m N : ℕ} (S : SimpleSpec (m + 1) N) (i : Fin N)
    {h : Fin N → ℝ} (hh : S.InCone h) :
    (S.facetSpec i).InCone (S.projSupport i h) := by
  intro v' hv' k hk
  obtain ⟨v, hv_mem, rfl⟩ := Finset.mem_image.mp hv'
  rw [Finset.mem_filter] at hv_mem
  obtain ⟨hv, hi⟩ := hv_mem
  have hj_not : (S.adjEquiv i k).1 ∉ v := fun hmem =>
    hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
  change vdot (S.projNormal i k)
    (vertOf (S.projNormal i) _ _ (S.projSupport i h)) < S.projSupport i h k
  rw [S.facetVert_eq i hv hi h]
  set p := vertOf S.u v (S.V_card v hv) h
  set Q := orthoFrame (S.u i) (S.u_unit i)
  have hp_cons : Q *ᵥ Fin.cons (h i) (Fin.tail (Qᵀ *ᵥ p)) = p := by
    have h0 : (Qᵀ *ᵥ p) 0 = h i := by
      rw [orthoFrame_transpose_mulVec_zero]
      exact vertOf_vdot_mem S.u v (S.V_card v hv) (S.V_indep v hv) h hi
    have hfin : Fin.cons (h i) (Fin.tail (Qᵀ *ᵥ p)) = Qᵀ *ᵥ p := by
      rw [← h0, Fin.cons_self_tail]
    rw [hfin, Matrix.mulVec_mulVec, orthoFrame_mul_transpose, Matrix.one_mulVec]
  have hstrict := hh v hv (S.adjEquiv i k).1 hj_not
  have heq := S.vdot_projNormal_eq i k (h i) (Fin.tail (Qᵀ *ᵥ p))
  rw [hp_cons] at heq
  have hs := S.adjSin_pos (S.adjEquiv i k).2
  dsimp only [projSupport]
  rw [lt_div_iff₀ hs]
  linarith

/-- The cross-section of `S.polytope h` at `u_i · z = h_i` in the rotated frame `orthoFrame (u i)`
is identically `(S.facetSpec i).polytope (S.projSupport i h)`. -/
lemma slice_eq_facetPolytope {m N : ℕ} (S : SimpleSpec (m + 1) N) (i : Fin N)
    {h : Fin N → ℝ} (hh : S.InCone h) :
    {w : Fin (m + 1) → ℝ |
      orthoFrame (S.u i) (S.u_unit i) *ᵥ Fin.cons (h i) w ∈ S.polytope h} =
      (S.facetSpec i).polytope (S.projSupport i h) := by
  apply Set.Subset.antisymm
  · intro w hw k
    have hj := hw (S.adjEquiv i k).1
    have heq := S.vdot_projNormal_eq i k (h i) w
    have hs := S.adjSin_pos (S.adjEquiv i k).2
    change vdot (S.projNormal i k) w ≤ S.projSupport i h k
    dsimp only [projSupport]
    rw [le_div_iff₀ hs]
    linarith
  · rw [(S.facetSpec i).polytope_eq_convexHull (S.inCone_facetSpec i hh)]
    have hconv : Convex ℝ {w : Fin (m + 1) → ℝ |
        orthoFrame (S.u i) (S.u_unit i) *ᵥ Fin.cons (h i) w ∈ S.polytope h} := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      have hcomb : orthoFrame (S.u i) (S.u_unit i) *ᵥ Fin.cons (h i) (a • w₁ + b • w₂) =
          a • (orthoFrame (S.u i) (S.u_unit i) *ᵥ Fin.cons (h i) w₁) +
          b • (orthoFrame (S.u i) (S.u_unit i) *ᵥ Fin.cons (h i) w₂) := by
        rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
        congr 1; ext r
        refine Fin.cases ?_ ?_ r
        · simp only [Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith [show a * h i + b * h i = h i by rw [← add_mul, hab, one_mul]]
        · intro k; simp
      change _ ∈ S.polytope h
      rw [hcomb]
      exact S.polytope_convex h hw₁ hw₂ ha hb hab
    refine convexHull_min ?_ hconv
    rintro w ⟨v', hv', rfl⟩
    obtain ⟨v, hv_mem, rfl⟩ := Finset.mem_image.mp hv'
    rw [Finset.mem_filter] at hv_mem
    obtain ⟨hv, hi⟩ := hv_mem
    change orthoFrame (S.u i) (S.u_unit i) *ᵥ Fin.cons (h i)
      (vertOf (S.projNormal i) _ _ (S.projSupport i h)) ∈ S.polytope h
    rw [S.facetVert_eq i hv hi h]
    set p := vertOf S.u v (S.V_card v hv) h
    set Q := orthoFrame (S.u i) (S.u_unit i)
    have hp_cons : Q *ᵥ Fin.cons (h i) (Fin.tail (Qᵀ *ᵥ p)) = p := by
      have h0 : (Qᵀ *ᵥ p) 0 = h i := by
        rw [orthoFrame_transpose_mulVec_zero]
        exact vertOf_vdot_mem S.u v (S.V_card v hv) (S.V_indep v hv) h hi
      have hfin : Fin.cons (h i) (Fin.tail (Qᵀ *ᵥ p)) = Qᵀ *ᵥ p := by
        rw [← h0, Fin.cons_self_tail]
      rw [hfin, Matrix.mulVec_mulVec, orthoFrame_mul_transpose, Matrix.one_mulVec]
    rw [hp_cons]
    exact S.vert_mem_polytope hh hv

end SimpleSpec

end AlexandrovFenchel
end PosetNeighbors0311
