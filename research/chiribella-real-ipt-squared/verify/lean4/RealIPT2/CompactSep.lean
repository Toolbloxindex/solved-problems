import RealIPT2.Defs
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compactness of Trace-One Complex Separable Matrices via Carathéodory's Theorem

This file proves that for any dimensions `n, m`, the set `traceOneComplexSep n m` of trace-one
`ℂ`-separable bipartite matrices on `ℂ^n ⊗ ℂ^m` is compact (equal to the convex hull of the
compact set of unit-norm rank-1 product projectors `unitProdStates n m`), using Carathéodory's
theorem in the finite-dimensional real vector space `Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ`.

Consequently (`exists_threshold_not_complexSeparable`), if `M` is PSD with `Tr(M) > 0` and
`¬ IsComplexSeparable M`, and `N` is PSD, then there exists `ε₀ > 0` such that
`M + ε⁻² N` is not `ℂ`-separable for all `ε ≥ ε₀`.
-/

namespace RealIPT2

open scoped Matrix BigOperators ComplexOrder

/-- Unit Euclidean sphere in `ℂ^n` defined via `∑ i, Complex.normSq (a i) = 1`. -/
def unitSphereC (n : ℕ) : Set (Fin n → ℂ) :=
  {a | ∑ i : Fin n, Complex.normSq (a i) = 1}

lemma isCompact_unitSphereC (n : ℕ) : IsCompact (unitSphereC n) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hsub : unitSphereC n ⊆ Set.pi Set.univ fun _ : Fin n => Metric.closedBall (0 : ℂ) 1 := by
    intro a ha i _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : Complex.normSq (a i) ≤ 1 := by
      rw [← ha]
      exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (a j)) (Finset.mem_univ i)
    have hsq : ‖a i‖ ^ 2 ≤ 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]; simpa using hle
    nlinarith [norm_nonneg (a i)]
  have hclosed : IsClosed (unitSphereC n) :=
    isClosed_eq (continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i))
      continuous_const
  exact hbox.of_isClosed_subset hclosed hsub

/-- The set of unit-norm rank-1 complex product projectors `(a ⊗ b)(a ⊗ b)*`. -/
def unitProdStates (n m : ℕ) : Set (Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) :=
  (fun p : (Fin n → ℂ) × (Fin m → ℂ) => prodProjC p.1 p.2) '' (unitSphereC n ×ˢ unitSphereC m)

lemma continuous_prodProjC (n m : ℕ) :
    Continuous (fun p : (Fin n → ℂ) × (Fin m → ℂ) => prodProjC p.1 p.2) := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  have h1 : Continuous (fun p : (Fin n → ℂ) × (Fin m → ℂ) => p.1 x.1 * p.2 x.2) :=
    ((continuous_apply x.1).comp continuous_fst).mul ((continuous_apply x.2).comp continuous_snd)
  have h2 : Continuous (fun p : (Fin n → ℂ) × (Fin m → ℂ) => star (p.1 y.1 * p.2 y.2)) :=
    continuous_star.comp
      (((continuous_apply y.1).comp continuous_fst).mul ((continuous_apply y.2).comp continuous_snd))
  exact h1.mul h2

lemma isCompact_unitProdStates (n m : ℕ) : IsCompact (unitProdStates n m) :=
  ((isCompact_unitSphereC n).prod (isCompact_unitSphereC m)).image (continuous_prodProjC n m)

/-- **Carathéodory Compactness Theorem**: in any finite-dimensional real topological vector space `E`,
the convex hull of a compact set `K` is compact. -/
theorem isCompact_convexHull_of_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · rw [convexHull_empty]; exact isCompact_empty
  set N := Module.finrank ℝ E + 1
  -- Define the continuous map `(w, pts) ↦ ∑ i : Fin N, w i • pts i` on `stdSimplex ℝ (Fin N) × K^N`.
  let φ : (Fin N → ℝ) × (Fin N → E) → E := fun p => ∑ i : Fin N, p.1 i • p.2 i
  have hφ_cont : Continuous φ :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have hdom_compact : IsCompact (stdSimplex ℝ (Fin N) ×ˢ Set.pi Set.univ fun _ : Fin N => K) :=
    (isCompact_stdSimplex ℝ (Fin N)).prod (isCompact_univ_pi fun _ => hK)
  -- Show `convexHull ℝ K = φ '' (stdSimplex ℝ (Fin N) ×ˢ K^N)`!
  have himg : convexHull ℝ K = φ '' (stdSimplex ℝ (Fin N) ×ˢ Set.pi Set.univ fun _ : Fin N => K) := by
    apply Set.Subset.antisymm
    · intro x hx
      let t := Caratheodory.minCardFinsetOfMemConvexHull hx
      have ht_sub : (t : Set E) ⊆ K := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hx
      have ht_aff : AffineIndependent ℝ ((↑) : t → E) :=
        Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hx
      have ht_mem : x ∈ convexHull ℝ (t : Set E) := Caratheodory.mem_minCardFinsetOfMemConvexHull hx
      have ht_card : t.card ≤ N :=
        le_trans (by simpa using ht_aff.card_le_finrank_succ)
          (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      rw [Finset.convexHull_eq] at ht_mem
      rcases ht_mem with ⟨w, hw0, hw1, hwx⟩
      -- Embed `t` into `Fin N` via `Finset.equivFin` followed by `Fin.castLE ht_card`.
      let e : t ≃ Fin t.card := t.equivFin
      let emb : Fin t.card ↪ Fin N := Fin.castLEEmb ht_card
      let pts : Fin N → E := fun i =>
        if h : i.val < t.card then (e.symm ⟨i.val, h⟩).1 else k₀
      let wt : Fin N → ℝ := fun i =>
        if h : i.val < t.card then w (e.symm ⟨i.val, h⟩).1 else 0
      refine ⟨(wt, pts), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro i
        dsimp only [wt]
        split_ifs with h
        · exact hw0 _ (e.symm ⟨i.val, h⟩).2
        · exact le_rfl
      · -- `∑ i : Fin N, wt i = 1`
        have hsum : ∑ i : Fin N, wt i = ∑ y ∈ t, w y := by
          calc
            ∑ i : Fin N, wt i
              = ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < t.card), wt i := by
                  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < t.card)]
                  have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < t.card), wt i = 0 := by
                    refine Finset.sum_eq_zero fun i hi => ?_
                    simp [wt, (Finset.mem_filter.mp hi).2]
                  rw [h0, add_zero]
            _ = ∑ j : Fin t.card, w (e.symm j).1 := by
                  refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_univ _
                  · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                  · intro j _
                    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt ht_card⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by simp⟩
                  · intro i hi
                    simp [wt, (Finset.mem_filter.mp hi).2]
            _ = ∑ y : t, w y.1 := Equiv.sum_comp e.symm (fun y : t => w y.1)
            _ = ∑ y ∈ t, w y := Finset.sum_coe_sort t w
        rw [hsum, hw1]
      · intro i _
        dsimp only [pts]
        split_ifs with h
        · exact ht_sub (e.symm ⟨i.val, h⟩).2
        · exact hk₀
      · -- `∑ i : Fin N, wt i • pts i = x`
        dsimp only [φ]
        have hsum : ∑ i : Fin N, wt i • pts i = ∑ y ∈ t, w y • y := by
          calc
            ∑ i : Fin N, wt i • pts i
              = ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < t.card), wt i • pts i := by
                  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < t.card)]
                  have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < t.card), wt i • pts i = 0 := by
                    refine Finset.sum_eq_zero fun i hi => ?_
                    simp [wt, (Finset.mem_filter.mp hi).2]
                  rw [h0, add_zero]
            _ = ∑ j : Fin t.card, w (e.symm j).1 • (e.symm j).1 := by
                  refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_univ _
                  · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                  · intro j _
                    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt ht_card⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by simp⟩
                  · intro i hi
                    simp [wt, pts, (Finset.mem_filter.mp hi).2]
            _ = ∑ y : t, w y.1 • y.1 := Equiv.sum_comp e.symm (fun y : t => w y.1 • y.1)
            _ = ∑ y ∈ t, w y • y := Finset.sum_coe_sort t (fun y => w y • y)
        rw [hsum]
        simpa [Finset.centerMass, hw1] using hwx
    · rintro _ ⟨⟨w, pts⟩, ⟨⟨hw0, hw1⟩, hpts⟩, rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw0 i) hw1
        fun i _ => subset_convexHull ℝ K (hpts i (Set.mem_univ i))
  rw [himg]
  exact hdom_compact.image hφ_cont

/-- Trace-one complex separable matrices on `ℂ^n ⊗ ℂ^m`. -/
def traceOneComplexSep (n m : ℕ) : Set (Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) :=
  {M | IsComplexSeparable M ∧ M.trace = 1}

lemma trace_prodProjC {n m : ℕ} (a : Fin n → ℂ) (b : Fin m → ℂ) :
    (prodProjC a b).trace =
      ((∑ i : Fin n, Complex.normSq (a i)) * (∑ p : Fin m, Complex.normSq (b p)) : ℝ) := by
  change ∑ x : Fin n × Fin m, prodProjC a b x x = _
  rw [Fintype.sum_prod_type]
  simp only [prodProjC, Matrix.vecMulVec_apply, Pi.star_apply, star_mul',
    Complex.ofReal_mul, Complex.ofReal_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have ha : a i * star (a i) = (Complex.normSq (a i) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  have hb : b p * star (b p) = (Complex.normSq (b p) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  calc
    a i * b p * (star (a i) * star (b p))
      = (a i * star (a i)) * (b p * star (b p)) := by ring
    _ = (Complex.normSq (a i) : ℂ) * (Complex.normSq (b p) : ℂ) := by rw [ha, hb]

lemma isComplexSeparable_add {n m : ℕ}
    {M₁ M₂ : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ}
    (h₁ : IsComplexSeparable M₁) (h₂ : IsComplexSeparable M₂) :
    IsComplexSeparable (M₁ + M₂) := by
  rcases h₁ with ⟨k₁, a₁, b₁, rfl⟩
  rcases h₂ with ⟨k₂, a₂, b₂, rfl⟩
  refine ⟨k₁ + k₂,
    fun r => match finSumFinEquiv.symm r with | Sum.inl i => a₁ i | Sum.inr j => a₂ j,
    fun r => match finSumFinEquiv.symm r with | Sum.inl i => b₁ i | Sum.inr j => b₂ j, ?_⟩
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp [Fintype.sum_sum_type]

/-- Exact characterization `traceOneComplexSep n m = convexHull ℝ (unitProdStates n m)`. -/
theorem traceOneComplexSep_eq_convexHull (n m : ℕ) :
    traceOneComplexSep n m = convexHull ℝ (unitProdStates n m) := by
  apply Set.Subset.antisymm
  · rintro M ⟨⟨k, a, b, rfl⟩, htr⟩
    classical
    let na : Fin k → ℝ := fun r => ∑ i : Fin n, Complex.normSq (a r i)
    let nb : Fin k → ℝ := fun r => ∑ p : Fin m, Complex.normSq (b r p)
    let w : Fin k → ℝ := fun r => na r * nb r
    have hna0 : ∀ r, 0 ≤ na r := fun r => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    have hnb0 : ∀ r, 0 ≤ nb r := fun r => Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _
    have hw0 : ∀ r, 0 ≤ w r := fun r => mul_nonneg (hna0 r) (hnb0 r)
    have hw_sum : ∑ r : Fin k, w r = 1 := by
      have h1 : (∑ r : Fin k, prodProjC (a r) (b r)).trace = ((∑ r : Fin k, w r : ℝ) : ℂ) := by
        rw [Matrix.trace_sum, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun r _ => trace_prodProjC (a r) (b r)
      rw [h1] at htr
      exact Complex.ofReal_injective (by simpa using htr)
    let s : Finset (Fin k) := Finset.univ.filter (fun r => w r ≠ 0)
    have hna_pos : ∀ r ∈ s, 0 < na r := by
      intro r hr
      have hne : w r ≠ 0 := (Finset.mem_filter.mp hr).2
      exact lt_of_le_of_ne (hna0 r) (fun h0 => hne (by simp [w, ← h0]))
    have hnb_pos : ∀ r ∈ s, 0 < nb r := by
      intro r hr
      have hne : w r ≠ 0 := (Finset.mem_filter.mp hr).2
      exact lt_of_le_of_ne (hnb0 r) (fun h0 => hne (by simp [w, ← h0]))
    have hzero_term : ∀ r : Fin k, r ∉ s → prodProjC (a r) (b r) = 0 := by
      intro r hr
      have hwz : w r = 0 := by
        by_contra hne; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rcases mul_eq_zero.mp hwz with ha0 | hb0
      · have hall : ∀ i, a r i = 0 := fun i =>
          Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
            (fun j _ => Complex.normSq_nonneg (a r j))).mp ha0 i (Finset.mem_univ i))
        ext ⟨i, p⟩ ⟨j, q⟩; simp [prodProjC, Matrix.vecMulVec_apply, hall i]
      · have hall : ∀ p, b r p = 0 := fun p =>
          Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
            (fun q _ => Complex.normSq_nonneg (b r q))).mp hb0 p (Finset.mem_univ p))
        ext ⟨i, p⟩ ⟨j, q⟩; simp [prodProjC, Matrix.vecMulVec_apply, hall p]
    let aHat : Fin k → Fin n → ℂ := fun r i => (((Real.sqrt (na r))⁻¹ : ℝ) : ℂ) * a r i
    let bHat : Fin k → Fin m → ℂ := fun r p => (((Real.sqrt (nb r))⁻¹ : ℝ) : ℂ) * b r p
    have hterm_mem : ∀ r ∈ s, prodProjC (aHat r) (bHat r) ∈ unitProdStates n m := by
      intro r hr
      refine ⟨(aHat r, bHat r), ⟨?_, ?_⟩, rfl⟩
      · have hpos := hna_pos r hr
        change ∑ i : Fin n, Complex.normSq ((((Real.sqrt (na r))⁻¹ : ℝ) : ℂ) * a r i) = 1
        simp_rw [map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
        have hsq : (Real.sqrt (na r))⁻¹ * (Real.sqrt (na r))⁻¹ = (na r)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hpos)]
        rw [hsq]; exact inv_mul_cancel₀ (ne_of_gt hpos)
      · have hpos := hnb_pos r hr
        change ∑ p : Fin m, Complex.normSq ((((Real.sqrt (nb r))⁻¹ : ℝ) : ℂ) * b r p) = 1
        simp_rw [map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
        have hsq : (Real.sqrt (nb r))⁻¹ * (Real.sqrt (nb r))⁻¹ = (nb r)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hpos)]
        rw [hsq]; exact inv_mul_cancel₀ (ne_of_gt hpos)
    have hterm_eq : ∀ r ∈ s, w r • prodProjC (aHat r) (bHat r) = prodProjC (a r) (b r) := by
      intro r hr
      have hposA := hna_pos r hr
      have hposB := hnb_pos r hr
      ext ⟨i, p⟩ ⟨j, q⟩
      simp only [Matrix.smul_apply, Complex.real_smul, prodProjC, Matrix.vecMulVec_apply,
        Pi.star_apply, aHat, bHat, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsqA : (((Real.sqrt (na r))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (na r))⁻¹ : ℝ) : ℂ) = ((na r : ℂ))⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (le_of_lt hposA), Complex.ofReal_inv]
      have hsqB : (((Real.sqrt (nb r))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (nb r))⁻¹ : ℝ) : ℂ) = ((nb r : ℂ))⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (le_of_lt hposB), Complex.ofReal_inv]
      have hneA : (na r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hposA)
      have hneB : (nb r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hposB)
      calc
        (w r : ℂ) *
            ((((Real.sqrt (na r))⁻¹ : ℝ) : ℂ) * a r i * ((((Real.sqrt (nb r))⁻¹ : ℝ) : ℂ) * b r p) *
              ((((Real.sqrt (na r))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (a r j) *
                ((((Real.sqrt (nb r))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (b r q))))
          = ((na r : ℂ) * ((((Real.sqrt (na r))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (na r))⁻¹ : ℝ) : ℂ))) *
            ((nb r : ℂ) * ((((Real.sqrt (nb r))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (nb r))⁻¹ : ℝ) : ℂ))) *
            (a r i * b r p * ((starRingEnd ℂ) (a r j) * (starRingEnd ℂ) (b r q))) := by
              simp only [w, Complex.ofReal_mul]; ring
        _ = a r i * b r p * ((starRingEnd ℂ) (a r j) * (starRingEnd ℂ) (b r q)) := by
              rw [hsqA, hsqB, mul_inv_cancel₀ hneA, mul_inv_cancel₀ hneB, one_mul, one_mul]
    have hM_eq : ∑ r : Fin k, prodProjC (a r) (b r) =
        ∑ r ∈ s, w r • prodProjC (aHat r) (bHat r) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin k => w r ≠ 0)]
      have h0 : ∑ r ∈ Finset.univ.filter (fun r : Fin k => ¬ w r ≠ 0), prodProjC (a r) (b r) = 0 :=
        Finset.sum_eq_zero fun r hr => hzero_term r (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr
          simp [s, hr])
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun r hr => (hterm_eq r hr).symm
    have hws_sum : ∑ r ∈ s, w r = 1 := by
      rw [← hw_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin k => w r ≠ 0)]
      have h0 : ∑ r ∈ Finset.univ.filter (fun r : Fin k => ¬ w r ≠ 0), w r = 0 :=
        Finset.sum_eq_zero fun r hr => by simpa using (Finset.mem_filter.mp hr).2
      rw [h0, add_zero]
    rw [hM_eq]
    exact (convex_convexHull ℝ (unitProdStates n m)).sum_mem (fun r _ => hw0 r) hws_sum
      fun r hr => subset_convexHull ℝ _ (hterm_mem r hr)
  · refine convexHull_min ?_ ?_
    · rintro M ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      refine ⟨⟨1, fun _ => a, fun _ => b, by simp⟩, ?_⟩
      rw [trace_prodProjC, ha, hb]; simp
    · intro M₁ hM₁ M₂ hM₂ c₁ c₂ hc₁ hc₂ hc12
      refine ⟨?_, ?_⟩
      · have h1 : IsComplexSeparable ((c₁ : ℂ) • M₁) := hM₁.1.smul hc₁
        have h2 : IsComplexSeparable ((c₂ : ℂ) • M₂) := hM₂.1.smul hc₂
        simpa [Complex.real_smul] using isComplexSeparable_add h1 h2
      · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hM₁.2, hM₂.2,
          Complex.real_smul, Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_add, hc12,
          Complex.ofReal_one]

/-- The set of trace-one `ℂ`-separable bipartite matrices is compact (and hence closed). -/
theorem isCompact_traceOneComplexSep (n m : ℕ) : IsCompact (traceOneComplexSep n m) := by
  rw [traceOneComplexSep_eq_convexHull]
  exact isCompact_convexHull_of_isCompact (isCompact_unitProdStates n m)

/-- **Perturbation Threshold Theorem**:
If `M` is PSD with `Tr(M).re > 0` and `¬ IsComplexSeparable M`, and `N` is PSD, then
there exists `ε₀ > 0` such that `M + ε⁻² N` is not `ℂ`-separable for all `ε ≥ ε₀`. -/
theorem exists_threshold_not_complexSeparable {n m : ℕ}
    {M N : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ}
    (hM_psd : M.PosSemidef) (hN_psd : N.PosSemidef)
    (hM_tr : 0 < M.trace.re) (hM_ent : ¬ IsComplexSeparable M) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, ε₀ ≤ ε →
      ¬ IsComplexSeparable (M + ((ε⁻¹ ^ 2 : ℝ) : ℂ) • N) := by
  have hM_tr_im : M.trace.im = 0 := by
    have hdiag : ∀ i, (M i i).im = 0 := fun i => (Complex.le_def.mp hM_psd.diag_nonneg).2.symm
    change (∑ i, M i i).im = 0
    rw [Complex.im_sum]; exact Finset.sum_eq_zero fun i _ => hdiag i
  have hN_tr_re : 0 ≤ N.trace.re := by
    have hdiag : ∀ i, 0 ≤ (N i i).re := fun i => (Complex.le_def.mp hN_psd.diag_nonneg).1
    change 0 ≤ (∑ i, N i i).re
    rw [Complex.re_sum]; exact Finset.sum_nonneg fun i _ => hdiag i
  have hN_tr_im : N.trace.im = 0 := by
    have hdiag : ∀ i, (N i i).im = 0 := fun i => (Complex.le_def.mp hN_psd.diag_nonneg).2.symm
    change (∑ i, N i i).im = 0
    rw [Complex.im_sum]; exact Finset.sum_eq_zero fun i _ => hdiag i
  -- Define the continuous curve `γ(t) = (Tr(M) + t Tr(N))⁻¹ • (M + t • N)` on `ℝ`.
  let denom : ℝ → ℝ := fun t => M.trace.re + t * N.trace.re
  let γ : ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
    fun t => (denom t)⁻¹ • (M + (t : ℂ) • N)
  have hγ_cont : ContinuousAt γ 0 := by
    have hden0 : denom 0 ≠ 0 := by simp [denom, ne_of_gt hM_tr]
    have hden_cont : ContinuousAt denom 0 :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
    have hnum_cont : ContinuousAt (fun t : ℝ => M + (t : ℂ) • N) 0 :=
      continuousAt_const.add ((Complex.continuous_ofReal.continuousAt).smul continuousAt_const)
    exact (hden_cont.inv₀ hden0).smul hnum_cont
  have hsmul_real : ∀ (r : ℝ) (A : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ),
      r • A = (r : ℂ) • A := by
    intro r A; ext x y; simp [Complex.real_smul]
  have hγ0_not_mem : γ 0 ∉ traceOneComplexSep n m := by
    rintro ⟨hsep, -⟩
    have hM_sep : IsComplexSeparable M := by
      have heq : M = ((M.trace.re : ℂ)) • γ 0 := by
        simp only [γ, denom, zero_mul, add_zero, Complex.ofReal_zero, zero_smul, add_zero,
          hsmul_real, smul_smul, Complex.ofReal_inv]
        rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hM_tr)), one_smul]
      rw [heq]
      exact hsep.smul (le_of_lt hM_tr)
    exact hM_ent hM_sep
  have hopen : IsOpen (traceOneComplexSep n m)ᶜ :=
    (isCompact_traceOneComplexSep n m).isClosed.isOpen_compl
  have hnhds : (traceOneComplexSep n m)ᶜ ∈ nhds (γ 0) :=
    hopen.mem_nhds hγ0_not_mem
  have hpre : γ ⁻¹' (traceOneComplexSep n m)ᶜ ∈ nhds (0 : ℝ) :=
    hγ_cont.preimage_mem_nhds hnhds
  rcases Metric.mem_nhds_iff.mp hpre with ⟨δ, hδ_pos, hball⟩
  let ε₀ : ℝ := Real.sqrt (2 / δ) + 1
  have hε₀_pos : 0 < ε₀ := by positivity
  refine ⟨ε₀, hε₀_pos, fun ε hε hsep => ?_⟩
  have hε_pos : 0 < ε := lt_of_lt_of_le hε₀_pos hε
  set t : ℝ := ε⁻¹ ^ 2
  have ht_pos : 0 < t := by positivity
  have ht_lt_δ : t < δ := by
    have hsq : Real.sqrt (2 / δ) < ε := by linarith
    have h1 : 2 / δ < ε ^ 2 := by
      have hnonneg : 0 ≤ Real.sqrt (2 / δ) := Real.sqrt_nonneg _
      have hsq2 : (Real.sqrt (2 / δ)) ^ 2 < ε ^ 2 := by nlinarith
      rwa [Real.sq_sqrt (by positivity)] at hsq2
    have ht_eq : t = (ε ^ 2)⁻¹ := by simp [t]
    rw [ht_eq]
    have h2 : (ε ^ 2)⁻¹ < (2 / δ)⁻¹ := inv_strictAnti₀ (by positivity) h1
    have h3 : (2 / δ)⁻¹ = δ / 2 := by field_simp
    linarith
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ht_lt_δ
  have hγt_not : γ t ∉ traceOneComplexSep n m := hball ht_ball
  have hden_pos : 0 < denom t := by
    dsimp only [denom]; nlinarith
  have hγt_sep : IsComplexSeparable (γ t) := by
    have h1 : γ t = (((denom t)⁻¹ : ℝ) : ℂ) • (M + (t : ℂ) • N) := hsmul_real _ _
    rw [h1]
    exact hsep.smul (inv_nonneg.mpr (le_of_lt hden_pos))
  have hγt_tr : (γ t).trace = 1 := by
    have hM_trC : M.trace = (M.trace.re : ℂ) := by
      apply Complex.ext <;> simp [hM_tr_im]
    have hN_trC : N.trace = (N.trace.re : ℂ) := by
      apply Complex.ext <;> simp [hN_tr_im]
    have h1 : γ t = (((denom t)⁻¹ : ℝ) : ℂ) • (M + (t : ℂ) • N) := hsmul_real _ _
    rw [h1, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, hM_trC, hN_trC,
      smul_eq_mul, smul_eq_mul]
    have hsum : (M.trace.re : ℂ) + (t : ℂ) * (N.trace.re : ℂ) = (denom t : ℂ) := by
      simp [denom]
    rw [hsum, Complex.ofReal_inv]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hden_pos))
  exact hγt_not ⟨hγt_sep, hγt_tr⟩

end RealIPT2
