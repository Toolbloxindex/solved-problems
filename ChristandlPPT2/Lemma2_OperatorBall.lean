module

public import ChristandlPPT2.Lemma1_CliffordBall
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Kadison's Schwarz Inequality, Master Operator-Ball Separability Criterion (Lemma 2), and Werner Sharpness

This module proves:
- `kadison_schwarz`: self-contained 5-line proof of `Ψ(H)² ≼ Ψ(H²)` for every unital positive map `Ψ`
  and Hermitian `H`.
- `isCompact_traceOneSep`, `isClosed_sepSet`, and `isSeparable_iff_blockPositive`: Carathéodory
  compactness and finite-dimensional Hahn-Banach separation duality for `Sep(ℂ^{d₁} ⊗ ℂ^{d₂})`.
- `lemma2_operator_ball` (Lemma 2 of the manuscript): Master operator-ball separability criterion
  with arbitrary singular marginals.
- `prop_werner_sharpness` and `prop_clifford_ball_separation` (Proposition 2.1): exact Werner
  boundary sharpness in every dimension `d ≥ 2` and the 3x Clifford-ball separation over
  Gurvits-Barnum.
-/

@[expose] public section

namespace ChristandlPPT2

open scoped Matrix BigOperators ComplexOrder

/-! ### Kadison's 1952 Schwarz Inequality -/

/-- **Kadison's Schwarz Inequality**: for any unital positive linear map `Ψ : Mat n →ₗ[ℂ] Mat s`
and any Hermitian `H : Mat n`, `Ψ(H)² ≼ Ψ(H²)`. -/
theorem kadison_schwarz {n s : ℕ}
    (Ψ : Mat n →ₗ[ℂ] Mat s)
    (hPos : ∀ Y, Y.PosSemidef → (Ψ Y).PosSemidef)
    (hUnit : Ψ 1 = 1)
    (H : Mat n) (hH : H.IsHermitian) :
    LoewnerLE (Ψ H * Ψ H) (Ψ (H * H)) := by
  let lam : Fin n → ℝ := hH.eigenvalues
  let v : Fin n → Fin n → ℂ := fun j a => (hH.eigenvectorUnitary : Mat n) a j
  let P : Fin n → Mat n := fun j => Matrix.vecMulVec (v j) (star (v j))
  have hP_psd : ∀ j, (P j).PosSemidef := fun j => Matrix.posSemidef_vecMulVec_self_star (v j)
  have hP_sum : ∑ j : Fin n, P j = 1 := by
    have hUU : (hH.eigenvectorUnitary : Mat n) * (hH.eigenvectorUnitary : Mat n)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
    ext a b
    have hent := congrFun (congrFun hUU a) b
    simpa [P, v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply] using hent
  have hH_sum : H = ∑ j : Fin n, (lam j : ℂ) • P j := by
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    ext a b
    have hent := congrFun (congrFun hspec a) b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Pi.star_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, P, v, lam] at hent ⊢
    rw [hent]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]; ring
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hH2_sum : H * H = ∑ j : Fin n, ((lam j ^ 2 : ℝ) : ℂ) • P j := by
    have hsq : H * H = hermFunc H hH (fun x => x * x) := by
      conv_lhs => rw [← hermFunc_id H hH]
      rw [hermFunc_mul]; rfl
    rw [hsq]
    ext a b
    simp only [hermFunc, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply,
      P, v, lam]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, sq, Complex.ofReal_mul]; ring
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  let Q : Fin n → Mat s := fun j => Ψ (P j)
  have hQ_psd : ∀ j, (Q j).PosSemidef := fun j => hPos (P j) (hP_psd j)
  have hQ_sum : ∑ j : Fin n, Q j = 1 := by
    rw [← map_sum, hP_sum, hUnit]
  have hΨH_eq : Ψ H = ∑ j : Fin n, (lam j : ℂ) • Q j := by
    conv_lhs => rw [hH_sum]
    simp [map_sum, Q]
  have hΨH2_eq : Ψ (H * H) = ∑ j : Fin n, ((lam j ^ 2 : ℝ) : ℂ) • Q j := by
    conv_lhs => rw [hH2_sum]
    simp [map_sum, Q]
  have hΨH_H : (Ψ H).IsHermitian := by
    rw [hΨH_eq]
    change (∑ j : Fin n, (lam j : ℂ) • Q j)ᴴ = ∑ j : Fin n, (lam j : ℂ) • Q j
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_smul, (hQ_psd j).isHermitian.eq]
    simp
  have hΨH2_H : (Ψ (H * H)).IsHermitian :=
    (hPos (H * H) (by
      have hHH : H * H = Hᴴ * H := by rw [hH.eq]
      rw [hHH]
      exact Matrix.posSemidef_conjTranspose_mul_self H)).isHermitian
  -- Block-row co-isometry `U : Matrix (Fin s) (Fin n × Fin s) ℂ` with blocks `Q_j^{1/2}`.
  let S : Fin n → Mat s := fun j => psdSqrt (Q j) (hQ_psd j)
  let U : Matrix (Fin s) (Fin n × Fin s) ℂ := fun a (j, b) => S j a b
  have hUU : U * Uᴴ = 1 := by
    rw [← hQ_sum]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hSQ : S j * (S j)ᴴ = Q j := by
      rw [(psdSqrt_isHermitian (Q j) (hQ_psd j)).eq, psdSqrt_mul_self]
    have hcol : ∑ b_1 : Fin s, U a (j, b_1) * Uᴴ (j, b_1) b = (S j * (S j)ᴴ) a b := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b_1 _ => by
        rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    rw [hcol, hSQ]
  have hUU_le : LoewnerLE (Uᴴ * U) 1 := loewner_proj_le_one_of_coiso U hUU
  rw [LoewnerLE, posSemidef_iff_re_dotProduct_nonneg]
  refine ⟨?_, fun x => ?_⟩
  · change (Ψ (H * H) - Ψ H * Ψ H)ᴴ = Ψ (H * H) - Ψ H * Ψ H
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hΨH2_H.eq, hΨH_H.eq]
  · let y : Fin n × Fin s → ℂ := fun (j, b) => (lam j : ℂ) * (S j *ᵥ x) b
    have hUy : U *ᵥ y = Ψ H *ᵥ x := by
      ext a
      rw [hΨH_eq]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, U, y, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hSQ : S j * S j = Q j := psdSqrt_mul_self (Q j) (hQ_psd j)
      have hcol : ∑ b : Fin s, S j a b * ((lam j : ℂ) * ∑ c : Fin s, S j b c * x c) =
          ∑ c : Fin s, ((lam j : ℂ) * Q j a c) * x c := by
        rw [← hSQ]
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun b _ => by ring
      exact hcol
    have hLHS : star x ⬝ᵥ ((Ψ H * Ψ H) *ᵥ x) = star y ⬝ᵥ ((Uᴴ * U) *ᵥ y) := by
      calc
        star x ⬝ᵥ ((Ψ H * Ψ H) *ᵥ x) = star x ⬝ᵥ (Ψ H *ᵥ (Ψ H *ᵥ x)) := by
          rw [Matrix.mulVec_mulVec]
        _ = (star x ᵥ* Ψ H) ⬝ᵥ (Ψ H *ᵥ x) := Matrix.dotProduct_mulVec (star x) (Ψ H) (Ψ H *ᵥ x)
        _ = star (Ψ H *ᵥ x) ⬝ᵥ (Ψ H *ᵥ x) := by rw [Matrix.star_mulVec, hΨH_H.eq]
        _ = star (U *ᵥ y) ⬝ᵥ (U *ᵥ y) := by rw [hUy]
        _ = (star y ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ y) := by rw [Matrix.star_mulVec]
        _ = star y ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ y)) := (Matrix.dotProduct_mulVec (star y) Uᴴ (U *ᵥ y)).symm
        _ = star y ⬝ᵥ ((Uᴴ * U) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    have hRHS : star x ⬝ᵥ (Ψ (H * H) *ᵥ x) = star y ⬝ᵥ y := by
      have hL : star x ⬝ᵥ (Ψ (H * H) *ᵥ x) =
          ∑ j : Fin n, ((lam j ^ 2 : ℝ) : ℂ) * (star x ⬝ᵥ (Q j *ᵥ x)) := by
        rw [hΨH2_eq, Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hR : star y ⬝ᵥ y =
          ∑ j : Fin n, ((lam j ^ 2 : ℝ) : ℂ) * (star (S j *ᵥ x) ⬝ᵥ (S j *ᵥ x)) := by
        simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, y]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal, sq, Complex.ofReal_mul]
        ring
      rw [hL, hR]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      calc
        star x ⬝ᵥ (Q j *ᵥ x) = star x ⬝ᵥ (((S j)ᴴ * S j) *ᵥ x) := by
          rw [(psdSqrt_isHermitian (Q j) (hQ_psd j)).eq, psdSqrt_mul_self]
        _ = (star x ᵥ* (S j)ᴴ) ⬝ᵥ (S j *ᵥ x) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = star (S j *ᵥ x) ⬝ᵥ (S j *ᵥ x) := by rw [Matrix.star_mulVec]
    have hnn := hUU_le.re_dotProduct_nonneg y
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hnn
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hLHS, hRHS]
    simpa only [RCLike.re_to_complex, Complex.sub_re] using hnn

/-! ### Carathéodory compactness, closedness of `Sep`, and Hahn-Banach separation -/

/-- Unit Euclidean sphere in `ℂ^n`. -/
private def unitSphereC (n : ℕ) : Set (Fin n → ℂ) :=
  {a | ∑ i : Fin n, Complex.normSq (a i) = 1}

private lemma isCompact_unitSphereC (n : ℕ) : IsCompact (unitSphereC n) := by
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

/-- Pure product projector `|a⟩⟨a| ⊗ |b⟩⟨b|`. -/
private def prodProj {d₁ d₂ : ℕ} (a : Fin d₁ → ℂ) (b : Fin d₂ → ℂ) : BiMat d₁ d₂ :=
  kron (Matrix.vecMulVec a (star a)) (Matrix.vecMulVec b (star b))

private def unitProdStates (d₁ d₂ : ℕ) : Set (BiMat d₁ d₂) :=
  (fun p : (Fin d₁ → ℂ) × (Fin d₂ → ℂ) => prodProj p.1 p.2) '' (unitSphereC d₁ ×ˢ unitSphereC d₂)

private lemma continuous_prodProj (d₁ d₂ : ℕ) :
    Continuous (fun p : (Fin d₁ → ℂ) × (Fin d₂ → ℂ) => prodProj p.1 p.2) := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  have h1 : Continuous (fun p : (Fin d₁ → ℂ) × (Fin d₂ → ℂ) =>
      p.1 x.1 * star (p.1 y.1)) :=
    ((continuous_apply x.1).comp continuous_fst).mul
      (continuous_star.comp ((continuous_apply y.1).comp continuous_fst))
  have h2 : Continuous (fun p : (Fin d₁ → ℂ) × (Fin d₂ → ℂ) =>
      p.2 x.2 * star (p.2 y.2)) :=
    ((continuous_apply x.2).comp continuous_snd).mul
      (continuous_star.comp ((continuous_apply y.2).comp continuous_snd))
  exact h1.mul h2

private lemma isCompact_unitProdStates (d₁ d₂ : ℕ) : IsCompact (unitProdStates d₁ d₂) :=
  ((isCompact_unitSphereC d₁).prod (isCompact_unitSphereC d₂)).image (continuous_prodProj d₁ d₂)

/-- Carathéodory compactness in any finite-dimensional real TVS. -/
private theorem isCompact_convexHull_of_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · rw [convexHull_empty]; exact isCompact_empty
  set N := Module.finrank ℝ E + 1
  let φ : (Fin N → ℝ) × (Fin N → E) → E := fun p => ∑ i : Fin N, p.1 i • p.2 i
  have hφ_cont : Continuous φ :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  let simplexSet : Set (Fin N → ℝ) := { w | (∀ i, 0 ≤ w i) ∧ ∑ i : Fin N, w i = 1 }
  have hsimplex_compact : IsCompact simplexSet := by
    have hclosed : IsClosed simplexSet := by
      have heq : simplexSet = (⋂ i : Fin N, {w : Fin N → ℝ | (0 : ℝ) ≤ w i}) ∩
          {w : Fin N → ℝ | ∑ i : Fin N, w i = 1} := by
        ext w; simp [simplexSet]
      rw [heq]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const)
    have hsub : simplexSet ⊆ Set.Icc (0 : Fin N → ℝ) (fun _ => 1) := by
      intro w ⟨hw0, hw1⟩
      refine ⟨hw0, fun i => ?_⟩
      calc w i ≤ ∑ j : Fin N, w j := Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
        _ = 1 := hw1
    exact isCompact_Icc.of_isClosed_subset hclosed hsub
  have hdom_compact : IsCompact (simplexSet ×ˢ Set.pi Set.univ fun _ : Fin N => K) :=
    hsimplex_compact.prod (isCompact_univ_pi fun _ => hK)
  have himg : convexHull ℝ K = φ '' (simplexSet ×ˢ Set.pi Set.univ fun _ : Fin N => K) := by
    apply Set.Subset.antisymm
    · intro x hx
      rw [convexHull_eq_union] at hx
      simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨t, ht_sub, ht_aff, ht_mem⟩ := hx
      have ht_card : t.card ≤ N :=
        le_trans (by simpa using ht_aff.card_le_finrank_succ)
          (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      rw [Finset.convexHull_eq] at ht_mem
      rcases ht_mem with ⟨w, hw0, hw1, hwx⟩
      let e : t ≃ Fin t.card := t.equivFin
      let pts : Fin N → E := fun i =>
        if h : i.val < t.card then (e.symm ⟨i.val, h⟩).1 else k₀
      let wt : Fin N → ℝ := fun i =>
        if h : i.val < t.card then w (e.symm ⟨i.val, h⟩).1 else 0
      refine ⟨(wt, pts), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro i; dsimp only [wt]; split_ifs with h
        · exact hw0 _ (e.symm ⟨i.val, h⟩).2
        · exact le_rfl
      · have hsum : ∑ i : Fin N, wt i = ∑ y ∈ t, w y := by
          calc
            ∑ i : Fin N, wt i
              = ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < t.card), wt i := by
                  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < t.card)]
                  have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < t.card), wt i = 0 :=
                    Finset.sum_eq_zero fun i hi => by simp [wt, (Finset.mem_filter.mp hi).2]
                  rw [h0, add_zero]
            _ = ∑ j : Fin t.card, w (e.symm j).1 := by
                  refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_univ _
                  · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                  · intro j _
                    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt ht_card⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by simp⟩
                  · intro i hi; simp [wt, (Finset.mem_filter.mp hi).2]
            _ = ∑ y : t, w y.1 := Equiv.sum_comp e.symm (fun y : t => w y.1)
            _ = ∑ y ∈ t, w y := Finset.sum_coe_sort t w
        rw [hsum, hw1]
      · intro i _; dsimp only [pts]; split_ifs with h
        · exact ht_sub (e.symm ⟨i.val, h⟩).2
        · exact hk₀
      · dsimp only [φ]
        have hsum : ∑ i : Fin N, wt i • pts i = ∑ y ∈ t, w y • y := by
          calc
            ∑ i : Fin N, wt i • pts i
              = ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < t.card), wt i • pts i := by
                  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < t.card)]
                  have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < t.card), wt i • pts i = 0 :=
                    Finset.sum_eq_zero fun i hi => by simp [wt, (Finset.mem_filter.mp hi).2]
                  rw [h0, add_zero]
            _ = ∑ j : Fin t.card, w (e.symm j).1 • (e.symm j).1 := by
                  refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_univ _
                  · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                  · intro j _
                    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt ht_card⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by simp⟩
                  · intro i hi; simp [wt, pts, (Finset.mem_filter.mp hi).2]
            _ = ∑ y : t, w y.1 • y.1 := Equiv.sum_comp e.symm (fun y : t => w y.1 • y.1)
            _ = ∑ y ∈ t, w y • y := Finset.sum_coe_sort t (fun y => w y • y)
        rw [hsum]
        simpa [Finset.centerMass, hw1] using hwx
    · rintro _ ⟨⟨w, pts⟩, ⟨⟨hw0, hw1⟩, hpts⟩, rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw0 i) hw1
        fun i _ => subset_convexHull ℝ K (hpts i (Set.mem_univ i))
  rw [himg]
  exact hdom_compact.image hφ_cont

private lemma trace_prodProj {d₁ d₂ : ℕ} (a : Fin d₁ → ℂ) (b : Fin d₂ → ℂ) :
    (prodProj a b).trace =
      ((∑ i : Fin d₁, Complex.normSq (a i)) * (∑ p : Fin d₂, Complex.normSq (b p)) : ℝ) := by
  rw [prodProj, kron_trace]
  have htr : ∀ {n : ℕ} (v : Fin n → ℂ),
      (Matrix.vecMulVec v (star v)).trace = ((∑ i : Fin n, Complex.normSq (v i) : ℝ) : ℂ) := by
    intro n v
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
  rw [htr a, htr b, Complex.ofReal_mul]

/-- The set of trace-1 separable matrices is compact. -/
theorem isCompact_traceOneSep (d₁ d₂ : ℕ) :
    IsCompact {W : BiMat d₁ d₂ | IsSeparable W ∧ W.trace = 1} := by
  have heq : {W : BiMat d₁ d₂ | IsSeparable W ∧ W.trace = 1} =
      convexHull ℝ (unitProdStates d₁ d₂) := by
    apply Set.Subset.antisymm
    · rintro W ⟨hsep, htr⟩
      rw [isSeparable_iff_sum_rankOne] at hsep
      rcases hsep with ⟨k, a, b, rfl⟩
      classical
      let na : Fin k → ℝ := fun r => ∑ i : Fin d₁, Complex.normSq (a r i)
      let nb : Fin k → ℝ := fun r => ∑ p : Fin d₂, Complex.normSq (b r p)
      let w : Fin k → ℝ := fun r => na r * nb r
      have hna0 : ∀ r, 0 ≤ na r := fun r => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
      have hnb0 : ∀ r, 0 ≤ nb r := fun r => Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _
      have hw0 : ∀ r, 0 ≤ w r := fun r => mul_nonneg (hna0 r) (hnb0 r)
      have hw_sum : ∑ r : Fin k, w r = 1 := by
        have h1 : (∑ r : Fin k, prodProj (a r) (b r)).trace = ((∑ r : Fin k, w r : ℝ) : ℂ) := by
          rw [Matrix.trace_sum, Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun r _ => trace_prodProj (a r) (b r)
        have htr' : (∑ r : Fin k, prodProj (a r) (b r)).trace = 1 := htr
        rw [h1] at htr'
        exact Complex.ofReal_injective (by simpa using htr')
      let s : Finset (Fin k) := Finset.univ.filter (fun r => w r ≠ 0)
      have hna_pos : ∀ r ∈ s, 0 < na r := fun r hr =>
        lt_of_le_of_ne (hna0 r) (fun h0 => (Finset.mem_filter.mp hr).2 (by simp [w, ← h0]))
      have hnb_pos : ∀ r ∈ s, 0 < nb r := fun r hr =>
        lt_of_le_of_ne (hnb0 r) (fun h0 => (Finset.mem_filter.mp hr).2 (by simp [w, ← h0]))
      have hzero_term : ∀ r : Fin k, r ∉ s → prodProj (a r) (b r) = 0 := by
        intro r hr
        have hwz : w r = 0 := by
          by_contra hne; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rcases mul_eq_zero.mp hwz with ha0 | hb0
        · have hall : ∀ i, a r i = 0 := fun i =>
            Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
              (fun j _ => Complex.normSq_nonneg (a r j))).mp ha0 i (Finset.mem_univ i))
          ext ⟨i, p⟩ ⟨j, q⟩; simp [prodProj, kron, kronRect, Matrix.kroneckerMap_apply,
            Matrix.vecMulVec_apply, hall i]
        · have hall : ∀ p, b r p = 0 := fun p =>
            Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
              (fun q _ => Complex.normSq_nonneg (b r q))).mp hb0 p (Finset.mem_univ p))
          ext ⟨i, p⟩ ⟨j, q⟩; simp [prodProj, kron, kronRect, Matrix.kroneckerMap_apply,
            Matrix.vecMulVec_apply, hall p]
      let aHat : Fin k → Fin d₁ → ℂ := fun r i => (((Real.sqrt (na r))⁻¹ : ℝ) : ℂ) * a r i
      let bHat : Fin k → Fin d₂ → ℂ := fun r p => (((Real.sqrt (nb r))⁻¹ : ℝ) : ℂ) * b r p
      have hterm_mem : ∀ r ∈ s, prodProj (aHat r) (bHat r) ∈ unitProdStates d₁ d₂ := by
        intro r hr
        refine ⟨(aHat r, bHat r), ⟨?_, ?_⟩, rfl⟩
        · have hpos := hna_pos r hr
          change ∑ i : Fin d₁, Complex.normSq ((((Real.sqrt (na r))⁻¹ : ℝ) : ℂ) * a r i) = 1
          simp_rw [map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
          have hsq : (Real.sqrt (na r))⁻¹ * (Real.sqrt (na r))⁻¹ = (na r)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hpos)]
          rw [hsq]; exact inv_mul_cancel₀ (ne_of_gt hpos)
        · have hpos := hnb_pos r hr
          change ∑ p : Fin d₂, Complex.normSq ((((Real.sqrt (nb r))⁻¹ : ℝ) : ℂ) * b r p) = 1
          simp_rw [map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
          have hsq : (Real.sqrt (nb r))⁻¹ * (Real.sqrt (nb r))⁻¹ = (nb r)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hpos)]
          rw [hsq]; exact inv_mul_cancel₀ (ne_of_gt hpos)
      have hterm_eq : ∀ r ∈ s, prodProj (a r) (b r) = w r • prodProj (aHat r) (bHat r) := by
        intro r hr
        have ha_pos := hna_pos r hr
        have hb_pos := hnb_pos r hr
        ext ⟨i, p⟩ ⟨j, q⟩
        simp only [prodProj, kron, kronRect, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
          Matrix.smul_apply, Pi.star_apply, aHat, bHat, Complex.real_smul, star_mul',
          Complex.star_def, Complex.conj_ofReal]
        have h1 : (na r : ℂ) * (((Real.sqrt (na r))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (na r))⁻¹ : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc, ← mul_inv,
            Real.mul_self_sqrt (le_of_lt ha_pos), mul_inv_cancel₀ (ne_of_gt ha_pos), Complex.ofReal_one]
        have h2 : (nb r : ℂ) * (((Real.sqrt (nb r))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (nb r))⁻¹ : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc, ← mul_inv,
            Real.mul_self_sqrt (le_of_lt hb_pos), mul_inv_cancel₀ (ne_of_gt hb_pos), Complex.ofReal_one]
        calc
          a r i * (starRingEnd ℂ) (a r j) * (b r p * (starRingEnd ℂ) (b r q))
            = 1 * 1 * (a r i * (starRingEnd ℂ) (a r j) * (b r p * (starRingEnd ℂ) (b r q))) := by ring
          _ = ((na r : ℂ) * (((Real.sqrt (na r))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (na r))⁻¹ : ℝ) : ℂ)) *
              ((nb r : ℂ) * (((Real.sqrt (nb r))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (nb r))⁻¹ : ℝ) : ℂ)) *
              (a r i * (starRingEnd ℂ) (a r j) * (b r p * (starRingEnd ℂ) (b r q))) := by rw [h1, h2]
          _ = (w r : ℂ) *
              ((((Real.sqrt (na r))⁻¹ : ℝ) : ℂ) * a r i *
                ((((Real.sqrt (na r))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (a r j)) *
              ((((Real.sqrt (nb r))⁻¹ : ℝ) : ℂ) * b r p *
                ((((Real.sqrt (nb r))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (b r q)))) := by
              simp only [w, Complex.ofReal_mul]; ring
      have hws : ∑ r ∈ s, w r = 1 := by
        rw [← hw_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin k => w r ≠ 0)]
        have h0 : ∑ r ∈ Finset.univ.filter (fun r : Fin k => ¬ w r ≠ 0), w r = 0 :=
          Finset.sum_eq_zero fun r hr => by simpa using (Finset.mem_filter.mp hr).2
        rw [h0, add_zero]
      have hW_eq : ∑ r : Fin k, prodProj (a r) (b r) =
          ∑ r ∈ s, w r • prodProj (aHat r) (bHat r) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin k => w r ≠ 0)]
        have h0 : ∑ r ∈ Finset.univ.filter (fun r : Fin k => ¬ w r ≠ 0), prodProj (a r) (b r) = 0 :=
          Finset.sum_eq_zero fun r hr =>
            hzero_term r (fun hmem => (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hmem).2)
        rw [h0, add_zero]
        exact Finset.sum_congr rfl hterm_eq
      change ∑ r : Fin k, prodProj (a r) (b r) ∈ convexHull ℝ (unitProdStates d₁ d₂)
      rw [hW_eq]
      exact (convex_convexHull ℝ (unitProdStates d₁ d₂)).sum_mem
        (fun r _ => hw0 r) hws (fun r hr => subset_convexHull ℝ _ (hterm_mem r hr))
    · intro W hW
      have hconv : Convex ℝ {M : BiMat d₁ d₂ | IsSeparable M ∧ M.trace = 1} := by
        rintro M₁ ⟨hsep₁, htr₁⟩ M₂ ⟨hsep₂, htr₂⟩ a b ha hb hab
        refine ⟨isSeparable_add (isSeparable_smul ha hsep₁) (isSeparable_smul hb hsep₂), ?_⟩
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr₁, htr₂,
          Complex.real_smul, Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_add, hab,
          Complex.ofReal_one]
      have hsub : unitProdStates d₁ d₂ ⊆ {M : BiMat d₁ d₂ | IsSeparable M ∧ M.trace = 1} := by
        rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        refine ⟨isSeparable_kron (Matrix.posSemidef_vecMulVec_self_star a)
          (Matrix.posSemidef_vecMulVec_self_star b), ?_⟩
        rw [trace_prodProj, ha, hb, mul_one, Complex.ofReal_one]
      exact convexHull_min hsub hconv hW
  rw [heq]
  exact isCompact_convexHull_of_isCompact (isCompact_unitProdStates d₁ d₂)

/-- The separable cone `{W : BiMat d₁ d₂ | IsSeparable W}` is convex. -/
lemma convex_sepSet (d₁ d₂ : ℕ) : Convex ℝ {W : BiMat d₁ d₂ | IsSeparable W} := by
  intro W₁ hW₁ W₂ hW₂ a b ha hb _
  exact isSeparable_add (isSeparable_smul ha hW₁) (isSeparable_smul hb hW₂)

/-- The separable cone `{W : BiMat d₁ d₂ | IsSeparable W}` is closed. -/
theorem isClosed_sepSet (d₁ d₂ : ℕ) : IsClosed {W : BiMat d₁ d₂ | IsSeparable W} := by
  have : SequentialSpace (BiMat d₁ d₂) :=
    inferInstanceAs (SequentialSpace ((Fin d₁ × Fin d₂) → (Fin d₁ × Fin d₂) → ℂ))
  rw [← isSeqClosed_iff_isClosed]
  intro u W hu hlim
  have htr_cont : Continuous (fun M : BiMat d₁ d₂ => Complex.re M.trace) :=
    Complex.continuous_re.comp (continuous_finsetSum _ fun p _ => continuous_matrix_entry p p)
  have htr_lim : Filter.Tendsto (fun n => Complex.re (u n).trace) Filter.atTop
      (nhds (Complex.re W.trace)) :=
    (htr_cont.tendsto W).comp hlim
  have htr_nn : ∀ n, 0 ≤ Complex.re (u n).trace := fun n =>
    (Complex.le_def.mp (isSeparable_posSemidef (hu n)).trace_nonneg).1
  have htrW_nn : 0 ≤ Complex.re W.trace :=
    ge_of_tendsto' htr_lim htr_nn
  rcases eq_or_lt_of_le htrW_nn with htr0 | htrpos
  · -- Trace approaches `0`: since `u n` is PSD and `Tr(u n) → 0`, `u n → 0`, hence `W = 0 ∈ Sep`!
    -- Specifically, `W ∈ {M | M.PosSemidef}` (closed!) with `Tr(W) = 0`, so `W = 0`.
    have hW_psd : W.PosSemidef :=
      (isClosed_posSemidef (Fin d₁ × Fin d₂)).mem_of_tendsto hlim
        (Filter.Eventually.of_forall fun n => isSeparable_posSemidef (hu n))
    have hW_tr0 : W.trace = 0 := by
      have him : Complex.im W.trace = 0 := by
        have h := Complex.le_def.mp hW_psd.trace_nonneg
        exact h.2.symm
      exact Complex.ext (by simpa using htr0.symm) him
    have hW0 : W = 0 := (Matrix.PosSemidef.trace_eq_zero_iff hW_psd).mp hW_tr0
    rw [hW0]
    exact isSeparable_zero d₁ d₂
  · -- `Re Tr(W) > 0`: normalize `v n = (Re Tr(u n))⁻¹ • u n ∈ traceOneSep`, which is closed!
    have hev : ∀ᶠ n in Filter.atTop, 0 < Complex.re (u n).trace :=
      htr_lim.eventually (Ioi_mem_nhds htrpos)
    have hv_lim : Filter.Tendsto (fun n => (Complex.re (u n).trace)⁻¹ • u n) Filter.atTop
        (nhds ((Complex.re W.trace)⁻¹ • W)) :=
      (htr_lim.inv₀ (ne_of_gt htrpos)).smul hlim
    have hv_mem : ∀ᶠ n in Filter.atTop,
        (Complex.re (u n).trace)⁻¹ • u n ∈ {M : BiMat d₁ d₂ | IsSeparable M ∧ M.trace = 1} := by
      filter_upwards [hev] with n hn
      refine ⟨isSeparable_smul (inv_nonneg.mpr (le_of_lt hn)) (hu n), ?_⟩
      set tr_n : ℝ := Complex.re (u n).trace
      have htr_real : (u n).trace = (tr_n : ℂ) := by
        have h := Complex.le_def.mp (isSeparable_posSemidef (hu n)).trace_nonneg
        exact Complex.ext rfl (by simpa using h.2.symm)
      rw [Matrix.trace_smul, Complex.real_smul, htr_real, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (ne_of_gt hn), Complex.ofReal_one]
    have hnorm_mem : (Complex.re W.trace)⁻¹ • W ∈ {M : BiMat d₁ d₂ | IsSeparable M ∧ M.trace = 1} :=
      (isCompact_traceOneSep d₁ d₂).isClosed.mem_of_tendsto hv_lim hv_mem
    have hW_eq : W = (Complex.re W.trace) • ((Complex.re W.trace)⁻¹ • W) := by
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt htrpos), one_smul]
    rw [hW_eq]
    exact isSeparable_smul (le_of_lt htrpos) hnorm_mem.1

/-- Finite-dimensional Hahn-Banach separation duality: a Hermitian bipartite matrix `W` is separable
iff `Re Tr(W_ew * W) ≥ 0` for every Hermitian block-positive operator `W_ew`. -/
theorem isSeparable_iff_blockPositive {d₁ d₂ : ℕ} {W : BiMat d₁ d₂} (hW : W.IsHermitian) :
    IsSeparable W ↔
      ∀ W_ew : BiMat d₁ d₂, W_ew.IsHermitian →
        (∀ (a : Fin d₁ → ℂ) (b : Fin d₂ → ℂ),
          0 ≤ Complex.re (star (fun p : Fin d₁ × Fin d₂ => a p.1 * b p.2) ⬝ᵥ
            (W_ew *ᵥ (fun p : Fin d₁ × Fin d₂ => a p.1 * b p.2)))) →
        0 ≤ Complex.re (W_ew * W).trace := by
  constructor
  · intro hsep W_ew _ hbp
    rw [isSeparable_iff_sum_rankOne] at hsep
    rcases hsep with ⟨N, a, b, rfl⟩
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun t _ => ?_
    have htr : (W_ew * kron (Matrix.vecMulVec (a t) (star (a t)))
        (Matrix.vecMulVec (b t) (star (b t)))).trace =
        star (fun p : Fin d₁ × Fin d₂ => a t p.1 * b t p.2) ⬝ᵥ
          (W_ew *ᵥ (fun p : Fin d₁ × Fin d₂ => a t p.1 * b t p.2)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec,
        kron, kronRect, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [star_mul']; ring
    rw [htr]
    exact hbp (a t) (b t)
  · intro hall
    by_contra hnot
    have : LocallyConvexSpace ℝ (BiMat d₁ d₂) :=
      inferInstanceAs (LocallyConvexSpace ℝ ((Fin d₁ × Fin d₂) → (Fin d₁ × Fin d₂) → ℂ))
    obtain ⟨f, u, hfu, hf_sep⟩ :=
      geometric_hahn_banach_point_closed (convex_sepSet d₁ d₂) (isClosed_sepSet d₁ d₂) hnot
    have hu_neg : u < 0 := by
      have h0 := hf_sep 0 (isSeparable_zero d₁ d₂)
      simpa using h0
    have hfW_neg : f W < 0 := lt_trans hfu hu_neg
    have hf_nonneg : ∀ S, IsSeparable S → 0 ≤ f S := by
      intro S hS
      by_contra hlt
      push Not at hlt
      -- Pick `t > 0` large enough so `t * f S < u`, contradicting `u < f (t • S)`.
      have hpos : 0 < (-f S) := by linarith
      let t : ℝ := (|u| + 1) / (-f S)
      have ht_pos : 0 < t := div_pos (by positivity) hpos
      have h1 : u < f (t • S) := hf_sep (t • S) (isSeparable_smul (le_of_lt ht_pos) hS)
      rw [map_smul, smul_eq_mul] at h1
      have ht_mul : t * f S = -(|u| + 1) := by
        dsimp only [t]
        have hne : f S ≠ 0 := ne_of_lt hlt
        rw [div_neg, neg_mul, div_mul_cancel₀ _ hne]
      rw [ht_mul] at h1
      have : -|u| ≤ u := neg_abs_le u
      linarith
    -- Construct the Hermitian Riesz representative `W_ew` of `f` on Hermitian matrices.
    let M : BiMat d₁ d₂ := fun p q =>
      (f (Matrix.single q p (1 : ℂ)) : ℂ) - Complex.I * (f (Matrix.single q p Complex.I) : ℂ)
    have hf_M : ∀ X : BiMat d₁ d₂, f X = Complex.re (M * X).trace := by
      intro X
      have hX_sum : X = ∑ q : Fin d₁ × Fin d₂, ∑ p : Fin d₁ × Fin d₂,
          (Complex.re (X q p) • Matrix.single q p (1 : ℂ) +
           Complex.im (X q p) • Matrix.single q p Complex.I) := by
        ext a b
        simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
          Matrix.single]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp [Complex.re_add_im]
          · intro p _ hpb; simp [hpb]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro q _ hqa
          refine Finset.sum_eq_zero fun p _ => by simp [hqa]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      conv_lhs => rw [hX_sum]
      simp only [map_sum, map_add, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [M, Complex.mul_re, Complex.I_re, Complex.I_im]; ring
    let W_ew : BiMat d₁ d₂ := (1 / 2 : ℂ) • (M + Mᴴ)
    have hWew_H : W_ew.IsHermitian := by
      change ((1 / 2 : ℂ) • (M + Mᴴ))ᴴ = (1 / 2 : ℂ) • (M + Mᴴ)
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
        add_comm]
      simp
    have hf_Wew : ∀ X : BiMat d₁ d₂, X.IsHermitian → f X = Complex.re (W_ew * X).trace := by
      intro X hX
      rw [hf_M X]
      have htr_H : Complex.re (Mᴴ * X).trace = Complex.re (M * X).trace := by
        have h1 : (Mᴴ * X).trace = star (M * X).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, Matrix.trace_mul_comm]
        rw [h1, Complex.star_def, Complex.conj_re]
      have heq : (W_ew * X).trace = (1 / 2 : ℂ) * ((M * X).trace + (Mᴴ * X).trace) := by
        simp [W_ew, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add]
        ring
      rw [heq]
      have hre : Complex.re ((1 / 2 : ℂ) * ((M * X).trace + (Mᴴ * X).trace)) =
          (1 / 2 : ℝ) * (Complex.re (M * X).trace + Complex.re (Mᴴ * X).trace) := by
        simp [Complex.mul_re]
      rw [hre, htr_H]; ring
    have hbp : ∀ (a : Fin d₁ → ℂ) (b : Fin d₂ → ℂ),
        0 ≤ Complex.re (star (fun p : Fin d₁ × Fin d₂ => a p.1 * b p.2) ⬝ᵥ
          (W_ew *ᵥ (fun p : Fin d₁ × Fin d₂ => a p.1 * b p.2))) := by
      intro a b
      let P := prodProj a b
      have hP_sep : IsSeparable P :=
        isSeparable_kron (Matrix.posSemidef_vecMulVec_self_star a)
          (Matrix.posSemidef_vecMulVec_self_star b)
      have hP_H : P.IsHermitian := (isSeparable_posSemidef hP_sep).isHermitian
      have hnn := hf_nonneg P hP_sep
      rw [hf_Wew P hP_H] at hnn
      have htr : (W_ew * P).trace =
          star (fun p : Fin d₁ × Fin d₂ => a p.1 * b p.2) ⬝ᵥ
            (W_ew *ᵥ (fun p : Fin d₁ × Fin d₂ => a p.1 * b p.2)) := by
        simp only [P, prodProj, Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec,
          kron, kronRect, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [star_mul']; ring
      rwa [← htr]
    have hW_nn := hall W_ew hWew_H hbp
    rw [← hf_Wew W hW] at hW_nn
    linarith

/-! ### Lemma 2: Master Operator-Ball Separability Criterion -/

/-- Helper: identity-marginal case of Lemma 2 (`I_{rA} ⊗ I_{rB} + ∑ A_k ⊗ B_k ∈ Sep`
when `∑ A_k² ≼ I_{rA}` and `∑ B_k² ≼ I_{rB}`). -/
private theorem lemma2_identity_marginals {rA rB m : ℕ}
    (A : Fin m → Mat rA) (B : Fin m → Mat rB)
    (hHA : ∀ k, (A k).IsHermitian) (hHB : ∀ k, (B k).IsHermitian)
    (hA : LoewnerLE (∑ k : Fin m, A k * A k) 1)
    (hB : LoewnerLE (∑ k : Fin m, B k * B k) 1) :
    IsSeparable (kron (1 : Mat rA) (1 : Mat rB) + ∑ k : Fin m, kron (A k) (B k)) := by
  set W : BiMat rA rB := kron (1 : Mat rA) (1 : Mat rB) + ∑ k : Fin m, kron (A k) (B k)
  have hW_H : W.IsHermitian := by
    change (kron (1 : Mat rA) (1 : Mat rB) + ∑ k : Fin m, kron (A k) (B k))ᴴ = _
    rw [Matrix.conjTranspose_add, kron_conjTranspose, Matrix.conjTranspose_sum]
    simp only [Matrix.conjTranspose_one]
    congr 1
    exact Finset.sum_congr rfl fun k _ => (kron_isHermitian (hHA k) (hHB k)).eq
  rw [isSeparable_iff_blockPositive hW_H]
  intro W_ew hWew_H hbp
  -- Define positive linear map `Λ(Y) := Tr_B(W_ew (I_{rA} ⊗ Yᵀ))`.
  let Λ : Mat rB →ₗ[ℂ] Mat rA :=
    { toFun := fun Y => partialTraceB (W_ew * kron 1 Yᵀ)
      map_add' := fun Y₁ Y₂ => by
        rw [Matrix.transpose_add, kron_add_right, Matrix.mul_add, partialTraceB_add]
      map_smul' := fun c Y => by
        rw [Matrix.transpose_smul, kron_smul_right, Matrix.mul_smul, partialTraceB_smul]
        rfl }
  have hΛ_pos : ∀ Y : Mat rB, Y.PosSemidef → (Λ Y).PosSemidef := by
    intro Y hY
    have hY_H : Yᵀ.IsHermitian := hY.transpose.isHermitian
    rw [posSemidef_iff_re_dotProduct_nonneg]
    refine ⟨partialTraceB_mul_kron_right_isHermitian hWew_H hY_H, fun a => ?_⟩
    -- Spectral decomposition `Y = ∑ j, |b_j⟩⟨b_j|`, so `Yᵀ = ∑ j, |b̄_j⟩⟨b̄_j|`.
    have hspec := hY.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    let bVec : Fin rB → Fin rB → ℂ := fun j x =>
      (Real.sqrt (hY.1.eigenvalues j) : ℂ) * (hY.1.eigenvectorUnitary : Mat rB) x j
    have hY_eq : Y = ∑ j : Fin rB, Matrix.vecMulVec (bVec j) (star (bVec j)) := by
      ext x y
      have hent := congrFun (congrFun hspec x) y
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, bVec] at hent ⊢
      rw [hent]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hsq : ((Real.sqrt (hY.1.eigenvalues j) : ℂ) * (Real.sqrt (hY.1.eigenvalues j) : ℂ)) =
            (hY.1.eigenvalues j : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hY.eigenvalues_nonneg j)]
        calc
          (hY.1.eigenvectorUnitary : Mat rB) x j * (hY.1.eigenvalues j : ℂ) *
              (starRingEnd ℂ) ((hY.1.eigenvectorUnitary : Mat rB) y j)
            = (hY.1.eigenvectorUnitary : Mat rB) x j *
                ((Real.sqrt (hY.1.eigenvalues j) : ℂ) * (Real.sqrt (hY.1.eigenvalues j) : ℂ)) *
                (starRingEnd ℂ) ((hY.1.eigenvectorUnitary : Mat rB) y j) := by rw [hsq]
          _ = _ := by ring
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hΛ_rank1 : ∀ u : Fin rB → ℂ,
        star a ⬝ᵥ (Λ (Matrix.vecMulVec u (star u)) *ᵥ a) =
        star (fun p : Fin rA × Fin rB => a p.1 * star (u p.2)) ⬝ᵥ
          (W_ew *ᵥ (fun p : Fin rA × Fin rB => a p.1 * star (u p.2))) := by
      intro u
      simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec, partialTraceB,
        Matrix.mul_apply, kron, kronRect, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.transpose_apply, Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type]
      have h1 : ∀ i j : Fin rA,
          ∑ x : Fin rB, ∑ k : Fin rA, ∑ y : Fin rB,
            W_ew (i, x) (k, y) * ((if k = j then (1 : ℂ) else 0) * (u x * star (u y))) =
          ∑ x : Fin rB, ∑ y : Fin rB, W_ew (i, x) (j, y) * (u x * star (u y)) := by
        intro i j
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp_rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [star_mul', star_star]; ring
    rw [hY_eq, map_sum]
    have hsum : star a ⬝ᵥ ((∑ j : Fin rB, Λ (Matrix.vecMulVec (bVec j) (star (bVec j)))) *ᵥ a) =
        ∑ j : Fin rB, star a ⬝ᵥ (Λ (Matrix.vecMulVec (bVec j) (star (bVec j))) *ᵥ a) := by
      simp [Matrix.sum_mulVec, dotProduct_sum]
    rw [hsum, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [hΛ_rank1 (bVec j)]
    exact hbp a (fun x => star (bVec j x))
  -- Direct trace expansion `Tr(W_ew W) = Tr(Λ 1) + ∑_k Tr(A_k Λ(B_kᵀ))`.
  have htr_expand : (W_ew * W).trace =
      (Λ 1).trace + ∑ k : Fin m, (A k * Λ (B k)ᵀ).trace := by
    have h1 : ∀ (X : Mat rA) (Y : Mat rB), (W_ew * kron X Y).trace = (X * Λ Yᵀ).trace := by
      intro X Y
      calc
        (W_ew * kron X Y).trace = (W_ew * (kron 1 Y * kron X 1)).trace := by
          rw [kron_mul, Matrix.one_mul, Matrix.mul_one]
        _ = ((W_ew * kron 1 Y) * kron X 1).trace := by rw [Matrix.mul_assoc]
        _ = (partialTraceB (W_ew * kron 1 Y) * X).trace :=
          trace_mul_kron_one_eq_trace_partialTraceB_mul _ _
        _ = (X * Λ Yᵀ).trace := by
          rw [Matrix.trace_mul_comm]
          simp [Λ, Matrix.transpose_transpose]
    simp only [W, Matrix.mul_add, Matrix.mul_sum, Matrix.trace_add, Matrix.trace_sum]
    congr 1
    · rw [h1 1 1, Matrix.one_mul, Matrix.transpose_one]
    · refine Finset.sum_congr rfl fun k _ => h1 (A k) (B k)
  -- Kernel inclusion `ker(D) ⊆ ker(Λ Y)` for `D := Λ 1` and Hermitian `Y`.
  set D : Mat rA := Λ 1
  have hD : D.PosSemidef := hΛ_pos 1 Matrix.PosSemidef.one
  have hΛ_H : ∀ Y : Mat rB, Y.IsHermitian → (Λ Y).IsHermitian := fun Y hY =>
    partialTraceB_mul_kron_right_isHermitian hWew_H hY.transpose
  have hker_D : ∀ Y : Mat rB, Y.IsHermitian → ∀ v, D *ᵥ v = 0 → Λ Y *ᵥ v = 0 := by
    intro Y hY v hv
    let M : ℝ := ∑ i : Fin rB, |hY.eigenvalues i|
    have hM_plus : ((M : ℂ) • (1 : Mat rB) + Y).PosSemidef := by
      have heq : (M : ℂ) • (1 : Mat rB) + Y = hermFunc Y hY (fun x => M + x) := by
        rw [← hermFunc_one Y hY]
        conv_lhs => arg 2; rw [← hermFunc_id Y hY]
        unfold hermFunc
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext i j; by_cases hij : i = j
        · subst hij; simp [Complex.ofReal_add]
        · simp [hij]
      rw [heq]
      refine hermFunc_posSemidef Y hY fun i => ?_
      have hle : |hY.eigenvalues i| ≤ M :=
        Finset.single_le_sum (f := fun j => |hY.eigenvalues j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      linarith [neg_abs_le (hY.eigenvalues i)]
    have hM_minus : ((M : ℂ) • (1 : Mat rB) - Y).PosSemidef := by
      have heq : (M : ℂ) • (1 : Mat rB) - Y = hermFunc Y hY (fun x => M - x) := by
        rw [← hermFunc_one Y hY]
        conv_lhs => arg 2; rw [← hermFunc_id Y hY]
        unfold hermFunc
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j; by_cases hij : i = j
        · subst hij; simp [Complex.ofReal_sub]
        · simp [hij]
      rw [heq]
      refine hermFunc_posSemidef Y hY fun i => ?_
      have hle : |hY.eigenvalues i| ≤ M :=
        Finset.single_le_sum (f := fun j => |hY.eigenvalues j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      linarith [le_abs_self (hY.eigenvalues i)]
    have hpos1 : ((M : ℂ) • D + Λ Y).PosSemidef := by
      simpa [D, map_add, map_smul] using hΛ_pos _ hM_plus
    have hpos2 : ((M : ℂ) • D - Λ Y).PosSemidef := by
      simpa [D, map_sub, map_smul] using hΛ_pos _ hM_minus
    have hq1 : 0 ≤ Complex.re (star v ⬝ᵥ (Λ Y *ᵥ v)) := by
      have h := hpos1.re_dotProduct_nonneg v
      simpa [Matrix.add_mulVec, Matrix.smul_mulVec, hv] using h
    have hq2 : 0 ≤ -Complex.re (star v ⬝ᵥ (Λ Y *ᵥ v)) := by
      have h := hpos2.re_dotProduct_nonneg v
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, hv] using h
    have hq0 : star v ⬝ᵥ (Λ Y *ᵥ v) = 0 := by
      rw [← posSemidef_re_dotProduct_eq_dotProduct (hΛ_H Y hY) v]
      have : Complex.re (star v ⬝ᵥ (Λ Y *ᵥ v)) = 0 := by linarith
      simp [this]
    have hmv : ((M : ℂ) • D + Λ Y) *ᵥ v = 0 := by
      rw [← posSemidef_mulVec_eq_zero_iff hpos1 v]
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, hv, hq0]
    simpa [Matrix.add_mulVec, Matrix.smul_mulVec, hv] using hmv
  -- Compress to `ran(D)` via `J := psdRangeIso D hD`, `Ds := psdRangeDiag D hD`,
  -- `DsS := psdRangeSqrt D hD`, `DsSi := psdRangeInvSqrt D hD`.
  set s := psdRank D hD
  set J : Matrix (Fin rA) (Fin s) ℂ := psdRangeIso D hD
  set Ds : Mat s := psdRangeDiag D hD
  set DsS : Mat s := psdRangeSqrt D hD
  set DsSi : Mat s := psdRangeInvSqrt D hD
  have hDsS_H : DsSᴴ = DsS := (psdRangeSqrt_isHermitian D hD).eq
  have hDsSi_H : DsSiᴴ = DsSi := (psdRangeInvSqrt_isHermitian D hD).eq
  have hDs_psd : Ds.PosSemidef := by
    change (psdRangeDiag D hD).PosSemidef
    rw [← psdRangeSqrt_sq D hD]
    have h1 : psdRangeSqrt D hD * psdRangeSqrt D hD = DsS * DsSᴴ := by rw [hDsS_H]
    rw [h1]
    exact Matrix.posSemidef_self_mul_conjTranspose DsS
  let Ψ : Mat rB →ₗ[ℂ] Mat s :=
    { toFun := fun Y => DsSi * (Jᴴ * Λ Y * J) * DsSi
      map_add' := fun Y₁ Y₂ => by
        simp only [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c Y => by
        simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hΨ_pos : ∀ Y, Y.PosSemidef → (Ψ Y).PosSemidef := by
    intro Y hY
    have heq : Ψ Y = (DsSi * Jᴴ) * Λ Y * (DsSi * Jᴴ)ᴴ := by
      simp [Ψ, Matrix.conjTranspose_mul, hDsSi_H, Matrix.mul_assoc]
    rw [heq]
    exact (hΛ_pos Y hY).mul_mul_conjTranspose_same _
  have hΨ_unit : Ψ 1 = 1 := by
    simpa [Ψ, D, Matrix.mul_assoc] using psdRange_whitened_eq_one D hD
  have hΛ_reconstruct : ∀ Y : Mat rB, Y.IsHermitian →
      Λ Y = J * DsS * Ψ Y * DsS * Jᴴ := by
    intro Y hY
    have hrec := psdRange_compress_reconstruct hD (hΛ_H Y hY) (hker_D Y hY)
    have hΨY : Ψ Y = DsSi * (Jᴴ * Λ Y * J) * DsSi := rfl
    calc
      Λ Y = J * (Jᴴ * Λ Y * J) * Jᴴ := hrec.symm
      _ = J * ((DsS * DsSi) * (Jᴴ * Λ Y * J) * (DsSi * DsS)) * Jᴴ := by
            rw [psdRangeSqrt_mul_invSqrt, psdRangeInvSqrt_mul_sqrt, Matrix.one_mul, Matrix.mul_one]
      _ = J * DsS * Ψ Y * DsS * Jᴴ := by rw [hΨY]; simp only [Matrix.mul_assoc]
  -- Define `U_k = DsS * (Jᴴ * A_k * J)` and `V_k = Ψ(B_kᵀ) * DsS`.
  let A' : Fin m → Mat s := fun k => Jᴴ * A k * J
  let B' : Fin m → Mat s := fun k => Ψ (B k)ᵀ
  let Uk : Fin m → Mat s := fun k => DsS * A' k
  let Vk : Fin m → Mat s := fun k => B' k * DsS
  have hA'_H : ∀ k, (A' k).IsHermitian := fun k => by
    change (Jᴴ * A k * J)ᴴ = Jᴴ * A k * J
    simp [Matrix.conjTranspose_mul, (hHA k).eq, Matrix.mul_assoc]
  have hB'_H : ∀ k, (B' k).IsHermitian := fun k => by
    change (DsSi * (Jᴴ * Λ (B k)ᵀ * J) * DsSi)ᴴ = DsSi * (Jᴴ * Λ (B k)ᵀ * J) * DsSi
    simp [Matrix.conjTranspose_mul, hDsSi_H, (hΛ_H (B k)ᵀ (hHB k).transpose).eq, Matrix.mul_assoc]
  have htr_term : ∀ k : Fin m, (A k * Λ (B k)ᵀ).trace = ((Uk k)ᴴ * Vk k).trace := by
    intro k
    have hrec := hΛ_reconstruct (B k)ᵀ (hHB k).transpose
    rw [hrec]
    calc
      (A k * (J * DsS * Ψ (B k)ᵀ * DsS * Jᴴ)).trace
        = ((A k * J * DsS * Ψ (B k)ᵀ * DsS) * Jᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Jᴴ * (A k * J * DsS * Ψ (B k)ᵀ * DsS)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uk k)ᴴ * Vk k).trace := by
            simp only [Uk, Vk, A', B', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              hDsS_H, (hHA k).eq, Matrix.mul_assoc]
  have hD_tr : D.trace = Ds.trace := by
    conv_lhs => rw [← psdRange_eq_self D hD]
    rw [Matrix.trace_mul_cycle, psdRangeIso_conjTranspose_mul_self D hD, Matrix.one_mul]
  -- Bound 1: `∑_k Re Tr(Ukᴴ Uk) ≤ Re Tr(Ds)`.
  have hU_bound : ∑ k : Fin m, Complex.re ((Uk k)ᴴ * Uk k).trace ≤ Complex.re Ds.trace := by
    have hJJ_le : LoewnerLE (J * Jᴴ) 1 :=
      loewner_proj_le_one_of_iso J (psdRangeIso_conjTranspose_mul_self D hD)
    have hterm_le : ∀ k : Fin m, LoewnerLE (A' k * A' k) (Jᴴ * (A k * A k) * J) := by
      intro k
      have h1 := loewnerLE_conj' hJJ_le (A k * J)
      have hL : (A k * J)ᴴ * (J * Jᴴ) * (A k * J) = A' k * A' k := by
        simp [A', Matrix.conjTranspose_mul, (hHA k).eq, Matrix.mul_assoc]
      have hR : (A k * J)ᴴ * (1 : Mat rA) * (A k * J) = Jᴴ * (A k * A k) * J := by
        simp only [Matrix.mul_one, Matrix.conjTranspose_mul, (hHA k).eq, Matrix.mul_assoc]
      rw [hL, hR] at h1
      exact h1
    have hsum_le : LoewnerLE (∑ k : Fin m, A' k * A' k) 1 := by
      have h1 : LoewnerLE (∑ k : Fin m, A' k * A' k) (Jᴴ * (∑ k : Fin m, A k * A k) * J) := by
        rw [Matrix.mul_sum, Matrix.sum_mul, LoewnerLE, ← Finset.sum_sub_distrib]
        exact Matrix.posSemidef_sum Finset.univ fun k _ => hterm_le k
      have h2 : LoewnerLE (Jᴴ * (∑ k : Fin m, A k * A k) * J) 1 := by
        have := loewnerLE_conj' hA J
        rwa [Matrix.mul_one, psdRangeIso_conjTranspose_mul_self D hD] at this
      exact loewnerLE_trans h1 h2
    have hU_eq : ∑ k : Fin m, Complex.re ((Uk k)ᴴ * Uk k).trace =
        Complex.re (Ds * ∑ k : Fin m, A' k * A' k).trace := by
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine congrArg Complex.re ?_
      have hUk_H : (Uk k)ᴴ = A' k * DsS := by
        change (DsS * A' k)ᴴ = A' k * DsS
        rw [Matrix.conjTranspose_mul, hDsS_H, (hA'_H k).eq]
      have hUk_def : Uk k = DsS * A' k := rfl
      calc
        ((Uk k)ᴴ * Uk k).trace = ((A' k * DsS) * (DsS * A' k)).trace := by rw [hUk_H, hUk_def]
        _ = ((A' k * (DsS * DsS)) * A' k).trace := by
          rw [Matrix.mul_assoc (A' k) DsS (DsS * A' k), ← Matrix.mul_assoc DsS DsS (A' k),
            ← Matrix.mul_assoc (A' k) (DsS * DsS) (A' k)]
        _ = ((A' k * Ds) * A' k).trace := by rw [psdRangeSqrt_sq]
        _ = (A' k * (A' k * Ds)).trace := Matrix.trace_mul_comm _ _
        _ = ((A' k * A' k) * Ds).trace := by rw [← Matrix.mul_assoc]
        _ = (Ds * (A' k * A' k)).trace := Matrix.trace_mul_comm _ _
    rw [hU_eq]
    simpa [Matrix.mul_one] using trace_mul_le_of_loewnerLE hDs_psd hsum_le
  -- Bound 2: `∑_k Re Tr(Vkᴴ Vk) ≤ Re Tr(Ds)` via Kadison's Schwarz inequality!
  have hV_bound : ∑ k : Fin m, Complex.re ((Vk k)ᴴ * Vk k).trace ≤ Complex.re Ds.trace := by
    have hBT_sum : LoewnerLE (∑ k : Fin m, (B k)ᵀ * (B k)ᵀ) 1 := by
      have hT := loewnerLE_transpose hB
      rw [Matrix.transpose_one, Matrix.transpose_sum] at hT
      have heq : ∑ k : Fin m, (B k * B k)ᵀ = ∑ k : Fin m, (B k)ᵀ * (B k)ᵀ :=
        Finset.sum_congr rfl fun k _ => Matrix.transpose_mul (B k) (B k)
      rwa [heq] at hT
    have hsum_le : LoewnerLE (∑ k : Fin m, B' k * B' k) 1 := by
      have h1 : LoewnerLE (∑ k : Fin m, B' k * B' k) (Ψ (∑ k : Fin m, (B k)ᵀ * (B k)ᵀ)) := by
        rw [map_sum, LoewnerLE, ← Finset.sum_sub_distrib]
        exact Matrix.posSemidef_sum Finset.univ fun k _ =>
          kadison_schwarz Ψ hΨ_pos hΨ_unit (B k)ᵀ (hHB k).transpose
      have h2 : LoewnerLE (Ψ (∑ k : Fin m, (B k)ᵀ * (B k)ᵀ)) 1 := by
        rw [LoewnerLE, ← hΨ_unit, ← map_sub]
        exact hΨ_pos _ hBT_sum
      exact loewnerLE_trans h1 h2
    have hV_eq : ∑ k : Fin m, Complex.re ((Vk k)ᴴ * Vk k).trace =
        Complex.re (Ds * ∑ k : Fin m, B' k * B' k).trace := by
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine congrArg Complex.re ?_
      have hVk_H : (Vk k)ᴴ = DsS * B' k := by
        change (B' k * DsS)ᴴ = DsS * B' k
        rw [Matrix.conjTranspose_mul, hDsS_H, (hB'_H k).eq]
      calc
        ((Vk k)ᴴ * Vk k).trace = ((DsS * B' k) * (B' k * DsS)).trace := by rw [hVk_H]
        _ = ((DsS * (B' k * B' k)) * DsS).trace := by simp only [Matrix.mul_assoc]
        _ = (DsS * (DsS * (B' k * B' k))).trace := Matrix.trace_mul_comm _ _
        _ = ((DsS * DsS) * (B' k * B' k)).trace := by rw [Matrix.mul_assoc]
        _ = (Ds * (B' k * B' k)).trace := by rw [psdRangeSqrt_sq]
    rw [hV_eq]
    have hle := trace_mul_le_of_loewnerLE hDs_psd hsum_le
    rwa [Matrix.mul_one] at hle
  -- Combine via Frobenius Cauchy-Schwarz!
  have hcs := frobenius_sum_cauchy_schwarz Uk Vk
  have hV_nn : 0 ≤ ∑ k : Fin m, Complex.re ((Vk k)ᴴ * Vk k).trace :=
    Finset.sum_nonneg fun k _ =>
      (Complex.le_def.mp (Matrix.posSemidef_conjTranspose_mul_self (Vk k)).trace_nonneg).1
  have hDs_nn : 0 ≤ Complex.re Ds.trace := (Complex.le_def.mp hDs_psd.trace_nonneg).1
  have hsq : (∑ k : Fin m, Complex.re ((Uk k)ᴴ * Vk k).trace) ^ 2 ≤ (Complex.re Ds.trace) ^ 2 := by
    calc
      (∑ k : Fin m, Complex.re ((Uk k)ᴴ * Vk k).trace) ^ 2
        ≤ (∑ k : Fin m, Complex.re ((Uk k)ᴴ * Uk k).trace) *
            (∑ k : Fin m, Complex.re ((Vk k)ᴴ * Vk k).trace) := hcs
      _ ≤ Complex.re Ds.trace * Complex.re Ds.trace :=
          mul_le_mul hU_bound hV_bound hV_nn hDs_nn
      _ = (Complex.re Ds.trace) ^ 2 := (sq _).symm
  have hge : -(Complex.re Ds.trace) ≤ ∑ k : Fin m, Complex.re ((Uk k)ᴴ * Vk k).trace := by
    nlinarith [sq_nonneg (Complex.re Ds.trace + ∑ k : Fin m, Complex.re ((Uk k)ᴴ * Vk k).trace)]
  rw [htr_expand, Complex.add_re, Complex.re_sum]
  have hsum_eq : ∑ k : Fin m, Complex.re (A k * Λ (B k)ᵀ).trace =
      ∑ k : Fin m, Complex.re ((Uk k)ᴴ * Vk k).trace :=
    Finset.sum_congr rfl fun k _ => congrArg Complex.re (htr_term k)
  rw [hsum_eq, show (Λ 1).trace = Ds.trace from hD_tr]
  linarith

/-- **Lemma 2 (Master operator-ball separability criterion)**:
For arbitrary PSD marginals `P, Q` (possibly singular), Hermitian `A_k, B_k` with
`ker(P) ⊆ ker(A_k)`, `ker(Q) ⊆ ker(B_k)`, and scalars `α, β ≥ 0` with `α β ≤ 1`,
if `∑ A_k P⁺ A_k ≼ α P` and `∑ B_k Q⁺ B_k ≼ β Q`, then `P ⊗ Q + ∑ A_k ⊗ B_k ∈ Sep`. -/
theorem lemma2_operator_ball {dA dB m : ℕ}
    (P : Mat dA) (Q : Mat dB) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (A : Fin m → Mat dA) (B : Fin m → Mat dB)
    (hHA : ∀ k, (A k).IsHermitian) (hHB : ∀ k, (B k).IsHermitian)
    (hKerA : ∀ k v, P *ᵥ v = 0 → A k *ᵥ v = 0)
    (hKerB : ∀ k v, Q *ᵥ v = 0 → B k *ᵥ v = 0)
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α * β ≤ 1)
    (hA : LoewnerLE (∑ k : Fin m, A k * psdPinv P hP * A k) (α • P))
    (hB : LoewnerLE (∑ k : Fin m, B k * psdPinv Q hQ * B k) (β • Q)) :
    IsSeparable (kron P Q + ∑ k : Fin m, kron (A k) (B k)) := by
  -- Helper: if `∑ X_k M⁺ X_k ≼ 0` with `ker(M) ⊆ ker(X_k)`, then `X_k = 0` for all `k`.
  have hzero_of_le0 : ∀ {d : ℕ} (M : Mat d) (hM : M.PosSemidef) (X : Fin m → Mat d),
      (∀ k, (X k).IsHermitian) → (∀ k v, M *ᵥ v = 0 → X k *ᵥ v = 0) →
      LoewnerLE (∑ k : Fin m, X k * psdPinv M hM * X k) 0 → ∀ k, X k = 0 := by
    intro d M hM X hHX hKer hle0 k
    have hterm_psd : ∀ j : Fin m, (X j * psdPinv M hM * X j).PosSemidef := fun j => by
      have h : X j * psdPinv M hM * X j = X j * psdPinv M hM * (X j)ᴴ := by rw [(hHX j).eq]
      rw [h]; exact (psdPinv_posSemidef M hM).mul_mul_conjTranspose_same (X j)
    have hsum_psd : (∑ j : Fin m, X j * psdPinv M hM * X j).PosSemidef :=
      Matrix.posSemidef_sum Finset.univ fun j _ => hterm_psd j
    have hsum0 : ∑ j : Fin m, X j * psdPinv M hM * X j = 0 :=
      loewnerLE_antisymm hle0 (loewnerLE_of_posSemidef_zero hsum_psd)
    have hk_tr : (X k * psdPinv M hM * X k).trace = 0 := by
      have htr0 : (∑ j : Fin m, X j * psdPinv M hM * X j).trace = 0 := by rw [hsum0, Matrix.trace_zero]
      rw [Matrix.trace_sum] at htr0
      have hre0 := congrArg Complex.re htr0
      rw [Complex.re_sum, Complex.zero_re] at hre0
      have hk_re : Complex.re (X k * psdPinv M hM * X k).trace = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          (Complex.le_def.mp (hterm_psd j).trace_nonneg).1).mp hre0 k (Finset.mem_univ k)
      have hk_im : Complex.im (X k * psdPinv M hM * X k).trace = 0 :=
        (Complex.le_def.mp (hterm_psd k).trace_nonneg).2.symm
      exact Complex.ext hk_re hk_im
    have hk0 : X k * psdPinv M hM * X k = 0 := (Matrix.PosSemidef.trace_eq_zero_iff (hterm_psd k)).mp hk_tr
    have hSX0 : psdInvSqrt M hM * X k = 0 := by
      have hprod : (psdInvSqrt M hM * X k)ᴴ * (psdInvSqrt M hM * X k) = 0 := by
        rw [Matrix.conjTranspose_mul, (psdInvSqrt_isHermitian M hM).eq, (hHX k).eq,
          Matrix.mul_assoc, ← Matrix.mul_assoc (psdInvSqrt M hM), psdInvSqrt_mul_self,
          ← Matrix.mul_assoc, hk0]
      exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hprod, Matrix.trace_zero])
    have hproj := (psdProj_mul_eq_self_of_ker_le hM (hHX k) (hKer k)).2
    calc
      X k = psdProj M hM * X k := hproj.symm
      _ = psdSqrt M hM * (psdInvSqrt M hM * X k) := by
          rw [← Matrix.mul_assoc, psdSqrt_mul_psdInvSqrt]
      _ = 0 := by rw [hSX0, Matrix.mul_zero]
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hA0 := hzero_of_le0 P hP A hHA hKerA (by simpa using hA)
    have hsum0 : ∑ k : Fin m, kron (A k) (B k) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hA0 k, kron_zero_left]
    rw [hsum0, add_zero]
    exact isSeparable_kron hP hQ
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · have hB0 := hzero_of_le0 Q hQ B hHB hKerB (by simpa using hB)
    have hsum0 : ∑ k : Fin m, kron (A k) (B k) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hB0 k, kron_zero_right]
    rw [hsum0, add_zero]
    exact isSeparable_kron hP hQ
  -- Rescale `(A_k, B_k) ↦ (t • A_k, t⁻¹ • B_k)` with `t = (β/α)^(1/4) > 0` so `α = β = 1`.
  let t : ℝ := Real.sqrt (Real.sqrt (β / α))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hβ_pos hα_pos))
  have ht_sq : t ^ 2 = Real.sqrt (β / α) := Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mpr (div_pos hβ_pos hα_pos)))
  have ht2_α : t ^ 2 * α ≤ 1 := by
    rw [ht_sq]
    have h1 : Real.sqrt (β / α) * α = Real.sqrt (α * β) := by
      rw [Real.sqrt_div (le_of_lt hβ_pos), div_mul_eq_mul_div]
      have hα_eq : α = Real.sqrt α * Real.sqrt α := (Real.mul_self_sqrt (le_of_lt hα_pos)).symm
      conv_lhs => arg 1; arg 2; rw [hα_eq]
      have hne : Real.sqrt α ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hα_pos)
      rw [← mul_assoc, mul_div_assoc, div_self hne, mul_one, ← Real.sqrt_mul (le_of_lt hβ_pos), mul_comm]
    rw [h1]
    exact Real.sqrt_le_one.mpr hαβ
  have ht2_β : (t⁻¹) ^ 2 * β ≤ 1 := by
    rw [inv_pow, ht_sq]
    have h1 : (Real.sqrt (β / α))⁻¹ * β = Real.sqrt (α * β) := by
      rw [Real.sqrt_div (le_of_lt hβ_pos), inv_div, div_mul_eq_mul_div]
      have hβ_eq : β = Real.sqrt β * Real.sqrt β := (Real.mul_self_sqrt (le_of_lt hβ_pos)).symm
      conv_lhs => arg 1; arg 2; rw [hβ_eq]
      have hne : Real.sqrt β ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hβ_pos)
      rw [← mul_assoc, mul_div_assoc, div_self hne, mul_one, ← Real.sqrt_mul (le_of_lt hα_pos)]
    rw [h1]
    exact Real.sqrt_le_one.mpr hαβ
  let A1 : Fin m → Mat dA := fun k => t • A k
  let B1 : Fin m → Mat dB := fun k => t⁻¹ • B k
  have hW_eq : kron P Q + ∑ k : Fin m, kron (A k) (B k) =
      kron P Q + ∑ k : Fin m, kron (A1 k) (B1 k) := by
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [kron_rsmul_left, kron_rsmul_right, smul_smul, mul_inv_cancel₀ (ne_of_gt ht_pos), one_smul]
  rw [hW_eq]
  have hA1_le : LoewnerLE (∑ k : Fin m, A1 k * psdPinv P hP * A1 k) P := by
    have h1 : ∑ k : Fin m, A1 k * psdPinv P hP * A1 k =
        (t ^ 2) • ∑ k : Fin m, A k * psdPinv P hP * A k := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [A1, smul_smul, sq]
    have h2 : LoewnerLE ((t ^ 2) • ∑ k : Fin m, A k * psdPinv P hP * A k) ((t ^ 2 * α) • P) := by
      rw [mul_smul]
      exact loewnerLE_smul_of_nonneg (sq_nonneg t) hA
    have h3 : LoewnerLE ((t ^ 2 * α) • P) P := by
      rw [LoewnerLE]
      have hsub : P - (t ^ 2 * α) • P = (1 - t ^ 2 * α) • P := by
        rw [sub_smul, one_smul]
      rw [hsub]
      exact posSemidef_real_smul (by linarith) hP
    rw [h1]; exact loewnerLE_trans h2 h3
  have hB1_le : LoewnerLE (∑ k : Fin m, B1 k * psdPinv Q hQ * B1 k) Q := by
    have h1 : ∑ k : Fin m, B1 k * psdPinv Q hQ * B1 k =
        ((t⁻¹) ^ 2) • ∑ k : Fin m, B k * psdPinv Q hQ * B k := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [B1, smul_smul, sq]
    have h2 : LoewnerLE (((t⁻¹) ^ 2) • ∑ k : Fin m, B k * psdPinv Q hQ * B k) (((t⁻¹) ^ 2 * β) • Q) := by
      rw [mul_smul]
      exact loewnerLE_smul_of_nonneg (sq_nonneg t⁻¹) hB
    have h3 : LoewnerLE (((t⁻¹) ^ 2 * β) • Q) Q := by
      rw [LoewnerLE]
      have hsub : Q - ((t⁻¹) ^ 2 * β) • Q = (1 - (t⁻¹) ^ 2 * β) • Q := by
        rw [sub_smul, one_smul]
      rw [hsub]
      exact posSemidef_real_smul (by linarith) hQ
    rw [h1]; exact loewnerLE_trans h2 h3
  -- Spectral range compression onto `ran(P)` and `ran(Q)`.
  set rA := psdRank P hP
  set rB := psdRank Q hQ
  set UA := psdRangeIso P hP
  set UB := psdRangeIso Q hQ
  set SA := psdRangeSqrt P hP
  set SB := psdRangeSqrt Q hQ
  set SiA := psdRangeInvSqrt P hP
  set SiB := psdRangeInvSqrt Q hQ
  have hSA_H : SAᴴ = SA := (psdRangeSqrt_isHermitian P hP).eq
  have hSB_H : SBᴴ = SB := (psdRangeSqrt_isHermitian Q hQ).eq
  have hSiA_H : SiAᴴ = SiA := (psdRangeInvSqrt_isHermitian P hP).eq
  have hSiB_H : SiBᴴ = SiB := (psdRangeInvSqrt_isHermitian Q hQ).eq
  let Atilde : Fin m → Mat rA := fun k => SiA * (UAᴴ * A1 k * UA) * SiA
  let Btilde : Fin m → Mat rB := fun k => SiB * (UBᴴ * B1 k * UB) * SiB
  have hA1_H : ∀ k, (A1 k).IsHermitian := fun k => by
    change (t • A k)ᴴ = t • A k
    ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul, (hHA k).apply]
  have hB1_H : ∀ k, (B1 k).IsHermitian := fun k => by
    change (t⁻¹ • B k)ᴴ = t⁻¹ • B k
    ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul, (hHB k).apply]
  have hA1_ker : ∀ k v, P *ᵥ v = 0 → A1 k *ᵥ v = 0 := fun k v hv => by
    simp [A1, Matrix.smul_mulVec, hKerA k v hv]
  have hB1_ker : ∀ k v, Q *ᵥ v = 0 → B1 k *ᵥ v = 0 := fun k v hv => by
    simp [B1, Matrix.smul_mulVec, hKerB k v hv]
  have hAt_H : ∀ k, (Atilde k).IsHermitian := fun k => by
    change (SiA * (UAᴴ * A1 k * UA) * SiA)ᴴ = SiA * (UAᴴ * A1 k * UA) * SiA
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSiA_H, (hA1_H k).eq,
      Matrix.mul_assoc]
  have hBt_H : ∀ k, (Btilde k).IsHermitian := fun k => by
    change (SiB * (UBᴴ * B1 k * UB) * SiB)ᴴ = SiB * (UBᴴ * B1 k * UB) * SiB
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSiB_H, (hB1_H k).eq,
      Matrix.mul_assoc]
  have hAt_sq : LoewnerLE (∑ k : Fin m, Atilde k * Atilde k) 1 := by
    have hconj := loewnerLE_conj hA1_le (SiA * UAᴴ)
    have hL : (SiA * UAᴴ) * (∑ k : Fin m, A1 k * psdPinv P hP * A1 k) * (SiA * UAᴴ)ᴴ =
        ∑ k : Fin m, Atilde k * Atilde k := by
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hrec : A1 k * psdPinv P hP * A1 k =
          (UA * SA) * (Atilde k * Atilde k) * (UA * SA)ᴴ :=
        (psdRange_reconstruct_quad hP (hA1_H k) (hA1_ker k)).symm
      rw [hrec]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hSiA_H, hSA_H]
      have hUU : UAᴴ * UA = 1 := psdRangeIso_conjTranspose_mul_self P hP
      have hS1 : SiA * SA = 1 := psdRangeInvSqrt_mul_sqrt P hP
      have hS2 : SA * SiA = 1 := psdRangeSqrt_mul_invSqrt P hP
      calc
        SiA * UAᴴ * (UA * SA * (Atilde k * Atilde k) * (SA * UAᴴ)) * (UA * SiA)
          = (SiA * ((UAᴴ * UA) * SA)) * (Atilde k * Atilde k) * ((SA * (UAᴴ * UA)) * SiA) := by
              simp only [Matrix.mul_assoc]
        _ = (SiA * SA) * (Atilde k * Atilde k) * (SA * SiA) := by
              rw [hUU, Matrix.one_mul, Matrix.mul_one]
        _ = Atilde k * Atilde k := by rw [hS1, hS2, Matrix.one_mul, Matrix.mul_one]
    have hR : (SiA * UAᴴ) * P * (SiA * UAᴴ)ᴴ = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSiA_H]
      exact psdRange_whitened_eq_one P hP
    rw [hL, hR] at hconj
    exact hconj
  have hBt_sq : LoewnerLE (∑ k : Fin m, Btilde k * Btilde k) 1 := by
    have hconj := loewnerLE_conj hB1_le (SiB * UBᴴ)
    have hL : (SiB * UBᴴ) * (∑ k : Fin m, B1 k * psdPinv Q hQ * B1 k) * (SiB * UBᴴ)ᴴ =
        ∑ k : Fin m, Btilde k * Btilde k := by
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hrec : B1 k * psdPinv Q hQ * B1 k =
          (UB * SB) * (Btilde k * Btilde k) * (UB * SB)ᴴ :=
        (psdRange_reconstruct_quad hQ (hB1_H k) (hB1_ker k)).symm
      rw [hrec]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hSiB_H, hSB_H]
      have hUU : UBᴴ * UB = 1 := psdRangeIso_conjTranspose_mul_self Q hQ
      have hS1 : SiB * SB = 1 := psdRangeInvSqrt_mul_sqrt Q hQ
      have hS2 : SB * SiB = 1 := psdRangeSqrt_mul_invSqrt Q hQ
      calc
        SiB * UBᴴ * (UB * SB * (Btilde k * Btilde k) * (SB * UBᴴ)) * (UB * SiB)
          = (SiB * ((UBᴴ * UB) * SB)) * (Btilde k * Btilde k) * ((SB * (UBᴴ * UB)) * SiB) := by
              simp only [Matrix.mul_assoc]
        _ = (SiB * SB) * (Btilde k * Btilde k) * (SB * SiB) := by
              rw [hUU, Matrix.one_mul, Matrix.mul_one]
        _ = Btilde k * Btilde k := by rw [hS1, hS2, Matrix.one_mul, Matrix.mul_one]
    have hR : (SiB * UBᴴ) * Q * (SiB * UBᴴ)ᴴ = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSiB_H]
      exact psdRange_whitened_eq_one Q hQ
    rw [hL, hR] at hconj
    exact hconj
  have hsep_tilde := lemma2_identity_marginals Atilde Btilde hAt_H hBt_H hAt_sq hBt_sq
  have hreconstruct : kron P Q + ∑ k : Fin m, kron (A1 k) (B1 k) =
      kronRect (UA * SA) (UB * SB) *
        (kron (1 : Mat rA) (1 : Mat rB) + ∑ k : Fin m, kron (Atilde k) (Btilde k)) *
      (kronRect (UA * SA) (UB * SB))ᴴ := by
    rw [kronRect_conjTranspose]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, kron,
      kronRect_mul, Matrix.mul_one]
    congr 1
    · congr 1
      · rw [Matrix.conjTranspose_mul, hSA_H]
        calc
          P = UA * psdRangeDiag P hP * UAᴴ := (psdRange_eq_self P hP).symm
          _ = UA * (SA * SA) * UAᴴ := by rw [psdRangeSqrt_sq]
          _ = UA * SA * (SA * UAᴴ) := by simp only [Matrix.mul_assoc]
      · rw [Matrix.conjTranspose_mul, hSB_H]
        calc
          Q = UB * psdRangeDiag Q hQ * UBᴴ := (psdRange_eq_self Q hQ).symm
          _ = UB * (SB * SB) * UBᴴ := by rw [psdRangeSqrt_sq]
          _ = UB * SB * (SB * UBᴴ) := by simp only [Matrix.mul_assoc]
    · refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      · rw [Matrix.conjTranspose_mul, hSA_H]
        have hrec := psdRange_compress_reconstruct hP (hA1_H k) (hA1_ker k)
        calc
          A1 k = UA * (UAᴴ * A1 k * UA) * UAᴴ := hrec.symm
          _ = UA * ((SA * SiA) * (UAᴴ * A1 k * UA) * (SiA * SA)) * UAᴴ := by
              rw [psdRangeSqrt_mul_invSqrt, psdRangeInvSqrt_mul_sqrt, Matrix.one_mul, Matrix.mul_one]
          _ = UA * SA * Atilde k * (SA * UAᴴ) := by simp only [Atilde, Matrix.mul_assoc]
      · rw [Matrix.conjTranspose_mul, hSB_H]
        have hrec := psdRange_compress_reconstruct hQ (hB1_H k) (hB1_ker k)
        calc
          B1 k = UB * (UBᴴ * B1 k * UB) * UBᴴ := hrec.symm
          _ = UB * ((SB * SiB) * (UBᴴ * B1 k * UB) * (SiB * SB)) * UBᴴ := by
              rw [psdRangeSqrt_mul_invSqrt, psdRangeInvSqrt_mul_sqrt, Matrix.one_mul, Matrix.mul_one]
          _ = UB * SB * Btilde k * (SB * UBᴴ) := by simp only [Btilde, Matrix.mul_assoc]
  rw [hreconstruct]
  exact isSeparable_local_cong (UA * SA) (UB * SB) hsep_tilde

/-! ### Proposition 2.1: Exact Werner sharpness (all `d ≥ 2`) and Clifford-ball separation -/

/-- Swap operator `F_d = ∑_{i,j} E_{ij} ⊗ E_{ji}` on `ℂ^d ⊗ ℂ^d`. -/
def swapOp (d : ℕ) : BiMat d d :=
  fun (i, a) (j, b) => if i = b ∧ a = j then 1 else 0

/-- Generalized Gell-Mann Hermitian traceless basis of `M_d(ℂ)` normalized by `Tr(T_k T_ℓ) = d δ_{kℓ}`,
indexed by `{p : Fin d × Fin d // p ≠ (0, 0)}` (cardinality `d² - 1`). -/
noncomputable def gellMannBasis (d : ℕ) (hd : 0 < d) (idx : {p : Fin d × Fin d // p ≠ (⟨0, hd⟩, ⟨0, hd⟩)}) :
    Mat d :=
  if idx.1.1.val < idx.1.2.val then
    (Real.sqrt ((d : ℝ) / 2) : ℂ) • (Matrix.single idx.1.1 idx.1.2 (1 : ℂ) + Matrix.single idx.1.2 idx.1.1 (1 : ℂ))
  else if idx.1.2.val < idx.1.1.val then
    (Real.sqrt ((d : ℝ) / 2) : ℂ) •
      ((-Complex.I) • Matrix.single idx.1.2 idx.1.1 (1 : ℂ) + Complex.I • Matrix.single idx.1.1 idx.1.2 (1 : ℂ))
  else
    -- Diagonal element `i = j` with `k := idx.1.1.val ≥ 1` (since `(i, j) ≠ (0, 0)`).
    (Real.sqrt ((d : ℝ) / ((idx.1.1.val : ℝ) * ((idx.1.1.val : ℝ) + 1))) : ℂ) •
      Matrix.diagonal (fun m : Fin d =>
        if m.val < idx.1.1.val then (1 : ℂ) else if m.val = idx.1.1.val then (-(idx.1.1.val : ℝ) : ℂ) else 0)

lemma gellMannBasis_isHermitian (d : ℕ) (hd : 0 < d) (idx : {p : Fin d × Fin d // p ≠ (⟨0, hd⟩, ⟨0, hd⟩)}) :
    (gellMannBasis d hd idx).IsHermitian := by
  have hsingle_conj : ∀ a b : Fin d, (Matrix.single a b (1 : ℂ))ᴴ = Matrix.single b a (1 : ℂ) := by
    intro a b; ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.single]
    by_cases h1 : a = y <;> by_cases h2 : b = x <;> simp [h1, h2]
  unfold gellMannBasis
  split_ifs with h1 h2
  · change (_ : Mat d)ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hsingle_conj, hsingle_conj, add_comm]
    simp
  · change (_ : Mat d)ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, hsingle_conj, hsingle_conj, add_comm]
    simp
  · change (_ : Mat d)ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.diagonal_conjTranspose]
    ext a b
    by_cases hab : a = b
    · subst hab; simp only [Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal]
      congr 1
      by_cases hlt : a < idx.1.1
      · simp [hlt]
      · by_cases heq : a.val = idx.1.1.val
        · simp [hlt, heq]
        · simp [hlt, heq]
    · simp [hab]

lemma gellMannBasis_trace_zero (d : ℕ) (hd : 0 < d) (idx : {p : Fin d × Fin d // p ≠ (⟨0, hd⟩, ⟨0, hd⟩)}) :
    (gellMannBasis d hd idx).trace = 0 := by
  unfold gellMannBasis
  split_ifs with h1 h2
  · have hne : idx.1.1 ≠ idx.1.2 := fun h => by rw [h] at h1; exact lt_irrefl _ h1
    rw [Matrix.trace_smul, Matrix.trace_add]
    have hs : ∀ a b : Fin d, a ≠ b → (Matrix.single a b (1 : ℂ)).trace = 0 := fun a b hab => by
      simp only [Matrix.trace, Matrix.diag, Matrix.single]
      refine Finset.sum_eq_zero fun x _ => by
        by_cases hxa : a = x
        · subst hxa; simp [hab.symm]
        · simp [hxa]
    rw [hs _ _ hne, hs _ _ hne.symm, add_zero, smul_zero]
  · have hne : idx.1.2 ≠ idx.1.1 := fun h => by rw [h] at h2; exact lt_irrefl _ h2
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
    have hs : ∀ a b : Fin d, a ≠ b → (Matrix.single a b (1 : ℂ)).trace = 0 := fun a b hab => by
      simp only [Matrix.trace, Matrix.diag, Matrix.single]
      refine Finset.sum_eq_zero fun x _ => by
        by_cases hxa : a = x
        · subst hxa; simp [hab.symm]
        · simp [hxa]
    rw [hs _ _ hne, hs _ _ hne.symm]; simp
  · rw [Matrix.trace_smul, Matrix.trace_diagonal]
    have hk_eq : idx.1.1 = idx.1.2 := Fin.ext (by omega)
    have hk_pos : 0 < idx.1.1.val := by
      by_contra h0
      have hi0 : idx.1.1 = ⟨0, hd⟩ := Fin.ext (by dsimp; omega)
      have hj0 : idx.1.2 = ⟨0, hd⟩ := hk_eq ▸ hi0
      exact idx.2 (Prod.ext hi0 hj0)
    set k := idx.1.1.val
    have hk_lt : k < d := idx.1.1.isLt
    have hsum : ∑ m : Fin d, (if m.val < k then (1 : ℂ) else if m.val = k then (-(k : ℝ) : ℂ) else 0) = 0 := by
      have hcard : (Finset.univ.filter (fun m : Fin d => m.val < k)).card = k := by
        have hbij : (Finset.univ.filter (fun m : Fin d => m.val < k)).card = (Finset.univ : Finset (Fin k)).card := by
          refine Finset.card_bij (fun m hm => ⟨m.val, (Finset.mem_filter.mp hm).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _
            exact ⟨⟨j.val, lt_trans j.isLt hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
        simpa using hbij
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin d => m.val < k)]
      have h1' : ∑ m ∈ Finset.univ.filter (fun m : Fin d => m.val < k),
          (if m.val < k then (1 : ℂ) else if m.val = k then (-(k : ℝ) : ℂ) else 0) = (k : ℂ) := by
        have hcongr : ∑ m ∈ Finset.univ.filter (fun m : Fin d => m.val < k),
            (if m.val < k then (1 : ℂ) else if m.val = k then (-(k : ℝ) : ℂ) else 0) =
            ∑ _m ∈ Finset.univ.filter (fun m : Fin d => m.val < k), (1 : ℂ) :=
          Finset.sum_congr rfl fun m hm => by simp [(Finset.mem_filter.mp hm).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
      have h2' : ∑ m ∈ Finset.univ.filter (fun m : Fin d => ¬ m.val < k),
          (if m.val < k then (1 : ℂ) else if m.val = k then (-(k : ℝ) : ℂ) else 0) = -(k : ℂ) := by
        rw [Finset.sum_eq_single (⟨k, hk_lt⟩ : Fin d)]
        · simp
        · intro m hm hne
          have hnotlt : ¬ m.val < k := (Finset.mem_filter.mp hm).2
          have hneq : m.val ≠ k := fun h => hne (Fin.ext h)
          simp [hnotlt, hneq]
        · intro hmem
          exact absurd (by simp : (⟨k, hk_lt⟩ : Fin d) ∈ Finset.univ.filter (fun m : Fin d => ¬ m.val < k)) hmem
      rw [h1', h2', add_neg_cancel]
    rw [hsum, smul_zero]

lemma gellMannBasis_gram (d : ℕ) (hd : 0 < d)
    (α β : {p : Fin d × Fin d // p ≠ (⟨0, hd⟩, ⟨0, hd⟩)}) :
    (gellMannBasis d hd α * gellMannBasis d hd β).trace = if α = β then (d : ℂ) else 0 := by
  have hsingle_mul : ∀ (a b c e : Fin d),
      (Matrix.single a b (1 : ℂ) * Matrix.single c e (1 : ℂ)).trace =
        if b = c ∧ a = e then 1 else 0 := by
    intro a b c e
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · by_cases hbc : b = c <;> by_cases hae : a = e <;> simp [hbc, hae, eq_comm]
      · intro k _ hkb; simp [Ne.symm hkb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro x _ hxa
      refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hxa]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hsingle_diag : ∀ (a b : Fin d) (f : Fin d → ℂ), a ≠ b →
      (Matrix.single a b (1 : ℂ) * Matrix.diagonal f).trace = 0 := by
    intro a b f hab
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single, Matrix.diagonal_apply]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hxa : a = x
    · subst hxa; by_cases hyb : b = y
      · subst hyb; simp [Ne.symm hab]
      · simp [hyb]
    · simp [hxa]
  -- Split explicitly into the 3 × 3 cases (symmetric, antisymmetric, diagonal) without splitting `α = β`.
  by_cases ha1 : α.1.1.val < α.1.2.val
  · by_cases hb1 : β.1.1.val < β.1.2.val
    · -- symm * symm
      simp only [gellMannBasis, ha1, hb1, ↓reduceIte]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_add, hsingle_mul, hsingle_mul, hsingle_mul, hsingle_mul]
      by_cases hαβ : α = β
      · subst hαβ
        have hne : α.1.1 ≠ α.1.2 := fun h => by rw [h] at ha1; exact lt_irrefl _ ha1
        simp only [↓reduceIte, and_self, hne, hne.symm, add_zero, zero_add]
        rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)]
        push_cast; ring
      · have h1 : ¬ (α.1.2 = β.1.1 ∧ α.1.1 = β.1.2) := by rintro ⟨h1, h2⟩; omega
        have h2 : ¬ (α.1.2 = β.1.2 ∧ α.1.1 = β.1.1) := by rintro ⟨h1, h2⟩; exact hαβ (Subtype.ext (Prod.ext h2 h1))
        have h3 : ¬ (α.1.1 = β.1.1 ∧ α.1.2 = β.1.2) := by rintro ⟨h1, h2⟩; exact hαβ (Subtype.ext (Prod.ext h1 h2))
        have h4 : ¬ (α.1.1 = β.1.2 ∧ α.1.2 = β.1.1) := by rintro ⟨h1, h2⟩; omega
        simp [hαβ, h1, h2, h3, h4]
    · by_cases hb2 : β.1.2.val < β.1.1.val
      · -- symm * antisymm
        simp only [gellMannBasis, ha1, hb1, hb2, ↓reduceIte]
        have hαβ : α ≠ β := fun h => by subst h; omega
        rw [ite_eq_right hαβ, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
          hsingle_mul, smul_eq_mul]
        by_cases hswap : α.1.1 = β.1.2 ∧ α.1.2 = β.1.1
        · rcases hswap with ⟨h1, h2⟩
          have hne : β.1.1 ≠ β.1.2 := fun h => by rw [h] at hb2; exact lt_irrefl _ hb2
          simp [h1, h2, hne, hne.symm]
        · have hc1 : ¬ (α.1.2 = β.1.2 ∧ α.1.1 = β.1.1) := by rintro ⟨h1, h2⟩; omega
          have hc2 : ¬ (α.1.2 = β.1.1 ∧ α.1.1 = β.1.2) := fun ⟨h1, h2⟩ => hswap ⟨h2, h1⟩
          have hc3 : ¬ (α.1.1 = β.1.2 ∧ α.1.2 = β.1.1) := hswap
          have hc4 : ¬ (α.1.1 = β.1.1 ∧ α.1.2 = β.1.2) := by rintro ⟨h1, h2⟩; omega
          simp [hc1, hc2, hc3, hc4]
      · -- symm * diag
        simp only [gellMannBasis, ha1, hb1, hb2, ↓reduceIte]
        have hαβ : α ≠ β := fun h => by subst h; omega
        have hne : α.1.1 ≠ α.1.2 := fun h => by rw [h] at ha1; exact lt_irrefl _ ha1
        rw [ite_eq_right hαβ, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
          Matrix.add_mul, Matrix.trace_add, hsingle_diag _ _ _ hne, hsingle_diag _ _ _ hne.symm]
        simp
  · by_cases ha2 : α.1.2.val < α.1.1.val
    · by_cases hb1 : β.1.1.val < β.1.2.val
      · -- antisymm * symm
        simp only [gellMannBasis, ha1, ha2, hb1, ↓reduceIte]
        have hαβ : α ≠ β := fun h => by subst h; omega
        rw [ite_eq_right hαβ, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
          hsingle_mul, smul_eq_mul]
        by_cases hswap : α.1.2 = β.1.1 ∧ α.1.1 = β.1.2
        · rcases hswap with ⟨h1, h2⟩
          have hne : β.1.1 ≠ β.1.2 := fun h => by rw [h] at hb1; exact lt_irrefl _ hb1
          simp [h1, h2, hne, hne.symm]
        · have hc1 : ¬ (α.1.1 = β.1.1 ∧ α.1.2 = β.1.2) := by rintro ⟨h1, h2⟩; omega
          have hc2 : ¬ (α.1.1 = β.1.2 ∧ α.1.2 = β.1.1) := fun ⟨h1, h2⟩ => hswap ⟨h2, h1⟩
          have hc3 : ¬ (α.1.2 = β.1.1 ∧ α.1.1 = β.1.2) := hswap
          have hc4 : ¬ (α.1.2 = β.1.2 ∧ α.1.1 = β.1.1) := by rintro ⟨h1, h2⟩; omega
          simp [hc1, hc2, hc3, hc4]
      · by_cases hb2 : β.1.2.val < β.1.1.val
        · -- antisymm * antisymm
          simp only [gellMannBasis, ha1, ha2, hb1, hb2, ↓reduceIte]
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add,
            Matrix.trace_smul, hsingle_mul, smul_eq_mul]
          by_cases hαβ : α = β
          · subst hαβ
            have hne : α.1.2 ≠ α.1.1 := fun h => by rw [h] at ha2; exact lt_irrefl _ ha2
            simp only [↓reduceIte, and_self, hne, hne.symm, mul_zero, add_zero, zero_add]
            have h2 : (-Complex.I) * (Complex.I * 1) + Complex.I * ((-Complex.I) * 1) = (2 : ℂ) := by
              ring_nf; simp [Complex.I_sq]
            rw [h2, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)]
            push_cast; ring
          · have h1 : ¬ (α.1.1 = β.1.2 ∧ α.1.2 = β.1.1) := by rintro ⟨h1, h2⟩; omega
            have h2 : ¬ (α.1.1 = β.1.1 ∧ α.1.2 = β.1.2) := fun ⟨h1, h2⟩ => hαβ (Subtype.ext (Prod.ext h1 h2))
            have h3 : ¬ (α.1.2 = β.1.2 ∧ α.1.1 = β.1.1) := fun ⟨h1, h2⟩ => hαβ (Subtype.ext (Prod.ext h2 h1))
            have h4 : ¬ (α.1.2 = β.1.1 ∧ α.1.1 = β.1.2) := by rintro ⟨h1, h2⟩; omega
            simp [hαβ, h1, h2, h3, h4]
        · -- antisymm * diag
          simp only [gellMannBasis, ha1, ha2, hb1, hb2, ↓reduceIte]
          have hαβ : α ≠ β := fun h => by subst h; omega
          have hne : α.1.2 ≠ α.1.1 := fun h => by rw [h] at ha2; exact lt_irrefl _ ha2
          rw [ite_eq_right hαβ, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
            Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
            Matrix.trace_smul, hsingle_diag _ _ _ hne, hsingle_diag _ _ _ hne.symm]
          simp
    · by_cases hb1 : β.1.1.val < β.1.2.val
      · -- diag * symm
        simp only [gellMannBasis, ha1, ha2, hb1, ↓reduceIte]
        have hαβ : α ≠ β := fun h => by subst h; omega
        have hne : β.1.1 ≠ β.1.2 := fun h => by rw [h] at hb1; exact lt_irrefl _ hb1
        rw [ite_eq_right hαβ, Matrix.trace_mul_comm, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
          Matrix.trace_smul, Matrix.add_mul, Matrix.trace_add, hsingle_diag _ _ _ hne,
          hsingle_diag _ _ _ hne.symm]
        simp
      · by_cases hb2 : β.1.2.val < β.1.1.val
        · -- diag * antisymm
          simp only [gellMannBasis, ha1, ha2, hb1, hb2, ↓reduceIte]
          have hαβ : α ≠ β := fun h => by subst h; omega
          have hne : β.1.2 ≠ β.1.1 := fun h => by rw [h] at hb2; exact lt_irrefl _ hb2
          rw [ite_eq_right hαβ, Matrix.trace_mul_comm, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
            Matrix.trace_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
            Matrix.trace_smul, Matrix.trace_smul, hsingle_diag _ _ _ hne, hsingle_diag _ _ _ hne.symm]
          simp
        · -- both diagonal
          simp only [gellMannBasis, ha1, ha2, hb1, hb2, ↓reduceIte]
          set k := α.1.1.val
          set l := β.1.1.val
          have hα_diag : α.1.1 = α.1.2 := Fin.ext (by omega)
          have hβ_diag : β.1.1 = β.1.2 := Fin.ext (by omega)
          have hk_pos : 0 < k := by
            by_contra h0
            have hi0 : α.1.1 = ⟨0, hd⟩ := Fin.ext (by dsimp; omega)
            exact α.2 (Prod.ext hi0 (hα_diag ▸ hi0))
          have hl_pos : 0 < l := by
            by_contra h0
            have hi0 : β.1.1 = ⟨0, hd⟩ := Fin.ext (by dsimp; omega)
            exact β.2 (Prod.ext hi0 (hβ_diag ▸ hi0))
          have hk_lt : k < d := α.1.1.isLt
          have hl_lt : l < d := β.1.1.isLt
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
            Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, smul_eq_mul, smul_eq_mul]
          by_cases hkl : k = l
          · have hαβ : α = β := Subtype.ext (Prod.ext (Fin.ext hkl) (Fin.ext (by
              have := congrArg Fin.val hα_diag; have := congrArg Fin.val hβ_diag; omega)))
            subst hαβ
            rw [ite_eq_left rfl]
            have hcard : (Finset.univ.filter (fun m : Fin d => m.val < k)).card = k := by
              have hbij : (Finset.univ.filter (fun m : Fin d => m.val < k)).card = (Finset.univ : Finset (Fin k)).card := by
                refine Finset.card_bij (fun m hm => ⟨m.val, (Finset.mem_filter.mp hm).2⟩) ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                · intro j _
                  exact ⟨⟨j.val, lt_trans j.isLt hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
              simpa using hbij
            have hsum : ∑ m : Fin d,
                (if m.val < k then (1 : ℂ) else if m.val = k then (-(k : ℝ) : ℂ) else 0) *
                (if m.val < k then (1 : ℂ) else if m.val = k then (-(k : ℝ) : ℂ) else 0) =
                ((k : ℝ) * ((k : ℝ) + 1) : ℂ) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin d => m.val < k)]
              have h1' : ∑ m ∈ Finset.univ.filter (fun m : Fin d => m.val < k),
                  (if m.val < k then (1 : ℂ) else if m.val = k then (-(k : ℝ) : ℂ) else 0) *
                  (if m.val < k then (1 : ℂ) else if m.val = k then (-(k : ℝ) : ℂ) else 0) = (k : ℂ) := by
                have hc : ∑ m ∈ Finset.univ.filter (fun m : Fin d => m.val < k),
                    (if m.val < k then (1 : ℂ) else if m.val = k then (-(k : ℝ) : ℂ) else 0) *
                    (if m.val < k then (1 : ℂ) else if m.val = k then (-(k : ℝ) : ℂ) else 0) =
                    ∑ _m ∈ Finset.univ.filter (fun m : Fin d => m.val < k), (1 : ℂ) :=
                  Finset.sum_congr rfl fun m hm => by simp [(Finset.mem_filter.mp hm).2]
                rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
              have h2' : ∑ m ∈ Finset.univ.filter (fun m : Fin d => ¬ m.val < k),
                  (if m.val < k then (1 : ℂ) else if m.val = k then (-(k : ℝ) : ℂ) else 0) *
                  (if m.val < k then (1 : ℂ) else if m.val = k then (-(k : ℝ) : ℂ) else 0) = (k : ℂ) * (k : ℂ) := by
                rw [Finset.sum_eq_single (⟨k, hk_lt⟩ : Fin d)]
                · simp
                · intro m hm hne
                  have hnotlt : ¬ m.val < k := (Finset.mem_filter.mp hm).2
                  have hneq : m.val ≠ k := fun h => hne (Fin.ext h)
                  simp [hnotlt, hneq]
                · intro hmem
                  exact absurd (by simp : (⟨k, hk_lt⟩ : Fin d) ∈ Finset.univ.filter (fun m : Fin d => ¬ m.val < k)) hmem
              rw [h1', h2']; push_cast; ring
            rw [hsum, ← mul_assoc, ← Complex.ofReal_mul]
            have hden_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
            rw [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)))]
            have hne : ((k : ℝ) * ((k : ℝ) + 1) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hden_pos
            push_cast; field_simp [hne]
          · have hαβ : α ≠ β := fun h => hkl (by subst h; rfl)
            rw [ite_eq_right hαβ]
            have hzero : ∑ m : Fin d,
                (if m.val < k then (1 : ℂ) else if m.val = k then (-(k : ℝ) : ℂ) else 0) *
                (if m.val < l then (1 : ℂ) else if m.val = l then (-(l : ℝ) : ℂ) else 0) = 0 := by
              have haux : ∀ p q : ℕ, p < q → q < d →
                  ∑ m : Fin d,
                    (if m.val < p then (1 : ℂ) else if m.val = p then (-(p : ℝ) : ℂ) else 0) *
                    (if m.val < q then (1 : ℂ) else if m.val = q then (-(q : ℝ) : ℂ) else 0) = 0 := by
                intro p q hpq hqd
                have hcard : (Finset.univ.filter (fun m : Fin d => m.val < p)).card = p := by
                  have hbij : (Finset.univ.filter (fun m : Fin d => m.val < p)).card = (Finset.univ : Finset (Fin p)).card := by
                    refine Finset.card_bij (fun m hm => ⟨m.val, (Finset.mem_filter.mp hm).2⟩) ?_ ?_ ?_
                    · intro _ _; exact Finset.mem_univ _
                    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                    · intro j _
                      exact ⟨⟨j.val, lt_trans j.isLt (lt_trans hpq hqd)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
                  simpa using hbij
                have hcongr : ∀ m : Fin d,
                    (if m.val < p then (1 : ℂ) else if m.val = p then (-(p : ℝ) : ℂ) else 0) *
                    (if m.val < q then (1 : ℂ) else if m.val = q then (-(q : ℝ) : ℂ) else 0) =
                    (if m.val < p then (1 : ℂ) else if m.val = p then (-(p : ℝ) : ℂ) else 0) := by
                  intro m
                  by_cases hmp : m.val < p
                  · have hmq : m.val < q := lt_trans hmp hpq
                    simp [hmp, hmq]
                  · by_cases hmeq : m.val = p
                    · simp [hmeq, hpq]
                    · simp [hmp, hmeq]
                simp_rw [hcongr]
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin d => m.val < p)]
                have h1' : ∑ m ∈ Finset.univ.filter (fun m : Fin d => m.val < p),
                    (if m.val < p then (1 : ℂ) else if m.val = p then (-(p : ℝ) : ℂ) else 0) = (p : ℂ) := by
                  have hc : ∑ m ∈ Finset.univ.filter (fun m : Fin d => m.val < p),
                      (if m.val < p then (1 : ℂ) else if m.val = p then (-(p : ℝ) : ℂ) else 0) =
                      ∑ _m ∈ Finset.univ.filter (fun m : Fin d => m.val < p), (1 : ℂ) :=
                    Finset.sum_congr rfl fun m hm => by simp [(Finset.mem_filter.mp hm).2]
                  rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
                have h2' : ∑ m ∈ Finset.univ.filter (fun m : Fin d => ¬ m.val < p),
                    (if m.val < p then (1 : ℂ) else if m.val = p then (-(p : ℝ) : ℂ) else 0) = -(p : ℂ) := by
                  rw [Finset.sum_eq_single (⟨p, lt_trans hpq hqd⟩ : Fin d)]
                  · simp
                  · intro m hm hne
                    have hnotlt : ¬ m.val < p := (Finset.mem_filter.mp hm).2
                    have hneq : m.val ≠ p := fun h => hne (Fin.ext h)
                    simp [hnotlt, hneq]
                  · intro hmem
                    exact absurd (by simp : (⟨p, lt_trans hpq hqd⟩ : Fin d) ∈ Finset.univ.filter (fun m : Fin d => ¬ m.val < p)) hmem
                rw [h1', h2', add_neg_cancel]
              rcases lt_or_gt_of_ne hkl with hlt | hgt
              · exact haux k l hlt hl_lt
              · calc
                  ∑ m : Fin d,
                      (if m.val < k then (1 : ℂ) else if m.val = k then (-(k : ℝ) : ℂ) else 0) *
                      (if m.val < l then (1 : ℂ) else if m.val = l then (-(l : ℝ) : ℂ) else 0)
                    = ∑ m : Fin d,
                        (if m.val < l then (1 : ℂ) else if m.val = l then (-(l : ℝ) : ℂ) else 0) *
                        (if m.val < k then (1 : ℂ) else if m.val = k then (-(k : ℝ) : ℂ) else 0) :=
                      Finset.sum_congr rfl fun m _ => mul_comm _ _
                  _ = 0 := haux l k hgt hk_lt
            rw [hzero, mul_zero, mul_zero]

/-- Completeness of any traceless orthogonal Hermitian basis `{T_α}` normalized by `Tr(T_α T_β) = d δ_{αβ}`:
`∑_α T_α ⊗ T_α = d F_d - I_d ⊗ I_d` and `∑_α T_α² = (d² - 1) I_d`. -/
theorem traceless_ortho_basis_completeness {d : ℕ} (hd : 0 < d) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = d * d - 1)
    (T : ι → Mat d) (_hH : ∀ α, (T α).IsHermitian) (htr : ∀ α, (T α).trace = 0)
    (hgram : ∀ α β, (T α * T β).trace = if α = β then (d : ℂ) else 0) :
    (∀ X : Mat d, (d : ℂ) • X = X.trace • (1 : Mat d) + ∑ α : ι, (X * T α).trace • T α) ∧
    (∑ α : ι, kron (T α) (T α) = (d : ℂ) • swapOp d - kron (1 : Mat d) (1 : Mat d)) ∧
    (∑ α : ι, T α * T α = ((d * d - 1 : ℕ) : ℂ) • (1 : Mat d)) := by
  let B : Option ι → Mat d := fun o => match o with | none => 1 | some α => T α
  have hB_gram : ∀ o₁ o₂ : Option ι, (B o₁ * B o₂).trace = if o₁ = o₂ then (d : ℂ) else 0 := by
    intro o₁ o₂
    cases o₁ with
    | none =>
      cases o₂ with
      | none => simp [B, Matrix.trace_one]
      | some β => simp [B, htr β]
    | some α =>
      cases o₂ with
      | none => simp [B, htr α]
      | some β =>
        simp only [B, Option.some.injEq]
        exact hgram α β
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
  have hli : LinearIndependent ℂ B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc o
    have htr0 := congrArg (fun M : Mat d => (M * B o).trace) hc
    simp only [Matrix.zero_mul, Matrix.trace_zero, Matrix.sum_mul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, hB_gram] at htr0
    rw [Finset.sum_eq_single o] at htr0
    · simp only [↓reduceIte] at htr0
      exact (mul_eq_zero.mp htr0).resolve_right hd_ne
    · intro o' _ hne; simp [hne]
    · intro ho; exact absurd (Finset.mem_univ o) ho
  have hcard_opt : Fintype.card (Option ι) = d * d := by
    rw [Fintype.card_option, hcard]
    have hge : 1 ≤ d * d := Nat.mul_pos hd hd
    omega
  have hspan : Submodule.span ℂ (Set.range B) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, hcard_opt]; simp [Module.finrank_matrix])
  have hexpand : ∀ X : Mat d, (d : ℂ) • X = X.trace • (1 : Mat d) + ∑ α : ι, (X * T α).trace • T α := by
    intro X
    let hbasis := Module.Basis.mk hli (le_of_eq hspan.symm)
    have hrepr : ∃ c : Option ι → ℂ, X = ∑ o : Option ι, c o • B o :=
      ⟨fun o => hbasis.repr X o, by simpa [hbasis, Module.Basis.coe_mk] using (hbasis.sum_repr X).symm⟩
    rcases hrepr with ⟨c, rfl⟩
    have hcoeff : ∀ o : Option ι, ((∑ o' : Option ι, c o' • B o') * B o).trace = (d : ℂ) * c o := by
      intro o
      simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
        smul_eq_mul, hB_gram]
      rw [Finset.sum_eq_single o]
      · simp [mul_comm]
      · intro o' _ hne; simp [hne]
      · intro ho; exact absurd (Finset.mem_univ o) ho
    have htr_none : (∑ o' : Option ι, c o' • B o').trace = (d : ℂ) * c none := by
      simpa [B] using hcoeff none
    rw [htr_none]
    simp_rw [show ∀ α : ι, ((∑ o' : Option ι, c o' • B o') * T α).trace = (d : ℂ) * c (some α) from
      fun α => hcoeff (some α)]
    rw [Fintype.sum_option, smul_add, Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun α _ => by rw [smul_smul]
  have hswap : ∑ α : ι, kron (T α) (T α) = (d : ℂ) • swapOp d - kron (1 : Mat d) (1 : Mat d) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have hE := congrFun (congrFun (hexpand (Matrix.single j i (1 : ℂ))) a) b
    have htr_single : ∀ M : Mat d, (Matrix.single j i (1 : ℂ) * M).trace = M i j := by
      intro M
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi; simp [Ne.symm hxi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro y _ hyj; refine Finset.sum_eq_zero fun x _ => by simp [Ne.symm hyj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have htr1 : (Matrix.single j i (1 : ℂ)).trace = (1 : Mat d) i j := by
      simpa using htr_single 1
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply,
      smul_eq_mul, kron, kronRect, Matrix.kroneckerMap_apply, htr_single, htr1] at hE ⊢
    have hE' : (d : ℂ) * swapOp d (i, a) (j, b) =
        (1 : Mat d) i j * (1 : Mat d) a b + ∑ α : ι, T α i j * T α a b := by
      have hsw : Matrix.single j i (1 : ℂ) a b = swapOp d (i, a) (j, b) := by
        simp [Matrix.single, swapOp, and_comm, eq_comm]
      rwa [← hsw]
    have h1 := eq_sub_of_add_eq' hE'.symm
    exact h1
  have hsq : ∑ α : ι, T α * T α = ((d * d - 1 : ℕ) : ℂ) • (1 : Mat d) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have hstep : ∀ j : Fin d, ∑ α : ι, T α a j * T α j b =
        (d : ℂ) * swapOp d (a, j) (j, b) - (1 : Mat d) a j * (1 : Mat d) j b := fun j => by
      have hent := congrFun (congrFun hswap (a, j)) (j, b)
      simpa only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        kron, kronRect, Matrix.kroneckerMap_apply] using hent
    simp_rw [hstep, Finset.sum_sub_distrib]
    have h1 : ∑ j : Fin d, (d : ℂ) * swapOp d (a, j) (j, b) = (d : ℂ) * (d : ℂ) * (1 : Mat d) a b := by
      by_cases hab : a = b
      · subst hab
        have hall : ∀ j : Fin d, swapOp d (a, j) (j, a) = 1 := fun j => by simp [swapOp]
        simp [hall]
      · have hall : ∀ j : Fin d, swapOp d (a, j) (j, b) = 0 := fun j => by simp [swapOp, hab]
        simp [hall, hab]
    have h2 : ∑ j : Fin d, (1 : Mat d) a j * (1 : Mat d) j b = (1 : Mat d) a b := by
      rw [Finset.sum_eq_single a]
      · simp [Matrix.one_apply]
      · intro j _ hja; simp [Matrix.one_apply, Ne.symm hja]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [h1, h2]
    have hge : 1 ≤ d * d := Nat.mul_pos hd hd
    rw [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_one]
    ring
  exact ⟨hexpand, hswap, hsq⟩

/-- **Proposition 2.1(i) (Exact Werner sharpness in every dimension `d ≥ 2`)**:
Lemma 2 certifies separability of the exact Werner boundary `W_d = I_{d²} - (1/d) F_d`,
and `W_d^{T_B}` is PSD with zero expectation on the maximally entangled state `|Φ_d^+⟩`. -/
theorem prop_werner_sharpness (d : ℕ) (hd : 2 ≤ d) :
    let Wd : BiMat d d := 1 - ((d : ℂ)⁻¹) • swapOp d
    IsSeparable Wd ∧ (partialTransposeB Wd).PosSemidef ∧
      star (fun p : Fin d × Fin d => if p.1 = p.2 then (1 : ℂ) else 0) ⬝ᵥ
        (partialTransposeB Wd *ᵥ (fun p : Fin d × Fin d => if p.1 = p.2 then (1 : ℂ) else 0)) = 0 := by
  intro Wd
  have hd_pos : 0 < d := by omega
  let p0 : Fin d × Fin d := (⟨0, hd_pos⟩, ⟨0, hd_pos⟩)
  let ι := {p : Fin d × Fin d // p ≠ p0}
  have hcard : Fintype.card ι = d * d - 1 := by
    have h1 := Fintype.card_subtype_compl (fun p : Fin d × Fin d => p = p0)
    have h2 : Fintype.card {p : Fin d × Fin d // p = p0} = 1 :=
      Fintype.card_subtype_eq p0
    rw [h2, Fintype.card_prod, Fintype.card_fin] at h1
    exact h1
  let e : Fin (d * d - 1) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let T : Fin (d * d - 1) → Mat d := fun k => gellMannBasis d hd_pos (e k)
  have hT_H : ∀ k, (T k).IsHermitian := fun k => gellMannBasis_isHermitian d hd_pos (e k)
  have hcomp := traceless_ortho_basis_completeness hd_pos (Fintype.card_fin (d * d - 1)) T
    hT_H
    (fun k => gellMannBasis_trace_zero d hd_pos (e k))
    (fun a b => by
      have h := gellMannBasis_gram d hd_pos (e a) (e b)
      simpa [e.injective.eq_iff] using h)
  have hdd1_pos : (0 : ℝ) < ((d * d - 1 : ℕ) : ℝ) := by
    have : 1 < d * d := by nlinarith
    exact_mod_cast (show 0 < d * d - 1 by omega)
  let c : ℝ := (Real.sqrt ((d * d - 1 : ℕ) : ℝ))⁻¹
  let A : Fin (d * d - 1) → Mat d := fun k => (c : ℂ) • T k
  let B : Fin (d * d - 1) → Mat d := fun k => (-(c : ℂ)) • T k
  have hA_H : ∀ k, (A k).IsHermitian := fun k => by
    change ((c : ℂ) • T k)ᴴ = (c : ℂ) • T k
    rw [Matrix.conjTranspose_smul, (hT_H k).eq]; simp
  have hB_H : ∀ k, (B k).IsHermitian := fun k => by
    change ((-(c : ℂ)) • T k)ᴴ = (-(c : ℂ)) • T k
    rw [Matrix.conjTranspose_smul, (hT_H k).eq]; simp
  have hc_sq : (c : ℂ) * (c : ℂ) * ((d * d - 1 : ℕ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    have h1 : c * c * ((d * d - 1 : ℕ) : ℝ) = 1 := by
      dsimp only [c]
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hdd1_pos)]
      exact inv_mul_cancel₀ (ne_of_gt hdd1_pos)
    rw [h1, Complex.ofReal_one]
  have hA_sq : ∑ k : Fin (d * d - 1), A k * A k = 1 := by
    have h1 : ∑ k : Fin (d * d - 1), A k * A k = ((c : ℂ) * (c : ℂ)) • ∑ k, T k * T k := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => by
        dsimp only [A]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h1, hcomp.2.2, smul_smul, hc_sq, one_smul]
  have hB_sq : ∑ k : Fin (d * d - 1), B k * B k = 1 := by
    have h1 : ∑ k : Fin (d * d - 1), B k * B k = ((c : ℂ) * (c : ℂ)) • ∑ k, T k * T k := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => by
        dsimp only [B]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg]
    rw [h1, hcomp.2.2, smul_smul, hc_sq, one_smul]
  have hsep_scaled : IsSeparable (kron (1 : Mat d) (1 : Mat d) + ∑ k, kron (A k) (B k)) :=
    lemma2_identity_marginals A B hA_H hB_H
      (by rw [hA_sq]; exact loewnerLE_refl 1) (by rw [hB_sq]; exact loewnerLE_refl 1)
  have hscaled_eq : kron (1 : Mat d) (1 : Mat d) + ∑ k, kron (A k) (B k) =
      (((d * d : ℕ) : ℝ) / ((d * d - 1 : ℕ) : ℝ)) • Wd := by
    have hsum_AB : ∑ k, kron (A k) (B k) = (-((c : ℂ) * (c : ℂ))) • ∑ k, kron (T k) (T k) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => by
        dsimp only [A, B]; rw [kron_smul_left, kron_smul_right, smul_smul]; congr 1; ring
    have hcc : (c : ℂ) * (c : ℂ) = (((d * d - 1 : ℕ) : ℂ))⁻¹ := by
      exact eq_inv_of_mul_eq_one_left hc_sq
    rw [hsum_AB, hcc, hcomp.2.1, kron_one_one]
    ext p q
    simp only [Wd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_natCast]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdd1_ne : ((d * d - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hdd1_pos
    have hsub_cast : ((d * d - 1 : ℕ) : ℂ) = (d : ℂ) * (d : ℂ) - 1 := by
      rw [Nat.cast_sub (by nlinarith : 1 ≤ d * d), Nat.cast_mul, Nat.cast_one]
    have hmul_cast : ((d * d : ℕ) : ℂ) = (d : ℂ) * (d : ℂ) := by rw [Nat.cast_mul]
    rw [hsub_cast] at hdd1_ne ⊢
    rw [hmul_cast]
    apply mul_right_cancel₀ hdd1_ne
    have hinv1 : ((d : ℂ) * (d : ℂ) - 1)⁻¹ * ((d : ℂ) * (d : ℂ) - 1) = 1 := inv_mul_cancel₀ hdd1_ne
    have hinv2 : (d : ℂ) * (d : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hd_ne
    calc
      ((1 : BiMat d d) p q + -((d : ℂ) * (d : ℂ) - 1)⁻¹ * ((d : ℂ) * swapOp d p q - (1 : BiMat d d) p q)) *
          ((d : ℂ) * (d : ℂ) - 1)
        = (1 : BiMat d d) p q * ((d : ℂ) * (d : ℂ) - 1) -
            (((d : ℂ) * (d : ℂ) - 1)⁻¹ * ((d : ℂ) * (d : ℂ) - 1)) *
              ((d : ℂ) * swapOp d p q - (1 : BiMat d d) p q) := by ring
      _ = (1 : BiMat d d) p q * ((d : ℂ) * (d : ℂ)) - (d : ℂ) * swapOp d p q := by rw [hinv1]; ring
      _ = (1 : BiMat d d) p q * ((d : ℂ) * (d : ℂ)) -
            (d : ℂ) * ((d : ℂ) * (d : ℂ)⁻¹) * swapOp d p q := by rw [hinv2]; ring
      _ = ((d : ℂ) * (d : ℂ)) * (((d : ℂ) * (d : ℂ) - 1)⁻¹ * ((d : ℂ) * (d : ℂ) - 1)) *
            ((1 : BiMat d d) p q - (d : ℂ)⁻¹ * swapOp d p q) := by rw [hinv1]; ring
      _ = ((d : ℂ) * (d : ℂ) / ((d : ℂ) * (d : ℂ) - 1) * ((1 : BiMat d d) p q - (d : ℂ)⁻¹ * swapOp d p q)) *
            ((d : ℂ) * (d : ℂ) - 1) := by rw [div_eq_mul_inv]; ring
  have hWd_sep : IsSeparable Wd := by
    have hfac_pos : (0 : ℝ) < ((d * d - 1 : ℕ) : ℝ) / ((d * d : ℕ) : ℝ) :=
      div_pos hdd1_pos (by positivity)
    have hWd_eq : Wd = (((d * d - 1 : ℕ) : ℝ) / ((d * d : ℕ) : ℝ)) •
        (kron (1 : Mat d) (1 : Mat d) + ∑ k, kron (A k) (B k)) := by
      rw [hscaled_eq, smul_smul]
      have hne1 : ((d * d : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((d * d - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hdd1_pos
      have : (((d * d - 1 : ℕ) : ℝ) / ((d * d : ℕ) : ℝ)) *
          (((d * d : ℕ) : ℝ) / ((d * d - 1 : ℕ) : ℝ)) = 1 := by field_simp [hne1, hne2]
      rw [this, one_smul]
    rw [hWd_eq]
    exact isSeparable_smul (le_of_lt hfac_pos) hsep_scaled
  -- Partial transpose `Wd^{T_B} = I_{d²} - (1/d) |Ω_d⟩⟨Ω_d|` is PSD and annihilates `|Ω_d⟩`.
  refine ⟨hWd_sep, isSeparable_posSemidef (isSeparable_partialTransposeB hWd_sep), ?_⟩
  let Ω : Fin d × Fin d → ℂ := fun p => if p.1 = p.2 then 1 else 0
  have hPT : partialTransposeB Wd *ᵥ Ω = 0 := by
    ext ⟨i, a⟩
    simp only [Wd, partialTransposeB, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, swapOp, Fintype.sum_prod_type, Ω, Pi.zero_apply]
    have h1 : ∀ j : Fin d,
        ∑ b : Fin d, ((if (i, b) = (j, a) then (1 : ℂ) else 0) -
          (d : ℂ)⁻¹ * (if i = a ∧ b = j then (1 : ℂ) else 0)) * (if j = b then 1 else 0) =
        (if i = j ∧ j = a then (1 : ℂ) else 0) - (d : ℂ)⁻¹ * (if i = a then (1 : ℂ) else 0) := by
      intro j
      rw [Finset.sum_eq_single j]
      · simp [Prod.mk.injEq, eq_comm]
      · intro b _ hbj; simp [Ne.symm hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [h1, Finset.sum_sub_distrib]
    have hsum1 : ∑ j : Fin d, (if i = j ∧ j = a then (1 : ℂ) else 0) = if i = a then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsum2 : ∑ _j : Fin d, (d : ℂ)⁻¹ * (if i = a then (1 : ℂ) else 0) =
        if i = a then 1 else 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
    rw [hsum1, hsum2, sub_self]
  rw [hPT, dotProduct_zero]

/-- **Proposition 2.1(ii) (Clifford-ball separation from Gurvits-Barnum)**:
`ρ_cliff = (1/16) (I_{16} + (1/5) ∑_{k=1}^5 γ_k ⊗ γ_k)` is certified separable by Lemma 2,
attains purity `Tr(ρ_cliff²) = 3/40 > 1/15` (Gurvits-Barnum limit), and exceeds the
Gurvits-Barnum squared Frobenius radius by a factor of exactly `3` (`16/5 = 3 * 16/15`). -/
theorem prop_clifford_ball_separation :
    let ρ_cliff : BiMat 4 4 := (1 / 16 : ℂ) • (1 + (1 / 5 : ℂ) • ∑ k : Fin 5, kron (gamma k) (gamma k))
    IsSeparable ρ_cliff ∧
      (ρ_cliff * ρ_cliff).trace = (3 / 40 : ℂ) ∧
      (((16 : ℂ) • ρ_cliff - 1)ᴴ * ((16 : ℂ) • ρ_cliff - 1)).trace = (16 / 5 : ℂ) ∧
      ((3 / 40 : ℝ) > 1 / 15 ∧ (16 / 5 : ℝ) = 3 * (16 / 15 : ℝ)) := by
  intro ρ_cliff
  let A : Fin 5 → Mat 4 := fun k => ((Real.sqrt 5)⁻¹ : ℂ) • gamma k
  have hA_H : ∀ k, (A k).IsHermitian := fun k => by
    change (((Real.sqrt 5)⁻¹ : ℂ) • gamma k)ᴴ = ((Real.sqrt 5)⁻¹ : ℂ) • gamma k
    rw [Matrix.conjTranspose_smul, (gamma_isHermitian k).eq]; simp
  have hsq5 : ((Real.sqrt 5)⁻¹ : ℂ) * ((Real.sqrt 5)⁻¹ : ℂ) = (1 / 5 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hA_sq : ∑ k : Fin 5, A k * A k = 1 := by
    have h1 : ∀ k : Fin 5, A k * A k = (1 / 5 : ℂ) • (1 : Mat 4) := fun k => by
      simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq5, gamma_sq]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ext i j
    simp only [Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul]
    ring
  have hsep16 : IsSeparable ((16 : ℂ) • ρ_cliff) := by
    have heq : (16 : ℂ) • ρ_cliff = kron (1 : Mat 4) (1 : Mat 4) + ∑ k : Fin 5, kron (A k) (A k) := by
      simp only [ρ_cliff, smul_smul, kron_one_one]
      have h16 : (16 : ℂ) * (1 / 16 : ℂ) = 1 := by norm_num
      rw [h16, one_smul]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => by
        dsimp only [A]; rw [kron_smul_left, kron_smul_right, smul_smul, hsq5]
    rw [heq]
    exact lemma2_identity_marginals A A hA_H hA_H
      (by rw [hA_sq]; exact loewnerLE_refl 1) (by rw [hA_sq]; exact loewnerLE_refl 1)
  have hsep : IsSeparable ρ_cliff := by
    have heq : ρ_cliff = (1 / 16 : ℝ) • ((16 : ℂ) • ρ_cliff) := by
      ext p q; simp [Complex.real_smul]
    rw [heq]
    exact isSeparable_smul (by norm_num) hsep16
  -- Exact trace calculations.
  let S : BiMat 4 4 := ∑ k : Fin 5, kron (gamma k) (gamma k)
  have hS_tr : S.trace = 0 := by
    simp only [S, Matrix.trace_sum, kron_trace, gamma_trace_zero, mul_zero, Finset.sum_const_zero]
  have hS_sq_tr : (S * S).trace = 80 := by
    simp only [S, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, kron_mul, kron_trace,
      gamma_mul_trace]
    norm_num [Fin.sum_univ_five]
  have h16_sub : (16 : ℂ) • ρ_cliff - 1 = (1 / 5 : ℂ) • S := by
    simp only [ρ_cliff, smul_smul]
    have h16 : (16 : ℂ) * (1 / 16 : ℂ) = 1 := by norm_num
    rw [h16, one_smul]; abel
  have hS_H : Sᴴ = S := by
    change (∑ k : Fin 5, kron (gamma k) (gamma k))ᴴ = _
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => (kron_isHermitian (gamma_isHermitian k) (gamma_isHermitian k)).eq
  have hfrob : (((16 : ℂ) • ρ_cliff - 1)ᴴ * ((16 : ℂ) • ρ_cliff - 1)).trace = (16 / 5 : ℂ) := by
    rw [h16_sub, Matrix.conjTranspose_smul, hS_H, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, hS_sq_tr]
    norm_num
  have hpurity : (ρ_cliff * ρ_cliff).trace = (3 / 40 : ℂ) := by
    have h1 : ρ_cliff * ρ_cliff = (1 / 256 : ℂ) • (1 + (2 / 5 : ℂ) • S + (1 / 25 : ℂ) • (S * S)) := by
      simp only [ρ_cliff, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
      ext p q; simp [S]; ring
    rw [h1, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_one,
      Matrix.trace_smul, Matrix.trace_smul, hS_tr, hS_sq_tr]
    simp [Fintype.card_prod]
    norm_num
  exact ⟨hsep, hpurity, hfrob, by norm_num, by norm_num⟩

end ChristandlPPT2
