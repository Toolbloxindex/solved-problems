module

public import HerrRehn.Basic
public import HerrRehn.Theorem2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

namespace HerrRehn

open scoped BigOperators Matrix

section RealOrthogonalProjector

variable {n : ℕ}

/-- Column matrix whose columns are a chosen `ℝ`-basis of a real subspace `V ⊆ ℝ^n`. -/
noncomputable def realBasisColMat (V : Submodule ℝ (Fin n → ℝ)) :
    Matrix (Fin n) (Fin (Module.finrank ℝ V)) ℝ :=
  Matrix.of fun i j => (Module.finBasis ℝ V j : Fin n → ℝ) i

/-- Gram matrix `Dᵀ D` of the chosen `ℝ`-basis of `V`. -/
noncomputable def realGramMat (V : Submodule ℝ (Fin n → ℝ)) :
    Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
  (realBasisColMat V)ᵀ * realBasisColMat V

theorem realBasisColMat_mulVec_eq_sum (V : Submodule ℝ (Fin n → ℝ))
    (x : Fin (Module.finrank ℝ V) → ℝ) :
    (realBasisColMat V).mulVec x = ∑ j, x j • (Module.finBasis ℝ V j : Fin n → ℝ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, realBasisColMat, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem realBasisColMat_mulVec_mem (V : Submodule ℝ (Fin n → ℝ))
    (x : Fin (Module.finrank ℝ V) → ℝ) :
    (realBasisColMat V).mulVec x ∈ V := by
  rw [realBasisColMat_mulVec_eq_sum]
  exact V.sum_mem fun j _ => V.smul_mem (x j) (Module.finBasis ℝ V j).2

theorem realGramMat_transpose (V : Submodule ℝ (Fin n → ℝ)) :
    (realGramMat V)ᵀ = realGramMat V := by
  simp [realGramMat, Matrix.transpose_mul]

theorem dot_mulVec_transpose_rect {m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (u : Fin m → ℝ)
    (v : Fin n → ℝ) :
    dot (M.mulVec u) v = ∑ j : Fin m, u j * (Mᵀ.mulVec v j) := by
  simp only [dot, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  trans ∑ i : Fin n, ∑ j : Fin m, M i j * u j * v i
  · exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring

theorem realGramMat_mulVec_injective (V : Submodule ℝ (Fin n → ℝ)) :
    Function.Injective (realGramMat V).mulVec := by
  intro x y hxy
  have hzero : (realGramMat V).mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hns : normSq ((realBasisColMat V).mulVec (x - y)) = 0 := by
    unfold normSq
    rw [dot_mulVec_transpose_rect]
    have hmul : (realBasisColMat V)ᵀ.mulVec ((realBasisColMat V).mulVec (x - y)) = 0 := by
      simpa [realGramMat, Matrix.mulVec_mulVec] using hzero
    simp [hmul]
  have hDx : (realBasisColMat V).mulVec (x - y) = 0 := (normSq_eq_zero_iff _).mp hns
  rw [realBasisColMat_mulVec_eq_sum] at hDx
  have hsum_sub : (∑ j, (x - y) j • Module.finBasis ℝ V j : V) = 0 := by
    apply Subtype.ext
    simpa [AddSubmonoidClass.coe_finsetSum] using hDx
  have hli := (Module.finBasis ℝ V).linearIndependent
  have hxy0 : x - y = 0 := by
    ext j
    exact Fintype.linearIndependent_iff.mp hli (x - y) hsum_sub j
  exact sub_eq_zero.mp hxy0

theorem isUnit_realGramMat_det (V : Submodule ℝ (Fin n → ℝ)) :
    IsUnit (realGramMat V).det := by
  have hdet0 : (realGramMat V).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv0 (realGramMat_mulVec_injective V (by simpa using hMv))
  exact isUnit_iff_ne_zero.mpr hdet0

/-- Real orthogonal projector matrix `D (Dᵀ D)⁻¹ Dᵀ` onto an arbitrary real subspace `V ⊆ ℝ^n`. -/
noncomputable def realSubspaceProjMat (V : Submodule ℝ (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  realBasisColMat V * (realGramMat V)⁻¹ * (realBasisColMat V)ᵀ

theorem realSubspaceProjMat_transpose (V : Submodule ℝ (Fin n → ℝ)) :
    (realSubspaceProjMat V)ᵀ = realSubspaceProjMat V := by
  have hinvT : ((realGramMat V)⁻¹)ᵀ = (realGramMat V)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, realGramMat_transpose]
  calc
    (realSubspaceProjMat V)ᵀ
        = ((realBasisColMat V)ᵀ)ᵀ * (realBasisColMat V * (realGramMat V)⁻¹)ᵀ := by
          simp [realSubspaceProjMat, Matrix.transpose_mul]
    _ = realBasisColMat V * (((realGramMat V)⁻¹)ᵀ * (realBasisColMat V)ᵀ) := by
          rw [Matrix.transpose_transpose, Matrix.transpose_mul]
    _ = realSubspaceProjMat V := by
          rw [hinvT, ← Matrix.mul_assoc, realSubspaceProjMat]

theorem realSubspaceProjMat_mul_self (V : Submodule ℝ (Fin n → ℝ)) :
    realSubspaceProjMat V * realSubspaceProjMat V = realSubspaceProjMat V := by
  have hu : IsUnit (realGramMat V).det := isUnit_realGramMat_det V
  let I : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ := 1
  calc
    realSubspaceProjMat V * realSubspaceProjMat V
        = realBasisColMat V * (realGramMat V)⁻¹ *
            (((realBasisColMat V)ᵀ * realBasisColMat V) * (realGramMat V)⁻¹) *
            (realBasisColMat V)ᵀ := by
          simp only [realSubspaceProjMat, Matrix.mul_assoc]
    _ = realBasisColMat V * (realGramMat V)⁻¹ * (realGramMat V * (realGramMat V)⁻¹) *
            (realBasisColMat V)ᵀ := rfl
    _ = realBasisColMat V * (realGramMat V)⁻¹ * I * (realBasisColMat V)ᵀ := by
          rw [Matrix.mul_nonsing_inv _ hu]
    _ = realSubspaceProjMat V := by simp [I, realSubspaceProjMat]

theorem realSubspaceProjMat_mulVec_mem (V : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    (realSubspaceProjMat V).mulVec x ∈ V := by
  have : (realSubspaceProjMat V).mulVec x =
      (realBasisColMat V).mulVec (((realGramMat V)⁻¹ * (realBasisColMat V)ᵀ).mulVec x) := by
    simp [realSubspaceProjMat, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [this]
  exact realBasisColMat_mulVec_mem V _

theorem realSubspaceProjMat_mulVec_eq_self (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ}
    (hv : v ∈ V) : (realSubspaceProjMat V).mulVec v = v := by
  let b := Module.finBasis ℝ V
  let c : Fin (Module.finrank ℝ V) → ℝ := fun j => b.repr ⟨v, hv⟩ j
  have hv_eq : v = (realBasisColMat V).mulVec c := by
    rw [realBasisColMat_mulVec_eq_sum]
    have h1 : ((∑ j, c j • b j : V) : Fin n → ℝ) = v := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at h1
    simpa [c] using h1.symm
  rw [hv_eq]
  have hu : IsUnit (realGramMat V).det := isUnit_realGramMat_det V
  let I : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ := 1
  calc
    (realSubspaceProjMat V).mulVec ((realBasisColMat V).mulVec c)
        = (realBasisColMat V * ((realGramMat V)⁻¹ * ((realBasisColMat V)ᵀ * realBasisColMat V))).mulVec c := by
          simp [realSubspaceProjMat, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = (realBasisColMat V * ((realGramMat V)⁻¹ * realGramMat V)).mulVec c := rfl
    _ = (realBasisColMat V * I).mulVec c := by rw [Matrix.nonsing_inv_mul _ hu]
    _ = (realBasisColMat V).mulVec c := by simp [I]

theorem realSubspaceProjMat_mulVec_eq_zero_iff (V : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    (realSubspaceProjMat V).mulVec x = 0 ↔ ∀ v ∈ V, dot x v = 0 := by
  constructor
  · intro hx v hv
    have hPv : (realSubspaceProjMat V).mulVec v = v := realSubspaceProjMat_mulVec_eq_self V hv
    rw [← hPv, ← dot_mulVec_symm (realSubspaceProjMat_transpose V), hx]
    simp [dot]
  · intro horth
    have hns : normSq ((realSubspaceProjMat V).mulVec x) = 0 := by
      unfold normSq
      rw [dot_mulVec_symm (realSubspaceProjMat_transpose V), Matrix.mulVec_mulVec,
        realSubspaceProjMat_mul_self]
      exact horth _ (realSubspaceProjMat_mulVec_mem V x)
    exact (normSq_eq_zero_iff _).mp hns

theorem realSubspaceProjMat_comm_permAct {G : Subgroup (Equiv.Perm (Fin n))}
    (V : Submodule ℝ (Fin n → ℝ)) (hinv : IsInvariantSubspace G V)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ G) (x : Fin n → ℝ) :
    (realSubspaceProjMat V).mulVec (permAct g x) = permAct g ((realSubspaceProjMat V).mulVec x) := by
  set P := realSubspaceProjMat V
  have hx : x = P.mulVec x + (x - P.mulVec x) := by abel
  have h1 : permAct g (P.mulVec x) ∈ V := hinv g hg _ (realSubspaceProjMat_mulVec_mem V x)
  have h2 : P.mulVec (permAct g (x - P.mulVec x)) = 0 := by
    rw [realSubspaceProjMat_mulVec_eq_zero_iff]
    intro v hv
    rw [dot_permAct_left]
    have hv' : permAct g⁻¹ v ∈ V := hinv g⁻¹ (G.inv_mem hg) v hv
    have hPv' : P.mulVec (permAct g⁻¹ v) = permAct g⁻¹ v :=
      realSubspaceProjMat_mulVec_eq_self V hv'
    rw [dot_sub_left, ← hPv', ← dot_mulVec_symm (realSubspaceProjMat_transpose V) (P.mulVec x),
      Matrix.mulVec_mulVec, realSubspaceProjMat_mul_self,
      dot_mulVec_symm (realSubspaceProjMat_transpose V), hPv', sub_self]
  calc
    P.mulVec (permAct g x)
        = P.mulVec (permAct g (P.mulVec x) + permAct g (x - P.mulVec x)) := by
          rw [← permAct_add, ← hx]
    _ = P.mulVec (permAct g (P.mulVec x)) + P.mulVec (permAct g (x - P.mulVec x)) :=
          Matrix.mulVec_add _ _ _
    _ = permAct g (P.mulVec x) + 0 := by
          rw [realSubspaceProjMat_mulVec_eq_self V h1, h2]
    _ = permAct g (P.mulVec x) := add_zero _

end RealOrthogonalProjector

section FiniteDirection

variable {n : ℕ}

/-- Every 2-homogeneous transitive permutation group has `ℝ`-irreducible sum-zero space `1^⊥`. -/
theorem isIrreducibleOnSumZero_of_isTwoHomogeneous (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) (h2h : IsTwoHomogeneous G) :
    IsIrreducibleOnSumZero G := by
  intro V hV_le hV_inv
  set P := realSubspaceProjMat V
  have hP_entry : ∀ i j : Fin n, P i j = dot (stdBasisReal i) (P.mulVec (stdBasisReal j)) := by
    intro i j
    simp only [dot, stdBasisReal, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, one_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_inv : ∀ g ∈ G, ∀ i j : Fin n, P (g i) (g j) = P i j := by
    intro g hg i j
    rw [hP_entry (g i) (g j), hP_entry i j, ← permAct_stdBasisReal g i,
      ← permAct_stdBasisReal g j, realSubspaceProjMat_comm_permAct V hV_inv hg, dot_permAct]
  have hP_symm : ∀ i j : Fin n, P i j = P j i := fun i j => by
    have := congrFun (congrFun (realSubspaceProjMat_transpose V) j) i
    simpa [Matrix.transpose_apply] using this
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  let α : ℝ := P i₀ i₀
  let β : ℝ := P i₀ i₁
  have hdiag : ∀ i : Fin n, P i i = α := by
    intro i
    rcases htrans i₀ i with ⟨g, hg, hgi⟩
    rw [← hgi, hP_inv g hg i₀ i₀]
  have hoff : ∀ i j : Fin n, i ≠ j → P i j = β := by
    intro i j hij
    rcases h2h i₀ i₁ i j hi01 hij with ⟨g, hg, hpair⟩
    have hi_mem : g i₀ ∈ ({i, j} : Finset (Fin n)) := by
      rw [← hpair]; simp
    have hj_mem : g i₁ ∈ ({i, j} : Finset (Fin n)) := by
      rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hj_mem
    have hgne : g i₀ ≠ g i₁ := fun h => hi01 (g.injective h)
    rcases hi_mem with h1 | h1 <;> rcases hj_mem with h2 | h2
    · exact absurd (h1.trans h2.symm) hgne
    · rw [← h1, ← h2, hP_inv g hg i₀ i₁]
    · rw [← h2, ← h1, hP_symm, hP_inv g hg i₀ i₁]
    · exact absurd (h1.trans h2.symm) hgne
  have hP_scalar : ∀ x ∈ sumZeroSubspace n, P.mulVec x = (α - β) • x := by
    intro x hx
    have hsumx : ∑ j : Fin n, x j = 0 := hx
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hsplit : ∑ j : Fin n, P i j * x j =
        (α - β) * x i + β * ∑ j : Fin n, x j := by
      rw [Finset.mul_sum]
      calc
        ∑ j : Fin n, P i j * x j
            = ∑ j : Fin n, ((if j = i then (α - β) * x i else 0) + β * x j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hji : j = i
              · subst hji; rw [ite_eq_left rfl, hdiag j]; ring
              · rw [ite_eq_right hji, hoff i j (Ne.symm hji)]; ring
        _ = (∑ j : Fin n, if j = i then (α - β) * x i else 0) + ∑ j : Fin n, β * x j :=
              Finset.sum_add_distrib
        _ = (α - β) * x i + ∑ j : Fin n, β * x j := by simp
    rw [hsplit, hsumx, mul_zero, add_zero]
  -- Apply P^2 = P to v₀ = e_{i₀} - e_{i₁} ∈ 1^⊥.
  let v₀ : Fin n → ℝ := stdBasisReal i₀ - stdBasisReal i₁
  have hv₀_sz : v₀ ∈ sumZeroSubspace n := by
    change ∑ i : Fin n, (stdBasisReal i₀ i - stdBasisReal i₁ i) = 0
    rw [Finset.sum_sub_distrib]
    simp [stdBasisReal]
  have hv₀_i0 : v₀ i₀ = 1 := by simp [v₀, stdBasisReal, hi01]
  have hPv0 : P.mulVec v₀ = (α - β) • v₀ := hP_scalar v₀ hv₀_sz
  have hPPv0 : P.mulVec (P.mulVec v₀) = P.mulVec v₀ := by
    rw [Matrix.mulVec_mulVec, realSubspaceProjMat_mul_self]
  rw [hPv0, Matrix.mulVec_smul, hPv0, smul_smul] at hPPv0
  have hidem : (α - β) * (α - β) = α - β := by
    have := congrFun hPPv0 i₀
    simp only [Pi.smul_apply, smul_eq_mul, hv₀_i0, mul_one] at this
    exact this
  have hcases : α - β = 0 ∨ α - β = 1 := by
    have hfac : (α - β) * ((α - β) - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hcases with h0 | h1
  · left
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hPv := realSubspaceProjMat_mulVec_eq_self V hv
    rw [hP_scalar v (hV_le hv), h0, zero_smul] at hPv
    exact hPv.symm
  · right
    apply le_antisymm hV_le
    intro x hx
    have hPx := hP_scalar x hx
    rw [h1, one_smul] at hPx
    rw [← hPx]
    exact realSubspaceProjMat_mulVec_mem V x

/-- Cauchy-Schwarz inequality for `dot` and `normSq`. -/
theorem dot_sq_le_normSq_mul (u v : Fin n → ℝ) :
    (dot u v) ^ 2 ≤ normSq u * normSq v := by
  by_cases hu : normSq u = 0
  · have hu0 : u = 0 := (normSq_eq_zero_iff u).mp hu
    subst hu0
    simp [dot, normSq]
  · have hu_pos : 0 < normSq u := lt_of_le_of_ne (normSq_nonneg u) (Ne.symm hu)
    let t : ℝ := dot u v / normSq u
    have h0 : 0 ≤ normSq (v - t • u) := normSq_nonneg _
    rw [normSq_sub, dot_smul_right, normSq_smul, dot_comm v u] at h0
    have hmul : 0 ≤ normSq u * (normSq v - 2 * (t * dot u v) + t ^ 2 * normSq u) :=
      mul_nonneg (le_of_lt hu_pos) h0
    have hsimp : normSq u * (normSq v - 2 * (t * dot u v) + t ^ 2 * normSq u) =
        normSq u * normSq v - (dot u v) ^ 2 := by
      dsimp only [t]
      field_simp [hu]
      ring
    linarith

/-- **Herr-Rehn-Schürmann Theorem 9 (unconditional compactness + Hahn-Banach proof)**:
If `G ≤ S_n` (`n ≥ 2`) is transitive and `1^⊥` is `ℝ`-irreducible under `G`, then `G` has only
finitely many core points in `ℤ^n` modulo `ℤ · 1`. -/
theorem finiteCorePointsModOnes_of_isIrreducibleOnSumZero (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G)
    (hirred : IsIrreducibleOnSumZero G) :
    FiniteCorePointsModOnes G := by
  classical
  have hpos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
  have hnR_ne : (n : ℝ) ≠ 0 := ne_of_gt hnR_pos
  -- Step 1: Compactness and nonemptiness of the unit sphere S ⊂ 1^⊥.
  let S : Set (Fin n → ℝ) := {x | x ∈ sumZeroSubspace n ∧ normSq x = 1}
  have hcont_sum : Continuous (fun x : Fin n → ℝ => ∑ i : Fin n, x i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  have hcont_ns : Continuous (fun x : Fin n → ℝ => normSq x) := by
    unfold normSq dot
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
  have hS_closed : IsClosed S :=
    (isClosed_eq hcont_sum continuous_const).inter (isClosed_eq hcont_ns continuous_const)
  have hS_sub_ball : S ⊆ Metric.closedBall (0 : Fin n → ℝ) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hsq : x i * x i ≤ normSq x := by
      unfold normSq dot
      exact Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    rw [hx.2] at hsq
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (x i)]
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset hS_closed hS_sub_ball
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  have hS_nonempty : S.Nonempty := by
    let v : Fin n → ℝ := (1 / Real.sqrt 2) • (stdBasisReal i₀ - stdBasisReal i₁)
    refine ⟨v, ?_, ?_⟩
    · change ∑ i : Fin n, (1 / Real.sqrt 2) * (stdBasisReal i₀ i - stdBasisReal i₁ i) = 0
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp [stdBasisReal]
    · rw [show v = (1 / Real.sqrt 2) • (stdBasisReal i₀ - stdBasisReal i₁) from rfl,
        normSq_smul, normSq_sub]
      have hns0 : normSq (stdBasisReal i₀) = 1 := by
        unfold normSq dot stdBasisReal
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hns1 : normSq (stdBasisReal i₁) = 1 := by
        unfold normSq dot stdBasisReal
        rw [Finset.sum_eq_single i₁]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hdot01 : dot (stdBasisReal i₀) (stdBasisReal i₁) = 0 := by
        unfold dot stdBasisReal
        rw [Finset.sum_eq_single i₀]
        · simp [Pi.single_eq_of_ne hi01]
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hns0, hns1, hdot01, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
  -- Step 2: Uniform strictly positive support radius r₀ = min_{(v, u) ∈ S × S} max_{g ∈ G} ⟨u, g v⟩.
  have hGuniv : (Finset.univ : Finset G).Nonempty := ⟨⟨1, G.one_mem⟩, Finset.mem_univ _⟩
  let φ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p =>
    Finset.univ.sup' hGuniv (fun g : G => dot p.2 (permAct g.1 p.1))
  have hφ_cont : Continuous φ := by
    have hterm : ∀ g : G, Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        dot p.2 (permAct g.1 p.1)) := by
      intro g
      unfold dot permAct
      exact continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_snd).mul
          ((continuous_apply (g.1⁻¹ i)).comp continuous_fst)
    have hsup_cont : ∀ (s : Finset G) (hs : s.Nonempty),
        Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          s.sup' hs (fun g : G => dot p.2 (permAct g.1 p.1))) := by
      intro s
      induction s using Finset.induction with
      | empty => intro hs; exact absurd hs (by simp)
      | @insert a t ha ih =>
        intro _
        by_cases ht : t.Nonempty
        · have heq : (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
              (insert a t).sup' (Finset.insert_nonempty a t)
                (fun g : G => dot p.2 (permAct g.1 p.1))) =
              fun p => max (dot p.2 (permAct a.1 p.1))
                (t.sup' ht (fun g : G => dot p.2 (permAct g.1 p.1))) := by
            ext p; exact Finset.sup'_insert ht _
          rw [heq]
          exact (hterm a).max (ih ht)
        · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
          subst hte
          simpa using hterm a
    exact hsup_cont Finset.univ hGuniv
  have hsum_orbit_zero : ∀ v ∈ sumZeroSubspace n, ∑ g : G, permAct g.1 v = 0 := by
    intro v hv
    apply eq_zero_of_fixed_of_mem_sumZero htrans
    · change ∑ i : Fin n, (∑ g : G, permAct g.1 v) i = 0
      simp only [Finset.sum_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun g _ => by rw [sum_permAct]; exact hv
    · intro h hh
      rw [permAct_sum]
      let e : G ≃ G := Equiv.mulLeft ⟨h, hh⟩
      calc
        ∑ g : G, permAct h (permAct g.1 v)
            = ∑ g : G, permAct (e g).1 v := Finset.sum_congr rfl fun g _ => (permAct_mul h g.1 v).symm
        _ = ∑ g : G, permAct g.1 v := Equiv.sum_comp e (fun g : G => permAct g.1 v)
  have hφ_pos : ∀ p ∈ S ×ˢ S, 0 < φ p := by
    rintro ⟨v, u⟩ ⟨hvS, huS⟩
    by_contra hle
    push Not at hle
    have hall_le : ∀ g : G, dot u (permAct g.1 v) ≤ 0 := fun g =>
      le_trans (Finset.le_sup' (fun k : G => dot u (permAct k.1 v)) (Finset.mem_univ g)) hle
    have hsum0 : ∑ g : G, dot u (permAct g.1 v) = 0 := by
      rw [← dot_sum_right, hsum_orbit_zero v hvS.1]
      simp [dot]
    have hall0 : ∀ g : G, dot u (permAct g.1 v) = 0 := by
      intro g
      have hneg_sum : ∑ k : G, (-dot u (permAct k.1 v)) = 0 := by
        rw [Finset.sum_neg_distrib, hsum0, neg_zero]
      have hneg_nonneg : ∀ k ∈ (Finset.univ : Finset G), 0 ≤ -dot u (permAct k.1 v) :=
        fun k _ => neg_nonneg.mpr (hall_le k)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hneg_nonneg).mp hneg_sum g (Finset.mem_univ g)
      linarith
    -- U = span(G · v) is a nonzero proper G-invariant subspace of 1^⊥, contradicting irreducibility!
    let U : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (orbitVec G v)
    have hU_le : U ≤ sumZeroSubspace n := by
      rw [Submodule.span_le]
      rintro _ ⟨g, _, rfl⟩
      change ∑ i : Fin n, permAct g v i = 0
      rw [sum_permAct]; exact hvS.1
    have hU_inv : IsInvariantSubspace G U := by
      intro g hg x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨k, hk, rfl⟩
        rw [← permAct_mul]
        exact Submodule.subset_span ⟨g * k, G.mul_mem hg hk, rfl⟩
      · rw [permAct_zero]; exact U.zero_mem
      · intro a b _ _ ha hb; rw [permAct_add]; exact U.add_mem ha hb
      · intro r a _ ha; rw [permAct_smul]; exact U.smul_mem r ha
    have hU_ne_bot : U ≠ ⊥ := by
      intro hbot
      have hvU : v ∈ U := Submodule.subset_span ⟨1, G.one_mem, permAct_one v⟩
      rw [hbot, Submodule.mem_bot] at hvU
      have : normSq v = 0 := (normSq_eq_zero_iff v).mpr hvU
      linarith [hvS.2]
    have hU_orth_u : ∀ x ∈ U, dot u x = 0 := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨g, hg, rfl⟩
        exact hall0 ⟨g, hg⟩
      · simp [dot]
      · intro a b _ _ ha hb; rw [dot_add_right, ha, hb, add_zero]
      · intro r a _ ha; rw [dot_smul_right, ha, mul_zero]
    have hU_ne_top : U ≠ sumZeroSubspace n := by
      intro htop
      have huU : u ∈ U := htop ▸ huS.1
      have h0 : dot u u = 0 := hU_orth_u u huU
      have : normSq u = 0 := h0
      linarith [huS.2]
    rcases hirred U hU_le hU_inv with hbot | htop
    · exact hU_ne_bot hbot
    · exact hU_ne_top htop
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    (hS_compact.prod hS_compact).exists_isMinOn (hS_nonempty.prod hS_nonempty) hφ_cont.continuousOn
  set r₀ : ℝ := φ p₀
  have hr₀_pos : 0 < r₀ := hφ_pos p₀ hp₀_mem
  -- Step 3: For every v ∈ S, the ball {w ∈ 1^⊥ | normSq w ≤ r₀^2} lies in conv(G · v).
  have hball_in_hull : ∀ v ∈ S, ∀ w ∈ sumZeroSubspace n, normSq w ≤ r₀ ^ 2 →
      w ∈ convexHull ℝ (orbitVec G v) := by
    intro v hvS w hw_sz hw_le
    by_contra hw_not
    have horb_fin : (orbitVec G v).Finite := by
      have : orbitVec G v = Set.range (fun g : G => permAct g.1 v) := by ext x; simp [orbitVec]
      rw [this]
      exact Set.finite_range _
    have hK_closed : IsClosed (convexHull ℝ (orbitVec G v)) :=
      (horb_fin.isCompact_convexHull ℝ).isClosed
    obtain ⟨f, t, hf_lt, ht_lt⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hK_closed hw_not
    -- Represent f by its Riesz vector projected onto 1^⊥.
    let u' : Fin n → ℝ := fun i => f (stdBasisReal i)
    have hf_eq_dot : ∀ x : Fin n → ℝ, f x = dot u' x := by
      intro x
      have hx : x = ∑ i : Fin n, x i • stdBasisReal i := by
        ext j; simp [stdBasisReal, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      simp only [map_smul, smul_eq_mul, dot, u']
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    let u'' : Fin n → ℝ := u' - ((∑ i : Fin n, u' i) / (n : ℝ)) • onesReal n
    have hu''_sz : u'' ∈ sumZeroSubspace n := by
      change ∑ i : Fin n, (u' i - (∑ j : Fin n, u' j) / (n : ℝ) * 1) = 0
      simp only [mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnR_ne]
      ring
    have hf_eq_u'' : ∀ x ∈ sumZeroSubspace n, f x = dot u'' x := by
      intro x hx
      rw [hf_eq_dot x, show u'' = u' - ((∑ i : Fin n, u' i) / (n : ℝ)) • onesReal n from rfl,
        dot_sub_left, dot_smul_left, dot_comm (onesReal n) x, dot_onesReal]
      have hx0 : ∑ i : Fin n, x i = 0 := hx
      rw [hx0, mul_zero, sub_zero]
    -- 0 ∈ conv(G · v) as the average of the orbit!
    have h0_mem : (0 : Fin n → ℝ) ∈ convexHull ℝ (orbitVec G v) := by
      rw [mem_convexHull_orbitVec_iff]
      have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
        have : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨⟨1, G.one_mem⟩⟩
        exact_mod_cast this
      refine ⟨fun _ => (Fintype.card G : ℝ)⁻¹, fun _ => by positivity, ?_, ?_⟩
      · simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hcard_pos]
      · rw [← Finset.smul_sum, hsum_orbit_zero v hvS.1, smul_zero]
    have hfw_pos : 0 < dot u'' w := by
      have hf0 : f 0 = 0 := map_zero f
      have h0t : 0 < t := by rw [← hf0]; exact hf_lt 0 h0_mem
      rw [← hf_eq_u'' w hw_sz]
      linarith
    have hu''_ne : u'' ≠ 0 := by
      intro h0
      rw [h0] at hfw_pos
      simp [dot] at hfw_pos
    have hu''_ns_pos : 0 < normSq u'' := (normSq_pos_iff u'').mpr hu''_ne
    let s : ℝ := Real.sqrt (normSq u'')
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hu''_ns_pos
    let u : Fin n → ℝ := s⁻¹ • u''
    have huS : u ∈ S := by
      refine ⟨(sumZeroSubspace n).smul_mem _ hu''_sz, ?_⟩
      rw [show u = s⁻¹ • u'' from rfl, normSq_smul, inv_pow,
        Real.sq_sqrt (le_of_lt hu''_ns_pos), inv_mul_cancel₀ (ne_of_gt hu''_ns_pos)]
    have hduw_le : dot u w ≤ r₀ := by
      have hcs := dot_sq_le_normSq_mul u w
      rw [huS.2, one_mul] at hcs
      have hsq : (dot u w) ^ 2 ≤ r₀ ^ 2 := le_trans hcs hw_le
      nlinarith
    have hall_lt : ∀ g : G, dot u (permAct g.1 v) < r₀ := by
      intro g
      have hgv_mem : permAct g.1 v ∈ convexHull ℝ (orbitVec G v) :=
        subset_convexHull ℝ _ ⟨g.1, g.2, rfl⟩
      have hgv_sz : permAct g.1 v ∈ sumZeroSubspace n := by
        change ∑ i : Fin n, permAct g.1 v i = 0
        rw [sum_permAct]; exact hvS.1
      have hlt : dot u'' (permAct g.1 v) < dot u'' w := by
        rw [← hf_eq_u'' _ hgv_sz, ← hf_eq_u'' _ hw_sz]
        exact lt_trans (hf_lt _ hgv_mem) ht_lt
      have hlt_u : dot u (permAct g.1 v) < dot u w := by
        simp only [u, dot_smul_left]
        exact mul_lt_mul_of_pos_left hlt (inv_pos.mpr hs_pos)
      exact lt_of_lt_of_le hlt_u hduw_le
    have hφ_lt : φ (v, u) < r₀ := by
      dsimp only [φ]
      rw [Finset.sup'_lt_iff]
      intro g _
      exact hall_lt g
    have hr₀_le : r₀ ≤ φ (v, u) := hp₀_min ⟨hvS, huS⟩
    linarith
  -- Step 4: Every G-core point z has bounded centered normSq z₀ ≤ max (n / r₀^2) n.
  let R : ℝ := max ((n : ℝ) / r₀ ^ 2) (n : ℝ)
  have hcore_bound : ∀ z : Fin n → ℤ, IsCorePoint G z →
      let μ : ℝ := (∑ i : Fin n, (z i : ℝ)) / (n : ℝ)
      normSq (intCastVec z - μ • onesReal n) ≤ R := by
    intro z hz_core μ
    by_contra hgt
    push Not at hgt
    set z₀ : Fin n → ℝ := intCastVec z - μ • onesReal n
    have hz₀_sz : z₀ ∈ sumZeroSubspace n := by
      change ∑ i : Fin n, ((z i : ℝ) - μ * 1) = 0
      simp only [mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, μ]
      field_simp [hnR_ne]
      ring
    have hz₀_ge_n : (n : ℝ) < normSq z₀ := lt_of_le_of_lt (le_max_right _ _) hgt
    have hz₀_ge_div : (n : ℝ) / r₀ ^ 2 < normSq z₀ := lt_of_le_of_lt (le_max_left _ _) hgt
    have hz₀_pos : 0 < normSq z₀ := lt_trans hnR_pos hz₀_ge_n
    -- Construct a balanced integral vector y with ∑ y_i = ∑ z_i and normSq (y - μ·1) < n.
    let sInt : ℤ := ∑ i : Fin n, z i
    let qInt : ℤ := sInt / (n : ℤ)
    let rInt : ℤ := sInt % (n : ℤ)
    have hnInt_pos : (0 : ℤ) < (n : ℤ) := by omega
    have hr_nonneg : 0 ≤ rInt := Int.emod_nonneg sInt (ne_of_gt hnInt_pos)
    have hr_lt : rInt < (n : ℤ) := Int.emod_lt_of_pos sInt hnInt_pos
    have hdiv_mod : (n : ℤ) * qInt + rInt = sInt := by
      linarith [Int.emod_add_mul_ediv sInt (n : ℤ)]
    let rNat : ℕ := rInt.toNat
    have hrNat_cast : (rNat : ℤ) = rInt := Int.toNat_of_nonneg hr_nonneg
    have hrNat_lt : rNat < n := by omega
    let y : Fin n → ℤ := fun i => if i.val < rNat then qInt + 1 else qInt
    have hy_sum : ∑ i : Fin n, y i = sInt := by
      have hcard : (Finset.univ.filter fun i : Fin n => i.val < rNat).card = rNat := by
        have hbij : (Finset.univ.filter fun i : Fin n => i.val < rNat) =
            (Finset.range rNat).attach.image (fun k => ⟨k.1, lt_trans (Finset.mem_range.mp k.2) hrNat_lt⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists]
          constructor
          · intro hi; exact ⟨i.val, Finset.mem_range.mpr hi, rfl⟩
          · rintro ⟨k, hk, hki⟩
            have : i.val = k := congrArg Fin.val hki.symm
            rw [this]; exact Finset.mem_range.mp hk
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab
          apply Subtype.ext
          exact congrArg Fin.val hab
      calc
        ∑ i : Fin n, y i
            = ∑ i : Fin n, (qInt + if i.val < rNat then (1 : ℤ) else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases h : i.val < rNat <;> simp [y, h]
        _ = (∑ _ : Fin n, qInt) + ∑ i : Fin n, if i.val < rNat then (1 : ℤ) else 0 :=
              Finset.sum_add_distrib
        _ = (n : ℤ) * qInt + (rNat : ℤ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Finset.sum_boole, hcard]
        _ = sInt := by rw [hrNat_cast, hdiv_mod]
    have hμ_eq : μ = (qInt : ℝ) + (rNat : ℝ) / (n : ℝ) := by
      have hsR : (sInt : ℝ) = (n : ℝ) * (qInt : ℝ) + (rNat : ℝ) := by
        have : (n : ℤ) * qInt + (rNat : ℤ) = sInt := by rw [hrNat_cast]; exact hdiv_mod
        exact_mod_cast this.symm
      have hμ_s : μ = (sInt : ℝ) / (n : ℝ) := by
        simp only [μ, sInt, Int.cast_sum]
      rw [hμ_s, hsR]
      field_simp [hnR_ne]
    set y₀ : Fin n → ℝ := intCastVec y - μ • onesReal n
    have hy₀_sz : y₀ ∈ sumZeroSubspace n := by
      change ∑ i : Fin n, ((y i : ℝ) - μ * 1) = 0
      simp only [mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hyR : ∑ i : Fin n, (y i : ℝ) = (sInt : ℝ) := by exact_mod_cast hy_sum
      have hμ_s : μ = (sInt : ℝ) / (n : ℝ) := by simp only [μ, sInt, Int.cast_sum]
      rw [hyR, hμ_s]
      field_simp [hnR_ne]
      ring
    have hy₀_coord : ∀ i : Fin n, (y₀ i) ^ 2 < 1 := by
      intro i
      have hr0 : (0 : ℝ) ≤ (rNat : ℝ) / (n : ℝ) := by positivity
      have hr1 : (rNat : ℝ) / (n : ℝ) < 1 := by
        rw [div_lt_one hnR_pos]
        exact_mod_cast hrNat_lt
      by_cases hi : i.val < rNat
      · have hr_pos : (0 : ℝ) < (rNat : ℝ) / (n : ℝ) := by
          have : 0 < rNat := Nat.pos_of_ne_zero (by omega)
          exact div_pos (Nat.cast_pos.mpr this) hnR_pos
        have hyi : y₀ i = 1 - (rNat : ℝ) / (n : ℝ) := by
          simp only [y₀, Pi.sub_apply, intCastVec, y, ite_eq_left hi, Pi.smul_apply, smul_eq_mul,
            onesReal, mul_one, hμ_eq, Int.cast_add, Int.cast_one]
          ring
        rw [hyi]
        nlinarith
      · have hyi : y₀ i = -((rNat : ℝ) / (n : ℝ)) := by
          simp only [y₀, Pi.sub_apply, intCastVec, y, ite_eq_right hi, Pi.smul_apply, smul_eq_mul,
            onesReal, mul_one, hμ_eq]
          ring
        rw [hyi]
        nlinarith
    have hy₀_lt_n : normSq y₀ < (n : ℝ) := by
      calc
        normSq y₀ = ∑ i : Fin n, (y₀ i) ^ 2 := by
          unfold normSq dot
          exact Finset.sum_congr rfl fun i _ => (sq (y₀ i)).symm
        _ < ∑ _ : Fin n, (1 : ℝ) := by
          exact Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨i₀⟩)
            fun i _ => hy₀_coord i
        _ = (n : ℝ) := by simp
    -- Scale y₀ and z₀ by t = √(normSq z₀) > 0 to apply hball_in_hull.
    let t : ℝ := Real.sqrt (normSq z₀)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hz₀_pos
    have ht_sq : t ^ 2 = normSq z₀ := Real.sq_sqrt (le_of_lt hz₀_pos)
    let v : Fin n → ℝ := t⁻¹ • z₀
    have hvS : v ∈ S := by
      refine ⟨(sumZeroSubspace n).smul_mem _ hz₀_sz, ?_⟩
      rw [show v = t⁻¹ • z₀ from rfl, normSq_smul, inv_pow, ht_sq,
        inv_mul_cancel₀ (ne_of_gt hz₀_pos)]
    let w : Fin n → ℝ := t⁻¹ • y₀
    have hw_sz : w ∈ sumZeroSubspace n := (sumZeroSubspace n).smul_mem _ hy₀_sz
    have hw_le : normSq w ≤ r₀ ^ 2 := by
      rw [show w = t⁻¹ • y₀ from rfl, normSq_smul, inv_pow, ht_sq]
      have h1 : (n : ℝ) < normSq z₀ * r₀ ^ 2 := by
        have := mul_lt_mul_of_pos_right hz₀_ge_div (sq_pos_of_pos hr₀_pos)
        rwa [div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hr₀_pos))] at this
      have h2 : normSq y₀ < normSq z₀ * r₀ ^ 2 := lt_trans hy₀_lt_n h1
      have h3 := mul_le_mul_of_nonneg_left (le_of_lt h2) (inv_nonneg.mpr (le_of_lt hz₀_pos))
      rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hz₀_pos), one_mul] at h3
    have hw_hull : w ∈ convexHull ℝ (orbitVec G v) := hball_in_hull v hvS w hw_sz hw_le
    rcases (mem_convexHull_orbitVec_iff G v w).mp hw_hull with ⟨c, hc0, hc1, hwc⟩
    -- Lift back to intCastVec y ∈ conv(G · z).
    have hy_hull : intCastVec y ∈ convexHull ℝ (orbitReal G z) := by
      rw [mem_convexHull_orbitReal_iff]
      refine ⟨c, hc0, hc1, ?_⟩
      have hy₀_eq : y₀ = ∑ g : G, c g • permAct g.1 z₀ := by
        have ht_w : t • w = y₀ := by
          simp only [w, smul_smul, mul_inv_cancel₀ (ne_of_gt ht_pos), one_smul]
        rw [← ht_w, hwc, Finset.smul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        simp only [v, permAct_smul, smul_smul]
        congr 1
        field_simp [ne_of_gt ht_pos]
      have hy_decomp : intCastVec y = y₀ + μ • onesReal n := by
        simp only [y₀]; abel
      rw [hy_decomp, hy₀_eq]
      have hterm : ∀ g : G, permAct g.1 (intCastVec z) = permAct g.1 z₀ + μ • onesReal n := by
        intro g
        simp only [z₀, permAct_sub, permAct_smul, permAct_onesReal]
        abel
      simp_rw [hterm, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hc1, one_smul]
    -- But y ∉ orbitInt G z since normSq y₀ < n < normSq z₀!
    rcases hz_core y hy_hull with ⟨g, _, hgz⟩
    have hy0_eq_gz0 : y₀ = permAct g z₀ := by
      simp only [y₀, z₀, permAct_sub, permAct_smul, permAct_onesReal, ← permAct_intCastVec, hgz]
    have hns_eq : normSq y₀ = normSq z₀ := by
      rw [hy0_eq_gz0, normSq_permAct]
    linarith
  -- Step 5: Every G-core point class modulo ℤ·1 has a representative in a fixed bounded ball!
  let B : Set (Fin n → ℤ) := {x : Fin n → ℤ | normSq (intCastVec x) ≤ R + (n : ℝ)}
  have hB_fin : B.Finite := finite_int_normSq_le (R + (n : ℝ))
  have hsub : Quotient.mk (modOnesSetoid n) '' {u : Fin n → ℤ | IsCorePoint G u} ⊆
      Quotient.mk (modOnesSetoid n) '' B := by
    rintro _ ⟨u, hu_core, rfl⟩
    let sInt : ℤ := ∑ i : Fin n, u i
    let qInt : ℤ := sInt / (n : ℤ)
    let u' : Fin n → ℤ := u + (-qInt) • onesInt n
    have hu'_core : IsCorePoint G u' := (isCorePoint_iff_add_ones G u (-qInt)).mp hu_core
    have hu'_rel : modOnesRel u u' := ⟨qInt, by
      ext i
      simp only [u', Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesInt]
      ring⟩
    have hquot_eq : Quotient.mk (modOnesSetoid n) u' = Quotient.mk (modOnesSetoid n) u :=
      (Quotient.sound hu'_rel).symm
    refine ⟨u', ?_, hquot_eq⟩
    -- Compute normSq u' = normSq (u' - μ'·1) + n * μ'^2 ≤ R + n!
    let μ' : ℝ := (∑ i : Fin n, (u' i : ℝ)) / (n : ℝ)
    have hbound' : normSq (intCastVec u' - μ' • onesReal n) ≤ R := hcore_bound u' hu'_core
    have hu'_sum : ∑ i : Fin n, u' i = sInt % (n : ℤ) := by
      have hdiv : (n : ℤ) * qInt + sInt % (n : ℤ) = sInt := by
        linarith [Int.emod_add_mul_ediv sInt (n : ℤ)]
      have h1 : ∑ i : Fin n, u' i = sInt - (n : ℤ) * qInt := by
        simp only [u', Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesInt, mul_one,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sInt]
        ring
      linarith
    have hnInt_pos : (0 : ℤ) < (n : ℤ) := by omega
    have hμ'_ge0 : 0 ≤ μ' := by
      have h0 : 0 ≤ sInt % (n : ℤ) := Int.emod_nonneg sInt (ne_of_gt hnInt_pos)
      have h0R : (0 : ℝ) ≤ ∑ i : Fin n, (u' i : ℝ) := by
        have : ∑ i : Fin n, (u' i : ℝ) = ((sInt % (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hu'_sum
        rw [this]; exact_mod_cast h0
      exact div_nonneg h0R (le_of_lt hnR_pos)
    have hμ'_le1 : μ' ≤ 1 := by
      have hlt : sInt % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos sInt hnInt_pos
      have hltR : ∑ i : Fin n, (u' i : ℝ) ≤ (n : ℝ) := by
        have : ∑ i : Fin n, (u' i : ℝ) = ((sInt % (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hu'_sum
        rw [this]; exact_mod_cast le_of_lt hlt
      exact (div_le_one hnR_pos).mpr hltR
    have horth : dot (intCastVec u' - μ' • onesReal n) (μ' • onesReal n) = 0 := by
      rw [dot_smul_right, dot_onesReal]
      have hsum0 : ∑ i : Fin n, (intCastVec u' - μ' • onesReal n) i = 0 := by
        simp only [Pi.sub_apply, intCastVec, Pi.smul_apply, smul_eq_mul, onesReal, mul_one,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, μ']
        field_simp [hnR_ne]
        ring
      rw [hsum0, mul_zero]
    have hpyth : normSq (intCastVec u') =
        normSq (intCastVec u' - μ' • onesReal n) + normSq (μ' • onesReal n) := by
      have hadd : intCastVec u' = (intCastVec u' - μ' • onesReal n) + μ' • onesReal n := by abel
      conv_lhs => rw [hadd]
      rw [normSq_add, horth]
      ring
    have hns_ones : normSq (μ' • onesReal n) = μ' ^ 2 * (n : ℝ) := by
      rw [normSq_smul]
      have : normSq (onesReal n) = (n : ℝ) := by simp [normSq, dot, onesReal]
      rw [this]
    have hμ'_sq1 : μ' ^ 2 ≤ 1 := by nlinarith
    have hμ'_sq : μ' ^ 2 * (n : ℝ) ≤ (n : ℝ) := by nlinarith [hμ'_sq1, hnR_pos]
    change normSq (intCastVec u') ≤ R + (n : ℝ)
    linarith
  exact (hB_fin.image _).subset hsub

/-- **Herr-Rehn-Schürmann Corollary 10 (100% unconditional!)**:
Every 2-homogeneous transitive permutation group in degree `n ≥ 2` has finitely many core points
modulo `ℤ · 1`. -/
theorem finiteCorePointsModOnes_of_isTwoHomogeneous (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) (h2h : IsTwoHomogeneous G) :
    FiniteCorePointsModOnes G :=
  finiteCorePointsModOnes_of_isIrreducibleOnSumZero hn htrans
    (isIrreducibleOnSumZero_of_isTwoHomogeneous hn htrans h2h)

end FiniteDirection

section ImprimitiveBranch

variable {n : ℕ}

/-- **Herr-Rehn-Schürmann Theorem 28 (100% unconditional elementary block-averaging proof)**:
If `G ≤ S_n` (`n ≥ 2`) is transitive and imprimitive, then there exist integral vectors `z, w`
with coordinate sums `1` and `0` and `w ≠ 0` such that `z + m • w` is a `G`-core point for every
`m : ℕ`. In particular, `G` has infinitely many layer-one core points. -/
theorem imprimitive_core_ray (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) (himprim : ¬ IsPrimitive G) :
    ∃ z w : Fin n → ℤ,
      z ∈ layerOne n ∧ (∑ i : Fin n, w i = 0) ∧ w ≠ 0 ∧
      ∀ m : ℕ, IsCorePoint G (z + m • w) := by
  classical
  have hpos : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hpos⟩
  -- Extract a nontrivial G-invariant equivalence relation r.
  have hex_r : ∃ r : Fin n → Fin n → Prop,
      IsGInvariantEquiv G r ∧ (¬ ∀ x y, r x y ↔ x = y) ∧ (¬ ∀ x y, r x y) := by
    by_contra h
    apply himprim
    refine ⟨htrans, fun r hr => ?_⟩
    by_cases h1 : ∀ x y, r x y ↔ x = y
    · exact Or.inl h1
    · by_cases h2 : ∀ x y, r x y
      · exact Or.inr h2
      · exact absurd ⟨r, hr, h1, h2⟩ h
  rcases hex_r with ⟨r, ⟨hr_equiv, hr_inv⟩, hr_not_eq, hr_not_univ⟩
  let B (x : Fin n) : Finset (Fin n) := Finset.univ.filter fun y => r x y
  have hmemB : ∀ x y : Fin n, y ∈ B x ↔ r x y := fun x y => by simp [B]
  have hB_eq_of_r : ∀ {x y : Fin n}, r x y → B x = B y := by
    intro x y hxy
    ext z
    rw [hmemB, hmemB]
    exact ⟨fun hxz => hr_equiv.trans (hr_equiv.symm hxy) hxz, fun hyz => hr_equiv.trans hxy hyz⟩
  have hB_image : ∀ g ∈ G, ∀ x : Fin n, (B x).image g = B (g x) := by
    intro g hg x
    ext z
    simp only [Finset.mem_image, hmemB]
    constructor
    · rintro ⟨y, hxy, rfl⟩
      exact hr_inv g hg x y hxy
    · intro hgx
      refine ⟨g⁻¹ z, ?_, by simp⟩
      have := hr_inv g⁻¹ (G.inv_mem hg) (g x) z hgx
      simpa using this
  let s : ℕ := (B i₀).card
  have hB_card : ∀ x : Fin n, (B x).card = s := by
    intro x
    rcases htrans i₀ x with ⟨g, hg, hgx⟩
    rw [← hgx, ← hB_image g hg i₀, Finset.card_image_of_injective _ g.injective]
  have hs_ge2 : 2 ≤ s := by
    have hex_ne : ∃ x y : Fin n, x ≠ y ∧ r x y := by
      by_contra hall
      push Not at hall
      apply hr_not_eq
      intro x y
      exact ⟨fun h => by_contra fun hne => hall x y hne h, fun h => h ▸ hr_equiv.refl x⟩
    rcases hex_ne with ⟨x, y, hxy, hrxy⟩
    have h2 : ({x, y} : Finset (Fin n)) ⊆ B x := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [hmemB]
      rcases hz with rfl | rfl
      · exact hr_equiv.refl z
      · exact hrxy
    have hcard_le := Finset.card_le_card h2
    rw [Finset.card_pair hxy, hB_card x] at hcard_le
    exact hcard_le
  have hs_lt_n : s < n := by
    push Not at hr_not_univ
    rcases hr_not_univ with ⟨x, y, hnr⟩
    have hss : B x ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => hnr ?_⟩
      have hy : y ∈ B x := by rw [heq]; exact Finset.mem_univ y
      exact (hmemB x y).mp hy
    have hlt := Finset.card_lt_card hss
    simpa [hB_card x] using hlt
  -- Partition Fin n into blocks; let b = #blocks, so b * s = n and b ≥ 2.
  let blocks : Finset (Finset (Fin n)) := Finset.univ.image B
  let b : ℕ := blocks.card
  have hblocks_disj : (blocks : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro Ω₁ hΩ₁ Ω₂ hΩ₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hΩ₁ hΩ₂
    rcases hΩ₁ with ⟨x₁, _, rfl⟩
    rcases hΩ₂ with ⟨x₂, _, rfl⟩
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    exact hB_eq_of_r (hr_equiv.trans ((hmemB x₁ z).mp hz₁) (hr_equiv.symm ((hmemB x₂ z).mp hz₂)))
  have hblocks_biUnion : blocks.biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨B x, Finset.mem_image_of_mem B (Finset.mem_univ x), (hmemB x x).mpr (hr_equiv.refl x)⟩
  have hblocks_card : ∀ Ω ∈ blocks, Ω.card = s := by
    intro Ω hΩ
    rcases Finset.mem_image.mp hΩ with ⟨x, _, rfl⟩
    exact hB_card x
  have hbs_eq_n : b * s = n := by
    have h := Finset.card_biUnion hblocks_disj
    rw [hblocks_biUnion, Finset.card_univ, Fintype.card_fin] at h
    rw [h]
    calc
      b * s = ∑ _ ∈ blocks, s := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ Ω ∈ blocks, Ω.card := Finset.sum_congr rfl fun Ω hΩ => (hblocks_card Ω hΩ).symm
  have hb_ge2 : 2 ≤ b := by nlinarith
  -- Construct w = (b - 1) on B i₀ and -1 outside B i₀; z = e_{i₀}.
  let z : Fin n → ℤ := stdBasisInt i₀
  let w : Fin n → ℤ := fun i => if r i₀ i then (b : ℤ) - 1 else -1
  have hw_sum : ∑ i : Fin n, w i = 0 := by
    calc
      ∑ i : Fin n, w i
          = ∑ i : Fin n, ((if i ∈ B i₀ then (b : ℤ) else 0) + (-1 : ℤ)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h : r i₀ i
            · simp [w, h, (hmemB i₀ i).mpr h]; ring
            · have hn' : i ∉ B i₀ := fun hc => h ((hmemB i₀ i).mp hc)
              simp [w, h, hn']
      _ = (∑ i : Fin n, if i ∈ B i₀ then (b : ℤ) else 0) + ∑ _ : Fin n, (-1 : ℤ) :=
            Finset.sum_add_distrib
      _ = (s : ℤ) * (b : ℤ) - (n : ℤ) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
            ring
      _ = 0 := by
            have hbsZ : (s : ℤ) * (b : ℤ) = (n : ℤ) := by
              exact_mod_cast (mul_comm s b).trans hbs_eq_n
            linarith
  have hw_ne : w ≠ 0 := by
    intro h0
    have hi0 : w i₀ = (b : ℤ) - 1 := by simp [w, hr_equiv.refl i₀]
    rw [h0] at hi0
    have : (b : ℤ) - 1 = 0 := hi0.symm
    omega
  -- Define the within-block centering operator P_B.
  have hsR_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hsR_ne : (s : ℝ) ≠ 0 := ne_of_gt hsR_pos
  let PB (v : Fin n → ℝ) : Fin n → ℝ := fun i => v i - (∑ j ∈ B i, v j) / (s : ℝ)
  have hPB_add : ∀ u v, PB (u + v) = PB u + PB v := by
    intro u v; ext i
    simp only [PB, Pi.add_apply, Finset.sum_add_distrib]
    ring
  have hPB_smul : ∀ (c : ℝ) v, PB (c • v) = c • PB v := by
    intro c v; ext i
    simp only [PB, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  have hPB_sum : ∀ {ι : Type} [Fintype ι] (f : ι → Fin n → ℝ),
      PB (∑ k : ι, f k) = ∑ k : ι, PB (f k) := by
    intro ι _ f; ext i
    simp only [PB, Finset.sum_apply, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm, Finset.sum_div]
  have hPB_permAct : ∀ g ∈ G, ∀ v : Fin n → ℝ, PB (permAct g v) = permAct g (PB v) := by
    intro g hg v; ext i
    simp only [PB, permAct]
    congr 1
    have hBi : B i = (B (g⁻¹ i)).image g := by
      rw [hB_image g hg (g⁻¹ i)]; simp
    rw [hBi, Finset.sum_image (fun a _ b _ h => g.injective h)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp
  have hPB_w : PB (intCastVec w) = 0 := by
    ext i
    simp only [PB, intCastVec, Pi.zero_apply]
    have hconst : ∀ j ∈ B i, (w j : ℝ) = (w i : ℝ) := by
      intro j hj
      have hrij : r i j := (hmemB i j).mp hj
      by_cases h0i : r i₀ i
      · have h0j : r i₀ j := hr_equiv.trans h0i hrij
        simp [w, h0i, h0j]
      · have h0j : ¬ r i₀ j := fun hc => h0i (hr_equiv.trans hc (hr_equiv.symm hrij))
        simp [w, h0i, h0j]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hB_card i, nsmul_eq_mul]
    field_simp [hsR_ne]
    ring
  -- Compute normSq (PB (stdBasisReal x)) = (s - 1) / s.
  have hPB_std_normSq : ∀ x : Fin n, normSq (PB (stdBasisReal x)) = ((s : ℝ) - 1) / (s : ℝ) := by
    intro x
    have hval : ∀ i : Fin n, PB (stdBasisReal x) i =
        (if i = x then (1 : ℝ) else 0) - (if i ∈ B x then 1 / (s : ℝ) else 0) := by
      intro i
      simp only [PB, stdBasisReal, Pi.single_apply]
      congr 1
      by_cases hi : i ∈ B x
      · have hxBi : x ∈ B i := (hmemB i x).mpr (hr_equiv.symm ((hmemB x i).mp hi))
        rw [ite_eq_left hi, Finset.sum_eq_single x]
        · simp
        · intro j _ hj; simp [hj]
        · intro hx; exact absurd hxBi hx
      · have hxBi : x ∉ B i := fun hc => hi ((hmemB x i).mpr (hr_equiv.symm ((hmemB i x).mp hc)))
        rw [ite_eq_right hi]
        have h0 : ∑ j ∈ B i, (if j = x then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => ite_eq_right (fun hjeq => hxBi (by rwa [← hjeq]))
        rw [h0, zero_div]
    have hxBx : x ∈ B x := (hmemB x x).mpr (hr_equiv.refl x)
    calc
      normSq (PB (stdBasisReal x))
          = ∑ i : Fin n, (PB (stdBasisReal x) i) ^ 2 := by
            unfold normSq dot
            exact Finset.sum_congr rfl fun i _ => (sq _).symm
      _ = ∑ i ∈ B x, ((if i = x then (1 : ℝ) else 0) - 1 / (s : ℝ)) ^ 2 := by
            rw [← Finset.sum_subset (Finset.subset_univ (B x))]
            · refine Finset.sum_congr rfl fun i hi => by rw [hval i, ite_eq_left hi]
            · intro i _ hi; rw [hval i, ite_eq_right hi, ite_eq_right (fun h => hi (by rwa [h]))]; simp
      _ = (1 - 1 / (s : ℝ)) ^ 2 + ∑ i ∈ (B x).erase x, (0 - 1 / (s : ℝ)) ^ 2 := by
            rw [← Finset.add_sum_erase _ _ hxBx, ite_eq_left rfl]
            congr 1
            refine Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
      _ = (1 - 1 / (s : ℝ)) ^ 2 + (((s : ℝ) - 1) * (1 / (s : ℝ)) ^ 2) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hxBx, hB_card x, nsmul_eq_mul]
            have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
            rw [hcast]
            ring
      _ = ((s : ℝ) - 1) / (s : ℝ) := by
            field_simp [hsR_ne]
            ring
  -- PB (stdBasisReal x) determines x uniquely!
  have hPB_std_inj : ∀ x x' : Fin n, PB (stdBasisReal x) = PB (stdBasisReal x') → x = x' := by
    intro x x' heq
    by_contra hne
    have hx_val : PB (stdBasisReal x) x = 1 - 1 / (s : ℝ) := by
      have hxBx : x ∈ B x := (hmemB x x).mpr (hr_equiv.refl x)
      simp only [PB, stdBasisReal, Pi.single_eq_same]
      rw [Finset.sum_eq_single x]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd hxBx h
    have hx'_val : PB (stdBasisReal x') x ≤ 0 := by
      simp only [PB, stdBasisReal, Pi.single_eq_of_ne hne, zero_sub]
      have hge0 : 0 ≤ ∑ j ∈ B x, (Pi.single x' (1 : ℝ) : Fin n → ℝ) j :=
        Finset.sum_nonneg fun j _ => by by_cases h : j = x' <;> simp [h]
      linarith [div_nonneg hge0 (le_of_lt hsR_pos)]
    have hgt0 : 0 < 1 - 1 / (s : ℝ) := by
      have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge2
      rw [sub_pos, div_lt_one hsR_pos]
      linarith
    have := congrFun heq x
    linarith
  -- Key lower bound: for every y ∈ layerOne n, normSq (PB y) ≥ (s - 1) / s.
  have hPB_layerOne_ge : ∀ y ∈ layerOne n,
      ((s : ℝ) - 1) / (s : ℝ) ≤ normSq (PB (intCastVec y)) := by
    intro y hyL
    -- Not every block sum is divisible by s (since their sum is 1 and s ≥ 2).
    have hsum_blocks : ∑ Ω ∈ blocks, ∑ i ∈ Ω, y i = 1 := by
      change ∑ Ω ∈ blocks, ∑ i ∈ id Ω, y i = 1
      rw [← Finset.sum_biUnion hblocks_disj, hblocks_biUnion]
      exact hyL
    have hex_ndvd : ∃ Ω ∈ blocks, ¬ ((s : ℤ) ∣ ∑ i ∈ Ω, y i) := by
      by_contra hall
      push Not at hall
      have hdvd1 : (s : ℤ) ∣ (1 : ℤ) := by
        rw [← hsum_blocks]
        exact Finset.dvd_sum fun Ω hΩ => hall Ω hΩ
      have hle1 : s ≤ 1 := Int.ofNat_dvd.mp hdvd1 |> Nat.le_of_dvd zero_lt_one
      omega
    rcases hex_ndvd with ⟨Ω, hΩ_mem, hΩ_ndvd⟩
    let SΩ : ℤ := ∑ i ∈ Ω, y i
    have hsZ_pos : (0 : ℤ) < (s : ℤ) := by omega
    let q : ℤ := SΩ / (s : ℤ)
    let rem : ℤ := SΩ % (s : ℤ)
    have hrem_ge0 : 0 ≤ rem := Int.emod_nonneg SΩ (ne_of_gt hsZ_pos)
    have hrem_ne0 : rem ≠ 0 := fun h0 => hΩ_ndvd (Int.dvd_of_emod_eq_zero h0)
    have hrem_ge1 : 1 ≤ rem := by omega
    have hrem_lt : rem < (s : ℤ) := Int.emod_lt_of_pos SΩ hsZ_pos
    have hdivmod : (s : ℤ) * q + rem = SΩ := by
      linarith [Int.emod_add_mul_ediv SΩ (s : ℤ)]
    have hΩ_card : Ω.card = s := hblocks_card Ω hΩ_mem
    have hΩ_eq_Bi : ∀ i ∈ Ω, B i = Ω := by
      intro i hi
      rcases Finset.mem_image.mp hΩ_mem with ⟨x, _, rfl⟩
      exact hB_eq_of_r (hr_equiv.symm ((hmemB x i).mp hi))
    -- Restrict normSq to block Ω.
    have hle_block : ∑ i ∈ Ω, (PB (intCastVec y) i) ^ 2 ≤ normSq (PB (intCastVec y)) := by
      calc
        ∑ i ∈ Ω, (PB (intCastVec y) i) ^ 2
            ≤ ∑ i : Fin n, (PB (intCastVec y) i) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
        _ = normSq (PB (intCastVec y)) := by
              unfold normSq dot
              exact Finset.sum_congr rfl fun i _ => sq _
    let d : Fin n → ℤ := fun i => y i - q
    have hd_sum : ∑ i ∈ Ω, d i = rem := by
      have : ∑ i ∈ Ω, d i = SΩ - (s : ℤ) * q := by
        simp only [d, Finset.sum_sub_distrib, Finset.sum_const, hΩ_card, nsmul_eq_mul, SΩ]
      linarith
    have hPB_block_eq : ∑ i ∈ Ω, (PB (intCastVec y) i) ^ 2 =
        (∑ i ∈ Ω, (d i : ℝ) ^ 2) - (rem : ℝ) ^ 2 / (s : ℝ) := by
      have hterm : ∀ i ∈ Ω, PB (intCastVec y) i = (d i : ℝ) - (rem : ℝ) / (s : ℝ) := by
        intro i hi
        simp only [PB, hΩ_eq_Bi i hi, intCastVec, d, Int.cast_sub]
        have hSΩR : ∑ j ∈ Ω, (y j : ℝ) = (s : ℝ) * (q : ℝ) + (rem : ℝ) := by
          have : ∑ j ∈ Ω, (y j : ℝ) = (SΩ : ℝ) := by simp [SΩ]
          rw [this]
          exact_mod_cast hdivmod.symm
        rw [hSΩR]
        field_simp [hsR_ne]
        ring
      have hsq : ∀ i ∈ Ω, (PB (intCastVec y) i) ^ 2 =
          (d i : ℝ) ^ 2 - 2 * ((rem : ℝ) / (s : ℝ)) * (d i : ℝ) + ((rem : ℝ) / (s : ℝ)) ^ 2 := by
        intro i hi; rw [hterm i hi]; ring
      rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, hΩ_card, nsmul_eq_mul]
      have hd_sumR : ∑ i ∈ Ω, (d i : ℝ) = (rem : ℝ) := by exact_mod_cast hd_sum
      rw [hd_sumR]
      field_simp [hsR_ne]
      ring
    -- Every integer satisfies d_i ≤ d_i^2, so ∑ d_i^2 ≥ ∑ d_i = rem.
    have hd_sq_ge : (rem : ℝ) ≤ ∑ i ∈ Ω, (d i : ℝ) ^ 2 := by
      have h1 : ∀ i : Fin n, (d i : ℤ) ≤ (d i) ^ 2 := by
        intro i
        have hprod : 0 ≤ d i * (d i - 1) := by
          by_cases h : d i ≤ 0
          · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
          · exact mul_nonneg (by omega) (by omega)
        nlinarith
      have hsumZ : rem ≤ ∑ i ∈ Ω, (d i) ^ 2 := by
        rw [← hd_sum]
        exact Finset.sum_le_sum fun i _ => h1 i
      exact_mod_cast hsumZ
    -- Finally, rem - rem^2 / s = rem * (s - rem) / s ≥ (s - 1) / s since 1 ≤ rem ≤ s - 1!
    have hrem_bound : ((s : ℝ) - 1) / (s : ℝ) ≤ (rem : ℝ) - (rem : ℝ) ^ 2 / (s : ℝ) := by
      have hrem1R : (1 : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hrem_ge1
      have hremsR : (rem : ℝ) ≤ (s : ℝ) - 1 := by exact_mod_cast (show rem ≤ (s : ℤ) - 1 by omega)
      have hquad : 0 ≤ ((rem : ℝ) - 1) * ((s : ℝ) - 1 - (rem : ℝ)) :=
        mul_nonneg (by linarith) (by linarith)
      rw [div_le_iff₀ hsR_pos]
      have hmul : ((rem : ℝ) - (rem : ℝ) ^ 2 / (s : ℝ)) * (s : ℝ) =
          (rem : ℝ) * (s : ℝ) - (rem : ℝ) ^ 2 := by
        field_simp [hsR_ne]
      rw [hmul]
      nlinarith
    linarith
  -- Now prove z + m • w is a G-core point for every m : ℕ!
  refine ⟨z, w, stdBasisInt_mem_layerOne i₀, hw_sum, hw_ne, fun m => ?_⟩
  let u : Fin n → ℤ := z + m • w
  have huL : u ∈ layerOne n := by
    change ∑ i : Fin n, (z i + (m : ℤ) * w i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, mul_zero, add_zero]
    exact stdBasisInt_mem_layerOne i₀
  have hPB_u : PB (intCastVec u) = PB (stdBasisReal i₀) := by
    rw [show u = z + m • w from rfl, intCastVec_add, intCastVec_smul_nat, hPB_add, hPB_smul,
      hPB_w, smul_zero, add_zero, intCastVec_stdBasisInt]
  have hperm_u_eq : ∀ g₁ g₂ : G, g₁.1 i₀ = g₂.1 i₀ → permAct g₁.1 u = permAct g₂.1 u := by
    intro g₁ g₂ hgi
    have he1 : permAct g₁.1 z = permAct g₂.1 z := by
      simp only [z, permAct_stdBasisInt, hgi]
    have hw1 : permAct g₁.1 w = permAct g₂.1 w := by
      ext i
      simp only [permAct, w]
      have hiff : r i₀ (g₁.1⁻¹ i) ↔ r i₀ (g₂.1⁻¹ i) := by
        have h1 : r i₀ (g₁.1⁻¹ i) ↔ r (g₁.1 i₀) i :=
          ⟨fun h => by simpa using hr_inv g₁.1 g₁.2 i₀ (g₁.1⁻¹ i) h,
           fun h => by simpa using hr_inv g₁.1⁻¹ (G.inv_mem g₁.2) (g₁.1 i₀) i h⟩
        have h2 : r i₀ (g₂.1⁻¹ i) ↔ r (g₂.1 i₀) i :=
          ⟨fun h => by simpa using hr_inv g₂.1 g₂.2 i₀ (g₂.1⁻¹ i) h,
           fun h => by simpa using hr_inv g₂.1⁻¹ (G.inv_mem g₂.2) (g₂.1 i₀) i h⟩
        rw [h1, h2, hgi]
      by_cases h : r i₀ (g₁.1⁻¹ i)
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun hc => h (hiff.mpr hc))]
    simp only [u, permAct_add, permAct_smul, he1, hw1]
  intro y hy
  rcases (mem_convexHull_orbitReal_iff G u (intCastVec y)).mp hy with ⟨c, hc0, hc1, hyc⟩
  have hyL : y ∈ layerOne n := mem_layerOne_of_mem_convexHull huL hy
  have hPBy_eq : PB (intCastVec y) = ∑ g : G, c g • PB (stdBasisReal (g.1 i₀)) := by
    rw [hyc, hPB_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hPB_smul, hPB_permAct g.1 g.2, hPB_u, ← hPB_permAct g.1 g.2, permAct_stdBasisReal]
  have hstrict := strict_convexity_normSq c (fun g : G => PB (stdBasisReal (g.1 i₀)))
    (((s : ℝ) - 1) / (s : ℝ)) hc0 hc1 (fun g => hPB_std_normSq (g.1 i₀))
    (by rw [← hPBy_eq]; exact hPB_layerOne_ge y hyL)
  have hex_pos : ∃ g₀ : G, 0 < c g₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∀ g : G, c g = 0 := fun g => le_antisymm (hall g) (hc0 g)
    have : ∑ g : G, c g = 0 := by simp [h0]
    linarith
  rcases hex_pos with ⟨g₀, hg₀⟩
  have hterm_eq : ∀ g : G, c g • permAct g.1 (intCastVec u) = c g • permAct g₀.1 (intCastVec u) := by
    intro g
    by_cases hcg : c g = 0
    · simp [hcg]
    · have hpos_g : 0 < c g := lt_of_le_of_ne (hc0 g) (Ne.symm hcg)
      have hPB_eq : PB (stdBasisReal (g.1 i₀)) = PB (stdBasisReal (g₀.1 i₀)) := by
        rw [hstrict g hpos_g, hstrict g₀ hg₀]
      have hgi : g.1 i₀ = g₀.1 i₀ := hPB_std_inj _ _ hPB_eq
      have hu_eq : permAct g.1 u = permAct g₀.1 u := hperm_u_eq g g₀ hgi
      rw [← permAct_intCastVec, ← permAct_intCastVec, hu_eq]
  have hy_eq : intCastVec y = permAct g₀.1 (intCastVec u) := by
    rw [hyc]
    simp_rw [hterm_eq, ← Finset.sum_smul, hc1, one_smul]
  exact ⟨g₀.1, g₀.2, intCastVec_injective hy_eq.symm⟩

/-- Corollary: every imprimitive transitive group in degree `n ≥ 2` has infinitely many
layer-one core points. -/
theorem infinite_layerOne_corePoints_of_imprimitive (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) (himprim : ¬ IsPrimitive G) :
    Set.Infinite {u : Fin n → ℤ | u ∈ layerOne n ∧ IsCorePoint G u} := by
  obtain ⟨z, w, hz, hw_sum, hw_ne, hcore⟩ := imprimitive_core_ray hn htrans himprim
  exact infinite_layerOne_corePoints_of_ray hz hw_sum hw_ne hcore

end ImprimitiveBranch

end HerrRehn
