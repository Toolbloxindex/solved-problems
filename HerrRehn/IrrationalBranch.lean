module

public import HerrRehn.FiniteAndImprimitive
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

namespace HerrRehn

open scoped BigOperators Matrix
open Filter Topology

section SpectralEigenspace

variable {n : ℕ}

/-- Rayleigh-quotient spectral existence: every real symmetric `n × n` matrix `A` preserving
`sumZeroSubspace n` (`n ≥ 2`) has a real eigenvalue `λ₀` with a nonzero eigenvector in
`sumZeroSubspace n`. -/
theorem exists_real_eigenvalue_on_sumZero (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hAsymm : Aᵀ = A)
    (hApres : ∀ v ∈ sumZeroSubspace n, A.mulVec v ∈ sumZeroSubspace n) :
    ∃ (lam : ℝ) (v₀ : Fin n → ℝ),
      v₀ ∈ sumZeroSubspace n ∧ v₀ ≠ 0 ∧ A.mulVec v₀ = lam • v₀ := by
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
  let R : (Fin n → ℝ) → ℝ := fun v => dot v (A.mulVec v)
  have hR_cont : Continuous R := by
    unfold R dot Matrix.mulVec dotProduct
    exact continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_apply j))
  obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := hS_compact.exists_isMaxOn hS_nonempty hR_cont.continuousOn
  let lam : ℝ := R v₀
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have : normSq v₀ = 0 := (normSq_eq_zero_iff v₀).mpr h0
    linarith [hv₀_mem.2]
  -- Prove w = A v₀ - lam • v₀ = 0 by quadratic Rayleigh perturbation.
  let w : Fin n → ℝ := A.mulVec v₀ - lam • v₀
  have hw_sz : w ∈ sumZeroSubspace n :=
    (sumZeroSubspace n).sub_mem (hApres v₀ hv₀_mem.1) ((sumZeroSubspace n).smul_mem lam hv₀_mem.1)
  have hdot_v0_w : dot v₀ w = 0 := by
    simp only [w, dot_sub_right, dot_smul_right]
    have h1 : dot v₀ v₀ = 1 := hv₀_mem.2
    rw [h1, mul_one]
    exact sub_self lam
  have hdot_w_Av0 : dot w (A.mulVec v₀) = normSq w := by
    have hAv0 : A.mulVec v₀ = w + lam • v₀ := by simp only [w]; abel
    conv_lhs => rw [hAv0]
    rw [dot_add_right, dot_smul_right, dot_comm w v₀, hdot_v0_w, mul_zero, add_zero]
    rfl
  have hquad : ∀ t : ℝ, 2 * t * normSq w ≤ t ^ 2 * (lam * normSq w - dot w (A.mulVec w)) := by
    intro t
    let u : Fin n → ℝ := v₀ + t • w
    have hu_sz : u ∈ sumZeroSubspace n :=
      (sumZeroSubspace n).add_mem hv₀_mem.1 ((sumZeroSubspace n).smul_mem t hw_sz)
    have hns_u : normSq u = 1 + t ^ 2 * normSq w := by
      simp only [u, normSq_add, dot_smul_right, normSq_smul, hdot_v0_w, hv₀_mem.2]
      ring
    have hns_u_pos : 0 < normSq u := by
      rw [hns_u]
      nlinarith [normSq_nonneg w, sq_nonneg t]
    let s : ℝ := Real.sqrt (normSq u)
    have hs_sq : s ^ 2 = normSq u := Real.sq_sqrt (le_of_lt hns_u_pos)
    let v' : Fin n → ℝ := s⁻¹ • u
    have hv'S : v' ∈ S := by
      refine ⟨(sumZeroSubspace n).smul_mem _ hu_sz, ?_⟩
      rw [show v' = s⁻¹ • u from rfl, normSq_smul, inv_pow, hs_sq,
        inv_mul_cancel₀ (ne_of_gt hns_u_pos)]
    have hmax' : R v' ≤ lam := hv₀_max hv'S
    have hRv' : R v' = (normSq u)⁻¹ * dot u (A.mulVec u) := by
      simp only [R, v', Matrix.mulVec_smul, dot_smul_left, dot_smul_right]
      have : s⁻¹ * (s⁻¹ * dot u (A.mulVec u)) = (s ^ 2)⁻¹ * dot u (A.mulVec u) := by ring
      rw [this, hs_sq]
    rw [hRv'] at hmax'
    have hle : dot u (A.mulVec u) ≤ lam * normSq u := by
      have hmul := mul_le_mul_of_nonneg_left hmax' (le_of_lt hns_u_pos)
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hns_u_pos), one_mul, mul_comm] at hmul
    have hdot_uAu : dot u (A.mulVec u) = lam + 2 * t * normSq w + t ^ 2 * dot w (A.mulVec w) := by
      have hsym : dot v₀ (A.mulVec w) = dot w (A.mulVec v₀) := by
        rw [dot_comm, dot_mulVec_symm hAsymm, dot_comm]
      simp only [u, Matrix.mulVec_add, Matrix.mulVec_smul, dot_add_left, dot_add_right,
        dot_smul_left, dot_smul_right, hsym, hdot_w_Av0]
      change lam + t * normSq w + t * (normSq w + t * dot w (A.mulVec w)) = _
      ring
    rw [hdot_uAu, hns_u] at hle
    linarith
  have hw0 : w = 0 := by
    by_contra hw_ne
    have hnsw_pos : 0 < normSq w := (normSq_pos_iff w).mpr hw_ne
    let C : ℝ := |lam * normSq w - dot w (A.mulVec w)| + 1
    have hC_pos : 0 < C := by positivity
    let t : ℝ := normSq w / C
    have ht_pos : 0 < t := div_pos hnsw_pos hC_pos
    have hq := hquad t
    have hC_ge : lam * normSq w - dot w (A.mulVec w) ≤ C := by
      have := le_abs_self (lam * normSq w - dot w (A.mulVec w))
      dsimp only [C]; linarith
    have hupper : t ^ 2 * (lam * normSq w - dot w (A.mulVec w)) ≤ t ^ 2 * C :=
      mul_le_mul_of_nonneg_left hC_ge (sq_nonneg t)
    have htC : t ^ 2 * C = t * normSq w := by
      dsimp only [t]
      field_simp [ne_of_gt hC_pos]
    nlinarith [mul_pos ht_pos hnsw_pos]
  exact ⟨lam, v₀, hv₀_mem.1, hv₀_ne, sub_eq_zero.mp hw0⟩

/-- If `G ≤ S_n` (`n ≥ 2`) is transitive and NOT 2-homogeneous, then `1^⊥` has a nonzero proper
`G`-invariant real subspace `E` (an eigenspace of a proper pair-orbit adjacency matrix). -/
theorem exists_proper_invariant_subspace_of_not_isTwoHomogeneous (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) (hnot2h : ¬ IsTwoHomogeneous G) :
    ∃ E : Submodule ℝ (Fin n → ℝ),
      E ≤ sumZeroSubspace n ∧ E ≠ ⊥ ∧ E ≠ sumZeroSubspace n ∧ IsInvariantSubspace G E := by
  classical
  have hex_pairs : ∃ a b c d : Fin n, a ≠ b ∧ c ≠ d ∧
      ¬ ∃ g ∈ G, ({g a, g b} : Finset (Fin n)) = {c, d} := by
    unfold IsTwoHomogeneous at hnot2h
    push Not at hnot2h
    rcases hnot2h with ⟨a, b, c, d, hab, hcd, hno⟩
    exact ⟨a, b, c, d, hab, hcd, fun ⟨g, hg, hge⟩ => hno g hg hge⟩
  rcases hex_pairs with ⟨a, b, c, d, hab, hcd, hno_g⟩
  -- Symmetric pair-orbit adjacency matrix A.
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => if ∃ g ∈ G, ({g a, g b} : Finset (Fin n)) = {i, j} then 1 else 0
  have hAsymm : Aᵀ = A := by
    ext i j
    simp only [Matrix.transpose_apply, A, Matrix.of_apply]
    have hpair : ({j, i} : Finset (Fin n)) = {i, j} := Finset.pair_comm j i
    rw [hpair]
  have hA_inv : ∀ g ∈ G, ∀ i j : Fin n, A (g i) (g j) = A i j := by
    intro g hg i j
    simp only [A, Matrix.of_apply]
    have hiff : (∃ k ∈ G, ({k a, k b} : Finset (Fin n)) = {g i, g j}) ↔
        (∃ k ∈ G, ({k a, k b} : Finset (Fin n)) = {i, j}) := by
      constructor
      · rintro ⟨k, hk, hkeq⟩
        refine ⟨g⁻¹ * k, G.mul_mem (G.inv_mem hg) hk, ?_⟩
        have him := congrArg (Finset.image (g⁻¹ : Equiv.Perm (Fin n))) hkeq
        simpa [Finset.image_insert, Finset.image_singleton, Equiv.Perm.mul_apply] using him
      · rintro ⟨k, hk, hkeq⟩
        refine ⟨g * k, G.mul_mem hg hk, ?_⟩
        have him := congrArg (Finset.image (g : Equiv.Perm (Fin n))) hkeq
        simpa [Finset.image_insert, Finset.image_singleton, Equiv.Perm.mul_apply] using him
    by_cases h : ∃ k ∈ G, ({k a, k b} : Finset (Fin n)) = {i, j}
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hc => h (hiff.mp hc)), ite_eq_right h]
  have hA_comm : ∀ g ∈ G, ∀ v : Fin n → ℝ, A.mulVec (permAct g v) = permAct g (A.mulVec v) := by
    intro g hg v
    ext i
    simp only [Matrix.mulVec, dotProduct, permAct]
    calc
      ∑ j : Fin n, A i j * v (g⁻¹ j)
          = ∑ j : Fin n, A i (g j) * v j := by
            have := Equiv.sum_comp g (fun j => A i j * v (g⁻¹ j))
            simpa using this.symm
      _ = ∑ j : Fin n, A (g⁻¹ i) j * v j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hAeq : A i (g j) = A (g⁻¹ i) j := by
              have := hA_inv g hg (g⁻¹ i) j
              simpa using this
            rw [hAeq]
  -- A is k-regular by transitivity.
  let i₀ : Fin n := ⟨0, by omega⟩
  let degA : ℝ := ∑ j : Fin n, A i₀ j
  have hA_ones : A.mulVec (onesReal n) = degA • onesReal n := by
    ext i
    simp only [Matrix.mulVec, dotProduct, onesReal, mul_one, Pi.smul_apply, smul_eq_mul, degA]
    rcases htrans i₀ i with ⟨g, hg, hgi⟩
    rw [← hgi]
    calc
      ∑ j : Fin n, A (g i₀) j = ∑ j : Fin n, A (g i₀) (g j) :=
        (Equiv.sum_comp g (fun j => A (g i₀) j)).symm
      _ = ∑ j : Fin n, A i₀ j := Finset.sum_congr rfl fun j _ => hA_inv g hg i₀ j
  have hA_pres : ∀ v ∈ sumZeroSubspace n, A.mulVec v ∈ sumZeroSubspace n := by
    intro v hv
    change ∑ i : Fin n, (A.mulVec v) i = 0
    rw [← dot_onesReal, dot_mulVec_symm hAsymm, hA_ones, dot_smul_right, dot_onesReal]
    have hv0 : ∑ i : Fin n, v i = 0 := hv
    rw [hv0, mul_zero]
  -- A is nonscalar on sumZeroSubspace n.
  have hA_ab : A a b = 1 := by
    simp only [A, Matrix.of_apply]
    rw [ite_eq_left ⟨1, G.one_mem, by simp⟩]
  have hA_cd : A c d = 0 := by
    simp only [A, Matrix.of_apply]
    rw [ite_eq_right hno_g]
  have hA_nonscalar : ∀ lam : ℝ, ∃ v ∈ sumZeroSubspace n, A.mulVec v ≠ lam • v := by
    intro lam
    by_contra hall
    push Not at hall
    have hhn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcoeff : ∀ i j : Fin n, i ≠ j → A i j = (degA - lam) / (n : ℝ) := by
      intro i j hij
      let ej0 : Fin n → ℝ := stdBasisReal j - ((1 : ℝ) / (n : ℝ)) • onesReal n
      have hej0_sz : ej0 ∈ sumZeroSubspace n := by
        change ∑ k : Fin n, (stdBasisReal j k - (1 / (n : ℝ)) * 1) = 0
        rw [Finset.sum_sub_distrib]
        simp only [stdBasisReal, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, mul_one,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hhn0]
        ring
      have hAej0 : A.mulVec ej0 = lam • ej0 := hall ej0 hej0_sz
      have hA_std : A.mulVec (stdBasisReal j) =
          lam • stdBasisReal j + ((degA - lam) / (n : ℝ)) • onesReal n := by
        have h1 : A.mulVec ej0 = A.mulVec (stdBasisReal j) - ((1 : ℝ) / (n : ℝ)) • A.mulVec (onesReal n) := by
          simp only [ej0, Matrix.mulVec_sub, Matrix.mulVec_smul]
        rw [h1, hA_ones, smul_smul] at hAej0
        ext k
        have hk := congrFun hAej0 k
        simp only [ej0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, onesReal, mul_one] at hk ⊢
        field_simp [hhn0] at hk ⊢
        linarith
      have hi_eq := congrFun hA_std i
      have hAij : (A.mulVec (stdBasisReal j)) i = A i j := by
        simp only [Matrix.mulVec, dotProduct, stdBasisReal]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hAij] at hi_eq
      simpa [stdBasisReal, Pi.single_eq_of_ne hij, onesReal] using hi_eq
    have h1 := hcoeff a b hab
    have h2 := hcoeff c d hcd
    rw [hA_ab] at h1
    rw [hA_cd] at h2
    linarith
  -- Apply Rayleigh quotient to get an eigenvalue lam and nonzero eigenspace E ⊂ 1^⊥.
  obtain ⟨lam, v₀, hv₀_sz, hv₀_ne, hv₀_eig⟩ := exists_real_eigenvalue_on_sumZero hn hAsymm hA_pres
  let E : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {v | v ∈ sumZeroSubspace n ∧ A.mulVec v = lam • v}
      add_mem' := fun {x y} hx hy =>
        ⟨(sumZeroSubspace n).add_mem hx.1 hy.1, by rw [Matrix.mulVec_add, hx.2, hy.2, smul_add]⟩
      zero_mem' := ⟨(sumZeroSubspace n).zero_mem, by simp⟩
      smul_mem' := fun r {x} hx =>
        ⟨(sumZeroSubspace n).smul_mem r hx.1, by rw [Matrix.mulVec_smul, hx.2, smul_comm]⟩ }
  refine ⟨E, fun _ hv => hv.1, ?_, ?_, ?_⟩
  · intro hbot
    have hv₀E : v₀ ∈ E := ⟨hv₀_sz, hv₀_eig⟩
    rw [hbot, Submodule.mem_bot] at hv₀E
    exact hv₀_ne hv₀E
  · intro htop
    rcases hA_nonscalar lam with ⟨v, hv_sz, hv_ne⟩
    have hvE : v ∈ E := htop ▸ hv_sz
    exact hv_ne hvE.2
  · intro g hg v hv
    refine ⟨?_, ?_⟩
    · change ∑ i : Fin n, permAct g v i = 0
      rw [sum_permAct]; exact hv.1
    · rw [hA_comm g hg v, hv.2, permAct_smul]

/-- **Exact equivalence**: for a transitive group `G ≤ S_n` (`n ≥ 2`), `G` is 2-homogeneous
if and only if `1^⊥` is `ℝ`-irreducible under `G`. -/
theorem isTwoHomogeneous_iff_isIrreducibleOnSumZero (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) :
    IsTwoHomogeneous G ↔ IsIrreducibleOnSumZero G := by
  constructor
  · exact isIrreducibleOnSumZero_of_isTwoHomogeneous hn htrans
  · intro hirred
    by_contra hnot2h
    obtain ⟨E, hE_le, hE_bot, hE_top, hE_inv⟩ :=
      exists_proper_invariant_subspace_of_not_isTwoHomogeneous hn htrans hnot2h
    rcases hirred E hE_le hE_inv with h | h
    · exact hE_bot h
    · exact hE_top h

end SpectralEigenspace

section KroneckerDensity

variable {n : ℕ}

/-- Every submodule `E ≤ ℝ^n` is topologically closed (kernel of `I - P_E`). -/
theorem isClosed_submodule_fin (E : Submodule ℝ (Fin n → ℝ)) : IsClosed (E : Set (Fin n → ℝ)) := by
  set P := realSubspaceProjMat E
  have hEq : (E : Set (Fin n → ℝ)) = {x | P.mulVec x = x} := by
    ext x
    constructor
    · exact realSubspaceProjMat_mulVec_eq_self E
    · intro h; rw [← h]; exact realSubspaceProjMat_mulVec_mem E x
  rw [hEq]
  have hcontP : Continuous (fun x : Fin n → ℝ => P.mulVec x) := by
    refine continuous_pi fun i => ?_
    unfold Matrix.mulVec dotProduct
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  exact isClosed_eq hcontP continuous_id

/-- **Kronecker's density criterion (100% unconditional elementary proof!)**:
Let `E ≤ ℝ^n` be a subspace and `M ≤ ℝ^n` an additive subgroup contained in `E`.
If the only vector `u ∈ E` pairing integrally with every `x ∈ M` is `u = 0`, then `M` is dense
in `E` (i.e., `E ⊆ closure M`). -/
theorem kronecker_dense_subspace (E : Submodule ℝ (Fin n → ℝ)) (M : AddSubgroup (Fin n → ℝ))
    (hME : (M : Set (Fin n → ℝ)) ⊆ E)
    (hdual : ∀ u ∈ E, (∀ x ∈ M, ∃ k : ℤ, dot u x = (k : ℝ)) → u = 0) :
    (E : Set (Fin n → ℝ)) ⊆ closure (M : Set (Fin n → ℝ)) := by
  classical
  set C : Set (Fin n → ℝ) := closure (M : Set (Fin n → ℝ))
  have hC_closed : IsClosed C := isClosed_closure
  have hCE : C ⊆ E := closure_minimal hME (isClosed_submodule_fin E)
  -- C is an additive subgroup of Fin n → ℝ.
  have hC_zero : (0 : Fin n → ℝ) ∈ C := subset_closure M.zero_mem
  have hC_add : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C := by
    intro x hx y hy
    have hsub : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 + p.2) ''
        closure ((M : Set (Fin n → ℝ)) ×ˢ (M : Set (Fin n → ℝ))) ⊆
        closure ((fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 + p.2) ''
          ((M : Set (Fin n → ℝ)) ×ˢ (M : Set (Fin n → ℝ)))) :=
      image_closure_subset_closure_image continuous_add
    have him : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 + p.2) ''
        ((M : Set (Fin n → ℝ)) ×ˢ (M : Set (Fin n → ℝ))) ⊆ (M : Set (Fin n → ℝ)) := by
      rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact M.add_mem ha hb
    have hcl := hsub ⟨(x, y), by rw [closure_prod_eq]; exact ⟨hx, hy⟩, rfl⟩
    exact closure_mono him hcl
  have hC_neg : ∀ x ∈ C, -x ∈ C := by
    intro x hx
    have hsub := image_closure_subset_closure_image (s := (M : Set (Fin n → ℝ))) continuous_neg
    have him : Neg.neg '' (M : Set (Fin n → ℝ)) ⊆ (M : Set (Fin n → ℝ)) := by
      rintro _ ⟨a, ha, rfl⟩; exact M.neg_mem ha
    exact closure_mono him (hsub ⟨x, hx, rfl⟩)
  have hC_sub : ∀ x ∈ C, ∀ y ∈ C, x - y ∈ C := fun x hx y hy => by
    rw [sub_eq_add_neg]; exact hC_add x hx (-y) (hC_neg y hy)
  have hC_nsmul : ∀ (k : ℕ) {x : Fin n → ℝ}, x ∈ C → (k : ℝ) • x ∈ C := by
    intro k x hx
    induction k with
    | zero => simpa using hC_zero
    | succ k ih =>
      rw [Nat.cast_succ, add_smul, one_smul]
      exact hC_add _ ih x hx
  have hC_zsmul : ∀ (m : ℤ) {x : Fin n → ℝ}, x ∈ C → (m : ℝ) • x ∈ C := by
    intro m x hx
    cases m with
    | ofNat k => simpa using hC_nsmul k hx
    | negSucc k =>
      have h1 : ((Int.negSucc k : ℤ) : ℝ) • x = -(((k + 1 : ℕ) : ℝ) • x) := by
        ext i
        simp [Int.cast_negSucc]
        ring
      rw [h1]
      exact hC_neg _ (hC_nsmul (k + 1) hx)
  -- Step 1: Largest vector subspace E₀ ⊆ C, and its orthogonal complement E₁ = E₀^⊥ ∩ E.
  let E₀ : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {v | ∀ t : ℝ, t • v ∈ C}
      add_mem' := fun {a b} ha hb t => by rw [smul_add]; exact hC_add _ (ha t) _ (hb t)
      zero_mem' := fun t => by rw [smul_zero]; exact hC_zero
      smul_mem' := fun r {x} hx t => by rw [smul_smul]; exact hx (t * r) }
  have hE₀_sub_C : (E₀ : Set (Fin n → ℝ)) ⊆ C := fun v hv => by simpa using hv 1
  have hE₀_le_E : E₀ ≤ E := fun v hv => hCE (hE₀_sub_C hv)
  let E₁ : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {v | v ∈ E ∧ ∀ w ∈ E₀, dot v w = 0}
      add_mem' := fun {a b} ha hb =>
        ⟨E.add_mem ha.1 hb.1, fun w hw => by rw [dot_add_left, ha.2 w hw, hb.2 w hw, add_zero]⟩
      zero_mem' := ⟨E.zero_mem, fun _ _ => by simp [dot]⟩
      smul_mem' := fun r {x} hx =>
        ⟨E.smul_mem r hx.1, fun w hw => by rw [dot_smul_left, hx.2 w hw, mul_zero]⟩ }
  -- Every x ∈ E decomposes as x = x₀ + x₁ with x₀ = P_{E₀} x ∈ E₀ and x₁ = x - P_{E₀} x ∈ E₁.
  have hdecomp : ∀ x ∈ E,
      (realSubspaceProjMat E₀).mulVec x ∈ E₀ ∧
      x - (realSubspaceProjMat E₀).mulVec x ∈ E₁ := by
    intro x hx
    refine ⟨realSubspaceProjMat_mulVec_mem E₀ x,
      E.sub_mem hx (hE₀_le_E (realSubspaceProjMat_mulVec_mem E₀ x)), fun w hw => ?_⟩
    rw [dot_sub_left, dot_mulVec_symm (realSubspaceProjMat_transpose E₀),
      realSubspaceProjMat_mulVec_eq_self E₀ hw, sub_self]
  -- Suppose for contradiction E ⊄ C, so E₁ ≠ ⊥.
  by_contra hnot_sub
  have hE₁_ne_bot : E₁ ≠ ⊥ := by
    intro hbot
    apply hnot_sub
    intro x hx
    have ⟨hx0, hx1⟩ := hdecomp x hx
    rw [hbot, Submodule.mem_bot] at hx1
    have hxeq : x = (realSubspaceProjMat E₀).mulVec x := sub_eq_zero.mp hx1
    rw [hxeq]
    exact hE₀_sub_C hx0
  let C₁ : Set (Fin n → ℝ) := C ∩ (E₁ : Set (Fin n → ℝ))
  have hC₁_closed : IsClosed C₁ := hC_closed.inter (isClosed_submodule_fin E₁)
  have hC₁_sub : ∀ x ∈ C₁, ∀ y ∈ C₁, x - y ∈ C₁ := fun x hx y hy =>
    ⟨hC_sub x hx.1 y hy.1, E₁.sub_mem hx.2 hy.2⟩
  have hC₁_add : ∀ x ∈ C₁, ∀ y ∈ C₁, x + y ∈ C₁ := fun x hx y hy =>
    ⟨hC_add x hx.1 y hy.1, E₁.add_mem hx.2 hy.2⟩
  have hC₁_zsmul : ∀ (m : ℤ) {x : Fin n → ℝ}, x ∈ C₁ → (m : ℝ) • x ∈ C₁ := fun m x hx =>
    ⟨hC_zsmul m hx.1, E₁.smul_mem (m : ℝ) hx.2⟩
  have hC_proj_C₁ : ∀ x ∈ C, x - (realSubspaceProjMat E₀).mulVec x ∈ C₁ := by
    intro x hx
    have ⟨hx0, hx1⟩ := hdecomp x (hCE hx)
    exact ⟨hC_sub x hx _ (hE₀_sub_C hx0), hx1⟩
  -- Step 2: Discreteness of C₁ at 0 by compactness of the unit sphere S₁ ⊂ E₁.
  have hC₁_disc : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ C₁, x ≠ 0 → δ ≤ normSq x := by
    by_contra hnot_disc
    push Not at hnot_disc
    have hex_seq : ∀ k : ℕ, ∃ x ∈ C₁, x ≠ 0 ∧ normSq x < (1 / ((k : ℝ) + 1)) ^ 2 := by
      intro k
      have hpos : (0 : ℝ) < (1 / ((k : ℝ) + 1)) ^ 2 := by positivity
      exact hnot_disc _ hpos
    choose x hxC₁ hxne hxlt using hex_seq
    let s : ℕ → ℝ := fun k => Real.sqrt (normSq (x k))
    have hs_pos : ∀ k, 0 < s k := fun k => Real.sqrt_pos.mpr ((normSq_pos_iff _).mpr (hxne k))
    have hs_lt : ∀ k, s k < 1 / ((k : ℝ) + 1) := by
      intro k
      have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      rw [← Real.sqrt_sq hpos]
      exact Real.sqrt_lt_sqrt (normSq_nonneg _) (hxlt k)
    let u : ℕ → Fin n → ℝ := fun k => (s k)⁻¹ • x k
    let S₁ : Set (Fin n → ℝ) := {v | v ∈ E₁ ∧ normSq v = 1}
    have hcont_ns : Continuous (fun v : Fin n → ℝ => normSq v) := by
      unfold normSq dot
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
    have hS₁_closed : IsClosed S₁ :=
      (isClosed_submodule_fin E₁).inter (isClosed_eq hcont_ns continuous_const)
    have hS₁_sub_ball : S₁ ⊆ Metric.closedBall (0 : Fin n → ℝ) 1 := by
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hsq : v i * v i ≤ normSq v := by
        unfold normSq dot
        exact Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
      rw [hv.2] at hsq
      rw [Real.norm_eq_abs]
      nlinarith [sq_abs (v i)]
    have hS₁_bdd : Bornology.IsBounded S₁ :=
      (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset hS₁_sub_ball
    have hu_mem : ∀ k, u k ∈ S₁ := by
      intro k
      refine ⟨E₁.smul_mem _ (hxC₁ k).2, ?_⟩
      rw [show u k = (s k)⁻¹ • x k from rfl, normSq_smul, inv_pow,
        Real.sq_sqrt (normSq_nonneg _), inv_mul_cancel₀ (ne_of_gt ((normSq_pos_iff _).mpr (hxne k)))]
    obtain ⟨v, hv_cl, φ, hφ_mono, hφ_tendsto⟩ := tendsto_subseq_of_bounded hS₁_bdd hu_mem
    have hv_mem : v ∈ S₁ := by rw [hS₁_closed.closure_eq] at hv_cl; exact hv_cl
    -- Show ∀ t : ℝ, t • v ∈ C, whence v ∈ E₀ ∩ E₁ = {0}, contradicting normSq v = 1!
    have hv_in_E₀ : v ∈ E₀ := by
      intro t
      let m : ℕ → ℤ := fun k => ⌊t / s (φ k)⌋
      let seq : ℕ → Fin n → ℝ := fun k => (m k : ℝ) • x (φ k)
      have hseq_C : ∀ k, seq k ∈ C := fun k => hC_zsmul (m k) (hxC₁ (φ k)).1
      have hseq_eq : ∀ k, seq k = ((m k : ℝ) * s (φ k)) • u (φ k) := by
        intro k
        simp only [seq, u, smul_smul]
        congr 1
        field_simp [ne_of_gt (hs_pos (φ k))]
      have hcoeff_tendsto : Tendsto (fun k => (m k : ℝ) * s (φ k)) atTop (nhds t) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun k hk => ?_⟩
        rw [Real.dist_eq]
        have hfl1 : (m k : ℝ) ≤ t / s (φ k) := Int.floor_le (t / s (φ k))
        have hfl2 : t / s (φ k) - 1 < (m k : ℝ) := Int.sub_one_lt_floor (t / s (φ k))
        have hs_p := hs_pos (φ k)
        have hmul1 : (m k : ℝ) * s (φ k) ≤ t := by
          have := mul_le_mul_of_nonneg_right hfl1 (le_of_lt hs_p)
          rwa [div_mul_cancel₀ _ (ne_of_gt hs_p)] at this
        have hmul2 : t - s (φ k) < (m k : ℝ) * s (φ k) := by
          have := mul_lt_mul_of_pos_right hfl2 hs_p
          rwa [sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hs_p)] at this
        have habs : |(m k : ℝ) * s (φ k) - t| < s (φ k) := by
          rw [abs_lt]; constructor <;> linarith
        have hφ_ge : N ≤ φ k := le_trans hk (hφ_mono.id_le k)
        have hinv_le : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
          gcongr
        exact lt_trans (lt_trans habs (hs_lt (φ k))) (lt_of_le_of_lt hinv_le hN)
      have hseq_tendsto : Tendsto seq atTop (nhds (t • v)) := by
        have hfun : seq = fun k => ((m k : ℝ) * s (φ k)) • u (φ k) := funext hseq_eq
        rw [hfun]
        exact hcoeff_tendsto.smul hφ_tendsto
      exact hC_closed.mem_of_tendsto hseq_tendsto (Eventually.of_forall hseq_C)
    have hv0 : dot v v = 0 := hv_mem.1.2 v hv_in_E₀
    have : normSq v = 0 := hv0
    linarith [hv_mem.2]
  rcases hC₁_disc with ⟨δ, hδ_pos, hδ⟩
  -- Step 3: Either span C₁ ⊊ E₁ or span C₁ = E₁.
  by_cases hspan : Submodule.span ℝ C₁ = E₁
  · -- Subcase B: span C₁ = E₁. Pick a basis of E₁ inside C₁.
    obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ C₁
    have hb_fin : b.Finite := hb_li.setFinite
    let : Fintype b := hb_fin.fintype
    have hb_span_E₁ : Submodule.span ℝ b = E₁ := hb_span.trans hspan
    -- Construct a Module.Basis of E₁ indexed by `b`.
    let bVec : b → E₁ := fun j => ⟨j.1, (hb_sub j.2).2⟩
    have hbVec_li : LinearIndependent ℝ bVec := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hval : ∑ j : b, g j • (j.1 : Fin n → ℝ) = 0 := by
        have := congrArg Subtype.val hg
        simpa [AddSubmonoidClass.coe_finsetSum, bVec] using this
      exact Fintype.linearIndependent_iff.mp hb_li g hval
    have hbVec_span : ⊤ ≤ Submodule.span ℝ (Set.range bVec) := by
      intro x _
      have hx_span : x.1 ∈ Submodule.span ℝ b := by rw [hb_span_E₁]; exact x.2
      refine Submodule.span_induction (p := fun y hy =>
        ∀ (hyE : y ∈ E₁), (⟨y, hyE⟩ : E₁) ∈ Submodule.span ℝ (Set.range bVec))
        ?_ ?_ ?_ ?_ hx_span x.2
      · intro y hy hyE
        exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
      · intro _; exact Submodule.zero_mem _
      · intro y₁ y₂ hy₁ hy₂ ih₁ ih₂ hy12
        have h1 : y₁ ∈ E₁ := by rw [← hb_span_E₁]; exact hy₁
        have h2 : y₂ ∈ E₁ := by rw [← hb_span_E₁]; exact hy₂
        exact Submodule.add_mem _ (ih₁ h1) (ih₂ h2)
      · intro r y hy ih hry
        have h1 : y ∈ E₁ := by rw [← hb_span_E₁]; exact hy
        exact Submodule.smul_mem _ r (ih h1)
    let bas : Module.Basis b ℝ E₁ := Module.Basis.mk hbVec_li hbVec_span
    -- Since E₁ ≠ ⊥, b is nonempty.
    have hb_ne : Nonempty b := by
      by_contra hne
      have : IsEmpty b := not_nonempty_iff.mp hne
      apply hE₁_ne_bot
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hrepr := bas.sum_repr ⟨v, hv⟩
      have h0 : (⟨v, hv⟩ : E₁) = 0 := by
        rw [← hrepr]
        exact Finset.sum_eq_zero fun j _ => (IsEmpty.false j).elim
      exact congrArg Subtype.val h0
    rcases hb_ne with ⟨j₀⟩
    -- Define lattice L₀ = ∑ ℤ • b_j ⊆ C₁ and compact fundamental cube K.
    let L₀ : Set (Fin n → ℝ) := {y | ∃ a : b → ℤ, y = ∑ j : b, (a j : ℝ) • (j.1 : Fin n → ℝ)}
    have hL₀_sub_C₁ : L₀ ⊆ C₁ := by
      rintro _ ⟨a, rfl⟩
      have hsum_mem : ∀ s : Finset b, ∑ j ∈ s, (a j : ℝ) • (j.1 : Fin n → ℝ) ∈ C₁ := by
        intro s
        induction s using Finset.induction with
        | empty => simp; exact ⟨hC_zero, E₁.zero_mem⟩
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj]
          exact hC₁_add _ (hC₁_zsmul (a j) (hb_sub j.2)) _ ih
      exact hsum_mem Finset.univ
    have hL₀_sub : ∀ x ∈ L₀, ∀ y ∈ L₀, x - y ∈ L₀ := by
      rintro _ ⟨a₁, rfl⟩ _ ⟨a₂, rfl⟩
      refine ⟨fun j => a₁ j - a₂ j, ?_⟩
      simp_rw [Int.cast_sub, sub_smul, Finset.sum_sub_distrib]
    have hL₀_nsmul : ∀ (k : ℕ) {x : Fin n → ℝ}, x ∈ L₀ → (k : ℝ) • x ∈ L₀ := by
      rintro k _ ⟨a, rfl⟩
      refine ⟨fun j => (k : ℤ) * a j, ?_⟩
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp [smul_smul]
    let evalCube : (b → ℝ) → (Fin n → ℝ) := fun t => ∑ j : b, t j • (j.1 : Fin n → ℝ)
    let cube : Set (b → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
    let K : Set (Fin n → ℝ) := evalCube '' cube
    have hK_compact : IsCompact K := by
      have hcube : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
      have hcont : Continuous evalCube :=
        continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const
      exact hcube.image hcont
    -- C₁ ∩ K is finite because every point of C₁ is isolated by distance √δ!
    have hCK_fin : (C₁ ∩ K).Finite := by
      have hCK_compact : IsCompact (C₁ ∩ K) := hK_compact.inter_left hC₁_closed
      let U : (Fin n → ℝ) → Set (Fin n → ℝ) := fun p => {y | normSq (y - p) < δ}
      have hU_open : ∀ p, IsOpen (U p) := by
        intro p
        have hcont : Continuous (fun y : Fin n → ℝ => normSq (y - p)) := by
          unfold normSq dot
          exact continuous_finsetSum _ fun i _ =>
            ((continuous_apply i).sub continuous_const).mul
              ((continuous_apply i).sub continuous_const)
        exact isOpen_lt hcont continuous_const
      have hU_cover : C₁ ∩ K ⊆ ⋃ p ∈ C₁ ∩ K, U p := by
        intro p hp
        exact Set.mem_biUnion hp (by change normSq (p - p) < δ; simp [normSq, dot, hδ_pos])
      obtain ⟨F, hF_sub, hF_fin, hF_cover⟩ := hCK_compact.elim_finite_subcover_image
        (fun p _ => hU_open p) hU_cover
      have hsub_F : C₁ ∩ K ⊆ F := by
        intro y hy
        have hmem := hF_cover hy
        rw [Set.mem_iUnion₂] at hmem
        rcases hmem with ⟨p, hpF, hyp⟩
        have hpC₁ : p ∈ C₁ := (hF_sub hpF).1
        have heq : y = p := by
          by_contra hne
          have hge : δ ≤ normSq (y - p) := hδ (y - p) (hC₁_sub y hy.1 p hpC₁) (sub_ne_zero.mpr hne)
          have hlt : normSq (y - p) < δ := hyp
          linarith
        rwa [heq]
      exact hF_fin.subset hsub_F
    -- Fractional-part representative in C₁ ∩ K for every x ∈ C₁.
    let coeff (x : Fin n → ℝ) (hx : x ∈ E₁) : b → ℝ := fun j => bas.repr ⟨x, hx⟩ j
    have hcoeff_sum : ∀ x (hx : x ∈ E₁), x = ∑ j : b, coeff x hx j • (j.1 : Fin n → ℝ) := by
      intro x hx
      have h1 := congrArg Subtype.val (bas.sum_repr ⟨x, hx⟩)
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      simpa [coeff, bas, bVec] using h1.symm
    let fracRep (x : Fin n → ℝ) (hx : x ∈ E₁) : Fin n → ℝ :=
      ∑ j : b, (coeff x hx j - (⌊coeff x hx j⌋ : ℝ)) • (j.1 : Fin n → ℝ)
    have hfrac_diff_L₀ : ∀ x (hx : x ∈ E₁), x - fracRep x hx ∈ L₀ := by
      intro x hx
      refine ⟨fun j => ⌊coeff x hx j⌋, ?_⟩
      have hx_eq := hcoeff_sum x hx
      calc
        x - fracRep x hx
            = (∑ j : b, coeff x hx j • (j.1 : Fin n → ℝ)) -
                ∑ j : b, (coeff x hx j - (⌊coeff x hx j⌋ : ℝ)) • (j.1 : Fin n → ℝ) := by
              rw [← hx_eq]
        _ = ∑ j : b, (⌊coeff x hx j⌋ : ℝ) • (j.1 : Fin n → ℝ) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ => by rw [← sub_smul]; congr 1; ring
    have hfrac_mem_CK : ∀ x (hx : x ∈ C₁), fracRep x hx.2 ∈ C₁ ∩ K := by
      intro x hx
      have hdiff_C₁ : x - fracRep x hx.2 ∈ C₁ := hL₀_sub_C₁ (hfrac_diff_L₀ x hx.2)
      have hfrac_C₁ : fracRep x hx.2 ∈ C₁ := by
        have : fracRep x hx.2 = x - (x - fracRep x hx.2) := by abel
        rw [this]
        exact hC₁_sub x hx _ hdiff_C₁
      have hfrac_K : fracRep x hx.2 ∈ K := by
        refine ⟨fun j => coeff x hx.2 j - (⌊coeff x hx.2 j⌋ : ℝ), ?_, rfl⟩
        intro j _
        exact ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩
      exact ⟨hfrac_C₁, hfrac_K⟩
    -- Pigeonhole + factorial gives N = (#(C₁ ∩ K))! > 0 with N • x ∈ L₀ for EVERY x ∈ C₁!
    let F : Finset (Fin n → ℝ) := hCK_fin.toFinset
    let N : ℕ := F.card.factorial
    have hN_pos : 0 < N := Nat.factorial_pos F.card
    have hN_mul_L₀ : ∀ x ∈ C₁, (N : ℝ) • x ∈ L₀ := by
      intro x hx
      let f : Fin (F.card + 1) → F := fun k =>
        ⟨fracRep ((k.1 : ℝ) • x) (E₁.smul_mem _ hx.2),
          hCK_fin.mem_toFinset.mpr (hfrac_mem_CK ((k.1 : ℝ) • x) ⟨hC_nsmul k.1 hx.1, E₁.smul_mem _ hx.2⟩)⟩
      have hlt : Fintype.card F < Fintype.card (Fin (F.card + 1)) := by simp
      obtain ⟨k₁, k₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
      have hval_eq : fracRep ((k₁.1 : ℝ) • x) (E₁.smul_mem _ hx.2) =
          fracRep ((k₂.1 : ℝ) • x) (E₁.smul_mem _ hx.2) := congrArg Subtype.val hfeq
      have hnat_ne : k₁.1 ≠ k₂.1 := fun h => hne (Fin.ext h)
      have hex_diff : ∃ m : ℕ, 0 < m ∧ m ≤ F.card ∧ (m : ℝ) • x ∈ L₀ := by
        rcases lt_or_gt_of_ne hnat_ne with h12 | h21
        · refine ⟨k₂.1 - k₁.1, by omega, by omega, ?_⟩
          have hd1 := hfrac_diff_L₀ ((k₂.1 : ℝ) • x) (E₁.smul_mem _ hx.2)
          have hd2 := hfrac_diff_L₀ ((k₁.1 : ℝ) • x) (E₁.smul_mem _ hx.2)
          have hsub := hL₀_sub _ hd1 _ hd2
          have heq : ((k₂.1 : ℝ) • x - fracRep ((k₂.1 : ℝ) • x) (E₁.smul_mem _ hx.2)) -
              ((k₁.1 : ℝ) • x - fracRep ((k₁.1 : ℝ) • x) (E₁.smul_mem _ hx.2)) =
              ((k₂.1 - k₁.1 : ℕ) : ℝ) • x := by
            rw [hval_eq, Nat.cast_sub (le_of_lt h12), sub_smul]
            abel
          rwa [heq] at hsub
        · refine ⟨k₁.1 - k₂.1, by omega, by omega, ?_⟩
          have hd1 := hfrac_diff_L₀ ((k₁.1 : ℝ) • x) (E₁.smul_mem _ hx.2)
          have hd2 := hfrac_diff_L₀ ((k₂.1 : ℝ) • x) (E₁.smul_mem _ hx.2)
          have hsub := hL₀_sub _ hd1 _ hd2
          have heq : ((k₁.1 : ℝ) • x - fracRep ((k₁.1 : ℝ) • x) (E₁.smul_mem _ hx.2)) -
              ((k₂.1 : ℝ) • x - fracRep ((k₂.1 : ℝ) • x) (E₁.smul_mem _ hx.2)) =
              ((k₁.1 - k₂.1 : ℕ) : ℝ) • x := by
            rw [hval_eq, Nat.cast_sub (le_of_lt h21), sub_smul]
            abel
          rwa [heq] at hsub
      rcases hex_diff with ⟨m, hm_pos, hm_le, hm_mem⟩
      have hdvd : m ∣ N := Nat.dvd_factorial hm_pos hm_le
      rcases hdvd with ⟨q, hq⟩
      have hN_eq : (N : ℝ) • x = (q : ℝ) • ((m : ℝ) • x) := by
        rw [smul_smul, ← Nat.cast_mul, mul_comm q m, ← hq]
      rw [hN_eq]
      exact hL₀_nsmul q hm_mem
    -- Construct dual vector u₁ ∈ E₁ with ⟨u₁, b j₀⟩ = 1 and ⟨u₁, b j⟩ = 0 for j ≠ j₀.
    let U' : Submodule ℝ (Fin n → ℝ) :=
      Submodule.span ℝ {y : Fin n → ℝ | ∃ j : b, j ≠ j₀ ∧ y = j.1}
    have hU'_le_E₁ : U' ≤ E₁ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, _, rfl⟩
      exact (hb_sub j.2).2
    have hj₀_not_U' : (j₀.1 : Fin n → ℝ) ∉ U' := by
      intro hmem
      have hmem' : (j₀.1 : Fin n → ℝ) ∈ Submodule.span ℝ ((fun j : b => j.1) '' {j : b | j ≠ j₀}) := by
        convert hmem using 2
        ext y
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
      have hnot := hb_li.notMem_span_image (s := {j : b | j ≠ j₀}) (x := j₀) (by simp)
      exact hnot hmem'
    let v : Fin n → ℝ := j₀.1 - (realSubspaceProjMat U').mulVec j₀.1
    have hv_E₁ : v ∈ E₁ := E₁.sub_mem (hb_sub j₀.2).2 (hU'_le_E₁ (realSubspaceProjMat_mulVec_mem U' j₀.1))
    have hv_ne : v ≠ 0 := by
      intro h0
      have heq : (j₀.1 : Fin n → ℝ) = (realSubspaceProjMat U').mulVec j₀.1 := sub_eq_zero.mp h0
      rw [heq] at hj₀_not_U'
      exact hj₀_not_U' (realSubspaceProjMat_mulVec_mem U' j₀.1)
    have hv_orth_U' : ∀ w ∈ U', dot v w = 0 := by
      intro w hw
      simp only [v, dot_sub_left, dot_mulVec_symm (realSubspaceProjMat_transpose U'),
        realSubspaceProjMat_mulVec_eq_self U' hw, sub_self]
    have hv_dot_j0 : dot v j₀.1 = normSq v := by
      have hj0_eq : (j₀.1 : Fin n → ℝ) = v + (realSubspaceProjMat U').mulVec j₀.1 := by
        simp only [v]; abel
      conv_lhs => rw [hj0_eq]
      rw [dot_add_right, hv_orth_U' _ (realSubspaceProjMat_mulVec_mem U' j₀.1), add_zero]
      rfl
    have hnsv_pos : 0 < normSq v := (normSq_pos_iff v).mpr hv_ne
    let u₁ : Fin n → ℝ := (normSq v)⁻¹ • v
    have hu₁_E₁ : u₁ ∈ E₁ := E₁.smul_mem _ hv_E₁
    have hu₁_j0 : dot u₁ j₀.1 = 1 := by
      rw [show u₁ = (normSq v)⁻¹ • v from rfl, dot_smul_left, hv_dot_j0,
        inv_mul_cancel₀ (ne_of_gt hnsv_pos)]
    have hu₁_ne : ∀ j : b, j ≠ j₀ → dot u₁ j.1 = 0 := by
      intro j hj
      rw [show u₁ = (normSq v)⁻¹ • v from rfl, dot_smul_left,
        hv_orth_U' j.1 (Submodule.subset_span ⟨j, hj, rfl⟩), mul_zero]
    -- Scale u = N • u₁ ∈ E₁ \ {0}: pairs integrally with every x ∈ M!
    let u : Fin n → ℝ := (N : ℝ) • u₁
    have hu_E₁ : u ∈ E₁ := E₁.smul_mem _ hu₁_E₁
    have hu_ne : u ≠ 0 := by
      intro h0
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN_pos)
      have hu₁0 : u₁ = 0 := (smul_eq_zero.mp h0).resolve_left hNne
      rw [hu₁0] at hu₁_j0
      simp [dot] at hu₁_j0
    have hu_int : ∀ x ∈ M, ∃ k : ℤ, dot u x = (k : ℝ) := by
      intro x hx
      have hxC : x ∈ C := subset_closure hx
      have hx0_mem : (realSubspaceProjMat E₀).mulVec x ∈ E₀ := realSubspaceProjMat_mulVec_mem E₀ x
      have hx1_mem : x - (realSubspaceProjMat E₀).mulVec x ∈ C₁ := hC_proj_C₁ x hxC
      have hNx1 : (N : ℝ) • (x - (realSubspaceProjMat E₀).mulVec x) ∈ L₀ := hN_mul_L₀ _ hx1_mem
      rcases hNx1 with ⟨a, ha⟩
      refine ⟨a j₀, ?_⟩
      have hdot_x0 : dot u ((realSubspaceProjMat E₀).mulVec x) = 0 := hu_E₁.2 _ hx0_mem
      have hx_eq : x = (realSubspaceProjMat E₀).mulVec x + (x - (realSubspaceProjMat E₀).mulVec x) := by abel
      calc
        dot u x = dot u ((realSubspaceProjMat E₀).mulVec x) +
            dot u (x - (realSubspaceProjMat E₀).mulVec x) := by
              conv_lhs => rw [hx_eq]; rw [dot_add_right]
        _ = dot u₁ ((N : ℝ) • (x - (realSubspaceProjMat E₀).mulVec x)) := by
              rw [hdot_x0, zero_add, show u = (N : ℝ) • u₁ from rfl, dot_smul_left, dot_smul_right]
        _ = dot u₁ (∑ j : b, (a j : ℝ) • (j.1 : Fin n → ℝ)) := by rw [ha]
        _ = ∑ j : b, (a j : ℝ) * dot u₁ j.1 := by
              rw [dot_sum_right]
              exact Finset.sum_congr rfl fun j _ => dot_smul_right _ _ _
        _ = (a j₀ : ℝ) := by
              rw [Finset.sum_eq_single j₀]
              · rw [hu₁_j0, mul_one]
              · intro j _ hj; rw [hu₁_ne j hj, mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
    exact hu_ne (hdual u hu_E₁.1 hu_int)
  · -- Subcase A: U = span C₁ ⊊ E₁. Pick nonzero u ∈ E₁ orthogonal to U!
    set U := Submodule.span ℝ C₁
    have hU_le_E₁ : U ≤ E₁ := Submodule.span_le.mpr fun _ hx => hx.2
    have hex_v : ∃ v ∈ E₁, v ∉ U := by
      by_contra hall
      push Not at hall
      exact hspan (le_antisymm hU_le_E₁ hall)
    rcases hex_v with ⟨v, hvE₁, hvU⟩
    let u : Fin n → ℝ := v - (realSubspaceProjMat U).mulVec v
    have hu_E₁ : u ∈ E₁ := E₁.sub_mem hvE₁ (hU_le_E₁ (realSubspaceProjMat_mulVec_mem U v))
    have hu_ne : u ≠ 0 := by
      intro h0
      have heq : v = (realSubspaceProjMat U).mulVec v := sub_eq_zero.mp h0
      rw [heq] at hvU
      exact hvU (realSubspaceProjMat_mulVec_mem U v)
    have hu_orth_C₁ : ∀ y ∈ C₁, dot u y = 0 := by
      intro y hy
      have hyU : y ∈ U := Submodule.subset_span hy
      simp only [u, dot_sub_left, dot_mulVec_symm (realSubspaceProjMat_transpose U),
        realSubspaceProjMat_mulVec_eq_self U hyU, sub_self]
    have hu_int : ∀ x ∈ M, ∃ k : ℤ, dot u x = (k : ℝ) := by
      intro x hx
      refine ⟨0, ?_⟩
      have hxC : x ∈ C := subset_closure hx
      have hx0_mem : (realSubspaceProjMat E₀).mulVec x ∈ E₀ := realSubspaceProjMat_mulVec_mem E₀ x
      have hx1_mem : x - (realSubspaceProjMat E₀).mulVec x ∈ C₁ := hC_proj_C₁ x hxC
      have hx_eq : x = (realSubspaceProjMat E₀).mulVec x + (x - (realSubspaceProjMat E₀).mulVec x) := by abel
      conv_lhs => rw [hx_eq]
      rw [dot_add_right, hu_E₁.2 _ hx0_mem, hu_orth_C₁ _ hx1_mem, add_zero, Int.cast_zero]
    exact hu_ne (hdual u hu_E₁.1 hu_int)

end KroneckerDensity

section IrrationalPrimitiveBranch

variable {n : ℕ}

/-- If `1^⊥` has no nonzero proper rational `G`-invariant subspace, then no proper `G`-invariant
real subspace `U ⊊ 1^⊥` contains a nonzero rational vector. -/
theorem no_nonzero_rat_in_proper_invariant
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hno_rat : ∀ V : Submodule ℝ (Fin n → ℝ),
      V ≤ sumZeroSubspace n → V ≠ ⊥ → V ≠ sumZeroSubspace n →
      IsRationalSubspace V → ¬ IsInvariantSubspace G V)
    {U : Submodule ℝ (Fin n → ℝ)}
    (hU_le : U ≤ sumZeroSubspace n) (hU_ne_top : U ≠ sumZeroSubspace n)
    (hU_inv : IsInvariantSubspace G U) :
    ∀ q : Fin n → ℚ, ratCastVec q ∈ U → q = 0 := by
  intro q hqU
  by_contra hq_ne
  let VQ : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ {r | ∃ g ∈ G, permAct g q = r}
  let V : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ)))
  have hVQ_in_U : ∀ r ∈ VQ, ratCastVec r ∈ U := by
    intro r hr
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨g, hg, rfl⟩
      rw [permAct_ratCastVec]
      exact hU_inv g hg _ hqU
    · rw [ratCastVec_zero]; exact U.zero_mem
    · intro x y _ _ hx hy; rw [ratCastVec_add]; exact U.add_mem hx hy
    · intro c x _ hx; rw [ratCastVec_smul]; exact U.smul_mem (c : ℝ) hx
  have hV_le_U : V ≤ U := by
    rw [Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    exact hVQ_in_U r hr
  have hV_ne_bot : V ≠ ⊥ := by
    intro hbot
    have hqVQ : q ∈ VQ := Submodule.subset_span ⟨1, G.one_mem, permAct_one q⟩
    have hqV : ratCastVec q ∈ V := Submodule.subset_span ⟨q, hqVQ, rfl⟩
    rw [hbot, Submodule.mem_bot] at hqV
    exact hq_ne (ratCastVec_injective (by simpa [ratCastVec_zero] using hqV))
  have hV_ne_top : V ≠ sumZeroSubspace n := fun htop =>
    hU_ne_top (le_antisymm hU_le (htop ▸ hV_le_U))
  have hVQ_inv : ∀ g ∈ G, ∀ r ∈ VQ, permAct g r ∈ VQ := by
    intro g hg r hr
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨k, hk, rfl⟩
      rw [← permAct_mul]
      exact Submodule.subset_span ⟨g * k, G.mul_mem hg hk, rfl⟩
    · rw [permAct_zero]; exact VQ.zero_mem
    · intro x y _ _ hx hy; rw [permAct_add]; exact VQ.add_mem hx hy
    · intro c x _ hx; rw [permAct_smul]; exact VQ.smul_mem c hx
  have hV_inv : IsInvariantSubspace G V := by
    intro g hg v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨r, hr, rfl⟩
      rw [← permAct_ratCastVec]
      exact Submodule.subset_span ⟨permAct g r, hVQ_inv g hg r hr, rfl⟩
    · rw [permAct_zero]; exact V.zero_mem
    · intro x y _ _ hx hy; rw [permAct_add]; exact V.add_mem hx hy
    · intro c x _ hx; rw [permAct_smul]; exact V.smul_mem c hx
  exact hno_rat V (le_trans hV_le_U hU_le) hV_ne_bot hV_ne_top ⟨VQ, rfl⟩ hV_inv

/-- **Irrational Branch of Theorem 1** (`RESULT-5.md`, Section 4; Herr-Rehn-Schürmann Theorem 32
in the rationally irreducible case, 100% unconditional via Kronecker density + local minimality!):
If `G ≤ S_n` (`n ≥ 2`) is transitive, not 2-homogeneous, and `1^⊥` has no nonzero proper rational
`G`-invariant subspace, then `G` has infinitely many core points in layer one `L`. -/
theorem infinite_layerOne_corePoints_of_no_rational_subspace (hn : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G) (hnot2h : ¬ IsTwoHomogeneous G)
    (hno_rat : ∀ V : Submodule ℝ (Fin n → ℝ),
      V ≤ sumZeroSubspace n → V ≠ ⊥ → V ≠ sumZeroSubspace n →
      IsRationalSubspace V → ¬ IsInvariantSubspace G V) :
    Set.Infinite {u : Fin n → ℤ | u ∈ layerOne n ∧ IsCorePoint G u} := by
  classical
  have hpos : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hpos⟩
  -- Step 1: Obtain nonzero proper G-invariant real subspace E ⊂ 1^⊥ and its complement F.
  obtain ⟨E, hE_le, hE_ne_bot, hE_ne_top, hE_inv⟩ :=
    exists_proper_invariant_subspace_of_not_isTwoHomogeneous hn htrans hnot2h
  let F : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {v | v ∈ sumZeroSubspace n ∧ ∀ e ∈ E, dot v e = 0}
      add_mem' := fun {a b} ha hb =>
        ⟨(sumZeroSubspace n).add_mem ha.1 hb.1, fun e he => by
          rw [dot_add_left, ha.2 e he, hb.2 e he, add_zero]⟩
      zero_mem' := ⟨(sumZeroSubspace n).zero_mem, fun _ _ => by simp [dot]⟩
      smul_mem' := fun r {x} hx =>
        ⟨(sumZeroSubspace n).smul_mem r hx.1, fun e he => by
          rw [dot_smul_left, hx.2 e he, mul_zero]⟩ }
  have hF_le : F ≤ sumZeroSubspace n := fun _ hv => hv.1
  have hF_ne_top : F ≠ sumZeroSubspace n := by
    intro htop
    apply hE_ne_bot
    rw [Submodule.eq_bot_iff]
    intro e he
    have heF : e ∈ F := htop ▸ hE_le he
    exact (normSq_eq_zero_iff e).mp (heF.2 e he)
  have hF_inv : IsInvariantSubspace G F := by
    intro g hg v hv
    refine ⟨?_, fun e he => ?_⟩
    · change ∑ i : Fin n, permAct g v i = 0
      rw [sum_permAct]; exact hv.1
    · rw [dot_permAct_left]
      exact hv.2 _ (hE_inv g⁻¹ (G.inv_mem hg) e he)
  -- Step 2: Neither E nor F contains a nonzero rational vector.
  have hE_no_rat : ∀ q : Fin n → ℚ, ratCastVec q ∈ E → q = 0 :=
    no_nonzero_rat_in_proper_invariant hno_rat hE_le hE_ne_top hE_inv
  have hF_no_rat : ∀ q : Fin n → ℚ, ratCastVec q ∈ F → q = 0 :=
    no_nonzero_rat_in_proper_invariant hno_rat hF_le hF_ne_top hF_inv
  -- Step 3: Let P = realSubspaceProjMat E. Prove P(Λ) is dense in E via Kronecker's criterion.
  set P := realSubspaceProjMat E
  let Λ : Set (Fin n → ℤ) := {z | ∑ i : Fin n, z i = 0}
  let M : AddSubgroup (Fin n → ℝ) :=
    { carrier := {x | ∃ z ∈ Λ, P.mulVec (intCastVec z) = x}
      add_mem' := by
        rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
        refine ⟨z₁ + z₂, ?_, ?_⟩
        · change ∑ i : Fin n, (z₁ i + z₂ i) = 0
          rw [Finset.sum_add_distrib, hz₁, hz₂, add_zero]
        · rw [intCastVec_add, Matrix.mulVec_add]
      zero_mem' := ⟨0, by simp [Λ], by
        have h0 : intCastVec (0 : Fin n → ℤ) = 0 := by ext i; simp [intCastVec]
        rw [h0, Matrix.mulVec_zero]⟩
      neg_mem' := by
        rintro _ ⟨z, hz, rfl⟩
        refine ⟨-z, ?_, ?_⟩
        · change ∑ i : Fin n, (-z i) = 0
          rw [Finset.sum_neg_distrib, hz, neg_zero]
        · have hneg : intCastVec (-z) = -intCastVec z := by ext i; simp [intCastVec]
          rw [hneg, Matrix.mulVec_neg] }
  have hME : (M : Set (Fin n → ℝ)) ⊆ E := by
    rintro _ ⟨z, _, rfl⟩
    exact realSubspaceProjMat_mulVec_mem E _
  have hM_dense : (E : Set (Fin n → ℝ)) ⊆ closure (M : Set (Fin n → ℝ)) := by
    apply kronecker_dense_subspace E M hME
    intro u huE hpair
    have hdiff_int : ∀ i j : Fin n, ∃ k : ℤ, u i - u j = (k : ℝ) := by
      intro i j
      let d : Fin n → ℤ := stdBasisInt i - stdBasisInt j
      have hdΛ : d ∈ Λ := by
        change ∑ l : Fin n, (stdBasisInt i l - stdBasisInt j l) = 0
        rw [Finset.sum_sub_distrib]
        simp [stdBasisInt]
      rcases hpair (P.mulVec (intCastVec d)) ⟨d, hdΛ, rfl⟩ with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hdot_eq : dot u (P.mulVec (intCastVec d)) = u i - u j := by
        rw [← dot_mulVec_symm (realSubspaceProjMat_transpose E),
          realSubspaceProjMat_mulVec_eq_self E huE]
        have hdR : intCastVec d = stdBasisReal i - stdBasisReal j := by
          rw [show d = stdBasisInt i - stdBasisInt j from rfl, intCastVec_sub,
            intCastVec_stdBasisInt, intCastVec_stdBasisInt]
        rw [hdR, dot_sub_right]
        have hdot_std : ∀ l : Fin n, dot u (stdBasisReal l) = u l := by
          intro l
          unfold dot stdBasisReal
          rw [Finset.sum_eq_single l]
          · simp
          · intro r _ hr; simp [Pi.single_eq_of_ne hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hdot_std i, hdot_std j]
      linarith
    choose kdiff hkdiff using hdiff_int
    -- Summing u i - u j over j gives n * u i = ∑_j kdiff i j ∈ ℤ!
    let q : Fin n → ℚ := fun i => ((∑ j : Fin n, kdiff i j : ℤ) : ℚ) / (n : ℚ)
    have hq_eq_u : ratCastVec q = u := by
      ext i
      have hsum_u : ∑ j : Fin n, u j = 0 := hE_le huE
      have hsum_diff : ∑ j : Fin n, (u i - u j) = (n : ℝ) * u i := by
        rw [Finset.sum_sub_distrib, hsum_u, sub_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      have hsum_k : ∑ j : Fin n, (u i - u j) = ((∑ j : Fin n, kdiff i j : ℤ) : ℝ) := by
        simp only [Int.cast_sum]
        exact Finset.sum_congr rfl fun j _ => hkdiff i j
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [ratCastVec, q, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
      rw [← hsum_k, hsum_diff]
      field_simp [hnR]
    have hq0 : q = 0 := hE_no_rat q (hq_eq_u.symm ▸ huE)
    rw [← hq_eq_u, hq0, ratCastVec_zero]
  -- Step 4: P is injective and never zero on layerOne n (via F ∩ ℚ^n = {0}).
  have hP_inj_layerOne : ∀ a b : Fin n → ℤ, a ∈ layerOne n → b ∈ layerOne n →
      P.mulVec (intCastVec a) = P.mulVec (intCastVec b) → a = b := by
    intro a b ha hb hPab
    let d : Fin n → ℤ := a - b
    have hd_sz : intCastVec d ∈ sumZeroSubspace n := by
      change ∑ i : Fin n, ((a i - b i : ℤ) : ℝ) = 0
      simp only [Int.cast_sub, Finset.sum_sub_distrib]
      have haR : ∑ i : Fin n, (a i : ℝ) = 1 := by exact_mod_cast ha
      have hbR : ∑ i : Fin n, (b i : ℝ) = 1 := by exact_mod_cast hb
      linarith
    have hPd0 : P.mulVec (intCastVec d) = 0 := by
      rw [show d = a - b from rfl, intCastVec_sub, Matrix.mulVec_sub, hPab, sub_self]
    have hdF : intCastVec d ∈ F :=
      ⟨hd_sz, (realSubspaceProjMat_mulVec_eq_zero_iff E (intCastVec d)).mp hPd0⟩
    have hdQ : intCastRat d = 0 := hF_no_rat (intCastRat d) (by rwa [ratCastVec_intCastRat])
    have hd0 : d = 0 := by
      ext i
      have hi : (d i : ℚ) = 0 := congrFun hdQ i
      exact_mod_cast hi
    exact sub_eq_zero.mp hd0
  have hP_ne_zero_layerOne : ∀ a ∈ layerOne n, P.mulVec (intCastVec a) ≠ 0 := by
    intro a ha hPa0
    let q : Fin n → ℚ := intCastRat a - ((1 : ℚ) / (n : ℚ)) • onesRat n
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_cast : ratCastVec q = intCastVec a - ((1 : ℝ) / (n : ℝ)) • onesReal n := by
      ext i
      simp [q, ratCastVec, intCastRat, intCastVec, onesRat, onesReal]
    have hq_sz : ratCastVec q ∈ sumZeroSubspace n := by
      rw [hq_cast]
      change ∑ i : Fin n, ((a i : ℝ) - (1 / (n : ℝ)) * 1) = 0
      rw [Finset.sum_sub_distrib]
      have haR : ∑ i : Fin n, (a i : ℝ) = 1 := by exact_mod_cast ha
      simp only [haR, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnR]
      ring
    have hqF : ratCastVec q ∈ F := by
      refine ⟨hq_sz, fun e he => ?_⟩
      rw [hq_cast, dot_sub_left, dot_smul_left]
      have h1 : dot (intCastVec a) e = 0 :=
        (realSubspaceProjMat_mulVec_eq_zero_iff E (intCastVec a)).mp hPa0 e he
      have h2 : dot (onesReal n) e = 0 := by
        rw [dot_comm, dot_onesReal]; exact hE_le he
      rw [h1, h2, mul_zero, sub_zero]
    have hq0 : q = 0 := hF_no_rat q hqF
    have h0i : q i₀ = 0 := congrFun hq0 i₀
    simp only [q, Pi.sub_apply, intCastRat, Pi.smul_apply, smul_eq_mul, onesRat, mul_one] at h0i
    have hai : (a i₀ : ℚ) = 1 / (n : ℚ) := sub_eq_zero.mp h0i
    have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hpos_a : (0 : ℚ) < (a i₀ : ℚ) := by rw [hai]; exact div_pos zero_lt_one (by linarith)
    have hlt1_a : (a i₀ : ℚ) < 1 := by
      rw [hai, div_lt_one (by linarith : (0 : ℚ) < (n : ℚ))]
      linarith
    have h1 : 0 < a i₀ := by exact_mod_cast hpos_a
    have h2 : a i₀ < 1 := by exact_mod_cast hlt1_a
    omega
  -- Step 5: For every ε > 0, find a G-core point z ∈ L with 0 < normSq (P z) < ε!
  have hex_small_core : ∀ ε : ℝ, 0 < ε →
      ∃ z ∈ layerOne n, IsCorePoint G z ∧ 0 < normSq (P.mulVec (intCastVec z)) ∧
        normSq (P.mulVec (intCastVec z)) < ε := by
    intro ε hε
    -- Use density of M in E around -P(e_{i₀}) ∈ E to find z₀ ∈ L with normSq (P z₀) < ε.
    let target : Fin n → ℝ := -(P.mulVec (stdBasisReal i₀))
    have htarget_E : target ∈ E := E.neg_mem (realSubspaceProjMat_mulVec_mem E _)
    have htarget_cl : target ∈ closure (M : Set (Fin n → ℝ)) := hM_dense htarget_E
    let Uε : Set (Fin n → ℝ) := {x | normSq (x - target) < ε}
    have hUε_open : IsOpen Uε := by
      have hcont : Continuous (fun x : Fin n → ℝ => normSq (x - target)) := by
        unfold normSq dot
        exact continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).sub continuous_const).mul
            ((continuous_apply i).sub continuous_const)
      exact isOpen_lt hcont continuous_const
    have htarget_Uε : target ∈ Uε := by
      change normSq (target - target) < ε
      simp [normSq, dot, hε]
    have hnonempty : (Uε ∩ (M : Set (Fin n → ℝ))).Nonempty :=
      mem_closure_iff.mp htarget_cl Uε hUε_open htarget_Uε
    rcases hnonempty with ⟨x, hxUε, ⟨d, hdΛ, rfl⟩⟩
    let z₀ : Fin n → ℤ := stdBasisInt i₀ + d
    have hz₀L : z₀ ∈ layerOne n := by
      change ∑ i : Fin n, (stdBasisInt i₀ i + d i) = 1
      rw [Finset.sum_add_distrib, show ∑ i : Fin n, stdBasisInt i₀ i = 1 from stdBasisInt_mem_layerOne i₀,
        hdΛ, add_zero]
    have hPz₀_lt : normSq (P.mulVec (intCastVec z₀)) < ε := by
      have heq : P.mulVec (intCastVec z₀) = P.mulVec (intCastVec d) - target := by
        simp only [z₀, target, intCastVec_add, intCastVec_stdBasisInt, Matrix.mulVec_add]
        abel
      rw [heq]
      exact hxUε
    -- Minimize normSq (P y) over the finite nonempty set B = {y ∈ L | normSq y ≤ normSq z₀}.
    let B : Set (Fin n → ℤ) := {y | y ∈ layerOne n ∧ normSq (intCastVec y) ≤ normSq (intCastVec z₀)}
    have hB_fin : B.Finite :=
      (finite_int_normSq_le (normSq (intCastVec z₀))).subset fun _ hy => hy.2
    have hB_ne : hB_fin.toFinset.Nonempty :=
      ⟨z₀, hB_fin.mem_toFinset.mpr ⟨hz₀L, le_rfl⟩⟩
    obtain ⟨z, hzB, hzmin⟩ :=
      Finset.exists_min_image hB_fin.toFinset (fun y => normSq (P.mulVec (intCastVec y))) hB_ne
    have hz_mem : z ∈ B := hB_fin.mem_toFinset.mp hzB
    have hz_core : IsCorePoint G z := by
      intro y hy
      rcases (mem_convexHull_orbitReal_iff G z (intCastVec y)).mp hy with ⟨c, hc0, hc1, hyc⟩
      have hyL : y ∈ layerOne n := mem_layerOne_of_mem_convexHull hz_mem.1 hy
      have hy_ns : normSq (intCastVec y) ≤ normSq (intCastVec z) := by
        rw [orbitReal_eq_orbitVec] at hy
        exact normSq_le_of_mem_convexHull_orbitVec hy
      have hyB : y ∈ hB_fin.toFinset :=
        hB_fin.mem_toFinset.mpr ⟨hyL, le_trans hy_ns hz_mem.2⟩
      have hPy_ge : normSq (P.mulVec (intCastVec z)) ≤ normSq (P.mulVec (intCastVec y)) :=
        hzmin y hyB
      have hPy_eq : P.mulVec (intCastVec y) =
          ∑ g : G, c g • permAct g.1 (P.mulVec (intCastVec z)) := by
        rw [hyc, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Matrix.mulVec_smul, realSubspaceProjMat_comm_permAct E hE_inv g.2]
      have hstrict := strict_convexity_normSq c (fun g : G => permAct g.1 (P.mulVec (intCastVec z)))
        (normSq (P.mulVec (intCastVec z))) hc0 hc1
        (fun g => normSq_permAct g.1 _) (by rw [← hPy_eq]; exact hPy_ge)
      have hex_pos : ∃ g₀ : G, 0 < c g₀ := by
        by_contra hall
        push Not at hall
        have h0 : ∀ g : G, c g = 0 := fun g => le_antisymm (hall g) (hc0 g)
        have : ∑ g : G, c g = 0 := by simp [h0]
        linarith
      rcases hex_pos with ⟨g₀, hg₀⟩
      have hterm_eq : ∀ g : G, c g • permAct g.1 (intCastVec z) = c g • permAct g₀.1 (intCastVec z) := by
        intro g
        by_cases hcg : c g = 0
        · simp [hcg]
        · have hpos_g : 0 < c g := lt_of_le_of_ne (hc0 g) (Ne.symm hcg)
          have hP_eq : permAct g.1 (P.mulVec (intCastVec z)) =
              permAct g₀.1 (P.mulVec (intCastVec z)) := by
            rw [hstrict g hpos_g, hstrict g₀ hg₀]
          rw [← realSubspaceProjMat_comm_permAct E hE_inv g.2,
            ← realSubspaceProjMat_comm_permAct E hE_inv g₀.2,
            ← permAct_intCastVec, ← permAct_intCastVec] at hP_eq
          have hgzL : permAct g.1 z ∈ layerOne n := by
            change ∑ i : Fin n, permAct g.1 z i = 1
            rw [sum_permAct]; exact hz_mem.1
          have hg0zL : permAct g₀.1 z ∈ layerOne n := by
            change ∑ i : Fin n, permAct g₀.1 z i = 1
            rw [sum_permAct]; exact hz_mem.1
          have hgz_eq : permAct g.1 z = permAct g₀.1 z :=
            hP_inj_layerOne _ _ hgzL hg0zL hP_eq
          rw [← permAct_intCastVec, ← permAct_intCastVec, hgz_eq]
      have hy_eq : intCastVec y = permAct g₀.1 (intCastVec z) := by
        rw [hyc]
        simp_rw [hterm_eq, ← Finset.sum_smul, hc1, one_smul]
      exact ⟨g₀.1, g₀.2, intCastVec_injective hy_eq.symm⟩
    have hPz_pos : 0 < normSq (P.mulVec (intCastVec z)) :=
      (normSq_pos_iff _).mpr (hP_ne_zero_layerOne z hz_mem.1)
    have hPz_le : normSq (P.mulVec (intCastVec z)) ≤ normSq (P.mulVec (intCastVec z₀)) :=
      hzmin z₀ (hB_fin.mem_toFinset.mpr ⟨hz₀L, le_rfl⟩)
    exact ⟨z, hz_mem.1, hz_core, hPz_pos, lt_of_le_of_lt hPz_le hPz₀_lt⟩
  -- Step 6: Arbitrarily small positive projected norms certify infinitude!
  intro hfin
  by_cases hempty : hfin.toFinset.Nonempty
  · obtain ⟨z_min, hz_min_mem, hz_min_le⟩ :=
      Finset.exists_min_image hfin.toFinset (fun z => normSq (P.mulVec (intCastVec z))) hempty
    have hz_minL : z_min ∈ layerOne n := (hfin.mem_toFinset.mp hz_min_mem).1
    have hε_pos : 0 < normSq (P.mulVec (intCastVec z_min)) :=
      (normSq_pos_iff _).mpr (hP_ne_zero_layerOne z_min hz_minL)
    obtain ⟨z, hzL, hz_core, _, hz_lt⟩ := hex_small_core _ hε_pos
    have hz_ge := hz_min_le z (hfin.mem_toFinset.mpr ⟨hzL, hz_core⟩)
    linarith
  · obtain ⟨z, hzL, hz_core, _, _⟩ := hex_small_core 1 zero_lt_one
    exact hempty ⟨z, hfin.mem_toFinset.mpr ⟨hzL, hz_core⟩⟩

end IrrationalPrimitiveBranch

end HerrRehn
