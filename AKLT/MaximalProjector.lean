module

public import AKLT.TwoSpin

/-!
# Maximal-Spin Orthogonal Projector (Eq. 1) and Exact Dicke-Subspace Equivalence

This module:
* Defines `maxSpinProj a b` verbatim by the manuscript's Casimir Lagrange-interpolation
  product formula (Eq. 1)
* Constructs the symmetric Dicke linear isometry `dickeEmbed a b : SpinSpace (a + b) →ₗᵢ[ℂ]
  TwoSpinSpace a b` and proves it intertwines the `su(2)` generators `(spinSz, spinSp, spinSm)`
  with `(twoSpinSz, twoSpinSp, twoSpinSm)`
* Proves the exact loophole-closing bridge `maxSpinProj_eq_dickeProj`, together with
  `maxSpinProj_isSymmetric`, `maxSpinProj_idempotent`, `maxSpinProj_range_eq_casimir_eigenspace`,
  and the explicit matrix-element formula `maxSpinProj_inner_single`.
-/

@[expose] public section

namespace AKLT

open scoped InnerProductSpace

/-! ### Manuscript Eq. (1): Casimir Lagrange-Interpolation Projector -/

/-- Manuscript Eq. (1): Maximal-spin projector `P_{S_1 + S_2}(S_1 + S_2)` defined verbatim as
    the Casimir Lagrange-interpolation product over `l = (a + b)/2 - k` for `1 ≤ k ≤ min a b`. -/
noncomputable def maxSpinProj (a b : ℕ) : Module.End ℂ (TwoSpinSpace a b) :=
  let Se : ℂ := ((a + b : ℕ) : ℂ) / ((2 : ℕ) : ℂ)
  ((List.range' 1 (min a b)).map fun (k : ℕ) =>
    let l : ℂ := Se - (k : ℂ)
    ((Se * (Se + 1) - l * (l + 1))⁻¹ •
      (twoSpinCasimir a b - (l * (l + 1)) • (1 : Module.End ℂ (TwoSpinSpace a b))))).prod

private lemma list_prod_linfactor_apply {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : Module.End ℂ E) (L : List ℕ) (α β : ℕ → ℂ) {v : E} {μ : ℂ} (hv : T v = μ • v) :
    (L.map fun k => α k • (T - β k • (1 : Module.End ℂ E))).prod v =
      (L.map fun k => α k * (μ - β k)).prod • v := by
  induction L with
  | nil => simp
  | cons k tl ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, map_smul,
      LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self, hv, ← sub_smul, smul_smul]
    congr 1
    ring

lemma maxSpinProj_apply_cgVec (a b : ℕ) (idx : CGIdx a b) :
    maxSpinProj a b (cgVec a b idx) =
      if idx.1.1 = 0 then cgVec a b idx else 0 := by
  let Se : ℂ := ((a + b : ℕ) : ℂ) / 2
  let M : ℕ := a + b - 2 * idx.1.1
  let μ : ℂ := ((M : ℂ) / 2) * ((M : ℂ) / 2 + 1)
  have hcas : twoSpinCasimir a b (cgVec a b idx) = μ • cgVec a b idx :=
    twoSpinCasimir_cgVec a b idx
  have hprod := list_prod_linfactor_apply (twoSpinCasimir a b) (List.range' 1 (min a b))
    (fun k => (Se * (Se + 1) - (Se - (k : ℂ)) * (Se - (k : ℂ) + 1))⁻¹)
    (fun k => (Se - (k : ℂ)) * (Se - (k : ℂ) + 1)) hcas
  unfold maxSpinProj
  dsimp only
  simp only [Nat.cast_ofNat]
  rw [show ((List.range' 1 (min a b)).map fun (k : ℕ) =>
    (((a + b : ℕ) : ℂ) / 2 * (((a + b : ℕ) : ℂ) / 2 + 1) -
      (((a + b : ℕ) : ℂ) / 2 - (k : ℂ)) * (((a + b : ℕ) : ℂ) / 2 - (k : ℂ) + 1))⁻¹ •
      (twoSpinCasimir a b -
        ((((a + b : ℕ) : ℂ) / 2 - (k : ℂ)) * (((a + b : ℕ) : ℂ) / 2 - (k : ℂ) + 1)) •
        (1 : Module.End ℂ (TwoSpinSpace a b)))).prod (cgVec a b idx) = _ from hprod]
  by_cases hk0 : idx.1.1 = 0
  · rw [ite_eq_left hk0]
    have hμ : μ = Se * (Se + 1) := by
      simp [μ, M, Se, hk0]
    have hones : ∀ k ∈ List.range' 1 (min a b),
        (Se * (Se + 1) - (Se - (k : ℂ)) * (Se - (k : ℂ) + 1))⁻¹ *
          (μ - (Se - (k : ℂ)) * (Se - (k : ℂ) + 1)) = 1 := by
      intro k hk
      rw [List.mem_range'] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      simp only [one_mul]
      have hne : Se * (Se + 1) - (Se - ((1 + j : ℕ) : ℂ)) * (Se - ((1 + j : ℕ) : ℂ) + 1) ≠ 0 := by
        intro hzero
        have hfact : Se * (Se + 1) - (Se - ((1 + j : ℕ) : ℂ)) * (Se - ((1 + j : ℕ) : ℂ) + 1) =
            ((1 + j : ℕ) : ℂ) * (2 * Se + 1 - ((1 + j : ℕ) : ℂ)) := by ring
        rw [hfact] at hzero
        rcases mul_eq_zero.mp hzero with h1 | h2
        · have : (1 + j : ℕ) = 0 := Nat.cast_eq_zero.mp h1
          omega
        · have hSe : (2 : ℂ) * Se = ((a + b : ℕ) : ℂ) := by
            simp only [Se]
            ring
          rw [hSe] at h2
          have hsub : ((a + b + 1 : ℕ) : ℂ) = ((1 + j : ℕ) : ℂ) := by
            push_cast at h2 ⊢
            linear_combination h2
          have : a + b + 1 = 1 + j := Nat.cast_injective hsub
          omega
      rw [hμ]
      exact inv_mul_cancel₀ hne
    have hprod1 : ((List.range' 1 (min a b)).map fun (k : ℕ) =>
        (Se * (Se + 1) - (Se - (k : ℂ)) * (Se - (k : ℂ) + 1))⁻¹ *
          (μ - (Se - (k : ℂ)) * (Se - (k : ℂ) + 1))).prod = 1 := by
      apply List.prod_eq_one
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      exact hones k hk
    rw [hprod1, one_smul]
  · rw [ite_eq_right hk0]
    have hk_le : idx.1.1 ≤ min a b := Nat.lt_succ_iff.mp idx.1.2
    have hmem : idx.1.1 ∈ List.range' 1 (min a b) := by
      rw [List.mem_range']
      exact ⟨idx.1.1 - 1, by omega, by omega⟩
    have hM : (M : ℂ) / 2 = Se - (idx.1.1 : ℂ) := by
      have h2k : 2 * idx.1.1 ≤ a + b := by omega
      have hsub : ((a + b - 2 * idx.1.1 : ℕ) : ℂ) = ((a + b : ℕ) : ℂ) - 2 * (idx.1.1 : ℂ) := by
        have h := Nat.cast_sub (R := ℂ) h2k
        push_cast at h ⊢
        exact h
      simp only [M, Se]
      rw [hsub]
      ring
    have hzero_mem : (0 : ℂ) ∈ ((List.range' 1 (min a b)).map fun (k : ℕ) =>
        (Se * (Se + 1) - (Se - (k : ℂ)) * (Se - (k : ℂ) + 1))⁻¹ *
          (μ - (Se - (k : ℂ)) * (Se - (k : ℂ) + 1))) := by
      rw [List.mem_map]
      refine ⟨idx.1.1, hmem, ?_⟩
      simp only [μ, hM, sub_self, mul_zero]
    rw [List.prod_eq_zero hzero_mem, zero_smul]

/-! ### Symmetric Dicke Isometry `dickeEmbed a b` -/

/-- Normalized Clebsch-Gordan / Dicke overlap coefficient `√(C(a, r) C(b, s) / C(a + b, r + s))`. -/
noncomputable def dickeCoeff (a b r s : ℕ) : ℝ :=
  Real.sqrt (((a.choose r * b.choose s : ℕ) : ℝ) / (((a + b).choose (r + s) : ℕ) : ℝ))

/-- Linear map embedding `SpinSpace (a + b)` onto the symmetric Dicke subspace of `TwoSpinSpace a b`. -/
noncomputable def dickeEmbedLM (a b : ℕ) : SpinSpace (a + b) →ₗ[ℂ] TwoSpinSpace a b :=
  (EuclideanSpace.basisFun (Fin (a + b + 1)) ℂ).toBasis.constr ℂ fun p =>
    ∑ rs : Fin (a + 1) × Fin (b + 1),
      if rs.1.1 + rs.2.1 = p.1 then
        (dickeCoeff a b rs.1.1 rs.2.1 : ℂ) • EuclideanSpace.single rs (1 : ℂ)
      else 0

@[simp]
lemma dickeEmbedLM_apply_single (a b : ℕ) (p : Fin (a + b + 1)) :
    dickeEmbedLM a b (EuclideanSpace.single p (1 : ℂ)) =
      ∑ rs : Fin (a + 1) × Fin (b + 1),
        if rs.1.1 + rs.2.1 = p.1 then
          (dickeCoeff a b rs.1.1 rs.2.1 : ℂ) • EuclideanSpace.single rs (1 : ℂ)
        else 0 := by
  have h := (EuclideanSpace.basisFun (Fin (a + b + 1)) ℂ).toBasis.constr_basis ℂ
    (fun p : Fin (a + b + 1) =>
      ∑ rs : Fin (a + 1) × Fin (b + 1),
        if rs.1.1 + rs.2.1 = p.1 then
          (dickeCoeff a b rs.1.1 rs.2.1 : ℂ) • EuclideanSpace.single rs (1 : ℂ)
        else 0) p
  simpa only [dickeEmbedLM, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using h

lemma dickeEmbedLM_coord (a b : ℕ) (p : Fin (a + b + 1)) (r : Fin (a + 1)) (s : Fin (b + 1)) :
    (dickeEmbedLM a b (EuclideanSpace.single p (1 : ℂ))) (r, s) =
      if r.1 + s.1 = p.1 then (dickeCoeff a b r.1 s.1 : ℂ) else 0 := by
  rw [← EuclideanSpace.basisFun_inner (Fin (a + 1) × Fin (b + 1)) ℂ _ (r, s),
    dickeEmbedLM_apply_single, inner_sum]
  rw [Finset.sum_eq_single (r, s)]
  · split_ifs with hrs
    · rw [inner_smul_right, ← EuclideanSpace.basisFun_apply,
        (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1)) ℂ).inner_eq_ite, ite_eq_left rfl, mul_one]
    · simp
  · intro rs _ hrs
    split_ifs
    · rw [inner_smul_right, ← EuclideanSpace.basisFun_apply,
        (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1)) ℂ).inner_eq_ite,
        ite_eq_right (Ne.symm hrs), mul_zero]
    · simp
  · intro hmem; exact absurd (Finset.mem_univ (r, s)) hmem

private lemma sum_prod_choose_eq (a b p : ℕ) :
    ∑ rs : Fin (a + 1) × Fin (b + 1),
      (if rs.1.1 + rs.2.1 = p then a.choose rs.1.1 * b.choose rs.2.1 else 0) =
    (a + b).choose p := by
  rw [Nat.add_choose_eq a b p,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.choose i * b.choose j) p]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ r : Fin (a + 1),
      (∑ s : Fin (b + 1), if r.1 + s.1 = p then a.choose r.1 * b.choose s.1 else 0) =
      if r.1 ≤ p then a.choose r.1 * b.choose (p - r.1) else 0 := by
    intro r
    by_cases hrp : r.1 ≤ p
    · rw [ite_eq_left hrp]
      by_cases hpb : p - r.1 < b + 1
      · rw [Finset.sum_eq_single (⟨p - r.1, hpb⟩ : Fin (b + 1))]
        · rw [ite_eq_left (by dsimp; omega)]
        · intro s _ hs
          rw [ite_eq_right]
          intro h
          apply hs
          ext
          dsimp
          omega
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have hzero : b.choose (p - r.1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hzero, mul_zero]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [ite_eq_right]
        omega
    · rw [ite_eq_right hrp]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [ite_eq_right]
      omega
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun r => if r ≤ p then a.choose r * b.choose (p - r) else 0) (a + 1)]
  by_cases hap : a ≤ p
  · have hsub : Finset.range (a + 1) ⊆ Finset.range (p + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hrp : r ≤ p := by
        have := Finset.mem_range.mp hr
        omega
      rw [ite_eq_left hrp]
    · intro r hr hnot
      have ha_lt : a < r := by
        simp only [Finset.mem_range] at hnot
        omega
      rw [Nat.choose_eq_zero_of_lt ha_lt, zero_mul]
  · have hsub : Finset.range (p + 1) ⊆ Finset.range (a + 1) :=
      Finset.range_mono (by omega)
    calc
      ∑ r ∈ Finset.range (a + 1), (if r ≤ p then a.choose r * b.choose (p - r) else 0)
        = ∑ r ∈ Finset.range (p + 1), (if r ≤ p then a.choose r * b.choose (p - r) else 0) := by
            symm
            exact Finset.sum_subset hsub fun r _ hnot => by
              rw [ite_eq_right]
              simp only [Finset.mem_range] at hnot
              omega
      _ = ∑ r ∈ Finset.range (p + 1), a.choose r * b.choose (p - r) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]

private lemma euclidean_inner_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : EuclideanSpace ℂ ι) :
    ⟪u, v⟫_ℂ = ∑ i : ι, starRingEnd ℂ (u i) * v i := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℂ).sum_repr' u]
  simp only [sum_inner, inner_smul_left, EuclideanSpace.basisFun_inner]

lemma dickeEmbedLM_inner_single (a b : ℕ) (p q : Fin (a + b + 1)) :
    ⟪dickeEmbedLM a b (EuclideanSpace.single p (1 : ℂ)),
      dickeEmbedLM a b (EuclideanSpace.single q (1 : ℂ))⟫_ℂ =
    if p = q then 1 else 0 := by
  rw [euclidean_inner_eq_sum]
  by_cases hpq : p = q
  · subst hpq
    rw [ite_eq_left rfl]
    have hterm : ∀ rs : Fin (a + 1) × Fin (b + 1),
        starRingEnd ℂ ((dickeEmbedLM a b (EuclideanSpace.single p (1 : ℂ))) rs) *
          (dickeEmbedLM a b (EuclideanSpace.single p (1 : ℂ))) rs =
        if rs.1.1 + rs.2.1 = p.1 then
          (((a.choose rs.1.1 * b.choose rs.2.1 : ℕ) : ℂ) / (((a + b).choose p.1 : ℕ) : ℂ))
        else 0 := by
      rintro ⟨r, s⟩
      rw [dickeEmbedLM_coord]
      split_ifs with hrs
      · rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
        unfold dickeCoeff
        rw [hrs, Real.mul_self_sqrt (by positivity)]
        push_cast
        rfl
      · simp
    simp_rw [hterm]
    have hpos : (((a + b).choose p.1 : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.lt_succ_iff.mp p.2)))
    have hpull :
        (∑ rs : Fin (a + 1) × Fin (b + 1),
          if rs.1.1 + rs.2.1 = p.1 then
            (((a.choose rs.1.1 * b.choose rs.2.1 : ℕ) : ℂ) / (((a + b).choose p.1 : ℕ) : ℂ))
          else 0) =
        ((∑ rs : Fin (a + 1) × Fin (b + 1),
          if rs.1.1 + rs.2.1 = p.1 then a.choose rs.1.1 * b.choose rs.2.1 else 0 : ℕ) : ℂ) /
          (((a + b).choose p.1 : ℕ) : ℂ) := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun rs _ => ?_
      split_ifs <;> simp
    rw [hpull, sum_prod_choose_eq a b p.1, div_self hpos]
  · rw [ite_eq_right hpq]
    refine Finset.sum_eq_zero fun ⟨r, s⟩ _ => ?_
    rw [dickeEmbedLM_coord, dickeEmbedLM_coord]
    split_ifs with h1 h2
    · exact absurd (Fin.ext (h1.symm.trans h2)) hpq
    · simp
    · simp
    · simp

lemma dickeEmbedLM_inner (a b : ℕ) (x y : SpinSpace (a + b)) :
    ⟪dickeEmbedLM a b x, dickeEmbedLM a b y⟫_ℂ = ⟪x, y⟫_ℂ := by
  let eb := EuclideanSpace.basisFun (Fin (a + b + 1)) ℂ
  conv_lhs => rw [← eb.sum_repr' x, ← eb.sum_repr' y]
  conv_rhs => rw [← eb.sum_repr' x, ← eb.sum_repr' y]
  simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_right, inner_smul_left]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [eb.inner_eq_ite]
  simp only [eb, EuclideanSpace.basisFun_apply]
  exact dickeEmbedLM_inner_single a b p q

/-- Isometric embedding `dickeEmbed a b : SpinSpace (a + b) →ₗᵢ[ℂ] TwoSpinSpace a b`. -/
noncomputable def dickeEmbed (a b : ℕ) : SpinSpace (a + b) →ₗᵢ[ℂ] TwoSpinSpace a b where
  toLinearMap := dickeEmbedLM a b
  norm_map' x := by
    have h := dickeEmbedLM_inner a b x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have hR : ‖dickeEmbedLM a b x‖ ^ 2 = ‖x‖ ^ 2 := by
      apply Complex.ofReal_injective
      push_cast
      exact h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hR

@[simp]
lemma dickeEmbed_toLinearMap (a b : ℕ) : (dickeEmbed a b).toLinearMap = dickeEmbedLM a b := rfl

@[simp]
lemma dickeEmbed_apply (a b : ℕ) (x : SpinSpace (a + b)) :
    dickeEmbed a b x = dickeEmbedLM a b x := rfl

/-! ### `su(2)` Intertwining Properties of `dickeEmbed a b` -/

lemma twoSpinSz_dickeEmbed (a b : ℕ) :
    twoSpinSz a b ∘ₗ dickeEmbedLM a b = dickeEmbedLM a b ∘ₗ spinSz (a + b) := by
  apply (EuclideanSpace.basisFun (Fin (a + b + 1)) ℂ).toBasis.ext
  intro p
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    LinearMap.comp_apply, spinSz_apply_single, map_smul, dickeEmbedLM_apply_single,
    map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ⟨r, s⟩ _ => ?_
  split_ifs with hrs
  · rw [map_smul, twoSpinSz, LinearMap.add_apply, liftLeft_spinSz_single, liftRight_spinSz_single,
      ← add_smul, smul_smul, smul_smul, mul_comm (dickeCoeff a b r.1 s.1 : ℂ)]
    congr 2
    have hsum : (p.1 : ℂ) = (r.1 : ℂ) + (s.1 : ℂ) := by exact_mod_cast hrs.symm
    rw [hsum]
    push_cast
    ring
  · simp

private lemma dicke_sm_coeff_left (a b r s p : ℕ) (hr : 0 < r) (hra : r ≤ a) (hsb : s ≤ b)
    (hrs : r + s = p + 1) :
    dickeCoeff a b (r - 1) s * Real.sqrt ((((r - 1 : ℕ) : ℝ) + 1) * ((a : ℝ) - ((r - 1 : ℕ) : ℝ))) =
      (r : ℝ) * Real.sqrt (((a.choose r * b.choose s : ℕ) : ℝ) / (((a + b).choose p : ℕ) : ℝ)) := by
  unfold dickeCoeff
  have h1 : r - 1 + s = p := by omega
  have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    simpa using (Nat.cast_sub (by omega : 1 ≤ r) : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - (1 : ℕ))
  have ha_sub : ((a - (r - 1) : ℕ) : ℝ) = (a : ℝ) - ((r - 1 : ℕ) : ℝ) :=
    Nat.cast_sub (by omega)
  have hL_nonneg : 0 ≤ Real.sqrt (((a.choose (r - 1) * b.choose s : ℕ) : ℝ) /
      (((a + b).choose (r - 1 + s) : ℕ) : ℝ)) *
      Real.sqrt ((((r - 1 : ℕ) : ℝ) + 1) * ((a : ℝ) - ((r - 1 : ℕ) : ℝ))) := by positivity
  have hR_nonneg : 0 ≤ (r : ℝ) *
      Real.sqrt (((a.choose r * b.choose s : ℕ) : ℝ) / (((a + b).choose p : ℕ) : ℝ)) := by
    positivity
  apply (sq_eq_sq₀ hL_nonneg hR_nonneg).mp
  have hnonneg2 : 0 ≤ (((r - 1 : ℕ) : ℝ) + 1) * ((a : ℝ) - ((r - 1 : ℕ) : ℝ)) := by
    rw [← ha_sub]; positivity
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hnonneg2,
    Real.sq_sqrt (by positivity), h1]
  have hcho : (a.choose r : ℝ) * (r : ℝ) = (a.choose (r - 1) : ℝ) * ((a - (r - 1) : ℕ) : ℝ) := by
    have h := Nat.choose_succ_right_eq a (r - 1)
    have hr' : r - 1 + 1 = r := by omega
    rw [hr'] at h
    exact_mod_cast h
  rw [ha_sub] at hcho
  have hden : (0 : ℝ) < (((a + b).choose p : ℕ) : ℝ) := by
    have : p ≤ a + b := by omega
    exact_mod_cast Nat.choose_pos this
  rw [div_mul_eq_mul_div, mul_div_assoc']
  congr 1
  push_cast
  rw [hr1]
  have hcho' : (a.choose (r - 1) : ℝ) * ((a : ℝ) - ((r : ℝ) - 1)) = (a.choose r : ℝ) * (r : ℝ) := by
    rw [← hr1]; exact hcho.symm
  calc
    (a.choose (r - 1) : ℝ) * (b.choose s : ℝ) * (((r : ℝ) - 1 + 1) * ((a : ℝ) - ((r : ℝ) - 1)))
      = ((a.choose (r - 1) : ℝ) * ((a : ℝ) - ((r : ℝ) - 1))) * (b.choose s : ℝ) * (r : ℝ) := by ring
    _ = ((a.choose r : ℝ) * (r : ℝ)) * (b.choose s : ℝ) * (r : ℝ) := by rw [hcho']
    _ = (r : ℝ) ^ 2 * ((a.choose r : ℝ) * (b.choose s : ℝ)) := by ring

private lemma dicke_sm_coeff_right (a b r s p : ℕ) (hs : 0 < s) (hra : r ≤ a) (hsb : s ≤ b)
    (hrs : r + s = p + 1) :
    dickeCoeff a b r (s - 1) * Real.sqrt ((((s - 1 : ℕ) : ℝ) + 1) * ((b : ℝ) - ((s - 1 : ℕ) : ℝ))) =
      (s : ℝ) * Real.sqrt (((a.choose r * b.choose s : ℕ) : ℝ) / (((a + b).choose p : ℕ) : ℝ)) := by
  have hcomm : dickeCoeff a b r (s - 1) = dickeCoeff b a (s - 1) r := by
    unfold dickeCoeff
    have h1 : a.choose r * b.choose (s - 1) = b.choose (s - 1) * a.choose r := Nat.mul_comm _ _
    have h2 : a + b = b + a := Nat.add_comm a b
    have h3 : r + (s - 1) = s - 1 + r := Nat.add_comm _ _
    rw [h1, h2, h3]
  rw [hcomm, dicke_sm_coeff_left b a s r p hs hsb hra (by omega)]
  have h1 : b.choose s * a.choose r = a.choose r * b.choose s := Nat.mul_comm _ _
  have h2 : b + a = a + b := Nat.add_comm b a
  rw [h1, h2]

private lemma dicke_sm_coeff_rhs (a b r s p : ℕ) (hra : r ≤ a) (hsb : s ≤ b)
    (hrs : r + s = p + 1) :
    Real.sqrt (((p : ℝ) + 1) * (((a + b : ℕ) : ℝ) - (p : ℝ))) * dickeCoeff a b r s =
      ((r : ℝ) + (s : ℝ)) *
        Real.sqrt (((a.choose r * b.choose s : ℕ) : ℝ) / (((a + b).choose p : ℕ) : ℝ)) := by
  unfold dickeCoeff
  have hp_lt : p < a + b := by omega
  have hL_nonneg : 0 ≤ Real.sqrt (((p : ℝ) + 1) * (((a + b : ℕ) : ℝ) - (p : ℝ))) *
      Real.sqrt (((a.choose r * b.choose s : ℕ) : ℝ) / (((a + b).choose (r + s) : ℕ) : ℝ)) := by
    positivity
  have hR_nonneg : 0 ≤ ((r : ℝ) + (s : ℝ)) *
      Real.sqrt (((a.choose r * b.choose s : ℕ) : ℝ) / (((a + b).choose p : ℕ) : ℝ)) := by
    positivity
  apply (sq_eq_sq₀ hL_nonneg hR_nonneg).mp
  have hnonneg1 : 0 ≤ ((p : ℝ) + 1) * (((a + b : ℕ) : ℝ) - (p : ℝ)) := by
    have : (p : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast le_of_lt hp_lt
    have : 0 ≤ ((a + b : ℕ) : ℝ) - (p : ℝ) := by linarith
    positivity
  rw [mul_pow, mul_pow, Real.sq_sqrt hnonneg1, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), hrs]
  have hden1 : (0 : ℝ) < (((a + b).choose (p + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : p + 1 ≤ a + b)
  have hden2 : (0 : ℝ) < (((a + b).choose p : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_of_lt hp_lt)
  have hcho : (((a + b).choose (p + 1) : ℕ) : ℝ) * ((p : ℝ) + 1) =
      (((a + b).choose p : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - (p : ℝ)) := by
    have h := Nat.choose_succ_right_eq (a + b) p
    have hsub : ((a + b - p : ℕ) : ℝ) = ((a + b : ℕ) : ℝ) - (p : ℝ) :=
      Nat.cast_sub (le_of_lt hp_lt)
    have hR : (((a + b).choose (p + 1) : ℕ) : ℝ) * ((p + 1 : ℕ) : ℝ) =
        (((a + b).choose p : ℕ) : ℝ) * ((a + b - p : ℕ) : ℝ) := by exact_mod_cast h
    rw [hsub] at hR
    simpa [Nat.cast_add, Nat.cast_one] using hR
  have hrsR : (r : ℝ) + (s : ℝ) = (p : ℝ) + 1 := by exact_mod_cast hrs
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff (ne_of_gt hden1) (ne_of_gt hden2), hrsR]
  calc
    ((p : ℝ) + 1) * (((a + b : ℕ) : ℝ) - (p : ℝ)) * ((a.choose r * b.choose s : ℕ) : ℝ) *
        (((a + b).choose p : ℕ) : ℝ)
      = ((p : ℝ) + 1) * ((((a + b).choose p : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - (p : ℝ))) *
        ((a.choose r * b.choose s : ℕ) : ℝ) := by ring
    _ = ((p : ℝ) + 1) * ((((a + b).choose (p + 1) : ℕ) : ℝ) * ((p : ℝ) + 1)) *
        ((a.choose r * b.choose s : ℕ) : ℝ) := by rw [← hcho]
    _ = ((p : ℝ) + 1) ^ 2 * ((a.choose r * b.choose s : ℕ) : ℝ) *
        (((a + b).choose (p + 1) : ℕ) : ℝ) := by ring

lemma twoSpinSm_dickeEmbed (a b : ℕ) :
    twoSpinSm a b ∘ₗ dickeEmbedLM a b = dickeEmbedLM a b ∘ₗ spinSm (a + b) := by
  apply (EuclideanSpace.basisFun (Fin (a + b + 1)) ℂ).toBasis.ext
  intro p
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.comp_apply]
  apply ext_inner_left ℂ
  intro w
  rw [← (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1)) ℂ).sum_repr' w]
  simp only [sum_inner, inner_smul_left]
  refine Finset.sum_congr rfl fun ⟨r, s⟩ _ => ?_
  congr 1
  simp only [EuclideanSpace.basisFun_inner]
  have hL : (twoSpinSm a b (dickeEmbedLM a b (EuclideanSpace.single p (1 : ℂ)))) (r, s) =
      (if h : 0 < r.1 ∧ r.1 - 1 + s.1 = p.1 then
        ((dickeCoeff a b (r.1 - 1) s.1 *
          Real.sqrt ((((r.1 - 1 : ℕ) : ℝ) + 1) * ((a : ℝ) - ((r.1 - 1 : ℕ) : ℝ))) : ℝ) : ℂ)
      else 0) +
      (if h : 0 < s.1 ∧ r.1 + (s.1 - 1) = p.1 then
        ((dickeCoeff a b r.1 (s.1 - 1) *
          Real.sqrt ((((s.1 - 1 : ℕ) : ℝ) + 1) * ((b : ℝ) - ((s.1 - 1 : ℕ) : ℝ))) : ℝ) : ℂ)
      else 0) := by
    rw [← EuclideanSpace.basisFun_inner (Fin (a + 1) × Fin (b + 1)) ℂ _ (r, s)]
    rw [dickeEmbedLM_apply_single, twoSpinSm, LinearMap.add_apply, map_sum, map_sum,
      inner_add_right, inner_sum, inner_sum]
    congr 1
    · by_cases hr : 0 < r.1 ∧ r.1 - 1 + s.1 = p.1
      · rw [dite_eq_left hr]
        rw [Finset.sum_eq_single ((⟨r.1 - 1, by omega⟩ : Fin (a + 1)), s)]
        · rw [ite_eq_left hr.2, map_smul, liftLeft_spinSm_single, dite_eq_left (by dsimp; omega),
            smul_smul, inner_smul_right, ← EuclideanSpace.basisFun_apply,
            (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1)) ℂ).inner_eq_ite]
          have heq : (r, s) = ((⟨r.1 - 1 + 1, by omega⟩ : Fin (a + 1)), s) := by
            ext
            · dsimp; omega
            · rfl
          rw [ite_eq_left heq, mul_one]
          push_cast
          rfl
        · rintro ⟨r', s'⟩ _ hne
          split_ifs with h1
          · rw [map_smul, liftLeft_spinSm_single]
            split_ifs with h2
            · rw [smul_smul, inner_smul_right, ← EuclideanSpace.basisFun_apply,
                (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1)) ℂ).inner_eq_ite]
              have hne2 : (r, s) ≠ ((⟨r'.1 + 1, by omega⟩ : Fin (a + 1)), s') := by
                intro heq
                apply hne
                have hfst : r.1 = r'.1 + 1 := congrArg (fun x : Fin (a + 1) × Fin (b + 1) => x.1.1) heq
                have hsnd : s = s' := congrArg Prod.snd heq
                subst hsnd
                ext
                · dsimp; omega
                · rfl
              rw [ite_eq_right hne2, mul_zero]
            · simp
          · simp
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [dite_eq_right hr]
        refine Finset.sum_eq_zero fun ⟨r', s'⟩ _ => ?_
        split_ifs with h1
        · rw [map_smul, liftLeft_spinSm_single]
          split_ifs with h2
          · rw [smul_smul, inner_smul_right, ← EuclideanSpace.basisFun_apply,
              (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1)) ℂ).inner_eq_ite]
            have hne2 : (r, s) ≠ ((⟨r'.1 + 1, by omega⟩ : Fin (a + 1)), s') := by
              intro heq
              apply hr
              have hfst : r.1 = r'.1 + 1 := congrArg (fun x : Fin (a + 1) × Fin (b + 1) => x.1.1) heq
              have hsnd : s.1 = s'.1 := congrArg (fun x : Fin (a + 1) × Fin (b + 1) => x.2.1) heq
              dsimp at h1
              omega
            rw [ite_eq_right hne2, mul_zero]
          · simp
        · simp
    · by_cases hs : 0 < s.1 ∧ r.1 + (s.1 - 1) = p.1
      · rw [dite_eq_left hs]
        rw [Finset.sum_eq_single (r, (⟨s.1 - 1, by omega⟩ : Fin (b + 1)))]
        · rw [ite_eq_left hs.2, map_smul, liftRight_spinSm_single, dite_eq_left (by dsimp; omega),
            smul_smul, inner_smul_right, ← EuclideanSpace.basisFun_apply,
            (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1)) ℂ).inner_eq_ite]
          have heq : (r, s) = (r, (⟨s.1 - 1 + 1, by omega⟩ : Fin (b + 1))) := by
            ext
            · rfl
            · dsimp; omega
          rw [ite_eq_left heq, mul_one]
          push_cast
          rfl
        · rintro ⟨r', s'⟩ _ hne
          split_ifs with h1
          · rw [map_smul, liftRight_spinSm_single]
            split_ifs with h2
            · rw [smul_smul, inner_smul_right, ← EuclideanSpace.basisFun_apply,
                (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1)) ℂ).inner_eq_ite]
              have hne2 : (r, s) ≠ (r', (⟨s'.1 + 1, by omega⟩ : Fin (b + 1))) := by
                intro heq
                apply hne
                have hfst : r = r' := congrArg Prod.fst heq
                have hsnd : s.1 = s'.1 + 1 := congrArg (fun x : Fin (a + 1) × Fin (b + 1) => x.2.1) heq
                subst hfst
                ext
                · rfl
                · dsimp; omega
              rw [ite_eq_right hne2, mul_zero]
            · simp
          · simp
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [dite_eq_right hs]
        refine Finset.sum_eq_zero fun ⟨r', s'⟩ _ => ?_
        split_ifs with h1
        · rw [map_smul, liftRight_spinSm_single]
          split_ifs with h2
          · rw [smul_smul, inner_smul_right, ← EuclideanSpace.basisFun_apply,
              (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1)) ℂ).inner_eq_ite]
            have hne2 : (r, s) ≠ (r', (⟨s'.1 + 1, by omega⟩ : Fin (b + 1))) := by
              intro heq
              apply hs
              have hfst : r.1 = r'.1 := congrArg (fun x : Fin (a + 1) × Fin (b + 1) => x.1.1) heq
              have hsnd : s.1 = s'.1 + 1 := congrArg (fun x : Fin (a + 1) × Fin (b + 1) => x.2.1) heq
              dsimp at h1
              omega
            rw [ite_eq_right hne2, mul_zero]
          · simp
        · simp
  rw [hL, spinSm_apply_single]
  by_cases hrs : r.1 + s.1 = p.1 + 1
  · have hp_lt : p.1 < a + b := by omega
    rw [dite_eq_left hp_lt, map_smul, PiLp.smul_apply, smul_eq_mul, dickeEmbedLM_coord,
      ite_eq_left hrs]
    have hR : ((Real.sqrt (((p.1 : ℝ) + 1) * (((a + b : ℕ) : ℝ) - (p.1 : ℝ))) : ℂ) *
        (dickeCoeff a b r.1 s.1 : ℂ)) =
        ((((r.1 : ℝ) + (s.1 : ℝ)) *
          Real.sqrt (((a.choose r.1 * b.choose s.1 : ℕ) : ℝ) / (((a + b).choose p.1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      exact dicke_sm_coeff_rhs a b r.1 s.1 p.1 (Nat.lt_succ_iff.mp r.2) (Nat.lt_succ_iff.mp s.2) hrs
    rw [hR]
    have hL1 : (if h : 0 < r.1 ∧ r.1 - 1 + s.1 = p.1 then
        ((dickeCoeff a b (r.1 - 1) s.1 *
          Real.sqrt ((((r.1 - 1 : ℕ) : ℝ) + 1) * ((a : ℝ) - ((r.1 - 1 : ℕ) : ℝ))) : ℝ) : ℂ)
      else 0) =
      (((r.1 : ℝ) *
        Real.sqrt (((a.choose r.1 * b.choose s.1 : ℕ) : ℝ) / (((a + b).choose p.1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      by_cases hr0 : 0 < r.1
      · rw [dite_eq_left ⟨hr0, by omega⟩]
        congr 1
        exact dicke_sm_coeff_left a b r.1 s.1 p.1 hr0 (Nat.lt_succ_iff.mp r.2)
          (Nat.lt_succ_iff.mp s.2) hrs
      · rw [dite_eq_right (by omega)]
        have : r.1 = 0 := by omega
        simp [this]
    have hL2 : (if h : 0 < s.1 ∧ r.1 + (s.1 - 1) = p.1 then
        ((dickeCoeff a b r.1 (s.1 - 1) *
          Real.sqrt ((((s.1 - 1 : ℕ) : ℝ) + 1) * ((b : ℝ) - ((s.1 - 1 : ℕ) : ℝ))) : ℝ) : ℂ)
      else 0) =
      (((s.1 : ℝ) *
        Real.sqrt (((a.choose r.1 * b.choose s.1 : ℕ) : ℝ) / (((a + b).choose p.1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      by_cases hs0 : 0 < s.1
      · rw [dite_eq_left ⟨hs0, by omega⟩]
        congr 1
        exact dicke_sm_coeff_right a b r.1 s.1 p.1 hs0 (Nat.lt_succ_iff.mp r.2)
          (Nat.lt_succ_iff.mp s.2) hrs
      · rw [dite_eq_right (by omega)]
        have : s.1 = 0 := by omega
        simp [this]
    rw [hL1, hL2, ← Complex.ofReal_add]
    congr 1
    ring
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), add_zero]
    split_ifs with hp_lt
    · rw [map_smul, PiLp.smul_apply, smul_eq_mul, dickeEmbedLM_coord, ite_eq_right hrs, mul_zero]
    · simp

lemma twoSpinSm_pow_dickeEmbed (a b t : ℕ) (x : SpinSpace (a + b)) :
    (twoSpinSm a b ^ t) (dickeEmbedLM a b x) = dickeEmbedLM a b ((spinSm (a + b) ^ t) x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    exact LinearMap.congr_fun (twoSpinSm_dickeEmbed a b) ((spinSm (a + b) ^ t) x)

lemma dickeEmbed_zero_eq_hwVec (a b : ℕ) :
    dickeEmbedLM a b (EuclideanSpace.single ⟨0, Nat.succ_pos (a + b)⟩ (1 : ℂ)) =
      hwVec a b 0 (Nat.zero_le _) := by
  rw [dickeEmbedLM_apply_single, hwVec_zero]
  rw [Finset.sum_eq_single ((⟨0, Nat.succ_pos a⟩ : Fin (a + 1)), (⟨0, Nat.succ_pos b⟩ : Fin (b + 1)))]
  · simp [dickeCoeff]
  · rintro ⟨r, s⟩ _ hne
    rw [ite_eq_right]
    intro h
    dsimp at h
    apply hne
    ext
    · dsimp; omega
    · dsimp; omega
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- The `k = 0` Clebsch-Gordan sector equals the image of the Dicke basis under `dickeEmbed a b`. -/
theorem cgVec_zero_eq_dickeEmbed (a b : ℕ) (t : Fin (a + b + 1)) :
    cgVec a b ⟨⟨0, Nat.succ_pos (min a b)⟩, t⟩ =
      dickeEmbed a b (EuclideanSpace.single t (1 : ℂ)) := by
  unfold cgVec
  dsimp only [Nat.mul_zero, Nat.sub_zero]
  have hhw_norm : ‖hwVec a b 0 (Nat.zero_le _)‖ = 1 := by
    rw [hwVec_zero]
    rw [← EuclideanSpace.basisFun_apply]
    exact (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1)) ℂ).orthonormal.1 _
  rw [hhw_norm, mul_one, ← dickeEmbed_zero_eq_hwVec a b, twoSpinSm_pow_dickeEmbed,
    spinSm_pow_zero (a + b) t.1 (Nat.lt_succ_iff.mp t.2), map_smul, smul_smul]
  have hfac_pos : 0 < Real.sqrt (Su2Rep.ladderFactor (a + b) t.1) :=
    Real.sqrt_pos.mpr (Su2Rep.ladderFactor_pos (Nat.lt_succ_iff.mp t.2))
  have hmul : (((Real.sqrt (Su2Rep.ladderFactor (a + b) t.1))⁻¹ : ℝ) : ℂ) *
      (Real.sqrt (Su2Rep.ladderFactor (a + b) t.1) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hfac_pos), Complex.ofReal_one]
  rw [hmul, one_smul]
  rfl

lemma twoSpinSp_dickeEmbed (a b : ℕ) :
    twoSpinSp a b ∘ₗ dickeEmbedLM a b = dickeEmbedLM a b ∘ₗ spinSp (a + b) := by
  apply (EuclideanSpace.basisFun (Fin (a + b + 1)) ℂ).toBasis.ext
  intro t
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.comp_apply]
  have h1 : dickeEmbedLM a b (EuclideanSpace.single t (1 : ℂ)) =
      cgVec a b ⟨⟨0, Nat.succ_pos (min a b)⟩, t⟩ := (cgVec_zero_eq_dickeEmbed a b t).symm
  cases ht : t.1 with
  | zero =>
    have ht0 : t = ⟨0, Nat.succ_pos (a + b)⟩ := Fin.ext ht
    rw [ht0, spinSp_apply_single, dite_eq_right (lt_irrefl 0), map_zero, dickeEmbed_zero_eq_hwVec]
    exact twoSpinSp_hwVec a b 0 (Nat.zero_le _)
  | succ t' =>
    have ht'_le : t' < a + b := by omega
    have hsp_single : spinSp (a + b) (EuclideanSpace.single t (1 : ℂ)) =
        ((Real.sqrt (((t' + 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - ((t' + 1 : ℕ) : ℝ) + 1)) : ℂ) •
          EuclideanSpace.single (⟨t', by omega⟩ : Fin (a + b + 1)) (1 : ℂ)) := by
      rw [spinSp_apply_single, dite_eq_left (by omega)]
      simp [ht]
    have h2 : dickeEmbedLM a b (EuclideanSpace.single (⟨t', by omega⟩ : Fin (a + b + 1)) (1 : ℂ)) =
        cgVec a b ⟨⟨0, Nat.succ_pos (min a b)⟩, ⟨t', by dsimp; omega⟩⟩ :=
      (cgVec_zero_eq_dickeEmbed a b ⟨t', by omega⟩).symm
    rw [hsp_single, map_smul, h1, h2]
    unfold cgVec
    dsimp only [Nat.mul_zero, Nat.sub_zero]
    rw [ht, map_smul]
    have hsp_pow := (twoSpinSu2Rep a b).Sp_pow_Sm_succ
      (twoSpinSp_hwVec a b 0 (Nat.zero_le _)) (twoSpinSz_hwVec a b 0 (Nat.zero_le _)) t'
    change twoSpinSp a b ((twoSpinSm a b ^ (t' + 1)) (hwVec a b 0 (Nat.zero_le _))) =
      (((t' : ℂ) + 1) * (((a + b : ℕ) : ℂ) - (t' : ℂ))) •
        ((twoSpinSm a b ^ t') (hwVec a b 0 (Nat.zero_le _))) at hsp_pow
    rw [hsp_pow, smul_smul, smul_smul]
    congr 1
    have hhw : ‖hwVec a b 0 (Nat.zero_le _)‖ = 1 := by
      rw [hwVec_zero, ← EuclideanSpace.basisFun_apply]
      exact (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1)) ℂ).orthonormal.1 _
    rw [hhw, mul_one, mul_one, Su2Rep.ladderFactor_succ]
    have hf1 : 0 < Su2Rep.ladderFactor (a + b) t' := Su2Rep.ladderFactor_pos (le_of_lt ht'_le)
    have hf2 : (((t' + 1) * (a + b - t') : ℕ) : ℝ) =
        ((t' + 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - ((t' + 1 : ℕ) : ℝ) + 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (le_of_lt ht'_le)]
      push_cast
      ring
    have hpos2 : 0 < ((t' + 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - ((t' + 1 : ℕ) : ℝ) + 1) := by
      rw [← hf2]
      have : 0 < a + b - t' := by omega
      positivity
    rw [hf2, Real.sqrt_mul (le_of_lt hf1), mul_inv]
    have hcast : (((t' : ℂ) + 1) * (((a + b : ℕ) : ℂ) - (t' : ℂ))) =
        ((((t' + 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - ((t' + 1 : ℕ) : ℝ) + 1) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hsq := Real.mul_self_sqrt (le_of_lt hpos2)
    have hne1 : Real.sqrt (Su2Rep.ladderFactor (a + b) t') ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hf1)
    have hne2 : Real.sqrt (((t' + 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - ((t' + 1 : ℕ) : ℝ) + 1)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hpos2)
    field_simp
    linarith [hsq]

/-! ### Exact Bridge: `maxSpinProj a b = dickeEmbed ∘ₗ dickeEmbed†` -/

lemma dickeProj_apply_cgVec (a b : ℕ) (idx : CGIdx a b) :
    ((dickeEmbed a b).toLinearMap ∘ₗ LinearMap.adjoint (dickeEmbed a b).toLinearMap) (cgVec a b idx) =
      if idx.1.1 = 0 then cgVec a b idx else 0 := by
  by_cases hk0 : idx.1.1 = 0
  · rw [ite_eq_left hk0]
    rcases idx with ⟨⟨k, hk⟩, t⟩
    dsimp only at hk0
    subst hk0
    have hidx : (⟨⟨0, hk⟩, t⟩ : CGIdx a b) = ⟨⟨0, Nat.succ_pos (min a b)⟩, t⟩ := rfl
    rw [hidx, cgVec_zero_eq_dickeEmbed]
    simp only [LinearMap.comp_apply, dickeEmbed_apply]
    have hadj : LinearMap.adjoint (dickeEmbed a b).toLinearMap
        (dickeEmbedLM a b (EuclideanSpace.single t (1 : ℂ))) =
        EuclideanSpace.single t (1 : ℂ) := by
      apply ext_inner_left ℂ
      intro u
      rw [LinearMap.adjoint_inner_right]
      exact dickeEmbedLM_inner a b u _
    rw [hadj]
    rfl
  · rw [ite_eq_right hk0]
    simp only [LinearMap.comp_apply]
    have hadj : LinearMap.adjoint (dickeEmbed a b).toLinearMap (cgVec a b idx) = 0 := by
      apply ext_inner_left ℂ
      intro u
      rw [LinearMap.adjoint_inner_right, inner_zero_right]
      rw [← (EuclideanSpace.basisFun (Fin (a + b + 1)) ℂ).sum_repr' u, map_sum, sum_inner]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [map_smul, inner_smul_left, EuclideanSpace.basisFun_apply]
      have hvec : (dickeEmbed a b).toLinearMap (EuclideanSpace.single t (1 : ℂ)) =
          cgVec a b ⟨⟨0, Nat.succ_pos (min a b)⟩, t⟩ :=
        (cgVec_zero_eq_dickeEmbed a b t).symm
      rw [hvec]
      have hne : (⟨⟨0, Nat.succ_pos (min a b)⟩, t⟩ : CGIdx a b) ≠ idx := by
        intro h
        exact hk0 (congrArg (fun x : CGIdx a b => x.1.1) h).symm
      have horth := (orthonormal_iff_ite.mp (cgVec_orthonormal a b))
        ⟨⟨0, Nat.succ_pos (min a b)⟩, t⟩ idx
      rw [ite_eq_right hne] at horth
      rw [horth, mul_zero]
    rw [hadj, map_zero]

/-- Loophole-closing bridge: Eq. (1) Casimir Lagrange-interpolation product equals the
    orthogonal Dicke projector `dickeEmbed a b ∘ₗ (dickeEmbed a b)†`. -/
theorem maxSpinProj_eq_dickeProj (a b : ℕ) :
    maxSpinProj a b =
      (dickeEmbed a b).toLinearMap ∘ₗ LinearMap.adjoint (dickeEmbed a b).toLinearMap := by
  apply (cgBasis a b).toBasis.ext
  intro idx
  simp only [OrthonormalBasis.coe_toBasis, cgBasis_apply]
  rw [maxSpinProj_apply_cgVec, dickeProj_apply_cgVec]

theorem maxSpinProj_isSymmetric (a b : ℕ) : (maxSpinProj a b).IsSymmetric := by
  rw [maxSpinProj_eq_dickeProj]
  intro x y
  simp only [LinearMap.comp_apply]
  rw [← LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_left]

theorem maxSpinProj_idempotent (a b : ℕ) : maxSpinProj a b * maxSpinProj a b = maxSpinProj a b := by
  apply (cgBasis a b).toBasis.ext
  intro idx
  simp only [OrthonormalBasis.coe_toBasis, cgBasis_apply, mul_apply_eq_comp,
    maxSpinProj_apply_cgVec]
  split_ifs with h
  · rw [maxSpinProj_apply_cgVec, ite_eq_left h]
  · simp

theorem maxSpinProj_range_eq_casimir_eigenspace (a b : ℕ) :
    LinearMap.range (maxSpinProj a b) =
      (twoSpinCasimir a b).eigenspace (((a + b : ℂ) / 2) * (((a + b : ℂ) / 2) + 1)) := by
  have hrange := range_eq_span_of_eigenbasis (cgBasis a b) (maxSpinProj a b)
    (fun idx => if idx.1.1 = 0 then (1 : ℂ) else 0)
    (fun idx => by
      simp only [cgBasis_apply, maxSpinProj_apply_cgVec]
      split_ifs <;> simp)
  have heig := eigenspace_eq_span_of_eigenbasis (cgBasis a b) (twoSpinCasimir a b)
    (fun idx => ((((a + b - 2 * idx.1.1 : ℕ) : ℂ) / 2) *
      ((((a + b - 2 * idx.1.1 : ℕ) : ℂ) / 2) + 1)))
    (fun idx => by simpa [cgBasis_apply] using twoSpinCasimir_cgVec a b idx)
    (((a + b : ℂ) / 2) * (((a + b : ℂ) / 2) + 1))
  rw [hrange, heig]
  congr 1
  ext v
  simp only [Set.mem_range, Subtype.exists]
  constructor
  · rintro ⟨idx, hne, rfl⟩
    have hk0 : idx.1.1 = 0 := by
      by_contra h
      exact hne (by simp [h])
    refine ⟨idx, ?_, rfl⟩
    simp [hk0]
  · rintro ⟨idx, heq, rfl⟩
    have hM : a + b - 2 * idx.1.1 = a + b := by
      apply Su2Rep.casimir_eigval_inj
      simpa [Nat.cast_add] using heq
    have hk0 : idx.1.1 = 0 := by
      have : idx.1.1 ≤ min a b := Nat.lt_succ_iff.mp idx.1.2
      omega
    exact ⟨idx, by simp [hk0], rfl⟩

/-- Explicit matrix elements of `maxSpinProj a b` in the standard basis of `TwoSpinSpace a b`. -/
lemma maxSpinProj_inner_single (a b : ℕ) (r r' : Fin (a + 1)) (s s' : Fin (b + 1)) :
    ⟪EuclideanSpace.single (r', s') (1 : ℂ),
      maxSpinProj a b (EuclideanSpace.single (r, s) (1 : ℂ))⟫_ℂ =
    if r'.1 + s'.1 = r.1 + s.1 then
      ((dickeCoeff a b r'.1 s'.1 * dickeCoeff a b r.1 s.1 : ℝ) : ℂ)
    else 0 := by
  rw [maxSpinProj_eq_dickeProj, LinearMap.comp_apply, ← LinearMap.adjoint_inner_left]
  let eb := EuclideanSpace.basisFun (Fin (a + b + 1)) ℂ
  have hexp : ∀ u v : SpinSpace (a + b),
      ⟪u, v⟫_ℂ = ∑ p : Fin (a + b + 1), starRingEnd ℂ ⟪eb p, u⟫_ℂ * ⟪eb p, v⟫_ℂ := fun u v => by
    rw [euclidean_inner_eq_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [eb, EuclideanSpace.basisFun_inner]
  rw [hexp]
  have hterm : ∀ p : Fin (a + b + 1),
      ⟪eb p, LinearMap.adjoint (dickeEmbed a b).toLinearMap (EuclideanSpace.single (r, s) (1 : ℂ))⟫_ℂ =
        if r.1 + s.1 = p.1 then (dickeCoeff a b r.1 s.1 : ℂ) else 0 := fun p => by
    rw [LinearMap.adjoint_inner_right, dickeEmbed_toLinearMap]
    have h1 : ⟪dickeEmbedLM a b (eb p), EuclideanSpace.single (r, s) (1 : ℂ)⟫_ℂ =
        starRingEnd ℂ ((dickeEmbedLM a b (EuclideanSpace.single p (1 : ℂ))) (r, s)) := by
      rw [← inner_conj_symm]
      congr 1
      simp only [eb, EuclideanSpace.basisFun_apply]
      rw [← EuclideanSpace.basisFun_apply (Fin (a + 1) × Fin (b + 1)) ℂ (r, s),
        EuclideanSpace.basisFun_inner]
    rw [h1, dickeEmbedLM_coord]
    split_ifs <;> simp
  have hterm' : ∀ p : Fin (a + b + 1),
      ⟪eb p, LinearMap.adjoint (dickeEmbed a b).toLinearMap (EuclideanSpace.single (r', s') (1 : ℂ))⟫_ℂ =
        if r'.1 + s'.1 = p.1 then (dickeCoeff a b r'.1 s'.1 : ℂ) else 0 := fun p => by
    rw [LinearMap.adjoint_inner_right, dickeEmbed_toLinearMap]
    have h1 : ⟪dickeEmbedLM a b (eb p), EuclideanSpace.single (r', s') (1 : ℂ)⟫_ℂ =
        starRingEnd ℂ ((dickeEmbedLM a b (EuclideanSpace.single p (1 : ℂ))) (r', s')) := by
      rw [← inner_conj_symm]
      congr 1
      simp only [eb, EuclideanSpace.basisFun_apply]
      rw [← EuclideanSpace.basisFun_apply (Fin (a + 1) × Fin (b + 1)) ℂ (r', s'),
        EuclideanSpace.basisFun_inner]
    rw [h1, dickeEmbedLM_coord]
    split_ifs <;> simp
  simp_rw [hterm, hterm']
  by_cases hsum : r'.1 + s'.1 = r.1 + s.1
  · rw [ite_eq_left hsum]
    have hp_lt : r.1 + s.1 < a + b + 1 := by omega
    rw [Finset.sum_eq_single (⟨r.1 + s.1, hp_lt⟩ : Fin (a + b + 1))]
    · rw [ite_eq_left hsum, ite_eq_left rfl, Complex.conj_ofReal, Complex.ofReal_mul]
    · intro p _ hp
      have hne : r.1 + s.1 ≠ p.1 := fun h => hp (Fin.ext h.symm)
      rw [ite_eq_right hne, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right hsum]
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) hsum
    · simp
    · simp
    · simp

end AKLT
