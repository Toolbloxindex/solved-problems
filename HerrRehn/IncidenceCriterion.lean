module

public import HerrRehn.RationalProjector
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace HerrRehn

open scoped BigOperators Matrix

section BinaryIncidenceCore

variable {n : ℕ}

/-- Core binary-incidence ray theorem: if `G` is transitive, `B` is a binary matrix with
pairwise distinct columns whose rows are orthogonal to a `G`-invariant rational subspace
`W ⊆ 1^⊥`, and `c • P_W = M` is integral (`c > 0`), then for every `a : Fin n` and `m : ℕ`,
`z_m = e_a + m (c P_W e_a)` is an integral layer-one `G`-core point. -/
theorem binary_incidence_core_ray
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G)
    {ι : Type*} [Fintype ι] (B : Matrix ι (Fin n) ℤ)
    (hbin : ∀ r x, B r x = 0 ∨ B r x = 1)
    (hdist : ∀ x y : Fin n, (∀ r : ι, B r x = B r y) → x = y)
    (WQ : Submodule ℚ (Fin n → ℚ))
    (hW_le : Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ))) ≤ sumZeroSubspace n)
    (hW_inv : IsInvariantSubspace G (Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ)))))
    (horth : ∀ r : ι, ∀ w ∈ Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ))),
      ∑ x : Fin n, (B r x : ℝ) * w x = 0)
    {c : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : ∀ i j, (c : ℝ) * realProjMat WQ i j = (M i j : ℝ))
    (a : Fin n) (m : ℕ) :
    let z : Fin n → ℤ := stdBasisInt a + m • M.mulVec (stdBasisInt a)
    intCastVec z = ((1 : Matrix (Fin n) (Fin n) ℝ) + ((m * c : ℕ) : ℝ) • realProjMat WQ).mulVec
      (stdBasisReal a) ∧
    z ∈ layerOne n ∧
    IsCorePoint G z := by
  classical
  set P := realProjMat WQ
  set W := Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ)))
  let T : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) + ((m * c : ℕ) : ℝ) • P
  let z : Fin n → ℤ := stdBasisInt a + m • M.mulVec (stdBasisInt a)
  have hM_mulVec : ∀ x : Fin n → ℤ, intCastVec (M.mulVec x) = (c : ℝ) • P.mulVec (intCastVec x) := by
    intro x
    ext i
    simp only [intCastVec, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, hM i j]
  have hz_eq : intCastVec z = T.mulVec (stdBasisReal a) := by
    ext i
    have h1 : intCastVec z = stdBasisReal a + ((m : ℝ) * (c : ℝ)) • P.mulVec (stdBasisReal a) := by
      rw [show z = stdBasisInt a + m • M.mulVec (stdBasisInt a) from rfl,
        intCastVec_add, intCastVec_stdBasisInt, intCastVec_smul_nat, hM_mulVec,
        intCastVec_stdBasisInt, smul_smul]
    have h2 : T.mulVec (stdBasisReal a) =
        stdBasisReal a + (((m * c : ℕ) : ℝ)) • P.mulVec (stdBasisReal a) := by
      simp [T, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    rw [h1, h2]
    push_cast
    rfl
  have hz_layer : z ∈ layerOne n := by
    have hsumR : ∑ i : Fin n, (z i : ℝ) = 1 := by
      have hmemW : P.mulVec (stdBasisReal a) ∈ W := realProjMat_mulVec_mem WQ (stdBasisReal a)
      have hsumP : ∑ i : Fin n, (P.mulVec (stdBasisReal a)) i = 0 := hW_le hmemW
      have hza := congrArg (fun v : Fin n → ℝ => ∑ i : Fin n, v i) hz_eq
      simp only [intCastVec] at hza
      rw [hza]
      simp only [T, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsumP]
      simp [stdBasisReal]
    change ∑ i : Fin n, z i = 1
    exact_mod_cast hsumR
  have hT_comm : ∀ g ∈ G, ∀ v : Fin n → ℝ, T.mulVec (permAct g v) = permAct g (T.mulVec v) := by
    intro g hg v
    simp only [T, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      permAct_add, permAct_smul]
    rw [realProjMat_comm_permAct WQ hW_inv hg v]
  have hz_core : IsCorePoint G z := by
    intro y hy
    rcases (mem_convexHull_orbitReal_iff G z (intCastVec y)).mp hy with ⟨w, hw0, hw1, hyw⟩
    let q : Fin n → ℝ := ∑ g : G, w g • stdBasisReal (g.1 a)
    have hq0 : ∀ x : Fin n, 0 ≤ q x := by
      intro x
      simp only [q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasisReal]
      refine Finset.sum_nonneg fun g _ => mul_nonneg (hw0 g) ?_
      by_cases h : x = g.1 a <;> simp [h]
    have hq1 : ∑ x : Fin n, q x = 1 := by
      simp only [q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have hstd : ∀ g : G, ∑ x : Fin n, w g * stdBasisReal (g.1 a) x = w g := by
        intro g
        rw [← Finset.mul_sum]
        simp [stdBasisReal]
      simp_rw [hstd]
      exact hw1
    have hy_Tq : intCastVec y = T.mulVec q := by
      rw [hyw]
      have hterm : ∀ g : G, permAct g.1 (intCastVec z) = T.mulVec (stdBasisReal (g.1 a)) := by
        intro g
        rw [hz_eq, ← hT_comm g.1 g.2 (stdBasisReal a), permAct_stdBasisReal]
      simp_rw [hterm]
      rw [show q = ∑ g : G, w g • stdBasisReal (g.1 a) from rfl, Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun g _ => by rw [Matrix.mulVec_smul]
    -- Every row of B annihilates P_W q, so (B y)_r = (B q)_r is an integer in [0, 1].
    have hBq_eq_By : ∀ r : ι, ∑ x : Fin n, (B r x : ℝ) * q x = ((∑ x : Fin n, B r x * y x : ℤ) : ℝ) := by
      intro r
      have hPw_mem : P.mulVec q ∈ W := realProjMat_mulVec_mem WQ q
      have horth_r : ∑ x : Fin n, (B r x : ℝ) * (P.mulVec q) x = 0 := horth r _ hPw_mem
      have hTy : ∀ x : Fin n, (y x : ℝ) = q x + ((m * c : ℕ) : ℝ) * (P.mulVec q) x := by
        intro x
        have hx := congrFun hy_Tq x
        simpa [intCastVec, T, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] using hx
      simp only [Int.cast_sum, Int.cast_mul]
      calc
        ∑ x : Fin n, (B r x : ℝ) * q x
            = ∑ x : Fin n, (B r x : ℝ) * q x +
                ((m * c : ℕ) : ℝ) * ∑ x : Fin n, (B r x : ℝ) * (P.mulVec q) x := by
              rw [horth_r, mul_zero, add_zero]
        _ = ∑ x : Fin n, (B r x : ℝ) * (q x + ((m * c : ℕ) : ℝ) * (P.mulVec q) x) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ x : Fin n, (B r x : ℝ) * (y x : ℝ) := by
              exact Finset.sum_congr rfl fun x _ => by rw [hTy x]
    have hrow_agree : ∀ r : ι, ∀ x₁ x₂ : Fin n, 0 < q x₁ → 0 < q x₂ → B r x₁ = B r x₂ := by
      intro r x₁ x₂ hx₁ hx₂
      let sInt : ℤ := ∑ x : Fin n, B r x * y x
      have hs_eq : ∑ x : Fin n, (B r x : ℝ) * q x = (sInt : ℝ) := hBq_eq_By r
      have hB01 : ∀ x : Fin n, (0 : ℝ) ≤ (B r x : ℝ) ∧ (B r x : ℝ) ≤ 1 := by
        intro x
        rcases hbin r x with h0 | h1
        · simp [h0]
        · simp [h1]
      have hs_ge0 : (0 : ℝ) ≤ (sInt : ℝ) := by
        rw [← hs_eq]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (hB01 x).1 (hq0 x)
      have hs_le1 : (sInt : ℝ) ≤ 1 := by
        rw [← hs_eq, ← hq1]
        exact Finset.sum_le_sum fun x _ => by nlinarith [(hB01 x).2, hq0 x]
      have hsInt_ge0 : 0 ≤ sInt := by exact_mod_cast hs_ge0
      have hsInt_le1 : sInt ≤ 1 := by exact_mod_cast hs_le1
      have hs_cases : sInt = 0 ∨ sInt = 1 := by omega
      rcases hs_cases with hs0 | hs1
      · rw [hs0, Int.cast_zero] at hs_eq
        have hterm0 : ∀ x : Fin n, 0 < q x → B r x = 0 := by
          intro x hqx
          have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (B r j : ℝ) * q j :=
            fun j _ => mul_nonneg (hB01 j).1 (hq0 j)
          have hprod0 : (B r x : ℝ) * q x = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hs_eq x (Finset.mem_univ x)
          have hBr0 : (B r x : ℝ) = 0 := (mul_eq_zero.mp hprod0).resolve_right (ne_of_gt hqx)
          exact_mod_cast hBr0
        rw [hterm0 x₁ hx₁, hterm0 x₂ hx₂]
      · rw [hs1, Int.cast_one] at hs_eq
        have hcomp : ∑ x : Fin n, (1 - (B r x : ℝ)) * q x = 0 := by
          calc
            ∑ x : Fin n, (1 - (B r x : ℝ)) * q x
                = (∑ x : Fin n, q x) - ∑ x : Fin n, (B r x : ℝ) * q x := by
                  simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
            _ = 1 - 1 := by rw [hq1, hs_eq]
            _ = 0 := sub_self 1
        have hterm1 : ∀ x : Fin n, 0 < q x → B r x = 1 := by
          intro x hqx
          have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (1 - (B r j : ℝ)) * q j :=
            fun j _ => mul_nonneg (by linarith [(hB01 j).2]) (hq0 j)
          have hprod0 : (1 - (B r x : ℝ)) * q x = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hcomp x (Finset.mem_univ x)
          have hBr1 : 1 - (B r x : ℝ) = 0 := (mul_eq_zero.mp hprod0).resolve_right (ne_of_gt hqx)
          have hBr1' : (B r x : ℝ) = 1 := by linarith
          exact_mod_cast hBr1'
        rw [hterm1 x₁ hx₁, hterm1 x₂ hx₂]
    -- Since ∑ q x = 1, there is a unique x₀ with q x₀ > 0, so q = e_{x₀}.
    have hex_pos : ∃ x₀ : Fin n, 0 < q x₀ := by
      by_contra hall
      push Not at hall
      have hqzero : ∀ x : Fin n, q x = 0 := fun x => le_antisymm (hall x) (hq0 x)
      have : ∑ x : Fin n, q x = 0 := by simp [hqzero]
      linarith
    rcases hex_pos with ⟨x₀, hx₀⟩
    have hq_zero_ne : ∀ x : Fin n, x ≠ x₀ → q x = 0 := by
      intro x hne
      by_contra hqx_ne
      have hqx_pos : 0 < q x := lt_of_le_of_ne (hq0 x) (Ne.symm hqx_ne)
      exact hne (hdist x x₀ fun r => hrow_agree r x x₀ hqx_pos hx₀)
    have hq_eq_e : q = stdBasisReal x₀ := by
      have hqx0 : q x₀ = 1 := by
        rw [← hq1]
        symm
        rw [Finset.sum_eq_single x₀]
        · intro x _ hne; exact hq_zero_ne x hne
        · intro h; exact absurd (Finset.mem_univ _) h
      ext x
      by_cases h : x = x₀
      · subst h; simp [stdBasisReal, hqx0]
      · simp [stdBasisReal, h, hq_zero_ne x h]
    rcases htrans a x₀ with ⟨g₀, hg₀, hg₀a⟩
    refine ⟨g₀, hg₀, ?_⟩
    apply intCastVec_injective
    rw [permAct_intCastVec, hz_eq, ← hT_comm g₀ hg₀ (stdBasisReal a), permAct_stdBasisReal,
      hg₀a, ← hq_eq_e, hy_Tq]
  exact ⟨hz_eq, hz_layer, hz_core⟩

/-- If `W ≠ ⊥` is `G`-invariant and `G` is transitive, then `P_W e_a ≠ 0` for every `a : Fin n`. -/
theorem realProjMat_stdBasis_ne_zero_of_transitive
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G)
    (WQ : Submodule ℚ (Fin n → ℚ))
    (hW_ne : Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ))) ≠ ⊥)
    (hW_inv : IsInvariantSubspace G (Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ)))))
    (a : Fin n) :
    (realProjMat WQ).mulVec (stdBasisReal a) ≠ 0 := by
  intro ha0
  have hall : ∀ x : Fin n, (realProjMat WQ).mulVec (stdBasisReal x) = 0 := by
    intro x
    rcases htrans a x with ⟨g, hg, hga⟩
    rw [← hga, ← permAct_stdBasisReal g a, realProjMat_comm_permAct WQ hW_inv hg, ha0, permAct_zero]
  apply hW_ne
  rw [Submodule.eq_bot_iff]
  intro w hw
  have hPw : (realProjMat WQ).mulVec w = w := realProjMat_mulVec_eq_self_of_mem WQ hw
  have hw_exp : w = ∑ x : Fin n, w x • stdBasisReal x := by
    ext i; simp [stdBasisReal, Pi.single_apply]
  rw [← hPw, hw_exp, Matrix.mulVec_sum]
  simp [Matrix.mulVec_smul, hall]

end BinaryIncidenceCore

section Proposition4

variable {n : ℕ}

/-- Linear map `T_m = I + m c P_W` restricted to `sumZeroSubspace n`. -/
noncomputable def incTransRestrictSumZero
    (WQ : Submodule ℚ (Fin n → ℚ))
    (hW_le : Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ))) ≤ sumZeroSubspace n)
    (c m : ℕ) : sumZeroSubspace n →ₗ[ℝ] sumZeroSubspace n where
  toFun v :=
    ⟨v.1 + ((m * c : ℕ) : ℝ) • (realProjMat WQ).mulVec v.1,
      (sumZeroSubspace n).add_mem v.2
        ((sumZeroSubspace n).smul_mem _ (hW_le (realProjMat_mulVec_mem WQ v.1)))⟩
  map_add' x y := by
    apply Subtype.ext
    change (x.1 + y.1) + ((m * c : ℕ) : ℝ) • (realProjMat WQ).mulVec (x.1 + y.1) =
      (x.1 + ((m * c : ℕ) : ℝ) • (realProjMat WQ).mulVec x.1) +
      (y.1 + ((m * c : ℕ) : ℝ) • (realProjMat WQ).mulVec y.1)
    rw [Matrix.mulVec_add, smul_add]
    abel
  map_smul' r x := by
    apply Subtype.ext
    change (r • x.1) + ((m * c : ℕ) : ℝ) • (realProjMat WQ).mulVec (r • x.1) =
      r • (x.1 + ((m * c : ℕ) : ℝ) • (realProjMat WQ).mulVec x.1)
    rw [Matrix.mulVec_smul, smul_add, smul_comm]

/-- Exact normalized simplex volume determinant: `det(T_m |_{1^⊥}) = (1 + m c)^(dim W)`. -/
theorem det_incTransRestrictSumZero (hn : 0 < n)
    (WQ : Submodule ℚ (Fin n → ℚ))
    (hW_le : Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ))) ≤ sumZeroSubspace n)
    (c m : ℕ) :
    LinearMap.det (incTransRestrictSumZero WQ hW_le c m) =
      (1 + (m : ℝ) * (c : ℝ)) ^
        Module.finrank ℝ (Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ)))) := by
  classical
  set W := Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ)))
  set UQ := orthComplementInSumZeroQ WQ
  set U := Submodule.span ℝ (ratCastVec '' (UQ : Set (Fin n → ℚ)))
  have hWQ : WQ ≤ sumZeroSubspaceQ n := VQ_le_sumZeroQ_of_span_le hW_le
  have hU_le : U ≤ sumZeroSubspace n := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    change ∑ i : Fin n, (u i : ℝ) = 0
    have hus : ∑ i : Fin n, u i = 0 := hu.1
    exact_mod_cast hus
  -- Submodules W' and U' inside `sumZeroSubspace n`.
  let W' : Submodule ℝ (sumZeroSubspace n) := Submodule.comap (sumZeroSubspace n).subtype W
  let U' : Submodule ℝ (sumZeroSubspace n) := Submodule.comap (sumZeroSubspace n).subtype U
  have hcompl : IsCompl W' U' := by
    constructor
    · rw [disjoint_iff]
      apply le_antisymm _ bot_le
      intro x hx
      rw [Submodule.mem_bot]
      apply Subtype.ext
      have hxW : x.1 ∈ W := hx.1
      have hxU : x.1 ∈ U := hx.2
      have hPW : (realProjMat WQ).mulVec x.1 = x.1 := realProjMat_mulVec_eq_self_of_mem WQ hxW
      have hPU : (realProjMat UQ).mulVec x.1 = x.1 := realProjMat_mulVec_eq_self_of_mem UQ hxU
      calc
        x.1 = (realProjMat WQ).mulVec ((realProjMat UQ).mulVec x.1) := by rw [hPU, hPW]
        _ = (realProjMat WQ * realProjMat UQ).mulVec x.1 := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [realProjMat_mul_orthComplement, Matrix.zero_mulVec]
    · rw [codisjoint_iff]
      apply le_antisymm le_top
      intro x _
      rw [Submodule.mem_sup]
      have hdecomp := real_decomp_sumZero hn hWQ x.1
      have hsumx : ∑ i : Fin n, x.1 i = 0 := x.2
      rw [hsumx, zero_div, zero_smul, zero_add] at hdecomp
      let xW : sumZeroSubspace n := ⟨(realProjMat WQ).mulVec x.1,
        hW_le (realProjMat_mulVec_mem WQ x.1)⟩
      let xU : sumZeroSubspace n := ⟨(realProjMat UQ).mulVec x.1,
        hU_le (realProjMat_mulVec_mem UQ x.1)⟩
      refine ⟨xW, realProjMat_mulVec_mem WQ x.1, xU, realProjMat_mulVec_mem UQ x.1, ?_⟩
      apply Subtype.ext
      exact hdecomp.symm
  -- Combined basis of `sumZeroSubspace n` from `finBasis W'` and `finBasis U'`.
  let : Module.Free ℝ W' := Module.Free.of_divisionRing ℝ W'
  let : Module.Free ℝ U' := Module.Free.of_divisionRing ℝ U'
  let bW := Module.finBasis ℝ W'
  let bU := Module.finBasis ℝ U'
  let b : Module.Basis (Fin (Module.finrank ℝ W') ⊕ Fin (Module.finrank ℝ U')) ℝ
      (sumZeroSubspace n) :=
    (bW.prod bU).map (Submodule.prodEquivOfIsCompl W' U' hcompl)
  let T := incTransRestrictSumZero WQ hW_le c m
  have hT_bW : ∀ j : Fin (Module.finrank ℝ W'),
      T (b (Sum.inl j)) = (1 + (m : ℝ) * (c : ℝ)) • b (Sum.inl j) := by
    intro j
    apply Subtype.ext
    have hmem : (b (Sum.inl j)).1 ∈ W := by
      have : b (Sum.inl j) = (bW j : sumZeroSubspace n) := by
        simp [b, Module.Basis.prod_apply]
      rw [this]
      exact (bW j).2
    have hP : (realProjMat WQ).mulVec (b (Sum.inl j)).1 = (b (Sum.inl j)).1 :=
      realProjMat_mulVec_eq_self_of_mem WQ hmem
    change (b (Sum.inl j)).1 + ((m * c : ℕ) : ℝ) • (realProjMat WQ).mulVec (b (Sum.inl j)).1 =
      (1 + (m : ℝ) * (c : ℝ)) • (b (Sum.inl j)).1
    rw [hP]
    ext i
    simp [Nat.cast_mul]
    ring
  have hT_bU : ∀ j : Fin (Module.finrank ℝ U'),
      T (b (Sum.inr j)) = (1 : ℝ) • b (Sum.inr j) := by
    intro j
    apply Subtype.ext
    have hmem : (b (Sum.inr j)).1 ∈ U := by
      have : b (Sum.inr j) = (bU j : sumZeroSubspace n) := by
        simp [b, Module.Basis.prod_apply]
      rw [this]
      exact (bU j).2
    have hPU : (realProjMat UQ).mulVec (b (Sum.inr j)).1 = (b (Sum.inr j)).1 :=
      realProjMat_mulVec_eq_self_of_mem UQ hmem
    have hPW : (realProjMat WQ).mulVec (b (Sum.inr j)).1 = 0 := by
      rw [← hPU, Matrix.mulVec_mulVec, realProjMat_mul_orthComplement, Matrix.zero_mulVec]
    change (b (Sum.inr j)).1 + ((m * c : ℕ) : ℝ) • (realProjMat WQ).mulVec (b (Sum.inr j)).1 =
      (1 : ℝ) • (b (Sum.inr j)).1
    rw [hPW, smul_zero, add_zero, one_smul]
  let d : Fin (Module.finrank ℝ W') ⊕ Fin (Module.finrank ℝ U') → ℝ :=
    Sum.elim (fun _ => 1 + (m : ℝ) * (c : ℝ)) (fun _ => 1)
  have hmat : LinearMap.toMatrix b b T = Matrix.diagonal d := by
    apply Matrix.ext
    intro r s
    rw [LinearMap.toMatrix_apply]
    cases s with
    | inl j =>
      rw [hT_bW j, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
        Matrix.diagonal_apply]
      by_cases h : Sum.inl j = r
      · subst h; simp [d]
      · have h' : r ≠ Sum.inl j := Ne.symm h
        simp [h, h']
    | inr j =>
      rw [hT_bU j, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
        Matrix.diagonal_apply]
      by_cases h : Sum.inr j = r
      · subst h; simp [d]
      · have h' : r ≠ Sum.inr j := Ne.symm h
        simp [h, h']
  have hdet : LinearMap.det T = (1 + (m : ℝ) * (c : ℝ)) ^ Module.finrank ℝ W' := by
    rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]
    rw [Fintype.prod_sum_type]
    simp [d, Finset.prod_const]
  have hrank : Module.finrank ℝ W' = Module.finrank ℝ W := by
    let e : W' ≃ₗ[ℝ] W :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, hW_le y.2⟩, y.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    exact e.finrank_eq
  rw [hdet, hrank]

/-- Rational kernel of a `G`-invariant family `ℱ` of subsets of `Fin n`. -/
def familyKernelQ (ℱ : Finset (Finset (Fin n))) : Submodule ℚ (Fin n → ℚ) where
  carrier := {w | ∀ F ∈ ℱ, ∑ x ∈ F, w x = 0}
  add_mem' {a b} ha hb F hF := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, ha F hF, hb F hF, add_zero]
  zero_mem' F _ := by simp
  smul_mem' c {x} hx F hF := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx F hF, mul_zero]

/-- **Proposition 4** (`RESULT-5.md`, Section 2): General binary incidence criterion.
Given a transitive group `G` on `Fin n` (`n ≥ 1`), a `G`-invariant family `ℱ` of subsets of
`Fin n` with at least one nonempty set, pairwise distinct incidence columns, and nonzero kernel
`W = ker B`, any positive integer `c` with `c P_W` integral yields for every `a : Fin n` and
every `m : ℕ` an integral layer-one `G`-core point `z_m = (I + m c P_W) e_a`, pairwise distinct
across `m : ℕ`, with orbit-simplex normalized volume `(1 + m c)^(dim W)`. -/
theorem proposition4_incidence_criterion
    (hn : 0 < n)
    {G : Subgroup (Equiv.Perm (Fin n))} (htrans : IsTransitive G)
    (ℱ : Finset (Finset (Fin n)))
    (hℱ_inv : ∀ g ∈ G, ∀ F ∈ ℱ, F.image g ∈ ℱ)
    (hℱ_nonempty : ∃ F ∈ ℱ, F.Nonempty)
    (hdist : ∀ x y : Fin n, (∀ F ∈ ℱ, (x ∈ F ↔ y ∈ F)) → x = y)
    (hker_ne : familyKernelQ ℱ ≠ ⊥) :
    let WQ := familyKernelQ ℱ
    let W := Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ)))
    W ≤ sumZeroSubspace n ∧
    IsInvariantSubspace G W ∧
    ∃ c : ℕ, 0 < c ∧ ∃ M : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, (c : ℝ) * realProjMat WQ i j = (M i j : ℝ)) ∧
      ∀ a : Fin n,
        let z : ℕ → (Fin n → ℤ) := fun m => stdBasisInt a + m • M.mulVec (stdBasisInt a)
        Function.Injective z ∧
        (∀ m : ℕ,
          intCastVec (z m) =
            ((1 : Matrix (Fin n) (Fin n) ℝ) + ((m * c : ℕ) : ℝ) • realProjMat WQ).mulVec
              (stdBasisReal a) ∧
          z m ∈ layerOne n ∧
          IsCorePoint G (z m)) ∧
        (∀ (hWle : W ≤ sumZeroSubspace n) (m : ℕ),
          LinearMap.det (incTransRestrictSumZero WQ hWle c m) =
            (1 + (m : ℝ) * (c : ℝ)) ^ Module.finrank ℝ W) := by
  classical
  set WQ := familyKernelQ ℱ
  set W := Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin n → ℚ)))
  -- Step 1: Transitivity + nonempty F ∈ ℱ implies every coordinate belongs to the same positive
  -- number k > 0 of sets in ℱ, so ker B ⊆ 1^⊥.
  let deg (x : Fin n) : ℕ := (ℱ.filter fun F => x ∈ F).card
  have hdeg_const : ∀ x y : Fin n, deg x = deg y := by
    intro x y
    rcases htrans x y with ⟨g, hg, hgx⟩
    have hmap : (ℱ.filter fun F => x ∈ F).image (fun F => F.image g) =
        ℱ.filter fun F => y ∈ F := by
      ext H
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨F, ⟨hF, hxF⟩, rfl⟩
        refine ⟨hℱ_inv g hg F hF, ?_⟩
        rw [← hgx]
        exact Finset.mem_image_of_mem g hxF
      · rintro ⟨hH, hyH⟩
        let ginv : Equiv.Perm (Fin n) := g⁻¹
        refine ⟨H.image ginv, ⟨hℱ_inv ginv (G.inv_mem hg) H hH, ?_⟩, ?_⟩
        · have : ginv y = x := by simp [ginv, ← hgx]
          rw [← this]
          exact Finset.mem_image_of_mem ginv hyH
        · ext z
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩; simpa [ginv] using hv
          · intro hz; exact ⟨ginv z, ⟨z, hz, rfl⟩, by simp [ginv]⟩
    have hinj : Set.InjOn (fun F : Finset (Fin n) => F.image g)
        ((ℱ.filter fun F => x ∈ F) : Set (Finset (Fin n))) := by
      intro F₁ _ F₂ _ heq
      ext z
      have hmem := Finset.ext_iff.mp heq (g z)
      simpa [Finset.mem_image] using hmem
    change (ℱ.filter fun F => x ∈ F).card = (ℱ.filter fun F => y ∈ F).card
    rw [← hmap]
    exact (Finset.card_image_of_injOn hinj).symm
  rcases hℱ_nonempty with ⟨F₀, hF₀, ⟨x₀, hx₀⟩⟩
  have hdeg_pos : 0 < deg x₀ := Finset.card_pos.mpr ⟨F₀, Finset.mem_filter.mpr ⟨hF₀, hx₀⟩⟩
  have hWQ_le : WQ ≤ sumZeroSubspaceQ n := by
    intro w hw
    have hsum_F : ∑ F ∈ ℱ, ∑ x ∈ F, w x = 0 := Finset.sum_eq_zero fun F hF => hw F hF
    have hdouble : ∑ F ∈ ℱ, ∑ x ∈ F, w x = ∑ x : Fin n, (deg x : ℚ) * w x := by
      calc
        ∑ F ∈ ℱ, ∑ x ∈ F, w x
            = ∑ F ∈ ℱ, ∑ x : Fin n, if x ∈ F then w x else 0 := by
              refine Finset.sum_congr rfl fun F _ => ?_
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ x : Fin n, ∑ F ∈ ℱ, if x ∈ F then w x else 0 := Finset.sum_comm
        _ = ∑ x : Fin n, (deg x : ℚ) * w x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hdouble] at hsum_F
    have hconst : ∑ x : Fin n, (deg x : ℚ) * w x = (deg x₀ : ℚ) * ∑ x : Fin n, w x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [hdeg_const x x₀]
    rw [hconst] at hsum_F
    have hdeg_ne : (deg x₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hdeg_pos)
    exact (mul_eq_zero.mp hsum_F).resolve_left hdeg_ne
  have hW_le : W ≤ sumZeroSubspace n := by
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    change ∑ x : Fin n, (w x : ℝ) = 0
    have hws : ∑ x : Fin n, w x = 0 := hWQ_le hw
    exact_mod_cast hws
  -- Step 2: W is G-invariant.
  have hWQ_inv : ∀ g ∈ G, ∀ w ∈ WQ, permAct g w ∈ WQ := by
    intro g hg w hw F hF
    let ginv : Equiv.Perm (Fin n) := g⁻¹
    have hFinv : F.image ginv ∈ ℱ := hℱ_inv ginv (G.inv_mem hg) F hF
    have hsum : ∑ x ∈ F, permAct g w x = ∑ y ∈ F.image ginv, w y := by
      rw [Finset.sum_image (f := w) (g := ginv) (fun a _ b _ h => ginv.injective h)]
      rfl
    rw [hsum]
    exact hw (F.image ginv) hFinv
  have hW_inv : IsInvariantSubspace G W := by
    intro g hg v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨w, hw, rfl⟩
      rw [← permAct_ratCastVec]
      exact Submodule.subset_span ⟨permAct g w, hWQ_inv g hg w hw, rfl⟩
    · rw [permAct_zero]; exact W.zero_mem
    · intro x y _ _ hx hy; rw [permAct_add]; exact W.add_mem hx hy
    · intro r x _ hx; rw [permAct_smul]; exact W.smul_mem r hx
  -- Step 3: Binary incidence matrix indexed by `F : ℱ` satisfies `binary_incidence_core_ray`.
  let B : Matrix ℱ (Fin n) ℤ := Matrix.of fun F x => if x ∈ F.1 then 1 else 0
  have hbin : ∀ F x, B F x = 0 ∨ B F x = 1 := by
    intro F x
    by_cases h : x ∈ F.1 <;> simp [B, h]
  have hdistB : ∀ x y : Fin n, (∀ F : ℱ, B F x = B F y) → x = y := by
    intro x y hxy
    apply hdist x y
    intro F hF
    have h := hxy ⟨F, hF⟩
    by_cases hx : x ∈ F <;> by_cases hy : y ∈ F <;> simp [B, hx, hy] at h ⊢
  have horthB : ∀ F : ℱ, ∀ w ∈ W, ∑ x : Fin n, (B F x : ℝ) * w x = 0 := by
    intro F w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨q, hq, rfl⟩
      have hqF : ∑ x ∈ F.1, q x = 0 := hq F.1 F.2
      have hsum : ∑ x : Fin n, (B F x : ℝ) * (q x : ℝ) = ∑ x ∈ F.1, (q x : ℝ) := by
        calc
          ∑ x : Fin n, (B F x : ℝ) * (q x : ℝ)
              = ∑ x : Fin n, if x ∈ F.1 then (q x : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hx : x ∈ F.1 <;> simp [B, hx]
          _ = ∑ x ∈ F.1, (q x : ℝ) := by
                rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [show (∑ x : Fin n, (B F x : ℝ) * ratCastVec q x) =
        ∑ x : Fin n, (B F x : ℝ) * (q x : ℝ) from rfl, hsum]
      exact_mod_cast hqF
    · simp
    · intro x y _ _ hx hy
      simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    · intro r x _ hx
      simp_rw [Pi.smul_apply, smul_eq_mul]
      calc
        ∑ i : Fin n, (B F i : ℝ) * (r * x i)
            = r * ∑ i : Fin n, (B F i : ℝ) * x i := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hx, mul_zero]
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    apply hker_ne
    rw [Submodule.eq_bot_iff]
    intro q hq
    have hqR : ratCastVec q ∈ W := Submodule.subset_span ⟨q, hq, rfl⟩
    rw [hbot, Submodule.mem_bot] at hqR
    exact ratCastVec_injective (by simpa [ratCastVec_zero] using hqR)
  obtain ⟨c, hc, M, hM⟩ := exists_pos_int_mul_realProjMat WQ
  refine ⟨hW_le, hW_inv, c, hc, M, hM, fun a => ?_⟩
  have hMa_ne : M.mulVec (stdBasisInt a) ≠ 0 := by
    intro h0
    have hPa : (realProjMat WQ).mulVec (stdBasisReal a) ≠ 0 :=
      realProjMat_stdBasis_ne_zero_of_transitive htrans WQ hW_ne hW_inv a
    have hM_eq : intCastVec (M.mulVec (stdBasisInt a)) =
        (c : ℝ) • (realProjMat WQ).mulVec (stdBasisReal a) := by
      ext i
      simp only [intCastVec, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Int.cast_sum, Int.cast_mul, Finset.mul_sum, ← intCastVec_stdBasisInt]
      exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, hM i j]
    rw [h0] at hM_eq
    have h0R : (c : ℝ) • (realProjMat WQ).mulVec (stdBasisReal a) = 0 := by
      rw [← hM_eq]; ext i; simp [intCastVec]
    have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hc)
    exact hPa ((smul_eq_zero.mp h0R).resolve_left hcR)
  refine ⟨?_, ?_, ?_⟩
  · intro m₁ m₂ heq
    dsimp only at heq
    have hdiff : (m₁ : ℤ) • M.mulVec (stdBasisInt a) = (m₂ : ℤ) • M.mulVec (stdBasisInt a) := by
      have hsub := congrArg (fun v => v - stdBasisInt a) heq
      simpa using hsub
    have hsub0 : ((m₁ : ℤ) - (m₂ : ℤ)) • M.mulVec (stdBasisInt a) = 0 := by
      rw [sub_smul, hdiff, sub_self]
    have hm_eq : (m₁ : ℤ) - (m₂ : ℤ) = 0 := (smul_eq_zero.mp hsub0).resolve_right hMa_ne
    omega
  · intro m
    exact binary_incidence_core_ray htrans B hbin hdistB WQ hW_le hW_inv horthB hM a m
  · intro hWle m
    exact det_incTransRestrictSumZero hn WQ hWle c m

end Proposition4

end HerrRehn
