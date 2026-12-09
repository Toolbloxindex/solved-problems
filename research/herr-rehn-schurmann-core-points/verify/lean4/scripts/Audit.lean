import HerrRehn

namespace HerrRehn.Audit

open scoped BigOperators Matrix

/-! ### Non-Vacuity Check 1: `n = 3`, `S_3` (2-homogeneous finite case + explicit core/non-core control) -/

theorem nonvacuity_s3_finite_and_core_control :
    let G : Subgroup (Equiv.Perm (Fin 3)) := ⊤
    IsTransitive G ∧
    IsTwoHomogeneous G ∧
    IsIrreducibleOnSumZero G ∧
    FiniteCorePointsModOnes G ∧
    IsCorePoint G (stdBasisInt (0 : Fin 3)) ∧
    ¬ IsCorePoint G ![2, 0, 0] := by
  let G : Subgroup (Equiv.Perm (Fin 3)) := ⊤
  have htrans : IsTransitive G := by
    intro x y
    exact ⟨Equiv.swap x y, Subgroup.mem_top _, by simp⟩
  have h2h : IsTwoHomogeneous G := by
    intro a b c d hab hcd
    -- Build an explicit permutation sending a ↦ c and b ↦ d.
    let g₁ : Equiv.Perm (Fin 3) := Equiv.swap a c
    have hg1_a : g₁ a = c := Equiv.swap_apply_left a c
    have hg1_b_ne_c : g₁ b ≠ c := by
      intro h; exact hab (g₁.injective (h.trans hg1_a.symm)).symm
    let g : Equiv.Perm (Fin 3) := Equiv.swap (g₁ b) d * g₁
    refine ⟨g, Subgroup.mem_top _, ?_⟩
    have hga : g a = c := by
      simp only [g, Equiv.Perm.mul_apply, hg1_a]
      exact Equiv.swap_apply_of_ne_of_ne hg1_b_ne_c.symm hcd
    have hgb : g b = d := by
      simp only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    rw [hga, hgb]
  have hirred : IsIrreducibleOnSumZero G :=
    (isTwoHomogeneous_iff_isIrreducibleOnSumZero (by omega) htrans).mp h2h
  have hfin : FiniteCorePointsModOnes G :=
    (theorem1_conjecture21 (by omega) htrans).mpr h2h
  -- Standard basis vector e_0 = (1, 0, 0) is a G-core point.
  have hcore_e0 : IsCorePoint G (stdBasisInt (0 : Fin 3)) := by
    intro y hy
    classical
    rcases (mem_convexHull_orbitReal_iff G (stdBasisInt (0 : Fin 3)) (intCastVec y)).mp hy with
      ⟨w, hw0, hw1, hyw⟩
    have hy_nonneg : ∀ i : Fin 3, 0 ≤ y i := by
      intro i
      have hR : (0 : ℝ) ≤ (y i : ℝ) := by
        have hi := congrFun hyw i
        simp only [intCastVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
        rw [hi]
        refine Finset.sum_nonneg fun g _ => mul_nonneg (hw0 g) ?_
        rw [← permAct_intCastVec, permAct_stdBasisInt, intCastVec_stdBasisInt]
        by_cases h : i = g.1 0 <;> simp [stdBasisReal, h]
      exact_mod_cast hR
    have hy_sum : ∑ i : Fin 3, y i = 1 :=
      mem_layerOne_of_mem_convexHull (stdBasisInt_mem_layerOne 0) hy
    have hy_sum' : y 0 + y 1 + y 2 = 1 := by
      simpa [Fin.sum_univ_three] using hy_sum
    have hy0 := hy_nonneg 0
    have hy1 := hy_nonneg 1
    have hy2 := hy_nonneg 2
    have hcases : (y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 0) ∨
        (y 0 = 0 ∧ y 1 = 1 ∧ y 2 = 0) ∨ (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 1) := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · refine ⟨1, Subgroup.mem_top _, ?_⟩
      ext i; fin_cases i <;> simp [stdBasisInt, h0, h1, h2]
    · refine ⟨Equiv.swap (0 : Fin 3) 1, Subgroup.mem_top _, ?_⟩
      rw [permAct_stdBasisInt, Equiv.swap_apply_left]
      ext i; fin_cases i <;> simp [stdBasisInt, h0, h1, h2]
    · refine ⟨Equiv.swap (0 : Fin 3) 2, Subgroup.mem_top _, ?_⟩
      rw [permAct_stdBasisInt, Equiv.swap_apply_left]
      ext i; fin_cases i <;> simp [stdBasisInt, h0, h1, h2]
  -- Non-core control: ![2, 0, 0] is NOT core because ![1, 1, 0] is the midpoint of ![2, 0, 0] and ![0, 2, 0].
  have hnot_core : ¬ IsCorePoint G ![2, 0, 0] := by
    intro hcore
    let y : Fin 3 → ℤ := ![1, 1, 0]
    have hy_mem : intCastVec y ∈ convexHull ℝ (orbitReal G ![2, 0, 0]) := by
      have h1 : intCastVec ![2, 0, 0] ∈ convexHull ℝ (orbitReal G ![2, 0, 0]) :=
        subset_convexHull ℝ _ (mem_orbitReal_self G _)
      have h2 : intCastVec ![0, 2, 0] ∈ convexHull ℝ (orbitReal G ![2, 0, 0]) := by
        apply subset_convexHull ℝ _
        refine ⟨![0, 2, 0], ⟨Equiv.swap (0 : Fin 3) 1, Subgroup.mem_top _, ?_⟩, rfl⟩
        ext i; fin_cases i <;> decide
      have hmid := (convex_convexHull ℝ (orbitReal G ![2, 0, 0])) h1 h2
        (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      have heq : (1 / 2 : ℝ) • intCastVec ![2, 0, 0] + (1 / 2 : ℝ) • intCastVec ![0, 2, 0] =
          intCastVec y := by
        ext i; fin_cases i <;> norm_num [intCastVec, y]
      rwa [heq] at hmid
    rcases hcore y hy_mem with ⟨g, _, hgy⟩
    have hval : y (g 0) = 2 := by
      have := congrFun hgy (g 0)
      simpa [permAct] using this.symm
    have hle1 : y (g 0) ≤ 1 := by
      generalize g 0 = k
      fin_cases k <;> decide
    omega
  exact ⟨htrans, h2h, hirred, hfin, hcore_e0, hnot_core⟩

/-! ### Non-Vacuity Check 2: `n = 4`, `C_4` (imprimitive group, HRS Example 26) -/

/-- Cyclic shift permutation `i ↦ i + k` on `Fin n`. -/
def cyclicShift {n : ℕ} [NeZero n] (k : Fin n) : Equiv.Perm (Fin n) where
  toFun i := i + k
  invFun i := i - k
  left_inv i := by simp
  right_inv i := by simp

/-- Cyclic subgroup `C_n ≤ Equiv.Perm (Fin n)` of all cyclic shifts. -/
def cyclicGroup (n : ℕ) [NeZero n] : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {g | ∃ k : Fin n, g = cyclicShift k}
  mul_mem' := by
    rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
    refine ⟨k₂ + k₁, ?_⟩
    ext i
    simp [cyclicShift, Equiv.Perm.mul_apply, add_assoc]
  one_mem' := ⟨0, by ext i; simp [cyclicShift]⟩
  inv_mem' := by
    rintro _ ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    ext i
    change (i - k : Fin n).val = (i + -k : Fin n).val
    rw [sub_eq_add_neg]

theorem cyclicGroup_transitive (n : ℕ) [NeZero n] : IsTransitive (cyclicGroup n) := by
  intro x y
  refine ⟨cyclicShift (y - x), ⟨y - x, rfl⟩, ?_⟩
  simp [cyclicShift]

theorem nonvacuity_c4_imprimitive :
    IsTransitive (cyclicGroup 4) ∧
    ¬ IsPrimitive (cyclicGroup 4) ∧
    ¬ IsTwoHomogeneous (cyclicGroup 4) ∧
    ¬ FiniteCorePointsModOnes (cyclicGroup 4) ∧
    (∃ z w : Fin 4 → ℤ,
      z ∈ layerOne 4 ∧ (∑ i : Fin 4, w i = 0) ∧ w ≠ 0 ∧
      ∀ m : ℕ, IsCorePoint (cyclicGroup 4) (z + m • w)) := by
  have htrans : IsTransitive (cyclicGroup 4) := cyclicGroup_transitive 4
  have hnot_prim : ¬ IsPrimitive (cyclicGroup 4) := by
    intro hprim
    let r : Fin 4 → Fin 4 → Prop := fun x y => x.val % 2 = y.val % 2
    have hr_inv : IsGInvariantEquiv (cyclicGroup 4) r := by
      refine ⟨⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩, ?_⟩
      rintro _ ⟨k, rfl⟩ x y hxy
      fin_cases k <;> fin_cases x <;> fin_cases y <;> simp_all [r, cyclicShift]
    rcases hprim.2 r hr_inv with heq | huniv
    · have : (0 : Fin 4) = 2 := (heq 0 2).mp rfl
      exact absurd this (by decide)
    · have : r 0 1 := huniv 0 1
      exact absurd this (by decide)
  have hnot_2h : ¬ IsTwoHomogeneous (cyclicGroup 4) := by
    intro h2h
    rcases h2h 0 1 0 2 (by decide) (by decide) with ⟨_, ⟨k, rfl⟩, hpair⟩
    fin_cases k <;> simp [cyclicShift] at hpair <;> exact absurd hpair (by decide)
  have hnot_fin : ¬ FiniteCorePointsModOnes (cyclicGroup 4) := by
    intro hfin
    exact hnot_2h ((theorem1_conjecture21 (by omega) htrans).mp hfin)
  have hray := imprimitive_core_ray (by omega) htrans hnot_prim
  exact ⟨htrans, hnot_prim, hnot_2h, hnot_fin, hray⟩

/-! ### Non-Vacuity Check 3: `n = 5`, `C_5` (primitive irrational case, HRS Example 39) -/

theorem nonvacuity_c5_primitive_irrational :
    IsTransitive (cyclicGroup 5) ∧
    IsPrimitive (cyclicGroup 5) ∧
    ¬ IsTwoHomogeneous (cyclicGroup 5) ∧
    ¬ FiniteCorePointsModOnes (cyclicGroup 5) ∧
    Set.Infinite {u : Fin 5 → ℤ | u ∈ layerOne 5 ∧ IsCorePoint (cyclicGroup 5) u} := by
  have htrans : IsTransitive (cyclicGroup 5) := cyclicGroup_transitive 5
  have hprim : IsPrimitive (cyclicGroup 5) := by
    refine ⟨htrans, fun r ⟨hr_eq, hr_inv⟩ => ?_⟩
    by_cases hstep : ∃ d : Fin 5, d ≠ 0 ∧ r 0 d
    · right
      rcases hstep with ⟨d, hd0, hr0d⟩
      have hshift : ∀ a : Fin 5, r a (a + d) := by
        intro a
        have h := hr_inv (cyclicShift a) ⟨a, rfl⟩ 0 d hr0d
        simpa [cyclicShift, add_comm] using h
      have hmul : ∀ m : ℕ, r 0 (m • d) := by
        intro m
        induction m with
        | zero => simpa using hr_eq.refl 0
        | succ m ih =>
          rw [succ_nsmul]
          exact hr_eq.trans ih (hshift (m • d))
      have hall0 : ∀ y : Fin 5, r 0 y := by
        intro y
        have hex_m : ∃ m : ℕ, m • d = y := by
          fin_cases d
          · exact absurd rfl hd0
          · fin_cases y
            · exact ⟨0, by decide⟩
            · exact ⟨1, by decide⟩
            · exact ⟨2, by decide⟩
            · exact ⟨3, by decide⟩
            · exact ⟨4, by decide⟩
          · fin_cases y
            · exact ⟨0, by decide⟩
            · exact ⟨3, by decide⟩
            · exact ⟨1, by decide⟩
            · exact ⟨4, by decide⟩
            · exact ⟨2, by decide⟩
          · fin_cases y
            · exact ⟨0, by decide⟩
            · exact ⟨2, by decide⟩
            · exact ⟨4, by decide⟩
            · exact ⟨1, by decide⟩
            · exact ⟨3, by decide⟩
          · fin_cases y
            · exact ⟨0, by decide⟩
            · exact ⟨4, by decide⟩
            · exact ⟨3, by decide⟩
            · exact ⟨2, by decide⟩
            · exact ⟨1, by decide⟩
        rcases hex_m with ⟨m, hm⟩
        rw [← hm]
        exact hmul m
      intro x y
      exact hr_eq.trans (hr_eq.symm (hall0 x)) (hall0 y)
    · left
      push Not at hstep
      intro x y
      constructor
      · intro hxy
        have h0 : r 0 (y - x) := by
          have h := hr_inv (cyclicShift (-x)) ⟨-x, rfl⟩ x y hxy
          simpa [cyclicShift, sub_eq_add_neg] using h
        have hd : y - x = 0 := by
          by_contra hne
          exact hstep (y - x) hne h0
        exact (sub_eq_zero.mp hd).symm
      · rintro rfl; exact hr_eq.refl x
  have hnot_2h : ¬ IsTwoHomogeneous (cyclicGroup 5) := by
    intro h2h
    rcases h2h 0 1 0 2 (by decide) (by decide) with ⟨_, ⟨k, rfl⟩, hpair⟩
    fin_cases k <;> simp [cyclicShift] at hpair <;> exact absurd hpair (by decide)
  have hfull := theorem1_full (by omega) htrans
  have hnot_fin : ¬ FiniteCorePointsModOnes (cyclicGroup 5) := fun hfin =>
    hnot_2h (hfull.1.mp hfin)
  exact ⟨htrans, hprim, hnot_2h, hnot_fin, hfull.2 hnot_2h⟩

/-! ### Non-Vacuity Check 4: `n = 10`, Johnson action of `S_5` on edges of `K_5`
(Direct instantiation of BOTH Proposition 4 and Theorem 2, matching `RESULT-5.md` §6 & Appendix!) -/

/-- The 10 edges of `K_5` encoded as ordered pairs `(i, j)` with `i < j` in `Fin 5`. -/
def k5Edge : Fin 10 → Fin 5 × Fin 5
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (1, 2)
  | 5 => (1, 3)
  | 6 => (1, 4)
  | 7 => (2, 3)
  | 8 => (2, 4)
  | 9 => (3, 4)

/-- Map any unordered pair `{u, v}` (`u ≠ v`) in `Fin 5` back to its index in `Fin 10`. -/
def k5EdgeIndex (u v : Fin 5) : Fin 10 :=
  let a := min u v
  let b := max u v
  if a = 0 then
    if b = 1 then 0 else if b = 2 then 1 else if b = 3 then 2 else 3
  else if a = 1 then
    if b = 2 then 4 else if b = 3 then 5 else 6
  else if a = 2 then
    if b = 3 then 7 else 8
  else 9

theorem k5EdgeIndex_symm (u v : Fin 5) : k5EdgeIndex u v = k5EdgeIndex v u := by
  fin_cases u <;> fin_cases v <;> decide

theorem k5Edge_endpoints_ne (e : Fin 10) : (k5Edge e).1 ≠ (k5Edge e).2 := by
  fin_cases e <;> decide

theorem k5EdgeIndex_k5Edge (e : Fin 10) : k5EdgeIndex (k5Edge e).1 (k5Edge e).2 = e := by
  fin_cases e <;> decide

theorem k5Edge_k5EdgeIndex (u v : Fin 5) (huv : u ≠ v) :
    ({(k5Edge (k5EdgeIndex u v)).1, (k5Edge (k5EdgeIndex u v)).2} : Finset (Fin 5)) = {u, v} := by
  fin_cases u <;> fin_cases v <;> simp_all [k5EdgeIndex, k5Edge] <;> decide

/-- Induced permutation of `Fin 10` (edges of `K_5`) from a vertex permutation `σ ∈ S_5`. -/
def johnsonMap (σ : Equiv.Perm (Fin 5)) (e : Fin 10) : Fin 10 :=
  k5EdgeIndex (σ (k5Edge e).1) (σ (k5Edge e).2)

theorem johnsonMap_comp (σ τ : Equiv.Perm (Fin 5)) (e : Fin 10) :
    johnsonMap (σ * τ) e = johnsonMap σ (johnsonMap τ e) := by
  have hne : τ (k5Edge e).1 ≠ τ (k5Edge e).2 := fun h =>
    k5Edge_endpoints_ne e (τ.injective h)
  have hset := k5Edge_k5EdgeIndex (τ (k5Edge e).1) (τ (k5Edge e).2) hne
  -- Two pairs of distinct vertices forming the same 2-set map to the same edge index.
  have hpair_eq : ∀ a b c d : Fin 5, ({a, b} : Finset (Fin 5)) = {c, d} →
      k5EdgeIndex (σ a) (σ b) = k5EdgeIndex (σ c) (σ d) := by
    intro a b c d heq
    have ha : a ∈ ({c, d} : Finset (Fin 5)) := by rw [← heq]; simp
    have hb : b ∈ ({c, d} : Finset (Fin 5)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha, hb] at heq ⊢
      have hcd : c = d := by
        have hd : d ∈ ({c, c} : Finset (Fin 5)) := by rw [heq]; simp
        have hdeq : d = c := by simpa using hd
        exact hdeq.symm
      rw [hcd]
    · rw [ha, hb]
    · rw [ha, hb]; exact k5EdgeIndex_symm (σ d) (σ c)
    · rw [ha, hb] at heq ⊢
      have hcd : c = d := by
        have hc : c ∈ ({d, d} : Finset (Fin 5)) := by rw [heq]; simp
        simpa using hc
      rw [hcd]
  dsimp only [johnsonMap]
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  exact (hpair_eq _ _ _ _ hset).symm

theorem johnsonMap_one (e : Fin 10) : johnsonMap 1 e = e := by
  simp [johnsonMap, k5EdgeIndex_k5Edge]

/-- Johnson permutation `S_5 →* S_{10}` acting on edges of `K_5`. -/
def johnsonPerm (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 10) where
  toFun := johnsonMap σ
  invFun := johnsonMap σ⁻¹
  left_inv e := by rw [← johnsonMap_comp, inv_mul_cancel, johnsonMap_one]
  right_inv e := by rw [← johnsonMap_comp, mul_inv_cancel, johnsonMap_one]

/-- The Johnson group `J5 ≤ S_{10}` (image of `S_5` acting on the 10 edges of `K_5`). -/
def johnsonS5 : Subgroup (Equiv.Perm (Fin 10)) where
  carrier := {g | ∃ σ : Equiv.Perm (Fin 5), g = johnsonPerm σ}
  mul_mem' := by
    rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
    refine ⟨σ * τ, ?_⟩
    exact Equiv.ext fun e => (johnsonMap_comp σ τ e).symm
  one_mem' := ⟨1, Equiv.ext fun e => (johnsonMap_one e).symm⟩
  inv_mem' := by
    rintro _ ⟨σ, rfl⟩
    exact ⟨σ⁻¹, rfl⟩

/-- Vertex-star incidence family `ℱ_K5`: 5 subsets of `Fin 10`, each of size 4. -/
def k5VertexStar (v : Fin 5) : Finset (Fin 10) :=
  Finset.univ.filter fun e => v = (k5Edge e).1 ∨ v = (k5Edge e).2

def k5StarFamily : Finset (Finset (Fin 10)) :=
  Finset.univ.image k5VertexStar

theorem nonvacuity_johnson_s5_proposition4_and_theorem2 :
    IsTransitive johnsonS5 ∧
    IsPrimitive johnsonS5 ∧
    ¬ IsTwoHomogeneous johnsonS5 ∧
    (∀ g ∈ johnsonS5, ∀ F ∈ k5StarFamily, F.image g ∈ k5StarFamily) ∧
    (∃ F ∈ k5StarFamily, F.Nonempty) ∧
    (∀ x y : Fin 10, (∀ F ∈ k5StarFamily, (x ∈ F ↔ y ∈ F)) → x = y) ∧
    familyKernelQ k5StarFamily ≠ ⊥ ∧
    (∃ z w : Fin 10 → ℤ,
      z ∈ layerOne 10 ∧ (∑ i : Fin 10, w i = 0) ∧ w ≠ 0 ∧
      ∀ m : ℕ, IsCorePoint johnsonS5 (z + m • w)) := by
  -- Helper: given any ordered pair of distinct vertices (a, b) and (c, d) in Fin 5,
  -- there is σ ∈ S_5 sending a ↦ c and b ↦ d.
  have hex_perm2 : ∀ a b c d : Fin 5, a ≠ b → c ≠ d →
      ∃ σ : Equiv.Perm (Fin 5), σ a = c ∧ σ b = d := by
    intro a b c d hab hcd
    let σ₁ : Equiv.Perm (Fin 5) := Equiv.swap a c
    have h1 : σ₁ a = c := Equiv.swap_apply_left a c
    have hne : σ₁ b ≠ c := fun h => hab (σ₁.injective (h.trans h1.symm)).symm
    refine ⟨Equiv.swap (σ₁ b) d * σ₁, ?_, ?_⟩
    · simp only [Equiv.Perm.mul_apply, h1]
      exact Equiv.swap_apply_of_ne_of_ne hne.symm hcd
    · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  -- Step 1: Transitivity of johnsonS5 on Fin 10.
  have htrans : IsTransitive johnsonS5 := by
    intro e₁ e₂
    obtain ⟨σ, hσ1, hσ2⟩ := hex_perm2 (k5Edge e₁).1 (k5Edge e₁).2 (k5Edge e₂).1 (k5Edge e₂).2
      (k5Edge_endpoints_ne e₁) (k5Edge_endpoints_ne e₂)
    refine ⟨johnsonPerm σ, ⟨σ, rfl⟩, ?_⟩
    change k5EdgeIndex (σ (k5Edge e₁).1) (σ (k5Edge e₁).2) = e₂
    rw [hσ1, hσ2, k5EdgeIndex_k5Edge]
  -- Helper: given any 3 distinct vertices (a, b, c) and (a', b', c') in Fin 5,
  -- there is σ ∈ S_5 sending a ↦ a', b ↦ b', c ↦ c'.
  have hex_perm3 : ∀ a b c a' b' c' : Fin 5,
      a ≠ b → a ≠ c → b ≠ c → a' ≠ b' → a' ≠ c' → b' ≠ c' →
      ∃ σ : Equiv.Perm (Fin 5), σ a = a' ∧ σ b = b' ∧ σ c = c' := by
    intro a b c a' b' c' hab hac hbc ha'b' ha'c' hb'c'
    obtain ⟨σ₁, h1a, h1b⟩ := hex_perm2 a b a' b' hab ha'b'
    have h1c_ne_a' : σ₁ c ≠ a' := fun h => hac (σ₁.injective (h.trans h1a.symm)).symm
    have h1c_ne_b' : σ₁ c ≠ b' := fun h => hbc (σ₁.injective (h.trans h1b.symm)).symm
    refine ⟨Equiv.swap (σ₁ c) c' * σ₁, ?_, ?_, ?_⟩
    · simp only [Equiv.Perm.mul_apply, h1a]
      exact Equiv.swap_apply_of_ne_of_ne h1c_ne_a'.symm ha'c'
    · simp only [Equiv.Perm.mul_apply, h1b]
      exact Equiv.swap_apply_of_ne_of_ne h1c_ne_b'.symm hb'c'
    · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  -- Helper: given any 4 distinct vertices and 4 distinct targets, ∃ σ ∈ S_5 mapping all 4.
  have hex_perm4 : ∀ a b c d a' b' c' d' : Fin 5,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      a' ≠ b' → a' ≠ c' → a' ≠ d' → b' ≠ c' → b' ≠ d' → c' ≠ d' →
      ∃ σ : Equiv.Perm (Fin 5), σ a = a' ∧ σ b = b' ∧ σ c = c' ∧ σ d = d' := by
    intro a b c d a' b' c' d' hab hac had hbc hbd hcd ha'b' ha'c' ha'd' hb'c' hb'd' hc'd'
    obtain ⟨σ₁, h1a, h1b, h1c⟩ := hex_perm3 a b c a' b' c' hab hac hbc ha'b' ha'c' hb'c'
    have h1d_a' : σ₁ d ≠ a' := fun h => had (σ₁.injective (h.trans h1a.symm)).symm
    have h1d_b' : σ₁ d ≠ b' := fun h => hbd (σ₁.injective (h.trans h1b.symm)).symm
    have h1d_c' : σ₁ d ≠ c' := fun h => hcd (σ₁.injective (h.trans h1c.symm)).symm
    refine ⟨Equiv.swap (σ₁ d) d' * σ₁, ?_, ?_, ?_, ?_⟩
    · simp only [Equiv.Perm.mul_apply, h1a]
      exact Equiv.swap_apply_of_ne_of_ne h1d_a'.symm ha'd'
    · simp only [Equiv.Perm.mul_apply, h1b]
      exact Equiv.swap_apply_of_ne_of_ne h1d_b'.symm hb'd'
    · simp only [Equiv.Perm.mul_apply, h1c]
      exact Equiv.swap_apply_of_ne_of_ne h1d_c'.symm hc'd'
    · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  -- Step 2: Primitivity of johnsonS5 (both orbital graphs on Fin 10 are connected!).
  have hprim : IsPrimitive johnsonS5 := by
    refine ⟨htrans, fun r ⟨hr_eq, hr_inv⟩ => ?_⟩
    -- Notice: {0,1} = edge 0, {0,2} = edge 1 (intersecting), {2,3} = edge 7 (disjoint from 0).
    have h01_implies_all_inter : r 0 1 → ∀ e₁ e₂ : Fin 10,
        ({(k5Edge e₁).1, (k5Edge e₁).2} ∩ {(k5Edge e₂).1, (k5Edge e₂).2} : Finset (Fin 5)).card = 1 →
        r e₁ e₂ := by
      intro h01 e₁ e₂ hcard
      -- Any two edges intersecting in 1 vertex are in the J5-orbit of (0, 1).
      have hex_σ : ∃ σ : Equiv.Perm (Fin 5), johnsonPerm σ 0 = e₁ ∧ johnsonPerm σ 1 = e₂ := by
        -- Let v be the unique shared vertex, u the other of e₁, w the other of e₂.
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
        have hv_mem : v ∈ ({(k5Edge e₁).1, (k5Edge e₁).2} ∩ {(k5Edge e₂).1, (k5Edge e₂).2} : Finset (Fin 5)) := by
          rw [hv]; simp
        rw [Finset.mem_inter] at hv_mem
        have hu : ∃ u : Fin 5, u ≠ v ∧ ({v, u} : Finset (Fin 5)) = {(k5Edge e₁).1, (k5Edge e₁).2} := by
          have h1 := hv_mem.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl
          · exact ⟨(k5Edge e₁).2, (k5Edge_endpoints_ne e₁).symm, rfl⟩
          · exact ⟨(k5Edge e₁).1, k5Edge_endpoints_ne e₁, Finset.pair_comm _ _⟩
        have hw : ∃ w : Fin 5, w ≠ v ∧ ({v, w} : Finset (Fin 5)) = {(k5Edge e₂).1, (k5Edge e₂).2} := by
          have h2 := hv_mem.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl
          · exact ⟨(k5Edge e₂).2, (k5Edge_endpoints_ne e₂).symm, rfl⟩
          · exact ⟨(k5Edge e₂).1, k5Edge_endpoints_ne e₂, Finset.pair_comm _ _⟩
        rcases hu with ⟨u, huv, hu_eq⟩
        rcases hw with ⟨w, hwv, hw_eq⟩
        have huw : u ≠ w := by
          intro h; subst h
          have hu_in : u ∈ ({(k5Edge e₁).1, (k5Edge e₁).2} ∩ {(k5Edge e₂).1, (k5Edge e₂).2} : Finset (Fin 5)) := by
            rw [Finset.mem_inter, ← hu_eq, ← hw_eq]; simp
          rw [hv, Finset.mem_singleton] at hu_in
          exact huv hu_in
        obtain ⟨σ, hσ0, hσ1, hσ2⟩ := hex_perm3 0 1 2 v u w (by decide) (by decide) (by decide)
          huv.symm hwv.symm huw
        refine ⟨σ, ?_, ?_⟩
        · have hidx : k5EdgeIndex v u = e₁ := by
            rw [← k5EdgeIndex_k5Edge e₁]
            have hp : ∀ x y : Fin 5, ({v, u} : Finset (Fin 5)) = {x, y} → k5EdgeIndex v u = k5EdgeIndex x y := by
              intro x y hxy
              have hx : x ∈ ({v, u} : Finset (Fin 5)) := by rw [hxy]; simp
              have hy : y ∈ ({v, u} : Finset (Fin 5)) := by rw [hxy]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with hx | hx <;> rcases hy with hy | hy
              · rw [hx, hy] at hxy
                have : u = v := by
                  have : u ∈ ({v, v} : Finset (Fin 5)) := by rw [← hxy]; simp
                  simpa using this
                exact absurd this huv
              · rw [hx, hy]
              · rw [hx, hy]; exact k5EdgeIndex_symm v u
              · rw [hx, hy] at hxy
                have : v = u := by
                  have : v ∈ ({u, u} : Finset (Fin 5)) := by rw [← hxy]; simp
                  simpa using this
                exact absurd this.symm huv
            exact hp _ _ hu_eq
          change k5EdgeIndex (σ 0) (σ 1) = e₁
          rw [hσ0, hσ1, hidx]
        · have hidx : k5EdgeIndex v w = e₂ := by
            rw [← k5EdgeIndex_k5Edge e₂]
            have hp : ∀ x y : Fin 5, ({v, w} : Finset (Fin 5)) = {x, y} → k5EdgeIndex v w = k5EdgeIndex x y := by
              intro x y hxy
              have hx : x ∈ ({v, w} : Finset (Fin 5)) := by rw [hxy]; simp
              have hy : y ∈ ({v, w} : Finset (Fin 5)) := by rw [hxy]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with hx | hx <;> rcases hy with hy | hy
              · rw [hx, hy] at hxy
                have : w = v := by
                  have : w ∈ ({v, v} : Finset (Fin 5)) := by rw [← hxy]; simp
                  simpa using this
                exact absurd this hwv
              · rw [hx, hy]
              · rw [hx, hy]; exact k5EdgeIndex_symm v w
              · rw [hx, hy] at hxy
                have : v = w := by
                  have : v ∈ ({w, w} : Finset (Fin 5)) := by rw [← hxy]; simp
                  simpa using this
                exact absurd this.symm hwv
            exact hp _ _ hw_eq
          change k5EdgeIndex (σ 0) (σ 2) = e₂
          rw [hσ0, hσ2, hidx]
      rcases hex_σ with ⟨σ, h0, h1⟩
      rw [← h0, ← h1]
      exact hr_inv (johnsonPerm σ) ⟨σ, rfl⟩ 0 1 h01
    have h07_implies_all_disj : r 0 7 → ∀ e₁ e₂ : Fin 10,
        Disjoint ({(k5Edge e₁).1, (k5Edge e₁).2} : Finset (Fin 5)) {(k5Edge e₂).1, (k5Edge e₂).2} →
        r e₁ e₂ := by
      intro h07 e₁ e₂ hdisj
      have h1 := k5Edge_endpoints_ne e₁
      have h2 := k5Edge_endpoints_ne e₂
      have hne13 : (k5Edge e₁).1 ≠ (k5Edge e₂).1 := fun h => by
        have hm1 : (k5Edge e₁).1 ∈ ({(k5Edge e₁).1, (k5Edge e₁).2} : Finset (Fin 5)) := by simp
        exact Finset.disjoint_left.mp hdisj hm1 (by rw [h]; simp)
      have hne14 : (k5Edge e₁).1 ≠ (k5Edge e₂).2 := fun h => by
        have hm1 : (k5Edge e₁).1 ∈ ({(k5Edge e₁).1, (k5Edge e₁).2} : Finset (Fin 5)) := by simp
        exact Finset.disjoint_left.mp hdisj hm1 (by rw [h]; simp)
      have hne23 : (k5Edge e₁).2 ≠ (k5Edge e₂).1 := fun h => by
        have hm2 : (k5Edge e₁).2 ∈ ({(k5Edge e₁).1, (k5Edge e₁).2} : Finset (Fin 5)) := by simp
        exact Finset.disjoint_left.mp hdisj hm2 (by rw [h]; simp)
      have hne24 : (k5Edge e₁).2 ≠ (k5Edge e₂).2 := fun h => by
        have hm2 : (k5Edge e₁).2 ∈ ({(k5Edge e₁).1, (k5Edge e₁).2} : Finset (Fin 5)) := by simp
        exact Finset.disjoint_left.mp hdisj hm2 (by rw [h]; simp)
      obtain ⟨σ, hσ0, hσ1, hσ2, hσ3⟩ := hex_perm4 0 1 2 3
        (k5Edge e₁).1 (k5Edge e₁).2 (k5Edge e₂).1 (k5Edge e₂).2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        h1 hne13 hne14 hne23 hne24 h2
      have h0 : johnsonPerm σ 0 = e₁ := by
        change k5EdgeIndex (σ 0) (σ 1) = e₁
        rw [hσ0, hσ1, k5EdgeIndex_k5Edge]
      have h7 : johnsonPerm σ 7 = e₂ := by
        change k5EdgeIndex (σ 2) (σ 3) = e₂
        rw [hσ2, hσ3, k5EdgeIndex_k5Edge]
      rw [← h0, ← h7]
      exact hr_inv (johnsonPerm σ) ⟨σ, rfl⟩ 0 7 h07
    -- Structural dichotomy: any two distinct edges of K_5 either intersect in 1 vertex or are disjoint.
    have hedge_pair_inj : ∀ x y : Fin 10,
        ({(k5Edge x).1, (k5Edge x).2} : Finset (Fin 5)) = {(k5Edge y).1, (k5Edge y).2} → x = y := by
      intro x y hxy
      rw [← k5EdgeIndex_k5Edge x, ← k5EdgeIndex_k5Edge y]
      have hx1 : (k5Edge x).1 ∈ ({(k5Edge y).1, (k5Edge y).2} : Finset (Fin 5)) := by
        rw [← hxy]; simp
      have hx2 : (k5Edge x).2 ∈ ({(k5Edge y).1, (k5Edge y).2} : Finset (Fin 5)) := by
        rw [← hxy]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
      · exact absurd (h1.trans h2.symm) (k5Edge_endpoints_ne x)
      · rw [h1, h2]
      · rw [h1, h2]; exact k5EdgeIndex_symm _ _
      · exact absurd (h1.trans h2.symm) (k5Edge_endpoints_ne x)
    have hedge_dichotomy : ∀ x y : Fin 10, x ≠ y →
        ({(k5Edge x).1, (k5Edge x).2} ∩ {(k5Edge y).1, (k5Edge y).2} : Finset (Fin 5)).card = 1 ∨
        Disjoint ({(k5Edge x).1, (k5Edge x).2} : Finset (Fin 5)) {(k5Edge y).1, (k5Edge y).2} := by
      intro x y hxy
      set Sx : Finset (Fin 5) := {(k5Edge x).1, (k5Edge x).2}
      set Sy : Finset (Fin 5) := {(k5Edge y).1, (k5Edge y).2}
      have hSx2 : Sx.card = 2 := Finset.card_pair (k5Edge_endpoints_ne x)
      have hSy2 : Sy.card = 2 := Finset.card_pair (k5Edge_endpoints_ne y)
      have hle2 : (Sx ∩ Sy).card ≤ 2 := by
        calc (Sx ∩ Sy).card ≤ Sx.card := Finset.card_le_card Finset.inter_subset_left
        _ = 2 := hSx2
      have hne2 : (Sx ∩ Sy).card ≠ 2 := by
        intro hc2
        have hsub1 : Sx ∩ Sy = Sx := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hsub2 : Sx ∩ Sy = Sy := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hxy (hedge_pair_inj x y (hsub1.symm.trans hsub2))
      have hcases : (Sx ∩ Sy).card = 0 ∨ (Sx ∩ Sy).card = 1 := by omega
      rcases hcases with h0 | h1
      · right; exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
      · left; exact h1
    -- If r 0 1 holds, then r 0 7 holds too via intermediate edge 1 = {0,2} intersecting 7 = {2,3}!
    -- If r 0 7 holds, then r 0 1 holds too via intermediate edge 9 = {3,4} disjoint from both 0 and 1!
    have h01_implies_univ : r 0 1 → ∀ x y : Fin 10, r x y := by
      intro h01
      have h07 : r 0 7 := hr_eq.trans h01 (h01_implies_all_inter h01 1 7 (by decide))
      intro x y
      by_cases hxy : x = y
      · rw [hxy]; exact hr_eq.refl y
      · rcases hedge_dichotomy x y hxy with h1 | h0
        · exact h01_implies_all_inter h01 x y h1
        · exact h07_implies_all_disj h07 x y h0
    have h07_implies_univ : r 0 7 → ∀ x y : Fin 10, r x y := by
      intro h07
      have h09 : r 0 9 := h07_implies_all_disj h07 0 9 (by decide)
      have h91 : r 9 1 := h07_implies_all_disj h07 9 1 (by decide)
      exact h01_implies_univ (hr_eq.trans h09 h91)
    by_cases hne : ∃ x y : Fin 10, x ≠ y ∧ r x y
    · right
      rcases hne with ⟨x, y, hxy, hrxy⟩
      rcases hedge_dichotomy x y hxy with h1 | h0
      · -- Map (x, y) to (0, 1) using symmetry of the intersecting orbital.
        have hsym : ∀ e₁ e₂ : Fin 10,
            ({(k5Edge e₁).1, (k5Edge e₁).2} ∩ {(k5Edge e₂).1, (k5Edge e₂).2} : Finset (Fin 5)).card = 1 →
            ∃ σ : Equiv.Perm (Fin 5), johnsonPerm σ e₁ = 0 ∧ johnsonPerm σ e₂ = 1 := by
          intro e₁ e₂ hc
          -- Same 3-vertex mapping in reverse!
          obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc
          have hv_mem : v ∈ ({(k5Edge e₁).1, (k5Edge e₁).2} ∩ {(k5Edge e₂).1, (k5Edge e₂).2} : Finset (Fin 5)) := by
            rw [hv]; simp
          rw [Finset.mem_inter] at hv_mem
          have hu : ∃ u : Fin 5, u ≠ v ∧ ({v, u} : Finset (Fin 5)) = {(k5Edge e₁).1, (k5Edge e₁).2} := by
            have h1' := hv_mem.1
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1'
            rcases h1' with rfl | rfl
            · exact ⟨(k5Edge e₁).2, (k5Edge_endpoints_ne e₁).symm, rfl⟩
            · exact ⟨(k5Edge e₁).1, k5Edge_endpoints_ne e₁, Finset.pair_comm _ _⟩
          have hw : ∃ w : Fin 5, w ≠ v ∧ ({v, w} : Finset (Fin 5)) = {(k5Edge e₂).1, (k5Edge e₂).2} := by
            have h2' := hv_mem.2
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2'
            rcases h2' with rfl | rfl
            · exact ⟨(k5Edge e₂).2, (k5Edge_endpoints_ne e₂).symm, rfl⟩
            · exact ⟨(k5Edge e₂).1, k5Edge_endpoints_ne e₂, Finset.pair_comm _ _⟩
          rcases hu with ⟨u, huv, hu_eq⟩
          rcases hw with ⟨w, hwv, hw_eq⟩
          have huw : u ≠ w := by
            intro h; subst h
            have hu_in : u ∈ ({(k5Edge e₁).1, (k5Edge e₁).2} ∩ {(k5Edge e₂).1, (k5Edge e₂).2} : Finset (Fin 5)) := by
              rw [Finset.mem_inter, ← hu_eq, ← hw_eq]; simp
            rw [hv, Finset.mem_singleton] at hu_in
            exact huv hu_in
          obtain ⟨σ, hσv, hσu, hσw⟩ := hex_perm3 v u w 0 1 2 huv.symm hwv.symm huw
            (by decide) (by decide) (by decide)
          refine ⟨σ, ?_, ?_⟩
          · have h1m : (k5Edge e₁).1 = v ∧ (k5Edge e₁).2 = u ∨ (k5Edge e₁).1 = u ∧ (k5Edge e₁).2 = v := by
              have ha : (k5Edge e₁).1 ∈ ({v, u} : Finset (Fin 5)) := by rw [hu_eq]; simp
              have hb : (k5Edge e₁).2 ∈ ({v, u} : Finset (Fin 5)) := by rw [hu_eq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with ha | ha <;> rcases hb with hb | hb
              · exact absurd (ha.trans hb.symm) (k5Edge_endpoints_ne e₁)
              · exact Or.inl ⟨ha, hb⟩
              · exact Or.inr ⟨ha, hb⟩
              · exact absurd (ha.trans hb.symm) (k5Edge_endpoints_ne e₁)
            rcases h1m with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
            · change k5EdgeIndex (σ (k5Edge e₁).1) (σ (k5Edge e₁).2) = 0
              rw [h1a, h1b, hσv, hσu]; decide
            · change k5EdgeIndex (σ (k5Edge e₁).1) (σ (k5Edge e₁).2) = 0
              rw [h1a, h1b, hσu, hσv]; decide
          · have h2m : (k5Edge e₂).1 = v ∧ (k5Edge e₂).2 = w ∨ (k5Edge e₂).1 = w ∧ (k5Edge e₂).2 = v := by
              have ha : (k5Edge e₂).1 ∈ ({v, w} : Finset (Fin 5)) := by rw [hw_eq]; simp
              have hb : (k5Edge e₂).2 ∈ ({v, w} : Finset (Fin 5)) := by rw [hw_eq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with ha | ha <;> rcases hb with hb | hb
              · exact absurd (ha.trans hb.symm) (k5Edge_endpoints_ne e₂)
              · exact Or.inl ⟨ha, hb⟩
              · exact Or.inr ⟨ha, hb⟩
              · exact absurd (ha.trans hb.symm) (k5Edge_endpoints_ne e₂)
            rcases h2m with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
            · change k5EdgeIndex (σ (k5Edge e₂).1) (σ (k5Edge e₂).2) = 1
              rw [h2a, h2b, hσv, hσw]; decide
            · change k5EdgeIndex (σ (k5Edge e₂).1) (σ (k5Edge e₂).2) = 1
              rw [h2a, h2b, hσw, hσv]; decide
        rcases hsym x y h1 with ⟨σ, hx0, hy1⟩
        have h01 : r 0 1 := by
          rw [← hx0, ← hy1]
          exact hr_inv (johnsonPerm σ) ⟨σ, rfl⟩ x y hrxy
        exact h01_implies_univ h01
      · have hne13 : (k5Edge x).1 ≠ (k5Edge y).1 := fun h => by
          have hm1 : (k5Edge x).1 ∈ ({(k5Edge x).1, (k5Edge x).2} : Finset (Fin 5)) := by simp
          exact Finset.disjoint_left.mp h0 hm1 (by rw [h]; simp)
        have hne14 : (k5Edge x).1 ≠ (k5Edge y).2 := fun h => by
          have hm1 : (k5Edge x).1 ∈ ({(k5Edge x).1, (k5Edge x).2} : Finset (Fin 5)) := by simp
          exact Finset.disjoint_left.mp h0 hm1 (by rw [h]; simp)
        have hne23 : (k5Edge x).2 ≠ (k5Edge y).1 := fun h => by
          have hm2 : (k5Edge x).2 ∈ ({(k5Edge x).1, (k5Edge x).2} : Finset (Fin 5)) := by simp
          exact Finset.disjoint_left.mp h0 hm2 (by rw [h]; simp)
        have hne24 : (k5Edge x).2 ≠ (k5Edge y).2 := fun h => by
          have hm2 : (k5Edge x).2 ∈ ({(k5Edge x).1, (k5Edge x).2} : Finset (Fin 5)) := by simp
          exact Finset.disjoint_left.mp h0 hm2 (by rw [h]; simp)
        obtain ⟨σ, h1, h2, h3, h4⟩ := hex_perm4
          (k5Edge x).1 (k5Edge x).2 (k5Edge y).1 (k5Edge y).2 0 1 2 3
          (k5Edge_endpoints_ne x) hne13 hne14 hne23 hne24 (k5Edge_endpoints_ne y)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hx0 : johnsonPerm σ x = 0 := by
          change k5EdgeIndex (σ (k5Edge x).1) (σ (k5Edge x).2) = 0
          rw [h1, h2]; decide
        have hy7 : johnsonPerm σ y = 7 := by
          change k5EdgeIndex (σ (k5Edge y).1) (σ (k5Edge y).2) = 7
          rw [h3, h4]; decide
        have h07 : r 0 7 := by
          rw [← hx0, ← hy7]
          exact hr_inv (johnsonPerm σ) ⟨σ, rfl⟩ x y hrxy
        exact h07_implies_univ h07
    · left
      push Not at hne
      intro x y
      exact ⟨fun h => by_contra fun hxy => hne x y hxy h, fun h => h ▸ hr_eq.refl x⟩
  -- Step 3: J5 is NOT 2-homogeneous (intersecting pair {0, 1} vs disjoint pair {0, 7}).
  have hnot_2h : ¬ IsTwoHomogeneous johnsonS5 := by
    intro h2h
    rcases h2h 0 1 0 7 (by decide) (by decide) with ⟨_, ⟨σ, rfl⟩, hpair⟩
    have h0_mem : johnsonPerm σ 0 ∈ ({0, 7} : Finset (Fin 10)) := by rw [← hpair]; simp
    have h1_mem : johnsonPerm σ 1 ∈ ({0, 7} : Finset (Fin 10)) := by rw [← hpair]; simp
    -- σ(0) lies in both σ(edge 0) and σ(edge 1), whereas edges 0 and 7 are disjoint!
    have hdisj : Disjoint ({(k5Edge (0 : Fin 10)).1, (k5Edge (0 : Fin 10)).2} : Finset (Fin 5))
        {(k5Edge (7 : Fin 10)).1, (k5Edge (7 : Fin 10)).2} := by decide
    have hσ0_in_0 : σ 0 ∈ ({(k5Edge (johnsonPerm σ 0)).1, (k5Edge (johnsonPerm σ 0)).2} : Finset (Fin 5)) := by
      have hset := k5Edge_k5EdgeIndex (σ 0) (σ 1) (fun h => by exact absurd (σ.injective h) (by decide))
      change σ 0 ∈ ({(k5Edge (k5EdgeIndex (σ 0) (σ 1))).1, (k5Edge (k5EdgeIndex (σ 0) (σ 1))).2} : Finset (Fin 5))
      rw [hset]; simp
    have hσ0_in_1 : σ 0 ∈ ({(k5Edge (johnsonPerm σ 1)).1, (k5Edge (johnsonPerm σ 1)).2} : Finset (Fin 5)) := by
      have hset := k5Edge_k5EdgeIndex (σ 0) (σ 2) (fun h => by exact absurd (σ.injective h) (by decide))
      change σ 0 ∈ ({(k5Edge (k5EdgeIndex (σ 0) (σ 2))).1, (k5Edge (k5EdgeIndex (σ 0) (σ 2))).2} : Finset (Fin 5))
      rw [hset]; simp
    have hgne : johnsonPerm σ 0 ≠ johnsonPerm σ 1 := fun h => by
      exact absurd ((johnsonPerm σ).injective h) (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0_mem h1_mem
    rcases h0_mem with h0 | h0 <;> rcases h1_mem with h1 | h1
    · exact hgne (h0.trans h1.symm)
    · rw [h0] at hσ0_in_0; rw [h1] at hσ0_in_1
      exact Finset.disjoint_left.mp hdisj hσ0_in_0 hσ0_in_1
    · rw [h0] at hσ0_in_0; rw [h1] at hσ0_in_1
      exact Finset.disjoint_left.mp hdisj hσ0_in_1 hσ0_in_0
    · exact hgne (h0.trans h1.symm)
  -- Step 4: Verify all hypotheses of Proposition 4 for k5StarFamily!
  have hℱ_inv : ∀ g ∈ johnsonS5, ∀ F ∈ k5StarFamily, F.image g ∈ k5StarFamily := by
    rintro _ ⟨σ, rfl⟩ F hF
    rcases Finset.mem_image.mp hF with ⟨v, _, rfl⟩
    have him : (k5VertexStar v).image (johnsonPerm σ) = k5VertexStar (σ v) := by
      ext e
      simp only [Finset.mem_image, k5VertexStar, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e', he', rfl⟩
        have hset := k5Edge_k5EdgeIndex (σ (k5Edge e').1) (σ (k5Edge e').2)
          (fun h => k5Edge_endpoints_ne e' (σ.injective h))
        have hmem : σ v ∈ ({(k5Edge (johnsonPerm σ e')).1, (k5Edge (johnsonPerm σ e')).2} : Finset (Fin 5)) := by
          change σ v ∈ ({(k5Edge (k5EdgeIndex (σ (k5Edge e').1) (σ (k5Edge e').2))).1,
            (k5Edge (k5EdgeIndex (σ (k5Edge e').1) (σ (k5Edge e').2))).2} : Finset (Fin 5))
          rw [hset]
          rcases he' with rfl | rfl <;> simp
        simpa using hmem
      · intro he
        refine ⟨(johnsonPerm σ)⁻¹ e, ?_, by simp⟩
        have hset := k5Edge_k5EdgeIndex (σ⁻¹ (k5Edge e).1) (σ⁻¹ (k5Edge e).2)
          (fun h => k5Edge_endpoints_ne e (σ⁻¹.injective h))
        have hmem : v ∈ ({(k5Edge ((johnsonPerm σ)⁻¹ e)).1, (k5Edge ((johnsonPerm σ)⁻¹ e)).2} : Finset (Fin 5)) := by
          change v ∈ ({(k5Edge (k5EdgeIndex (σ⁻¹ (k5Edge e).1) (σ⁻¹ (k5Edge e).2))).1,
            (k5Edge (k5EdgeIndex (σ⁻¹ (k5Edge e).1) (σ⁻¹ (k5Edge e).2))).2} : Finset (Fin 5))
          rw [hset]
          rcases he with h | h
          · rw [← h]; simp
          · rw [← h]; simp
        simpa using hmem
    rw [him]
    exact Finset.mem_image_of_mem k5VertexStar (Finset.mem_univ (σ v))
  have hℱ_nonempty : ∃ F ∈ k5StarFamily, F.Nonempty :=
    ⟨k5VertexStar 0, Finset.mem_image_of_mem k5VertexStar (Finset.mem_univ 0),
      ⟨0, by decide⟩⟩
  have hdist : ∀ x y : Fin 10, (∀ F ∈ k5StarFamily, (x ∈ F ↔ y ∈ F)) → x = y := by
    intro x y hxy
    have hv : ∀ v : Fin 5, (v = (k5Edge x).1 ∨ v = (k5Edge x).2) ↔
        (v = (k5Edge y).1 ∨ v = (k5Edge y).2) := by
      intro v
      have h := hxy (k5VertexStar v) (Finset.mem_image_of_mem k5VertexStar (Finset.mem_univ v))
      simpa [k5VertexStar] using h
    have hx1 := (hv (k5Edge x).1).mp (Or.inl rfl)
    have hx2 := (hv (k5Edge x).2).mp (Or.inr rfl)
    rw [← k5EdgeIndex_k5Edge x, ← k5EdgeIndex_k5Edge y]
    rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
    · exact absurd (h1.trans h2.symm) (k5Edge_endpoints_ne x)
    · rw [h1, h2]
    · rw [h1, h2]; exact k5EdgeIndex_symm _ _
    · exact absurd (h1.trans h2.symm) (k5Edge_endpoints_ne x)
  -- Explicit nonzero polytabloid in ker(B): +e_{01} - e_{02} - e_{13} + e_{23}.
  have hker_ne : familyKernelQ k5StarFamily ≠ ⊥ := by
    intro hbot
    let w : Fin 10 → ℚ := ![1, -1, 0, 0, 0, -1, 0, 1, 0, 0]
    have hs0 : k5VertexStar 0 = {0, 1, 2, 3} := by decide
    have hs1 : k5VertexStar 1 = {0, 4, 5, 6} := by decide
    have hs2 : k5VertexStar 2 = {1, 4, 7, 8} := by decide
    have hs3 : k5VertexStar 3 = {2, 5, 7, 9} := by decide
    have hs4 : k5VertexStar 4 = {3, 6, 8, 9} := by decide
    have hw_mem : w ∈ familyKernelQ k5StarFamily := by
      intro F hF
      rcases Finset.mem_image.mp hF with ⟨v, _, rfl⟩
      fin_cases v
      · change ∑ x ∈ k5VertexStar 0, w x = 0; rw [hs0]; simp [w]
      · change ∑ x ∈ k5VertexStar 1, w x = 0; rw [hs1]; simp [w]
      · change ∑ x ∈ k5VertexStar 2, w x = 0; rw [hs2]; simp [w]
      · change ∑ x ∈ k5VertexStar 3, w x = 0; rw [hs3]; simp [w]
      · change ∑ x ∈ k5VertexStar 4, w x = 0; rw [hs4]; simp [w]
    rw [hbot, Submodule.mem_bot] at hw_mem
    have h0 : w 0 = 0 := congrFun hw_mem 0
    norm_num [w] at h0
  -- Instantiate Proposition 4 AND Theorem 2 directly on johnsonS5!
  obtain ⟨hW_le, hW_inv, c, hc, M, hM, hprop4⟩ :=
    proposition4_incidence_criterion (by omega) htrans k5StarFamily hℱ_inv hℱ_nonempty hdist hker_ne
  set WQ := familyKernelQ k5StarFamily
  set W := Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin 10 → ℚ)))
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    apply hker_ne
    rw [Submodule.eq_bot_iff]
    intro q hq
    have hqR : ratCastVec q ∈ W := Submodule.subset_span ⟨q, hq, rfl⟩
    rw [hbot, Submodule.mem_bot] at hqR
    exact ratCastVec_injective (by simpa [ratCastVec_zero] using hqR)
  have hW_ne_top : W ≠ sumZeroSubspace 10 := by
    intro htop
    let v : Fin 10 → ℝ := stdBasisReal 0 - stdBasisReal 9
    have hv_sz : v ∈ sumZeroSubspace 10 := by
      change ∑ i : Fin 10, (stdBasisReal 0 i - stdBasisReal 9 i) = 0
      rw [Finset.sum_sub_distrib]
      simp [stdBasisReal]
    have hvW : v ∈ W := htop ▸ hv_sz
    -- Every element of W has zero sum on k5VertexStar 0, whereas v sums to 1 on k5VertexStar 0!
    have horth0 : ∀ x ∈ W, ∑ e ∈ k5VertexStar 0, x e = 0 := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨q, hq, rfl⟩
        have hq0 : ∑ e ∈ k5VertexStar 0, q e = 0 :=
          hq (k5VertexStar 0) (Finset.mem_image_of_mem k5VertexStar (Finset.mem_univ 0))
        change ∑ e ∈ k5VertexStar 0, (q e : ℝ) = 0
        exact_mod_cast hq0
      · simp
      · intro a b _ _ ha hb; simp [Finset.sum_add_distrib, ha, hb]
      · intro r a _ ha; simp [← Finset.mul_sum, ha]
    have hv_sum0 : ∑ e ∈ k5VertexStar 0, v e = 0 := horth0 v hvW
    have hv_val : ∑ e ∈ k5VertexStar 0, v e = 1 := by
      have hset : k5VertexStar 0 = {0, 1, 2, 3} := by decide
      rw [hset]
      have h0 : v 0 = 1 := by simp [v, stdBasisReal]
      have h1 : v 1 = 0 := by simp [v, stdBasisReal]
      have h2 : v 2 = 0 := by simp [v, stdBasisReal]
      have h3 : v 3 = 0 := by simp [v, stdBasisReal]
      simp [h0, h1, h2, h3]
    linarith
  have hthm2 := theorem2_primitive_rational_ray hprim hW_le hW_ne_bot hW_ne_top ⟨WQ, rfl⟩ hW_inv
  exact ⟨htrans, hprim, hnot_2h, hℱ_inv, hℱ_nonempty, hdist, hker_ne, hthm2⟩

/-! ### Non-Vacuity Check 5: Exact Johnson `6 P_W` ray `e_0 + m • (3, -1, -1, -1, -1, -1, -1, 1, 1, 1)`
and exact normalized volume `(1 + 6m)^5` (`16807` at `m = 1`, matching `RESULT-5.md` Appendix) -/

/-- Exact integer matrix `6 P_W` for the Johnson action of `S_5` on edges of `K_5`:
`(6 P_W)_{e,f} = 6 δ_{e,f} + 1 - 2 |e ∩ f|`. -/
def johnson6PW : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun e f =>
    (if e = f then 6 else 0) + 1 -
      2 * (({(k5Edge e).1, (k5Edge e).2} ∩ {(k5Edge f).1, (k5Edge f).2} : Finset (Fin 5)).card : ℤ)

theorem nonvacuity_johnson_s5_explicit_6PW_ray :
    johnson6PW.mulVec (stdBasisInt 0) = ![3, -1, -1, -1, -1, -1, -1, 1, 1, 1] ∧
    (∀ m : ℕ, IsCorePoint johnsonS5 (stdBasisInt 0 + m • ![3, -1, -1, -1, -1, -1, -1, 1, 1, 1])) ∧
    (∃ hW_le : Submodule.span ℝ (ratCastVec '' ((familyKernelQ k5StarFamily : Submodule ℚ (Fin 10 → ℚ)) : Set (Fin 10 → ℚ))) ≤ sumZeroSubspace 10,
      LinearMap.det (incTransRestrictSumZero (familyKernelQ k5StarFamily) hW_le 6 1) = 16807) := by
  obtain ⟨htrans, _, _, hℱ_inv, hℱ_nonempty, hdist, hker_ne, _⟩ :=
    nonvacuity_johnson_s5_proposition4_and_theorem2
  obtain ⟨hW_le, hW_inv, _, _, _, _, _⟩ :=
    proposition4_incidence_criterion (by omega) htrans k5StarFamily hℱ_inv hℱ_nonempty hdist hker_ne
  set WQ := familyKernelQ k5StarFamily
  set W := Submodule.span ℝ (ratCastVec '' (WQ : Set (Fin 10 → ℚ)))
  -- Step 1: Verify the first column of johnson6PW.
  have hcol0 : johnson6PW.mulVec (stdBasisInt 0) = ![3, -1, -1, -1, -1, -1, -1, 1, 1, 1] := by
    ext e
    have hmul : johnson6PW.mulVec (stdBasisInt 0) e = johnson6PW e 0 := by
      simp only [Matrix.mulVec, dotProduct, stdBasisInt]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmul]
    fin_cases e <;> decide
  -- Step 2: Prove 6 • realProjMat WQ = johnson6PW!
  have hM_symm : johnson6PWᵀ = johnson6PW := by
    ext e f
    simp only [Matrix.transpose_apply, johnson6PW, Matrix.of_apply]
    have hcomm : ({(k5Edge f).1, (k5Edge f).2} ∩ {(k5Edge e).1, (k5Edge e).2} : Finset (Fin 5)) =
        {(k5Edge e).1, (k5Edge e).2} ∩ {(k5Edge f).1, (k5Edge f).2} := Finset.inter_comm _ _
    rw [hcomm]
    by_cases h : e = f
    · subst h; simp
    · simp [h, Ne.symm h]
  have hM_col_in_WQ : ∀ f : Fin 10, (fun e => (johnson6PW e f : ℚ)) ∈ WQ := by
    intro f F hF
    rcases Finset.mem_image.mp hF with ⟨v, _, rfl⟩
    have hZ : ∑ e ∈ k5VertexStar v, johnson6PW e f = 0 := by
      fin_cases v <;> fin_cases f <;> decide
    change ∑ e ∈ k5VertexStar v, (johnson6PW e f : ℚ) = 0
    exact_mod_cast hZ
  have hM_on_WQ : ∀ q ∈ WQ, ∀ e : Fin 10, ∑ f : Fin 10, (johnson6PW e f : ℚ) * q f = 6 * q e := by
    intro q hq e
    have hq_sum0 : ∑ f : Fin 10, q f = 0 := by
      have hWQ_le : WQ ≤ sumZeroSubspaceQ 10 := VQ_le_sumZeroQ_of_span_le hW_le
      exact hWQ_le hq
    have hq_star : ∀ v : Fin 5, ∑ f ∈ k5VertexStar v, q f = 0 := fun v =>
      hq (k5VertexStar v) (Finset.mem_image_of_mem k5VertexStar (Finset.mem_univ v))
    have hcard_eq : ∀ f : Fin 10,
        ((({(k5Edge e).1, (k5Edge e).2} ∩ {(k5Edge f).1, (k5Edge f).2} : Finset (Fin 5)).card : ℤ) : ℚ) =
        (if f ∈ k5VertexStar (k5Edge e).1 then (1 : ℚ) else 0) +
        (if f ∈ k5VertexStar (k5Edge e).2 then (1 : ℚ) else 0) := by
      intro f
      have hne := k5Edge_endpoints_ne e
      set Sf : Finset (Fin 5) := {(k5Edge f).1, (k5Edge f).2}
      have h1 : (k5Edge e).1 ∈ Sf ↔ f ∈ k5VertexStar (k5Edge e).1 := by
        simp [Sf, k5VertexStar]
      have h2 : (k5Edge e).2 ∈ Sf ↔ f ∈ k5VertexStar (k5Edge e).2 := by
        simp [Sf, k5VertexStar]
      have hpair_inter : ({(k5Edge e).1, (k5Edge e).2} ∩ Sf : Finset (Fin 5)).card =
          (if (k5Edge e).1 ∈ Sf then 1 else 0) + (if (k5Edge e).2 ∈ Sf then 1 else 0) := by
        by_cases ha : (k5Edge e).1 ∈ Sf <;> by_cases hb : (k5Edge e).2 ∈ Sf
        · have heq : ({(k5Edge e).1, (k5Edge e).2} ∩ Sf : Finset (Fin 5)) = {(k5Edge e).1, (k5Edge e).2} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · exact fun h => h.1
            · rintro (rfl | rfl) <;> [exact ⟨Or.inl rfl, ha⟩; exact ⟨Or.inr rfl, hb⟩]
          rw [heq, Finset.card_pair hne]; simp [ha, hb]
        · have heq : ({(k5Edge e).1, (k5Edge e).2} ∩ Sf : Finset (Fin 5)) = {(k5Edge e).1} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hx⟩
              · rfl
              · exact absurd hx hb
            · rintro rfl; exact ⟨Or.inl rfl, ha⟩
          rw [heq]; simp [ha, hb]
        · have heq : ({(k5Edge e).1, (k5Edge e).2} ∩ Sf : Finset (Fin 5)) = {(k5Edge e).2} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hx⟩
              · exact absurd hx ha
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, hb⟩
          rw [heq]; simp [ha, hb]
        · have heq : ({(k5Edge e).1, (k5Edge e).2} ∩ Sf : Finset (Fin 5)) = ∅ := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false]
            rintro ⟨rfl | rfl, hx⟩ <;> [exact ha hx; exact hb hx]
          rw [heq]; simp [ha, hb]
      rw [Int.cast_natCast, hpair_inter, Nat.cast_add]
      by_cases ha : (k5Edge e).1 ∈ Sf <;> by_cases hb : (k5Edge e).2 ∈ Sf <;>
        simp [ha, hb, h1.mp, h2.mp, mt h1.mpr, mt h2.mpr]
    have hsplit : ∀ f : Fin 10, (johnson6PW e f : ℚ) * q f =
        (if e = f then 6 * q f else 0) + q f -
        2 * (if f ∈ k5VertexStar (k5Edge e).1 then q f else 0) -
        2 * (if f ∈ k5VertexStar (k5Edge e).2 then q f else 0) := by
      intro f
      simp only [johnson6PW, Matrix.of_apply, Int.cast_sub, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, Int.cast_one]
      rw [hcard_eq f]
      split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_mem, Finset.univ_inter,
      hq_sum0, hq_star (k5Edge e).1, hq_star (k5Edge e).2]
    have hdiag : ∑ f : Fin 10, (if e = f then 6 * q f else 0) = 6 * q e := by
      rw [Finset.sum_eq_single e]
      · simp
      · intro f _ hf; simp [Ne.symm hf]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdiag]
    ring
  have h6PW_eq : ∀ i j : Fin 10, (6 : ℝ) * realProjMat WQ i j = (johnson6PW i j : ℝ) := by
    have hQeq : (6 : ℚ) • ratProjMat WQ = johnson6PW.map (Int.cast : ℤ → ℚ) := by
      apply Matrix.ext_of_mulVec_single
      intro j
      set ej : Fin 10 → ℚ := Pi.single j (1 : ℚ)
      let colj : Fin 10 → ℚ := (johnson6PW.map (Int.cast : ℤ → ℚ)).mulVec ej
      have hcolj_eq : colj = fun i => (johnson6PW i j : ℚ) := by
        ext i
        simp only [colj, Matrix.mulVec, dotProduct, Matrix.map_apply, ej]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hcolj_WQ : colj ∈ WQ := by rw [hcolj_eq]; exact hM_col_in_WQ j
      -- Show 6 • P_WQ e_j - colj ∈ WQ is orthogonal to all of WQ, hence 0!
      let diff : Fin 10 → ℚ := ((6 : ℚ) • ratProjMat WQ).mulVec ej - colj
      have hdiff_WQ : diff ∈ WQ := by
        refine WQ.sub_mem ?_ hcolj_WQ
        rw [Matrix.smul_mulVec]
        exact WQ.smul_mem 6 (ratProjMat_mulVec_mem WQ ej)
      have hdiff_orth : ∀ q ∈ WQ, dotQ q diff = 0 := by
        intro q hq
        rw [dotQ_comm, dotQ_sub_left, dotQ_comm]
        have h1 : dotQ q (((6 : ℚ) • ratProjMat WQ).mulVec ej) = 6 * q j := by
          rw [Matrix.smul_mulVec, dotQ_comm, dotQ_smul_left, dotQ_mulVec_transpose_sq,
            ratProjMat_transpose, dotQ_comm, ratProjMat_mulVec_eq_self_of_mem WQ hq]
          simp only [dotQ, ej]
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : dotQ colj q = 6 * q j := by
          rw [hcolj_eq]
          have hsymmQ : ∀ i, (johnson6PW i j : ℚ) = (johnson6PW j i : ℚ) := fun i => by
            have := congrFun (congrFun hM_symm j) i
            simpa [Matrix.transpose_apply] using congrArg (Int.cast : ℤ → ℚ) this
          simp only [dotQ, hsymmQ]
          exact hM_on_WQ q hq j
        linarith
      have hdiff0 : diff = 0 := (dotQ_self_eq_zero_iff diff).mp (hdiff_orth diff hdiff_WQ)
      exact sub_eq_zero.mp hdiff0
    intro i j
    have hij := congrFun (congrFun hQeq i) j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at hij
    have hijR := congrArg (Rat.cast : ℚ → ℝ) hij
    simpa [realProjMat, ratMatToReal] using hijR
  -- Step 3: Apply binary_incidence_core_ray with c = 6 and M = johnson6PW!
  let B : Matrix k5StarFamily (Fin 10) ℤ := Matrix.of fun F x => if x ∈ F.1 then 1 else 0
  have hbin : ∀ F x, B F x = 0 ∨ B F x = 1 := by
    intro F x; by_cases h : x ∈ F.1 <;> simp [B, h]
  have hdistB : ∀ x y : Fin 10, (∀ F : k5StarFamily, B F x = B F y) → x = y := by
    intro x y hxy
    apply hdist x y
    intro F hF
    have h := hxy ⟨F, hF⟩
    by_cases hx : x ∈ F <;> by_cases hy : y ∈ F <;> simp [B, hx, hy] at h ⊢
  have horthB : ∀ F : k5StarFamily, ∀ w ∈ W, ∑ x : Fin 10, (B F x : ℝ) * w x = 0 := by
    intro F w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨q, hq, rfl⟩
      have hqF : ∑ x ∈ F.1, q x = 0 := hq F.1 F.2
      have hsum : ∑ x : Fin 10, (B F x : ℝ) * (q x : ℝ) = ∑ x ∈ F.1, (q x : ℝ) := by
        calc
          ∑ x : Fin 10, (B F x : ℝ) * (q x : ℝ)
              = ∑ x : Fin 10, if x ∈ F.1 then (q x : ℝ) else 0 :=
                Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ F.1 <;> simp [B, hx]
          _ = ∑ x ∈ F.1, (q x : ℝ) := by rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [show (∑ x : Fin 10, (B F x : ℝ) * ratCastVec q x) =
        ∑ x : Fin 10, (B F x : ℝ) * (q x : ℝ) from rfl, hsum]
      exact_mod_cast hqF
    · simp
    · intro x y _ _ hx hy; simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    · intro r x _ hx
      simp_rw [Pi.smul_apply, smul_eq_mul]
      calc
        ∑ i : Fin 10, (B F i : ℝ) * (r * x i)
            = r * ∑ i : Fin 10, (B F i : ℝ) * x i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hx, mul_zero]
  have hcore_ray : ∀ m : ℕ,
      IsCorePoint johnsonS5 (stdBasisInt 0 + m • ![3, -1, -1, -1, -1, -1, -1, 1, 1, 1]) := by
    intro m
    rw [← hcol0]
    exact (binary_incidence_core_ray htrans B hbin hdistB WQ hW_le hW_inv horthB h6PW_eq 0 m).2.2
  -- Step 4: Compute finrank ℝ W = 5 via trace of P_W = D (Dᵀ D)⁻¹ Dᵀ!
  have hfinrank_W : Module.finrank ℝ W = 5 := by
    have hP_eq : realProjMat WQ = realSubspaceProjMat W := by
      apply Matrix.ext_of_mulVec_single
      intro j
      set ej : Fin 10 → ℝ := Pi.single j (1 : ℝ)
      let diff : Fin 10 → ℝ := (realProjMat WQ).mulVec ej - (realSubspaceProjMat W).mulVec ej
      have hdiff_W : diff ∈ W :=
        W.sub_mem (realProjMat_mulVec_mem WQ ej) (realSubspaceProjMat_mulVec_mem W ej)
      have hdiff_orth : ∀ w ∈ W, dot diff w = 0 := by
        intro w hw
        rw [show diff = (realProjMat WQ).mulVec ej - (realSubspaceProjMat W).mulVec ej from rfl,
          dot_sub_left, dot_mulVec_symm (realProjMat_transpose WQ),
          dot_mulVec_symm (realSubspaceProjMat_transpose W),
          realProjMat_mulVec_eq_self_of_mem WQ hw, realSubspaceProjMat_mulVec_eq_self W hw,
          sub_self]
      have hdiff0 : diff = 0 := (normSq_eq_zero_iff diff).mp (hdiff_orth diff hdiff_W)
      exact sub_eq_zero.mp hdiff0
    have htr : Matrix.trace (realProjMat WQ) = (Module.finrank ℝ W : ℝ) := by
      rw [hP_eq, realSubspaceProjMat, Matrix.trace_mul_cycle, Matrix.mul_assoc]
      have hgram : (realBasisColMat W)ᵀ * realBasisColMat W = realGramMat W := rfl
      rw [← Matrix.mul_assoc (realBasisColMat W)ᵀ, hgram,
        Matrix.mul_nonsing_inv _ (isUnit_realGramMat_det W), Matrix.trace_one, Fintype.card_fin]
    have htr_val : Matrix.trace (realProjMat WQ) = 5 := by
      have h6tr : (6 : ℝ) * Matrix.trace (realProjMat WQ) = 30 := by
        simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
        simp_rw [h6PW_eq]
        have hZ : ∑ i : Fin 10, johnson6PW i i = 30 := by decide
        exact_mod_cast hZ
      linarith
    have hcast : (Module.finrank ℝ W : ℝ) = (5 : ℝ) := htr.symm.trans htr_val
    exact_mod_cast hcast
  have hdet : LinearMap.det (incTransRestrictSumZero WQ hW_le 6 1) = 16807 := by
    rw [det_incTransRestrictSumZero (by omega) WQ hW_le 6 1, hfinrank_W]
    norm_num
  exact ⟨hcol0, hcore_ray, ⟨hW_le, hdet⟩⟩

end HerrRehn.Audit

/-! ### Verbatim `#print axioms` Audit on ALL Headline Theorems and Controls -/

#print axioms HerrRehn.isCorePoint_iff_inter_eq
#print axioms HerrRehn.layerOne_injective_modOnes
#print axioms HerrRehn.not_finiteCorePointsModOnes_of_infinite_layerOne
#print axioms HerrRehn.ratProjMat_add_orthComplement
#print axioms HerrRehn.real_decomp_sumZero
#print axioms HerrRehn.exists_nonzero_int_fixed_in_rational
#print axioms HerrRehn.binary_incidence_core_ray
#print axioms HerrRehn.det_incTransRestrictSumZero
#print axioms HerrRehn.proposition4_incidence_criterion
#print axioms HerrRehn.rehn_orthogonality_lemma
#print axioms HerrRehn.exists_shortest_nonzero_proj
#print axioms HerrRehn.theorem2_case1_fixed_direction
#print axioms HerrRehn.theorem2_case2_zero_fixed_space
#print axioms HerrRehn.theorem2_primitive_rational_ray
#print axioms HerrRehn.isIrreducibleOnSumZero_of_isTwoHomogeneous
#print axioms HerrRehn.finiteCorePointsModOnes_of_isIrreducibleOnSumZero
#print axioms HerrRehn.finiteCorePointsModOnes_of_isTwoHomogeneous
#print axioms HerrRehn.imprimitive_core_ray
#print axioms HerrRehn.infinite_layerOne_corePoints_of_imprimitive
#print axioms HerrRehn.exists_real_eigenvalue_on_sumZero
#print axioms HerrRehn.exists_proper_invariant_subspace_of_not_isTwoHomogeneous
#print axioms HerrRehn.isTwoHomogeneous_iff_isIrreducibleOnSumZero
#print axioms HerrRehn.kronecker_dense_subspace
#print axioms HerrRehn.infinite_layerOne_corePoints_of_no_rational_subspace
#print axioms HerrRehn.theorem1_not_twoHomogeneous_infinite_layerOne
#print axioms HerrRehn.theorem1_conjecture21
#print axioms HerrRehn.theorem1_full
#print axioms HerrRehn.degree_one_all_core_one_class
#print axioms HerrRehn.Audit.nonvacuity_s3_finite_and_core_control
#print axioms HerrRehn.Audit.nonvacuity_c4_imprimitive
#print axioms HerrRehn.Audit.nonvacuity_c5_primitive_irrational
#print axioms HerrRehn.Audit.nonvacuity_johnson_s5_proposition4_and_theorem2
#print axioms HerrRehn.Audit.nonvacuity_johnson_s5_explicit_6PW_ray
