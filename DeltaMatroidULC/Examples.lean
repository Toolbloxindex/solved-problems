module

public import DeltaMatroidULC.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace DeltaMatroidULC

open Finset

/-!
# Enveloping Matroids, Sheltering Matroids, Morales, and Duchamp (Section 5)

This module formalizes:
1. Exact definitions of `envLin`, `deltaVertex`, `basePolytope`, `deltaPolytope`,
   `IsEnvelopingMatroid`, and `IsShelteringMatroid` (Larson Definition 3.11).
2. `IsEnvelopingMatroid.isSheltering`: every enveloping matroid is a sheltering matroid.
3. `matroidIndepDeltaMatroid_enveloped` (EFLS 2024 Proposition 6.11): the independent-set
   delta-matroid `(E, I(M))` of ANY finite matroid `M` admits an enveloping matroid.
4. `evenPlusOdd_enveloped`: every delta-matroid on `Fin n` containing all even subsets plus any
   collection of odd subsets admits an explicit enveloping matroid (whose bases are all `n`-sets
   except the forbidden odd transversals).
5. Morales's 4-element delta-matroid (`morales : DeltaMatroid 4`): exact `a = (1, 8, 24, 32, 9)`
   and explicit 63-basis enveloping matroid (`moralesEnvMatroid`).
6. Duchamp's 4-element delta-matroid (`duchamp : DeltaMatroid 4`): exact `a = (1, 8, 24, 29, 9)`
   and proof that `duchamp`, every twist of `duchamp`, and every direct sum containing `duchamp`
   admits neither a sheltering nor an enveloping matroid.
-/

section EnvelopingDefs

variable {n : ℕ}

/-- Projection linear map `env(y)_i = y_i - y_{\bar{i}}` from `ℝ^{[n, \bar{n}]}` to `ℝ^n`. -/
def envLin (n : ℕ) : (SignedElem n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun y i := y (i, true) - y (i, false)
  map_add' y₁ y₂ := by ext i; simp; ring
  map_smul' c y := by ext i; simp; ring

/-- Vertex `2 · 1_X - 1_E ∈ {-1, 1}^n` of a delta-matroid polytope. -/
def deltaVertex (X : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ X then 1 else -1

/-- Indicator vector `1_B ∈ {0, 1}^{[n, \bar{n}]}` of a subset `B ⊆ [n, \bar{n}]`. -/
def setIndicator {α : Type*} [DecidableEq α] (B : Finset α) : α → ℝ :=
  fun s => if s ∈ B then 1 else 0

lemma envLin_fullTransversal (X : Finset (Fin n)) :
    envLin n (setIndicator (fullTransversal X)) = deltaVertex X := by
  ext i
  simp only [envLin, LinearMap.coe_mk, AddHom.coe_mk, setIndicator, deltaVertex,
    mem_fullTransversal]
  by_cases hi : i ∈ X <;> simp [hi]

/-- The matroid base polytope `P(M) = conv {1_B : B basis of M} ⊆ ℝ^{[n, \bar{n}]}`. -/
def basePolytope (M : FinMatroid (SignedElem n)) : Set (SignedElem n → ℝ) :=
  convexHull ℝ {y | ∃ B : Finset (SignedElem n), M.IsBasis B ∧ y = setIndicator B}

/-- The delta-matroid polytope `P(D) = conv {2·1_X - 1_E : X ∈ F} ⊆ ℝ^n`. -/
def deltaPolytope (D : DeltaMatroid n) : Set (Fin n → ℝ) :=
  convexHull ℝ {x | ∃ X ∈ D.feasible, x = deltaVertex X}

/-- A matroid `M` on `[n, \bar{n}]` is an **enveloping matroid** of `D` (Larson Def 3.11)
if `env(P(M)) = P(D)`. -/
def IsEnvelopingMatroid (D : DeltaMatroid n) (M : FinMatroid (SignedElem n)) : Prop :=
  envLin n '' basePolytope M = deltaPolytope D

/-- A matroid `M` on `[n, \bar{n}]` is a **sheltering matroid** of `D` if `M` agrees with `D`
on independence of every admissible set. -/
def IsShelteringMatroid (D : DeltaMatroid n) (M : FinMatroid (SignedElem n)) : Prop :=
  ∀ S : Finset (SignedElem n), IsAdmissible S → (M.Indep S ↔ D.IsIndep S)

/-- Helper: every linear halfspace `{x | L x ≤ c}` is convex. -/
lemma convex_halfspace {V : Type*} [AddCommGroup V] [Module ℝ V] (L : V →ₗ[ℝ] ℝ) (c : ℝ) :
    Convex ℝ {x : V | L x ≤ c} := by
  intro x hx y hy a b ha hb hab
  change L (a • x + b • y) ≤ c
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : a * L x ≤ a * c := mul_le_mul_of_nonneg_left hx ha
  have h2 : b * L y ≤ b * c := mul_le_mul_of_nonneg_left hy hb
  have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith

/-- Helper: the unit cube `{y | ∀ s, 0 ≤ y s ∧ y s ≤ 1}` is convex. -/
lemma convex_unitCube {α : Type*} : Convex ℝ {y : α → ℝ | ∀ s, 0 ≤ y s ∧ y s ≤ 1} := by
  intro x hx y hy a b ha hb hab s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · exact add_nonneg (mul_nonneg ha (hx s).1) (mul_nonneg hb (hy s).1)
  · nlinarith [(hx s).2, (hy s).2]

/-- Every enveloping matroid of `D` contains `fullTransversal X` as a basis for every `X ∈ D.feasible`. -/
lemma IsEnvelopingMatroid.fullTransversal_isBasis {D : DeltaMatroid n}
    {M : FinMatroid (SignedElem n)} (henv : IsEnvelopingMatroid D M)
    {X : Finset (Fin n)} (hX : X ∈ D.feasible) :
    M.IsBasis (fullTransversal X) := by
  -- Step 1: `deltaVertex X ∈ envLin '' basePolytope M`, so `∃ y ∈ basePolytope M` with `envLin y = deltaVertex X`.
  have hmem : deltaVertex X ∈ envLin n '' basePolytope M := by
    rw [henv]
    exact subset_convexHull ℝ _ ⟨X, hX, rfl⟩
  rcases hmem with ⟨y, hy_poly, hy_env⟩
  -- Step 2: `basePolytope M ⊆ [0, 1]^{2n}`, forcing `y = setIndicator (fullTransversal X)`.
  have hy_cube : ∀ s : SignedElem n, 0 ≤ y s ∧ y s ≤ 1 := by
    have hsub : basePolytope M ⊆ {w : SignedElem n → ℝ | ∀ s, 0 ≤ w s ∧ w s ≤ 1} := by
      refine convexHull_min ?_ convex_unitCube
      rintro w ⟨B, _, rfl⟩ s
      simp only [setIndicator]; split_ifs <;> norm_num
    exact hsub hy_poly
  have hy_eq : y = setIndicator (fullTransversal X) := by
    ext ⟨i, b⟩
    have hi := congrFun hy_env i
    simp only [envLin, LinearMap.coe_mk, AddHom.coe_mk, deltaVertex] at hi
    have ht := hy_cube (i, true)
    have hf := hy_cube (i, false)
    simp only [setIndicator, mem_fullTransversal]
    by_cases hiX : i ∈ X
    · rw [ite_eq_left_iff.mpr (fun h => absurd hiX h)] at hi
      cases b
      · simp [hiX]; linarith
      · simp [hiX]; linarith
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hiX)] at hi
      cases b
      · simp [hiX]; linarith
      · simp [hiX]; linarith
  -- Step 3: If `fullTransversal X` were not a basis of `M`, the linear functional
  -- `L_X(w) = ∑_{s ∈ T} w s - ∑_{s ∉ T} w s` would be `≤ n - 1` on every basis indicator `1_B`,
  -- contradicting `L_X(1_T) = n`!
  by_contra hnotB
  let T := fullTransversal X
  let LX : (SignedElem n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∑ s : SignedElem n, (if s ∈ T then (1 : ℝ) else -1) * w s
      map_add' := fun w₁ w₂ => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring }
  have hLX_le : ∀ w ∈ basePolytope M, LX w ≤ (n : ℝ) - 1 := by
    refine convexHull_min ?_ (convex_halfspace LX ((n : ℝ) - 1))
    rintro w ⟨B, hB, rfl⟩
    have hBne : B ≠ T := fun h => hnotB (by change M.IsBasis T; rwa [← h])
    change ∑ s : SignedElem n, (if s ∈ T then (1 : ℝ) else -1) * setIndicator B s ≤ (n : ℝ) - 1
    have hval : ∑ s : SignedElem n, (if s ∈ T then (1 : ℝ) else -1) * setIndicator B s =
        ((B ∩ T).card : ℝ) - ((B \ T).card : ℝ) := by
      have h1 : ∀ s : SignedElem n, (if s ∈ T then (1 : ℝ) else -1) * setIndicator B s =
          (if s ∈ B ∩ T then (1 : ℝ) else 0) - (if s ∈ B \ T then (1 : ℝ) else 0) := by
        intro s
        simp only [setIndicator, Finset.mem_inter, Finset.mem_sdiff]
        by_cases hB' : s ∈ B <;> by_cases hT' : s ∈ T <;> simp [hB', hT']
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hval]
    have hTcard : T.card = n := card_fullTransversal X
    have hBT_le : (B ∩ T).card ≤ n := (Finset.card_le_card Finset.inter_subset_right).trans hTcard.le
    by_cases hsub : B ⊆ T
    · have hlt : (B ∩ T).card < n := by
        rw [Finset.inter_eq_left.mpr hsub]
        have hne : B.card ≠ T.card := fun hc => hBne (Finset.eq_of_subset_of_card_le hsub (by omega))
        have hle := Finset.card_le_card hsub
        omega
      have hnat : (B ∩ T).card + 1 ≤ n := hlt
      have hr : ((B ∩ T).card : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnat
      have hnn : (0 : ℝ) ≤ ((B \ T).card : ℝ) := Nat.cast_nonneg _
      linarith
    · have hpos : 1 ≤ (B \ T).card :=
        Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hsub)
      have hr1 : ((B ∩ T).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hBT_le
      have hr2 : (1 : ℝ) ≤ ((B \ T).card : ℝ) := by exact_mod_cast hpos
      linarith
  have hLX_T : LX y = (n : ℝ) := by
    rw [hy_eq]
    change ∑ s : SignedElem n, (if s ∈ T then (1 : ℝ) else -1) * setIndicator T s = (n : ℝ)
    have h1 : ∀ s : SignedElem n, (if s ∈ T then (1 : ℝ) else -1) * setIndicator T s =
        if s ∈ T then (1 : ℝ) else 0 := by
      intro s; simp only [setIndicator]; by_cases hs : s ∈ T <;> simp [hs]
    simp_rw [h1]
    simp [T, card_fullTransversal X]
  have hle := hLX_le y hy_poly
  linarith

/-- **Proposition:** Every enveloping matroid of `D` is a sheltering matroid of `D`
(agrees with `D` on independence of every admissible set). -/
theorem IsEnvelopingMatroid.isSheltering {D : DeltaMatroid n}
    {M : FinMatroid (SignedElem n)} (henv : IsEnvelopingMatroid D M) :
    IsShelteringMatroid D M := by
  -- First record `M.rk univ = n` from any feasible `X₀ ∈ D.feasible`.
  rcases D.nonempty with ⟨X₀, hX₀⟩
  have hB₀ := henv.fullTransversal_isBasis hX₀
  have hrkM : M.rk Finset.univ = n := by rw [← hB₀.2, card_fullTransversal]
  intro S hSadm
  constructor
  · -- `M.Indep S → D.IsIndep S` via the greedy-functional proof (`|S| - k ≤ |S| - 2k`).
    intro hSM
    let FS : Finset (SignedElem n) := S.image SignedElem.flip
    have hdisj : Disjoint S FS := by
      rw [Finset.disjoint_left]
      intro s hs hfs
      rcases Finset.mem_image.mp hfs with ⟨t, htS, hts⟩
      have hfst : t.1 = s.1 := by simpa using congrArg Prod.fst hts
      have hteq : t = s := (isAdmissible_iff_inj S).mp hSadm t htS s hs hfst
      subst hteq
      exact SignedElem.flip_ne t hts
    have hSsub : S ⊆ Finset.univ \ FS := by
      intro s hs
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, Finset.disjoint_left.mp hdisj hs⟩
    -- Extend `S` to a maximal independent subset `I` of `univ \ FS`, then to a basis `B` of `M`.
    rcases M.exists_indep_subset_card_eq_rk hSM hSsub with ⟨I, hIind, hSI, hIU, hIcard⟩
    rcases M.exists_basis_superset hIind with ⟨B, hB, hIB⟩
    have hSB : S ⊆ B := hSI.trans hIB
    let k : ℕ := n - M.rk (Finset.univ \ FS)
    have hBI_sub_FS : B \ I ⊆ FS := by
      intro u hu
      rcases Finset.mem_sdiff.mp hu with ⟨huB, huI⟩
      by_contra huFS
      have huU : u ∈ Finset.univ \ FS := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huFS⟩
      have hIu_sub : insert u I ⊆ Finset.univ \ FS := Finset.insert_subset_iff.mpr ⟨huU, hIU⟩
      have hIu_ind : M.Indep (insert u I) :=
        M.indep_subset hB.1 (Finset.insert_subset_iff.mpr ⟨huB, hIB⟩)
      have hle := M.rk_mono hIu_sub
      unfold FinMatroid.Indep at hIu_ind
      rw [hIu_ind, Finset.card_insert_of_notMem huI, hIcard] at hle
      omega
    have hBFS_eq : B ∩ FS = B \ I := by
      ext u
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨huB, huFS⟩
        exact ⟨huB, fun huI => (Finset.mem_sdiff.mp (hIU huI)).2 huFS⟩
      · intro hu
        exact ⟨hu.1, hBI_sub_FS (Finset.mem_sdiff.mpr hu)⟩
    have hBFS_card : (B ∩ FS).card = k := by
      rw [hBFS_eq]
      have hc := Finset.card_sdiff_add_card_eq_card hIB
      have hBc : B.card = n := by rw [hB.2, hrkM]
      omega
    -- Linear functional `φ_S(x) = ∑_{(i, b) ∈ S} (if b then 1 else -1) * x i`.
    let φS : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x => ∑ s ∈ S, (if s.2 then (1 : ℝ) else -1) * x s.1
        map_add' := fun x₁ x₂ => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring }
    -- Evaluate `φS (envLin (1_B)) = |S| - k`.
    have hφB : φS (envLin n (setIndicator B)) = (S.card : ℝ) - (k : ℝ) := by
      change ∑ s ∈ S, (if s.2 then (1 : ℝ) else -1) * (setIndicator B (s.1, true) - setIndicator B (s.1, false)) = _
      have hterm : ∀ s ∈ S,
          (if s.2 then (1 : ℝ) else -1) * (setIndicator B (s.1, true) - setIndicator B (s.1, false)) =
          1 - (if s.flip ∈ B then (1 : ℝ) else 0) := by
        intro s hs
        have hsB : s ∈ B := hSB hs
        rcases s with ⟨i, b⟩
        cases b <;> simp [SignedElem.flip, setIndicator, hsB]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have hflip_card : ∑ s ∈ S, (if s.flip ∈ B then (1 : ℝ) else 0) = ((B ∩ FS).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        refine Finset.card_bij (fun s _ => s.flip) ?_ ?_ ?_
        · intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hsS, hsfB⟩
          exact Finset.mem_inter.mpr ⟨hsfB, Finset.mem_image.mpr ⟨s, hsS, rfl⟩⟩
        · intro s₁ _ s₂ _ h; exact SignedElem.flip_injective h
        · intro u hu
          rcases Finset.mem_inter.mp hu with ⟨huB, huFS⟩
          rcases Finset.mem_image.mp huFS with ⟨s, hsS, rfl⟩
          exact ⟨s, Finset.mem_filter.mpr ⟨hsS, huB⟩, rfl⟩
      rw [hflip_card, hBFS_card]
    -- Upper bound `φS (deltaVertex X) ≤ |S| - 2k` for EVERY `X ∈ D.feasible`!
    have hφ_bound : ∀ X ∈ D.feasible, φS (deltaVertex X) ≤ (S.card : ℝ) - 2 * (k : ℝ) := by
      intro X hX
      have hBX := henv.fullTransversal_isBasis hX
      -- `fullTransversal X \ FS` is independent in `M` and subset of `univ \ FS`, so its card `≤ M.rk (univ \ FS)`.
      have hsubU : fullTransversal X \ FS ⊆ Finset.univ \ FS :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
      have hind_sub : M.Indep (fullTransversal X \ FS) :=
        M.indep_subset hBX.1 Finset.sdiff_subset
      have hle_rk : (fullTransversal X \ FS).card ≤ M.rk (Finset.univ \ FS) := by
        have := M.rk_mono hsubU; unfold FinMatroid.Indep at hind_sub; omega
      have hcard_split : (fullTransversal X \ FS).card + (fullTransversal X ∩ FS).card = n := by
        have h1 := Finset.card_sdiff_add_card_inter (fullTransversal X) FS
        rwa [card_fullTransversal] at h1
      have hk_le : k ≤ (fullTransversal X ∩ FS).card := by omega
      -- Compute `φS (deltaVertex X) = |S| - 2 * |fullTransversal X ∩ FS|`.
      have hφX : φS (deltaVertex X) = (S.card : ℝ) - 2 * ((fullTransversal X ∩ FS).card : ℝ) := by
        change ∑ s ∈ S, (if s.2 then (1 : ℝ) else -1) * deltaVertex X s.1 = _
        have hterm : ∀ s ∈ S, (if s.2 then (1 : ℝ) else -1) * deltaVertex X s.1 =
            1 - 2 * (if s.flip ∈ fullTransversal X then (1 : ℝ) else 0) := by
          intro ⟨i, b⟩ _
          simp only [deltaVertex, SignedElem.flip, mem_fullTransversal]
          by_cases hi : i ∈ X <;> cases b <;> simp [hi] <;> norm_num
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one, ← Finset.mul_sum]
        congr 2
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        refine Finset.card_bij (fun s _ => s.flip) ?_ ?_ ?_
        · intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hsS, hsf⟩
          exact Finset.mem_inter.mpr ⟨hsf, Finset.mem_image.mpr ⟨s, hsS, rfl⟩⟩
        · intro s₁ _ s₂ _ h; exact SignedElem.flip_injective h
        · intro u hu
          rcases Finset.mem_inter.mp hu with ⟨huX, huFS⟩
          rcases Finset.mem_image.mp huFS with ⟨s, hsS, rfl⟩
          exact ⟨s, Finset.mem_filter.mpr ⟨hsS, huX⟩, rfl⟩
      rw [hφX]
      have hkr : (k : ℝ) ≤ ((fullTransversal X ∩ FS).card : ℝ) := by exact_mod_cast hk_le
      linarith
    -- Since `envLin (1_B) ∈ deltaPolytope D`, `φS (envLin (1_B)) ≤ |S| - 2k`, forcing `k = 0`!
    have hB_in_D : envLin n (setIndicator B) ∈ deltaPolytope D := by
      rw [← henv]
      exact ⟨setIndicator B, subset_convexHull ℝ _ ⟨B, hB, rfl⟩, rfl⟩
    have hpoly_bound : ∀ x ∈ deltaPolytope D, φS x ≤ (S.card : ℝ) - 2 * (k : ℝ) := by
      refine convexHull_min ?_ (convex_halfspace φS ((S.card : ℝ) - 2 * (k : ℝ)))
      rintro x ⟨X, hX, rfl⟩
      exact hφ_bound X hX
    have hk0 : k = 0 := by
      have h1 := hpoly_bound _ hB_in_D
      rw [hφB] at h1
      have hkr : (k : ℝ) ≤ 0 := by linarith
      have hk_nat : k ≤ 0 := by exact_mod_cast hkr
      omega
    -- Now `φS (envLin (1_B)) = |S|`. If `¬ D.IsIndep S`, then every `X ∈ D.feasible` has `φS (deltaVertex X) ≤ |S| - 2`,
    -- contradiction!
    by_contra hnotD
    have hlt2 : ∀ X ∈ D.feasible, φS (deltaVertex X) ≤ (S.card : ℝ) - 2 := by
      intro X hX
      have hnotSub : ¬ S ⊆ fullTransversal X := fun hsub =>
        hnotD ((D.isIndep_iff_exists_feasible S).mpr ⟨X, hX, hsub⟩)
      rcases Finset.not_subset.mp hnotSub with ⟨s₀, hs₀S, hs₀X⟩
      have hflipX : s₀.flip ∈ fullTransversal X := by
        rcases s₀ with ⟨i, b⟩
        rw [mem_fullTransversal] at hs₀X ⊢
        cases b <;> cases h : decide (i ∈ X) <;> simp_all [SignedElem.flip]
      have hterm_le : ∀ s ∈ S, (if s.2 then (1 : ℝ) else -1) * deltaVertex X s.1 ≤ 1 := by
        intro ⟨i, b⟩ _; simp only [deltaVertex]; by_cases hi : i ∈ X <;> cases b <;> simp [hi]
      have hs₀_eq : (if s₀.2 then (1 : ℝ) else -1) * deltaVertex X s₀.1 = -1 := by
        rcases s₀ with ⟨i, b⟩
        rw [mem_fullTransversal] at hs₀X
        simp only [deltaVertex]
        by_cases hi : i ∈ X <;> cases b <;> simp_all
      change ∑ s ∈ S, (if s.2 then (1 : ℝ) else -1) * deltaVertex X s.1 ≤ (S.card : ℝ) - 2
      rw [← Finset.add_sum_erase S _ hs₀S, hs₀_eq]
      have hrest : ∑ s ∈ S.erase s₀, (if s.2 then (1 : ℝ) else -1) * deltaVertex X s.1 ≤
          ((S.erase s₀).card : ℝ) := by
        calc ∑ s ∈ S.erase s₀, (if s.2 then (1 : ℝ) else -1) * deltaVertex X s.1
            ≤ ∑ _s ∈ S.erase s₀, (1 : ℝ) := Finset.sum_le_sum fun s hs => hterm_le s (Finset.mem_erase.mp hs).2
          _ = ((S.erase s₀).card : ℝ) := by simp
      have hc : ((S.erase s₀).card : ℝ) = (S.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hs₀S, Nat.cast_sub (Finset.card_pos.mpr ⟨s₀, hs₀S⟩)]; simp
      linarith
    have hpoly2 : ∀ x ∈ deltaPolytope D, φS x ≤ (S.card : ℝ) - 2 := by
      refine convexHull_min ?_ (convex_halfspace φS ((S.card : ℝ) - 2))
      rintro x ⟨X, hX, rfl⟩
      exact hlt2 X hX
    have hcontra := hpoly2 _ hB_in_D
    rw [hφB, hk0] at hcontra
    norm_num at hcontra
  · -- `D.IsIndep S → M.Indep S`: immediate from `fullTransversal_isBasis`!
    intro hSD
    rcases (D.isIndep_iff_exists_feasible S).mp hSD with ⟨X, hX, hSX⟩
    exact M.indep_subset (henv.fullTransversal_isBasis hX).1 hSX

end EnvelopingDefs

/-! ## EFLS 2024 Proposition 6.11: Every Matroid-Independence Delta-Matroid is Enveloped -/

section MatroidIndepEnvelope

variable {n : ℕ}

/-- The delta-matroid `(Fin n, I(M))` whose feasible sets are all independent sets of a matroid `M`. -/
def matroidIndepDeltaMatroid (M : FinMatroid (Fin n)) : DeltaMatroid n where
  feasible := Finset.univ.filter M.Indep
  nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, M.indep_empty⟩⟩
  symm_exchange := by
    intro X hX Y hY i hi
    have hXind : M.Indep X := (Finset.mem_filter.mp hX).2
    have hYind : M.Indep Y := (Finset.mem_filter.mp hY).2
    rcases Finset.mem_symmDiff.mp hi with ⟨hiX, hiY⟩ | ⟨hiY, hiX⟩
    · -- `i ∈ X \ Y`: removing `i` from `X` stays independent (`j = i`)!
      refine ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hsub : symmDiff X ({i, i} : Finset (Fin n)) ⊆ X := by
        intro a ha
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, or_self] at ha
        rcases ha with ⟨haX, _⟩ | ⟨rfl, haX⟩
        · exact haX
        · exact absurd hiX haX
      exact M.indep_subset hXind hsub
    · -- `i ∈ Y \ X`: if `insert i X` is independent, take `j = i`; else fundamental circuit meets `X \ Y`!
      by_cases hind : M.Indep (insert i X)
      · refine ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have heq : symmDiff X ({i, i} : Finset (Fin n)) = insert i X := by
          ext a; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, or_self]
          by_cases hai : a = i
          · subst hai; simp [hiX]
          · simp [hai]
        rwa [heq]
      · -- `insert i X` has rank `X.card`, so there exists `j ∈ X \ Y` with `insert i (X.erase j)` independent!
        have hrkU : M.rk (insert i X) = X.card := by
          have h1 := M.rk_insert_le X i
          have h2 := M.rk_mono (Finset.subset_insert i X)
          have hne : M.rk (insert i X) ≠ (insert i X).card := hind
          rw [Finset.card_insert_of_notMem hiX] at hne
          unfold FinMatroid.Indep at hXind
          omega
        -- Extend `insert i (X ∩ Y)` (which is `⊆ Y`, hence independent!) inside `insert i X`!
        have hXY_sub : insert i (X ∩ Y) ⊆ Y :=
          Finset.insert_subset_iff.mpr ⟨hiY, Finset.inter_subset_right⟩
        have hXY_ind : M.Indep (insert i (X ∩ Y)) := M.indep_subset hYind hXY_sub
        have hXY_in_U : insert i (X ∩ Y) ⊆ insert i X :=
          Finset.insert_subset_insert i Finset.inter_subset_left
        rcases M.exists_indep_subset_card_eq_rk hXY_ind hXY_in_U with ⟨J, hJind, hXYJ, hJU, hJcard⟩
        rw [hrkU] at hJcard
        -- `J` has size `|X|` and `J ⊆ insert i X` with `i ∈ J`, so `J = insert i (X.erase j)` for some `j ∈ X \ Y`!
        have hiJ : i ∈ J := hXYJ (Finset.mem_insert_self i _)
        have hX_not_sub_J : ¬ X ⊆ J := by
          intro hXJ
          have hEq : insert i X = J :=
            Finset.Subset.antisymm (Finset.insert_subset_iff.mpr ⟨hiJ, hXJ⟩) hJU
          have hc := congrArg Finset.card hEq
          rw [Finset.card_insert_of_notMem hiX, hJcard] at hc
          omega
        rcases Finset.not_subset.mp hX_not_sub_J with ⟨j, hjX, hjJ⟩
        have hjY : j ∉ Y := fun h => hjJ (hXYJ (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hjX, h⟩)))
        have hji : j ≠ i := fun h => hiX (h ▸ hjX)
        have hJeq : J = symmDiff X ({i, j} : Finset (Fin n)) := by
          have hsub : J ⊆ symmDiff X ({i, j} : Finset (Fin n)) := by
            intro a ha
            have haU := hJU ha
            simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
            rcases Finset.mem_insert.mp haU with rfl | haX
            · exact Or.inr ⟨Or.inl rfl, hiX⟩
            · have haj : a ≠ j := fun h => hjJ (h ▸ ha)
              have hai : a ≠ i := fun h => hiX (h ▸ haX)
              exact Or.inl ⟨haX, not_or.mpr ⟨hai, haj⟩⟩
          have hsd_eq : symmDiff X ({i, j} : Finset (Fin n)) = insert i (X.erase j) := by
            ext a
            simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            by_cases hai : a = i
            · subst hai; simp [hiX, hji.symm]
            · by_cases haj : a = j
              · subst haj; simp [hjX, hai]
              · simp [hai, haj]
          have hsd_card : (symmDiff X ({i, j} : Finset (Fin n))).card = X.card := by
            rw [hsd_eq, Finset.card_insert_of_notMem (fun h => hiX (Finset.mem_erase.mp h).2),
              Finset.card_erase_add_one hjX]
          exact Finset.eq_of_subset_of_card_le hsub (by omega)
        refine ⟨j, Finset.mem_symmDiff.mpr (Or.inl ⟨hjX, hjY⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJeq ▸ hJind⟩⟩

/-- **EFLS 2024 Proposition 6.11:** For EVERY finite matroid `M` on `Fin n`, its independent-set
delta-matroid `(Fin n, I(M))` admits an enveloping matroid on `SignedElem n` (constructed via
Edmonds's submodular rank function `f(T) = r_M(pos T ∪ neg T) + r_{M*}(neg T)`). -/
theorem matroidIndepDeltaMatroid_enveloped (M : FinMatroid (Fin n)) :
    ∃ M_env : FinMatroid (SignedElem n),
      IsEnvelopingMatroid (matroidIndepDeltaMatroid M) M_env := by
  let posPart : Finset (SignedElem n) → Finset (Fin n) :=
    fun T => (T.filter (fun s => s.2 = true)).image Prod.fst
  let negPart : Finset (SignedElem n) → Finset (Fin n) :=
    fun T => (T.filter (fun s => s.2 = false)).image Prod.fst
  have hpos_mem : ∀ T i, i ∈ posPart T ↔ (i, true) ∈ T := by
    intro T i
    simp only [posPart, Finset.mem_image, Finset.mem_filter, Prod.exists]
    constructor
    · rintro ⟨j, b, ⟨hjb, rfl⟩, rfl⟩; exact hjb
    · intro h; exact ⟨i, true, ⟨h, rfl⟩, rfl⟩
  have hneg_mem : ∀ T i, i ∈ negPart T ↔ (i, false) ∈ T := by
    intro T i
    simp only [negPart, Finset.mem_image, Finset.mem_filter, Prod.exists]
    constructor
    · rintro ⟨j, b, ⟨hjb, rfl⟩, rfl⟩; exact hjb
    · intro h; exact ⟨i, false, ⟨h, rfl⟩, rfl⟩
  have hcard_T : ∀ T : Finset (SignedElem n), T.card = (posPart T).card + (negPart T).card := by
    intro T
    have hdisj : Disjoint (T.filter (fun s => s.2 = true)) (T.filter (fun s => s.2 = false)) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      simp_all
    have hu : T.filter (fun s => s.2 = true) ∪ T.filter (fun s => s.2 = false) = T := by
      ext ⟨i, b⟩; cases b <;> simp
    have hc1 : (posPart T).card = (T.filter (fun s => s.2 = true)).card :=
      Finset.card_image_of_injOn fun x hx y hy hxy =>
        Prod.ext hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have hc2 : (negPart T).card = (T.filter (fun s => s.2 = false)).card :=
      Finset.card_image_of_injOn fun x hx y hy hxy =>
        Prod.ext hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    rw [hc1, hc2, ← Finset.card_union_of_disjoint hdisj, hu]
  have hpi_eq : ∀ T : Finset (SignedElem n), posPart T ∪ negPart T = pi T := by
    intro T; ext i; simp only [Finset.mem_union, hpos_mem, hneg_mem, pi, Finset.mem_image, Prod.exists]
    constructor
    · rintro (h | h); exact ⟨i, true, h, rfl⟩; exact ⟨i, false, h, rfl⟩
    · rintro ⟨j, b, hjb, rfl⟩; cases b; exact Or.inr hjb; exact Or.inl hjb
  let f : Finset (SignedElem n) → ℕ := fun T => M.rk (pi T) + M.dual.rk (negPart T)
  have hf0 : f ∅ = 0 := by simp [f, pi, negPart, M.rk_empty, M.dual.rk_empty]
  have hf_mono : ∀ ⦃S T : Finset (SignedElem n)⦄, S ⊆ T → f S ≤ f T := by
    intro S T hST
    have h1 : pi S ⊆ pi T := Finset.image_subset_image hST
    have h2 : negPart S ⊆ negPart T := Finset.image_subset_image (Finset.filter_subset_filter _ hST)
    exact Nat.add_le_add (M.rk_mono h1) (M.dual.rk_mono h2)
  have hf_submod : ∀ S T : Finset (SignedElem n), f (S ∪ T) + f (S ∩ T) ≤ f S + f T := by
    intro S T
    have hpiU : pi (S ∪ T) = pi S ∪ pi T := Finset.image_union _ _
    have hpiI : pi (S ∩ T) ⊆ pi S ∩ pi T := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨s, hs, rfl⟩
      rcases Finset.mem_inter.mp hs with ⟨hsS, hsT⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨s, hsS, rfl⟩, Finset.mem_image.mpr ⟨s, hsT, rfl⟩⟩
    have hnegU : negPart (S ∪ T) = negPart S ∪ negPart T := by
      ext i; simp only [Finset.mem_union, hneg_mem]
    have hnegI : negPart (S ∩ T) = negPart S ∩ negPart T := by
      ext i; simp only [Finset.mem_inter, hneg_mem]
    have h1 := (Nat.add_le_add_left (M.rk_mono hpiI) _).trans (M.rk_submod (pi S) (pi T))
    have h2 := M.dual.rk_submod (negPart S) (negPart T)
    dsimp only [f]
    rw [hpiU, hnegU, hnegI]
    omega
  let M_env : FinMatroid (SignedElem n) := FinMatroid.ofSubmodular f hf0 hf_mono hf_submod
  -- Show `M_env.rk univ ≤ n` (from `T = univ`) and every `fullTransversal X` (`X ∈ I(M)`) is independent of size `n`!
  have hrk_le : M_env.rk Finset.univ ≤ n := by
    have hne : ((Finset.univ : Finset (SignedElem n)).powerset.image
        (fun T => f T + (Finset.univ \ T).card)).Nonempty :=
      Finset.Nonempty.image ⟨∅, Finset.empty_mem_powerset _⟩ _
    have hle := Finset.min'_le
      ((Finset.univ : Finset (SignedElem n)).powerset.image (fun T => f T + (Finset.univ \ T).card))
      (f Finset.univ + (Finset.univ \ Finset.univ).card)
      (Finset.mem_image.mpr ⟨Finset.univ, Finset.mem_powerset.mpr (Finset.Subset.refl _), rfl⟩)
    have hpi_u : pi (Finset.univ : Finset (SignedElem n)) = Finset.univ := by
      ext i; simp [pi]
    have hneg_u : negPart (Finset.univ : Finset (SignedElem n)) = Finset.univ := by
      ext i; simp [hneg_mem]
    have hdual_u := M.dual_rk_add Finset.univ
    simp only [Finset.sdiff_self, add_zero, Finset.card_univ, Fintype.card_fin,
      M.rk_empty] at hdual_u
    have hf_univ : f Finset.univ + ((Finset.univ : Finset (SignedElem n)) \ Finset.univ).card = n := by
      simp only [Finset.sdiff_self, Finset.card_empty, add_zero, f, hpi_u, hneg_u]
      omega
    exact hle.trans hf_univ.le
  have hFT_indep : ∀ X : Finset (Fin n), M.Indep X → M_env.Indep (fullTransversal X) := by
    intro X hXind
    rw [FinMatroid.ofSubmodular_indep_iff]
    intro T hTX
    rw [hcard_T T]
    have hpos_sub : posPart T ⊆ X := by
      intro i hi
      have hmem := mem_fullTransversal.mp (hTX ((hpos_mem T i).mp hi))
      simpa using hmem
    have hneg_sub : negPart T ⊆ Finset.univ \ X := by
      intro i hi
      have hmem := mem_fullTransversal.mp (hTX ((hneg_mem T i).mp hi))
      have hni : i ∉ X := by simpa using hmem
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩
    have hpos_ind : M.Indep (posPart T) := M.indep_subset hXind hpos_sub
    have hsub := M.rk_submod (posPart T ∪ negPart T) (Finset.univ \ negPart T)
    have hu : (posPart T ∪ negPart T) ∪ (Finset.univ \ negPart T) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    have hi : (posPart T ∪ negPart T) ∩ (Finset.univ \ negPart T) = posPart T := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hp | hn, hnn⟩; exact hp; exact absurd hn hnn
      · intro hp; exact ⟨Or.inl hp, fun hn => (Finset.mem_sdiff.mp (hneg_sub hn)).2 (hpos_sub hp)⟩
    rw [hu, hi, hpi_eq] at hsub
    have hd := M.dual_rk_add (negPart T)
    unfold FinMatroid.Indep at hpos_ind
    dsimp only [f]
    omega
  have hrk_eq : M_env.rk Finset.univ = n := by
    apply le_antisymm hrk_le
    have h0 := hFT_indep ∅ M.indep_empty
    have hmono := M_env.rk_mono (Finset.subset_univ (fullTransversal (∅ : Finset (Fin n))))
    unfold FinMatroid.Indep at h0
    rw [h0, card_fullTransversal] at hmono
    exact hmono
  -- Verify `IsEnvelopingMatroid (matroidIndepDeltaMatroid M) M_env`!
  refine ⟨M_env, Set.Subset.antisymm ?_ ?_⟩
  · -- `envLin '' basePolytope M_env ⊆ deltaPolytope (matroidIndepDeltaMatroid M)`:
    -- Every basis `B` of `M_env` has `envLin (1_B) = (1/2)(deltaVertex (posPart B) + deltaVertex (univ \ negPart B))`
    -- with BOTH `posPart B` and `univ \ negPart B` independent in `M`!
    rintro x ⟨y, hy, rfl⟩
    have hsub : basePolytope M_env ⊆ envLin n ⁻¹' deltaPolytope (matroidIndepDeltaMatroid M) := by
      refine convexHull_min ?_ ((convex_convexHull ℝ _).linear_preimage (envLin n))
      rintro w ⟨B, hB, rfl⟩
      have hBall : ∀ T ⊆ B, T.card ≤ f T := (FinMatroid.ofSubmodular_indep_iff _ _ _ _ B).mp hB.1
      -- `X₁ := posPart B` is independent in `M` (apply `hBall` to `T = B.filter (·.2 = true)`).
      have hX1_ind : M.Indep (posPart B) := by
        let T1 := B.filter (fun s => s.2 = true)
        have h1 := hBall T1 (Finset.filter_subset _ B)
        have hneg1 : negPart T1 = ∅ := by
          ext i; simp [hneg_mem, T1]
        have hpi1 : pi T1 = posPart B := rfl
        have hc1 : T1.card = (posPart B).card :=
          (Finset.card_image_of_injOn fun x hx y hy hxy =>
            Prod.ext hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)).symm
        dsimp only [f] at h1
        rw [hpi1, hneg1, M.dual.rk_empty, add_zero, hc1] at h1
        exact le_antisymm (M.rk_le_card _) h1
      -- `X₂ := Finset.univ \ negPart B` is independent in `M` (apply `hBall` to `T = B`).
      have hX2_ind : M.Indep (Finset.univ \ negPart B) := by
        have h2 := hBall B (Finset.Subset.refl B)
        have hd := M.dual_rk_add (negPart B)
        have hBc : B.card = n := by rw [hB.2, hrk_eq]
        have hmono : M.rk (pi B) ≤ M.rk Finset.univ := M.rk_mono (Finset.subset_univ _)
        have hsd : (Finset.univ \ negPart B).card + (negPart B).card = n := by
          have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (negPart B))
          simpa using hc
        dsimp only [f] at h2
        have hle := M.rk_le_card (Finset.univ \ negPart B)
        unfold FinMatroid.Indep
        omega
      -- Midpoint identity: `envLin (1_B) = (1/2) • deltaVertex (posPart B) + (1/2) • deltaVertex (univ \ negPart B)`!
      have hmid : envLin n (setIndicator B) =
          (1 / 2 : ℝ) • deltaVertex (posPart B) +
          (1 / 2 : ℝ) • deltaVertex (Finset.univ \ negPart B) := by
        ext i
        simp only [envLin, LinearMap.coe_mk, AddHom.coe_mk, setIndicator, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, deltaVertex, Finset.mem_sdiff, Finset.mem_univ, true_and,
          hpos_mem, hneg_mem]
        by_cases h1 : (i, true) ∈ B <;> by_cases h2 : (i, false) ∈ B <;> simp [h1, h2] <;> norm_num
      change envLin n (setIndicator B) ∈ deltaPolytope (matroidIndepDeltaMatroid M)
      rw [hmid]
      have h1 : deltaVertex (posPart B) ∈ deltaPolytope (matroidIndepDeltaMatroid M) :=
        subset_convexHull ℝ _ ⟨posPart B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX1_ind⟩, rfl⟩
      have h2 : deltaVertex (Finset.univ \ negPart B) ∈ deltaPolytope (matroidIndepDeltaMatroid M) :=
        subset_convexHull ℝ _ ⟨Finset.univ \ negPart B,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX2_ind⟩, rfl⟩
      exact (convex_convexHull ℝ _) h1 h2 (by norm_num) (by norm_num) (by norm_num)
    exact hsub hy
  · -- `deltaPolytope (matroidIndepDeltaMatroid M) ⊆ envLin '' basePolytope M_env`:
    refine convexHull_min ?_ ((convex_convexHull ℝ _).linear_image (envLin n))
    rintro x ⟨X, hX, rfl⟩
    have hXind : M.Indep X := (Finset.mem_filter.mp hX).2
    have hB : M_env.IsBasis (fullTransversal X) :=
      ⟨hFT_indep X hXind, by rw [card_fullTransversal, hrk_eq]⟩
    exact ⟨setIndicator (fullTransversal X), subset_convexHull ℝ _ ⟨fullTransversal X, hB, rfl⟩,
      envLin_fullTransversal X⟩

end MatroidIndepEnvelope

/-! ## General Even-Plus-Any-Odd Enveloping Theorem and Morales's 63-Basis Envelope -/

section Morales

/-- General enveloping construction (Section 5.1): if `D` is any delta-matroid on `Fin n` (`n ≥ 1`)
whose feasible sets include ALL even subsets of `Fin n`, then the `n`-subsets of `SignedElem n`
excluding the forbidden odd transversals form the bases of an enveloping matroid of `D`. -/
def evenPlusOddBases {n : ℕ} (D : DeltaMatroid n) : Finset (Finset (SignedElem n)) :=
  (Finset.univ.filter (fun B : Finset (SignedElem n) => B.card = n)).filter
    (fun B => ¬ ∃ X : Finset (Fin n), X ∉ D.feasible ∧ B = fullTransversal X)

lemma evenPlusOdd_basis_exchange {n : ℕ} (D : DeltaMatroid n)
    (heven : ∀ X : Finset (Fin n), Even X.card → X ∈ D.feasible) :
    ∀ B₁ ∈ evenPlusOddBases D, ∀ B₂ ∈ evenPlusOddBases D, ∀ x ∈ B₁ \ B₂,
      ∃ y ∈ B₂ \ B₁, insert y (B₁.erase x) ∈ evenPlusOddBases D := by
  intro B₁ hB₁ B₂ hB₂ x hx
  have hx1 : x ∈ B₁ := (Finset.mem_sdiff.mp hx).1
  have hx2 : x ∉ B₂ := (Finset.mem_sdiff.mp hx).2
  have hc1 : B₁.card = n := (Finset.mem_filter.mp (Finset.mem_filter.mp hB₁).1).2
  have hc2 : B₂.card = n := (Finset.mem_filter.mp (Finset.mem_filter.mp hB₂).1).2
  have hsd_eq : (B₁ \ B₂).card = (B₂ \ B₁).card := by
    have h1 := Finset.card_sdiff_add_card_inter B₁ B₂
    have h2 := Finset.card_sdiff_add_card_inter B₂ B₁
    rw [Finset.inter_comm] at h2
    omega
  have hpos : 1 ≤ (B₂ \ B₁).card := by
    have : 1 ≤ (B₁ \ B₂).card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  by_cases h1 : (B₂ \ B₁).card = 1
  · -- Only one replacement `y ∈ B₂ \ B₁` exists, and swapping `x` for `y` gives `B₂`!
    rcases Finset.card_eq_one.mp h1 with ⟨y, hy_eq⟩
    have hy : y ∈ B₂ \ B₁ := hy_eq ▸ Finset.mem_singleton_self y
    have hy2 : y ∈ B₂ := (Finset.mem_sdiff.mp hy).1
    have hy1 : y ∉ B₁ := (Finset.mem_sdiff.mp hy).2
    have hB1_diff : B₁ \ B₂ = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun z hz => by
      by_contra hzx
      have hge : 2 ≤ (B₁ \ B₂).card := Finset.one_lt_card.mpr ⟨x, hx, z, hz, Ne.symm hzx⟩
      omega⟩
    have hswap : insert y (B₁.erase x) = B₂ := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hzx, hz1⟩)
        · exact hy2
        · by_contra hz2
          have hmem : z ∈ B₁ \ B₂ := Finset.mem_sdiff.mpr ⟨hz1, hz2⟩
          rw [hB1_diff, Finset.mem_singleton] at hmem
          exact hzx hmem
      · intro hz2
        by_cases hzy : z = y
        · exact Or.inl hzy
        · right
          refine ⟨fun h => hx2 (h ▸ hz2), ?_⟩
          by_contra hz1
          have hmem : z ∈ B₂ \ B₁ := Finset.mem_sdiff.mpr ⟨hz2, hz1⟩
          rw [hy_eq, Finset.mem_singleton] at hmem
          exact hzy hmem
    exact ⟨y, hy, hswap.symm ▸ hB₂⟩
  · -- At least two choices `y₁ ≠ y₂ ∈ B₂ \ B₁`: they cannot BOTH produce forbidden odd transversals!
    have hgt : 1 < (B₂ \ B₁).card := by omega
    rcases Finset.one_lt_card.mp hgt with ⟨y₁, hy₁, y₂, hy₂, hne⟩
    have hcard_swap : ∀ y ∈ B₂ \ B₁, (insert y (B₁.erase x)).card = n := by
      intro y hy
      have hy1 : y ∉ B₁ := (Finset.mem_sdiff.mp hy).2
      rw [Finset.card_insert_of_notMem (fun h => hy1 (Finset.mem_erase.mp h).2),
        Finset.card_erase_add_one hx1, hc1]
    by_cases hok1 : insert y₁ (B₁.erase x) ∈ evenPlusOddBases D
    · exact ⟨y₁, hy₁, hok1⟩
    · refine ⟨y₂, hy₂, ?_⟩
      by_contra hok2
      -- Both `insert y₁ (B₁.erase x)` and `insert y₂ (B₁.erase x)` are forbidden transversals `fullTransversal X₁`, `fullTransversal X₂`!
      have hforb : ∀ y ∈ B₂ \ B₁, insert y (B₁.erase x) ∉ evenPlusOddBases D →
          ∃ X : Finset (Fin n), X ∉ D.feasible ∧ insert y (B₁.erase x) = fullTransversal X := by
        intro y hy hnot
        simp only [evenPlusOddBases, Finset.mem_filter, Finset.mem_univ, true_and, hcard_swap y hy,
          not_not] at hnot
        exact hnot
      rcases hforb y₁ hy₁ hok1 with ⟨X₁, hX₁not, hEq1⟩
      rcases hforb y₂ hy₂ hok2 with ⟨X₂, hX₂not, hEq2⟩
      -- Both `X₁` and `X₂` have ODD cardinality (since all even sets are in `D.feasible`).
      have hodd1 : Odd X₁.card := Nat.not_even_iff_odd.mp fun h => hX₁not (heven X₁ h)
      have hodd2 : Odd X₂.card := Nat.not_even_iff_odd.mp fun h => hX₂not (heven X₂ h)
      -- Since `y₁ ≠ y₂` and `y₁, y₂ ∉ B₁.erase x`, `fullTransversal X₁` and `fullTransversal X₂`
      -- share `B₁.erase x` (size `n - 1`) and differ on `y₁` vs `y₂`, so `X₁ ≠ X₂` and `|X₁ △ X₂| = 1`!
      have hB1e_sub : B₁.erase x ⊆ fullTransversal X₁ ∩ fullTransversal X₂ := by
        intro u hu
        exact Finset.mem_inter.mpr ⟨hEq1 ▸ Finset.mem_insert_of_mem hu,
          hEq2 ▸ Finset.mem_insert_of_mem hu⟩
      have hX12_ne : X₁ ≠ X₂ := by
        intro hEq
        subst hEq
        have h12 : insert y₁ (B₁.erase x) = insert y₂ (B₁.erase x) := hEq1.trans hEq2.symm
        have hy1_in : y₁ ∈ insert y₂ (B₁.erase x) := h12 ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hy1_in with h | h
        · exact hne h
        · exact (Finset.mem_sdiff.mp hy₁).2 (Finset.mem_erase.mp h).2
      -- Count `(symmDiff X₁ X₂).card`: for `i ∈ Fin n`, `(i, decide (i ∈ X₁)) ∈ fullTransversal X₁ ∩ fullTransversal X₂ ↔ i ∉ symmDiff X₁ X₂`!
      have hinter_card : (fullTransversal X₁ ∩ fullTransversal X₂).card + (symmDiff X₁ X₂).card = n := by
        have h1 : (fullTransversal X₁ ∩ fullTransversal X₂).card =
            (Finset.univ.filter (fun i : Fin n => i ∉ symmDiff X₁ X₂)).card := by
          refine Finset.card_bij (fun s _ => s.1) ?_ ?_ ?_
          · intro s hs
            rcases Finset.mem_inter.mp hs with ⟨h1, h2⟩
            rw [mem_fullTransversal] at h1 h2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [Finset.mem_symmDiff]
            by_cases hi1 : s.1 ∈ X₁ <;> by_cases hi2 : s.1 ∈ X₂ <;> simp_all
          · intro s₁ hs₁ s₂ hs₂ hfst
            exact (isAdmissible_iff_inj _).mp (isAdmissible_fullTransversal X₁)
              s₁ (Finset.mem_inter.mp hs₁).1 s₂ (Finset.mem_inter.mp hs₂).1 hfst
          · intro i hi
            have hnsd : i ∉ symmDiff X₁ X₂ := (Finset.mem_filter.mp hi).2
            refine ⟨(i, decide (i ∈ X₁)), Finset.mem_inter.mpr ⟨mem_fullTransversal.mpr rfl, ?_⟩, rfl⟩
            rw [mem_fullTransversal]
            simp only [Finset.mem_symmDiff] at hnsd
            by_cases hi1 : i ∈ X₁ <;> by_cases hi2 : i ∈ X₂ <;> simp_all
        rw [h1]
        have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun i => i ∈ symmDiff X₁ X₂)
        have hfil : Finset.univ.filter (fun i : Fin n => i ∈ symmDiff X₁ X₂) = symmDiff X₁ X₂ := by
          ext i; simp
        rw [hfil, Finset.card_univ, Fintype.card_fin] at hc
        omega
      have hsd_le : (symmDiff X₁ X₂).card ≤ 1 := by
        have hle := Finset.card_le_card hB1e_sub
        rw [Finset.card_erase_of_mem hx1, hc1] at hle
        omega
      have hsd_pos : 1 ≤ (symmDiff X₁ X₂).card := by
        refine Finset.card_pos.mpr ?_
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact hX12_ne (symmDiff_eq_bot.mp hempty)
      -- Yet `|X₁ △ X₂| = |X₁| + |X₂| - 2 |X₁ ∩ X₂|` is EVEN since both `|X₁|, |X₂|` are odd!
      have hsd_even : Even (symmDiff X₁ X₂).card := by
        have h1 : (symmDiff X₁ X₂).card + 2 * (X₁ ∩ X₂).card = X₁.card + X₂.card := by
          have hu := Finset.card_union_add_card_inter X₁ X₂
          have hdisj : Disjoint (symmDiff X₁ X₂) (X₁ ∩ X₂) := by
            rw [Finset.disjoint_left]; intro a ha1 ha2
            simp only [Finset.mem_symmDiff, Finset.mem_inter] at ha1 ha2; tauto
          have hunion : symmDiff X₁ X₂ ∪ (X₁ ∩ X₂) = X₁ ∪ X₂ := by
            ext a
            simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
            by_cases h1 : a ∈ X₁ <;> by_cases h2 : a ∈ X₂ <;> simp [h1, h2]
          have hc := Finset.card_union_of_disjoint hdisj
          rw [hunion] at hc
          omega
        rcases hodd1 with ⟨a, ha⟩
        rcases hodd2 with ⟨b, hb⟩
        exact ⟨a + b + 1 - (X₁ ∩ X₂).card, by omega⟩
      rcases hsd_even with ⟨k, hk⟩
      omega

/-- The explicit enveloping matroid for any delta-matroid on `Fin n` containing all even subsets. -/
def evenPlusOddEnvMatroid {n : ℕ} (D : DeltaMatroid n)
    (heven : ∀ X : Finset (Fin n), Even X.card → X ∈ D.feasible) :
    FinMatroid (SignedElem n) :=
  FinMatroid.ofBases (evenPlusOddBases D)
    (⟨fullTransversal ∅, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, card_fullTransversal ∅⟩, by
        rintro ⟨X, hXnot, hEq⟩
        have hX0 : X = ∅ := by
          ext i
          have hmem : (i, decide (i ∈ X)) ∈ fullTransversal (∅ : Finset (Fin n)) :=
            hEq ▸ mem_fullTransversal.mpr rfl
          rw [mem_fullTransversal] at hmem
          simp at hmem ⊢
          exact hmem
        exact hXnot (hX0 ▸ heven ∅ (by simp))⟩⟩)
    (evenPlusOdd_basis_exchange D heven)

/-- **General Theorem (Section 5.1):** Every delta-matroid on `Fin n` containing all even subsets
is enveloped by `evenPlusOddEnvMatroid D heven`. -/
theorem evenPlusOdd_enveloped {n : ℕ} (D : DeltaMatroid n)
    (heven : ∀ X : Finset (Fin n), Even X.card → X ∈ D.feasible) :
    IsEnvelopingMatroid D (evenPlusOddEnvMatroid D heven) := by
  let M := evenPlusOddEnvMatroid D heven
  have hB_iff : ∀ B, M.IsBasis B ↔ B ∈ evenPlusOddBases D :=
    FinMatroid.ofBases_isBasis_iff _ _ _
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨y, hy, rfl⟩
    have hsub : basePolytope M ⊆ envLin n ⁻¹' deltaPolytope D := by
      refine convexHull_min ?_ ((convex_convexHull ℝ _).linear_preimage (envLin n))
      rintro w ⟨B, hB, rfl⟩
      have hBmem : B ∈ evenPlusOddBases D := (hB_iff B).mp hB
      have hBcard : B.card = n := (Finset.mem_filter.mp (Finset.mem_filter.mp hBmem).1).2
      have hBnotf : ¬ ∃ X : Finset (Fin n), X ∉ D.feasible ∧ B = fullTransversal X :=
        (Finset.mem_filter.mp hBmem).2
      change envLin n (setIndicator B) ∈ deltaPolytope D
      -- Partition `Fin n` into `P` (`+1`), `N` (`-1`), `Dset` (doubled, `0`), `Z0` (empty, `0`).
      let P : Finset (Fin n) := Finset.univ.filter (fun i => (i, true) ∈ B ∧ (i, false) ∉ B)
      let N : Finset (Fin n) := Finset.univ.filter (fun i => (i, true) ∉ B ∧ (i, false) ∈ B)
      let Dset : Finset (Fin n) := Finset.univ.filter (fun i => (i, true) ∈ B ∧ (i, false) ∈ B)
      let Z0 : Finset (Fin n) := Finset.univ.filter (fun i => (i, true) ∉ B ∧ (i, false) ∉ B)
      let Z : Finset (Fin n) := Dset ∪ Z0
      by_cases hZempty : Z = ∅
      · -- `B` is a full transversal `fullTransversal P`, hence `P ∈ D.feasible`!
        have hBeq : B = fullTransversal P := by
          ext ⟨i, b⟩
          have hiZ : i ∉ Z := by rw [hZempty]; exact Finset.notMem_empty i
          simp only [Z, Dset, Z0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            not_or] at hiZ
          rw [mem_fullTransversal]
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases ht : (i, true) ∈ B <;> by_cases hf : (i, false) ∈ B <;> cases b <;> simp_all
        have hPin : P ∈ D.feasible := by
          by_contra hPnot; exact hBnotf ⟨P, hPnot, hBeq⟩
        rw [hBeq, envLin_fullTransversal]
        exact subset_convexHull ℝ _ ⟨P, hPin, rfl⟩
      · -- Non-transversal basis: `|Dset| = |Z0|`, so `|Z| = 2 * |Dset|` is EVEN and `≥ 2`!
        -- Express `envLin (1_B)` as the midpoint of two even-cardinality vertices!
        have hDZ_card : Dset.card = Z0.card := by
          -- Count `B.card = |P| + |N| + 2 * |Dset|` and `n = |P| + |N| + |Dset| + |Z0|`.
          have hsum_B : B.card = ∑ i : Fin n,
              ((if (i, true) ∈ B then 1 else 0) + (if (i, false) ∈ B then 1 else 0)) := by
            have h1 : B.card = ∑ s : SignedElem n, if s ∈ B then 1 else 0 := by simp
            rw [h1, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Fintype.sum_bool]
          have hsum_n : n = ∑ _i : Fin n, (1 : ℕ) := by simp
          have hdiff : ∑ i : Fin n, (if (i, true) ∈ B ∧ (i, false) ∈ B then (1 : ℕ) else 0) =
              ∑ i : Fin n, (if (i, true) ∉ B ∧ (i, false) ∉ B then (1 : ℕ) else 0) := by
            have hpt : ∀ i : Fin n,
                ((if (i, true) ∈ B then (1 : ℕ) else 0) + (if (i, false) ∈ B then 1 else 0)) +
                (if (i, true) ∉ B ∧ (i, false) ∉ B then 1 else 0) =
                1 + (if (i, true) ∈ B ∧ (i, false) ∈ B then 1 else 0) := by
              intro i; by_cases h1 : (i, true) ∈ B <;> by_cases h2 : (i, false) ∈ B <;> simp [h1, h2]
            have htot : (∑ i : Fin n, ((if (i, true) ∈ B then (1 : ℕ) else 0) + (if (i, false) ∈ B then 1 else 0))) +
                (∑ i : Fin n, (if (i, true) ∉ B ∧ (i, false) ∉ B then 1 else 0)) =
                (∑ _i : Fin n, (1 : ℕ)) + (∑ i : Fin n, (if (i, true) ∈ B ∧ (i, false) ∈ B then 1 else 0)) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => hpt i
            rw [← hsum_B, ← hsum_n, hBcard] at htot
            omega
          have hD : Dset.card = ∑ i : Fin n, if (i, true) ∈ B ∧ (i, false) ∈ B then 1 else 0 := by
            simp [Dset]
          have hZ : Z0.card = ∑ i : Fin n, if (i, true) ∉ B ∧ (i, false) ∉ B then 1 else 0 := by
            simp [Z0]
          omega
        have hdisj_DZ : Disjoint Dset Z0 := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have := (Finset.mem_filter.mp h1).2.1
          have := (Finset.mem_filter.mp h2).2.1
          exact this ‹_›
        have hZeven : Even Z.card := by
          rw [Finset.card_union_of_disjoint hdisj_DZ, hDZ_card]
          exact ⟨Z0.card, by omega⟩
        have hZne : Z.Nonempty := Finset.ne_empty_iff_nonempty.mp hZempty
        rcases hZne with ⟨z₀, hz₀⟩
        have hdisj_PZ : Disjoint P Z := by
          rw [Finset.disjoint_left]; intro i hP hZ
          have hp := (Finset.mem_filter.mp hP).2
          rcases Finset.mem_union.mp hZ with hD | hZ0
          · exact hp.2 (Finset.mem_filter.mp hD).2.2
          · exact (Finset.mem_filter.mp hZ0).2.1 hp.1
        -- Choose `U ⊆ Z` (`∅` if `|P|` is even, `{z₀}` if `|P|` is odd) so `|P ∪ U|` is even!
        let U : Finset (Fin n) := if Even P.card then ∅ else {z₀}
        have hUZ : U ⊆ Z := by
          dsimp only [U]; split_ifs
          · exact Finset.empty_subset Z
          · exact Finset.singleton_subset_iff.mpr hz₀
        let X₁ : Finset (Fin n) := P ∪ U
        let X₂ : Finset (Fin n) := P ∪ (Z \ U)
        have hX1_even : Even X₁.card := by
          have hd1 : Disjoint P U := Finset.disjoint_of_subset_right hUZ hdisj_PZ
          rw [Finset.card_union_of_disjoint hd1]
          dsimp only [U]
          by_cases hPe : Even P.card
          · rw [ite_eq_left_iff.mpr (fun h => absurd hPe h)]; simpa using hPe
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hPe), Finset.card_singleton]
            rcases Nat.not_even_iff_odd.mp hPe with ⟨k, hk⟩
            exact ⟨k + 1, by omega⟩
        have hX2_even : Even X₂.card := by
          have hd2 : Disjoint P (Z \ U) := Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj_PZ
          rw [Finset.card_union_of_disjoint hd2]
          have hcardZU : (Z \ U).card + U.card = Z.card := Finset.card_sdiff_add_card_eq_card hUZ
          have hd1 : Disjoint P U := Finset.disjoint_of_subset_right hUZ hdisj_PZ
          have hX1c : X₁.card = P.card + U.card := Finset.card_union_of_disjoint hd1
          rcases hZeven with ⟨a, ha⟩
          rcases hX1_even with ⟨b, hb⟩
          exact ⟨P.card + a - b, by omega⟩
        have hmid : envLin n (setIndicator B) =
            (1 / 2 : ℝ) • deltaVertex X₁ + (1 / 2 : ℝ) • deltaVertex X₂ := by
          ext i
          simp only [envLin, LinearMap.coe_mk, AddHom.coe_mk, setIndicator, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, deltaVertex, X₁, X₂, Finset.mem_union, Finset.mem_sdiff]
          by_cases h1 : (i, true) ∈ B <;> by_cases h2 : (i, false) ∈ B
          · -- `i ∈ Dset ⊆ Z` and `i ∉ P`
            have hiZ : i ∈ Z := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩)
            have hiP : i ∉ P := fun h => (Finset.mem_filter.mp h).2.2 h2
            by_cases hiU : i ∈ U <;> simp [h1, h2, hiZ, hiP, hiU]
          · -- `i ∈ P`
            have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩
            simp [h1, h2, hiP]; norm_num
          · -- `i ∈ N`, so `i ∉ P`, `i ∉ Z`
            have hiP : i ∉ P := fun h => h1 (Finset.mem_filter.mp h).2.1
            have hiZ : i ∉ Z := by
              simp only [Z, Dset, Z0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              tauto
            have hiU : i ∉ U := fun h => hiZ (hUZ h)
            simp [h1, h2, hiP, hiZ, hiU]; norm_num
          · -- `i ∈ Z0 ⊆ Z` and `i ∉ P`
            have hiZ : i ∈ Z := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩)
            have hiP : i ∉ P := fun h => h1 (Finset.mem_filter.mp h).2.1
            by_cases hiU : i ∈ U <;> simp [h1, h2, hiZ, hiP, hiU]
        rw [hmid]
        have hx1 : deltaVertex X₁ ∈ deltaPolytope D :=
          subset_convexHull ℝ _ ⟨X₁, heven X₁ hX1_even, rfl⟩
        have hx2 : deltaVertex X₂ ∈ deltaPolytope D :=
          subset_convexHull ℝ _ ⟨X₂, heven X₂ hX2_even, rfl⟩
        exact (convex_convexHull ℝ _) hx1 hx2 (by norm_num) (by norm_num) (by norm_num)
    exact hsub hy
  · refine convexHull_min ?_ ((convex_convexHull ℝ _).linear_image (envLin n))
    rintro x ⟨X, hX, rfl⟩
    have hmem : fullTransversal X ∈ evenPlusOddBases D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, card_fullTransversal X⟩, ?_⟩
      rintro ⟨Y, hYnot, hEq⟩
      have hXY : X = Y := by
        ext i
        have h1 : (i, decide (i ∈ X)) ∈ fullTransversal Y := hEq ▸ mem_fullTransversal.mpr rfl
        rw [mem_fullTransversal] at h1
        simpa using h1
      exact hYnot (hXY ▸ hX)
    exact ⟨setIndicator (fullTransversal X),
      subset_convexHull ℝ _ ⟨fullTransversal X, (hB_iff _).mpr hmem, rfl⟩,
      envLin_fullTransversal X⟩

/-- **Morales's 4-element delta-matroid (Section 5.1):** all 8 even subsets of `Fin 4` together
with `{3}` (representing `{4}` in 1-indexed notation). -/
def moralesFeasible : Finset (Finset (Fin 4)) :=
  Finset.univ.filter (fun X : Finset (Fin 4) => Even X.card ∨ X = {3})

def morales : DeltaMatroid 4 where
  feasible := moralesFeasible
  nonempty := ⟨∅, by decide⟩
  symm_exchange := by decide

lemma morales_indepCount :
    morales.indepCount 0 = 1 ∧
    morales.indepCount 1 = 8 ∧
    morales.indepCount 2 = 24 ∧
    morales.indepCount 3 = 32 ∧
    morales.indepCount 4 = 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [DeltaMatroid.indepCount_eq_sum_traceCount]; decide)

/-- Morales's explicit 63-basis enveloping matroid on `SignedElem 4`. -/
def moralesEnvMatroid : FinMatroid (SignedElem 4) :=
  evenPlusOddEnvMatroid morales (fun X hX => Finset.mem_filter.mpr ⟨Finset.mem_univ X, Or.inl hX⟩)

theorem morales_env_card : (evenPlusOddBases morales).card = 63 := by
  -- 70 four-subsets minus 7 forbidden odd transversals = 63.
  have hcard : (evenPlusOddBases morales).card =
      ((Finset.univ.filter (fun B : Finset (SignedElem 4) => B.card = 4)).card) -
      ((Finset.univ.filter (fun X : Finset (Fin 4) => X ∉ morales.feasible)).image fullTransversal).card := by
    have hsub : (Finset.univ.filter (fun X : Finset (Fin 4) => X ∉ morales.feasible)).image fullTransversal ⊆
        Finset.univ.filter (fun B : Finset (SignedElem 4) => B.card = 4) := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨X, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, card_fullTransversal X⟩
    have hEq : evenPlusOddBases morales =
        (Finset.univ.filter (fun B : Finset (SignedElem 4) => B.card = 4)) \
        ((Finset.univ.filter (fun X : Finset (Fin 4) => X ∉ morales.feasible)).image fullTransversal) := by
      ext B
      simp only [evenPlusOddBases, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hc, hnot⟩
        refine ⟨hc, fun ⟨X, hXn, hEq⟩ => hnot ⟨X, hXn, hEq.symm⟩⟩
      · rintro ⟨hc, hnot⟩
        refine ⟨hc, fun ⟨X, hXn, hEq⟩ => hnot ⟨X, hXn, hEq.symm⟩⟩
    rw [hEq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  rw [hcard]
  have h70 : (Finset.univ.filter (fun B : Finset (SignedElem 4) => B.card = 4)).card = 70 := by
    have hpow : Finset.univ.filter (fun B : Finset (SignedElem 4) => B.card = 4) =
        Finset.powersetCard 4 (Finset.univ : Finset (SignedElem 4)) := by
      ext B; simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ]
    decide
  have h7 : ((Finset.univ.filter (fun X : Finset (Fin 4) => X ∉ morales.feasible)).image fullTransversal).card = 7 := by
    rw [Finset.card_image_of_injective]
    · decide
    · intro X Y hXY
      ext i
      have h1 : (i, decide (i ∈ X)) ∈ fullTransversal Y := hXY ▸ mem_fullTransversal.mpr rfl
      rw [mem_fullTransversal] at h1
      simpa using h1
  omega

/-- **Section 5.1 Theorem:** Morales's 4-element delta-matroid admits an explicit 63-basis
enveloping matroid. -/
theorem morales_is_enveloped :
    (evenPlusOddBases morales).card = 63 ∧
    IsEnvelopingMatroid morales moralesEnvMatroid :=
  ⟨morales_env_card, evenPlusOdd_enveloped morales _⟩

end Morales

/-! ## Duchamp's 4-Element Non-Sheltered Delta-Matroid (Section 5.2) -/

section Duchamp

/-- **Duchamp's 4-element delta-matroid (Section 5.2):**
`{∅, {3}, {1,2}, {0,2}, {0,1}, {1,2,3}, {0,2,3}, {0,1,3}, {0,1,2,3}}` (0-indexed for `{1,2,3,4}`). -/
def duchampFeasible : Finset (Finset (Fin 4)) :=
  {∅, {3}, {1, 2}, {0, 2}, {0, 1}, {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2, 3}}

def duchamp : DeltaMatroid 4 where
  feasible := duchampFeasible
  nonempty := ⟨∅, by decide⟩
  symm_exchange := by decide

lemma duchamp_indepCount :
    duchamp.indepCount 0 = 1 ∧
    duchamp.indepCount 1 = 8 ∧
    duchamp.indepCount 2 = 24 ∧
    duchamp.indepCount 3 = 29 ∧
    duchamp.indepCount 4 = 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [DeltaMatroid.indepCount_eq_sum_traceCount]; decide)

private def duchampB : Finset (SignedElem 4) := {(0, false), (1, false), (2, false)}
private def duchampP : Finset (SignedElem 4) := {(0, true), (1, true), (2, true)}

private lemma duchampB_adm : IsAdmissible duchampB := by decide
private lemma duchampP_adm : IsAdmissible duchampP := by decide
private lemma duchampB3_adm : IsAdmissible (insert (3, false) duchampB) := by decide
private lemma duchampP3_adm : IsAdmissible (insert (3, false) duchampP) := by decide

private lemma duchampB_indep : duchamp.IsIndep duchampB := by
  rw [duchamp.isIndep_iff_exists_feasible]
  refine ⟨∅, by change (∅ : Finset (Fin 4)) ∈ duchampFeasible; simp [duchampFeasible], ?_⟩
  intro x hx; rw [mem_fullTransversal]
  simp only [duchampB, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> rfl

private lemma duchampP_indep : duchamp.IsIndep duchampP := by
  rw [duchamp.isIndep_iff_exists_feasible]
  refine ⟨{0, 1, 2, 3}, by change ({0, 1, 2, 3} : Finset (Fin 4)) ∈ duchampFeasible; simp [duchampFeasible], ?_⟩
  intro x hx; rw [mem_fullTransversal]
  simp only [duchampP, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> decide

private lemma duchampB3_indep : duchamp.IsIndep (insert (3, false) duchampB) := by
  rw [duchamp.isIndep_iff_exists_feasible]
  refine ⟨∅, by change (∅ : Finset (Fin 4)) ∈ duchampFeasible; simp [duchampFeasible], ?_⟩
  intro x hx; rw [mem_fullTransversal]
  simp only [duchampB, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

private lemma duchampP3_not_indep : ¬ duchamp.IsIndep (insert (3, false) duchampP) := by
  intro h
  rcases (duchamp.isIndep_iff_exists_feasible _).mp h with ⟨X, hX, hsub⟩
  have h0 : (0 : Fin 4) ∈ X := by
    have hm := mem_fullTransversal.mp (hsub (by decide : (0, true) ∈ insert (3, false) duchampP))
    simpa using hm
  have h1 : (1 : Fin 4) ∈ X := by
    have hm := mem_fullTransversal.mp (hsub (by decide : (1, true) ∈ insert (3, false) duchampP))
    simpa using hm
  have h2 : (2 : Fin 4) ∈ X := by
    have hm := mem_fullTransversal.mp (hsub (by decide : (2, true) ∈ insert (3, false) duchampP))
    simpa using hm
  have h3 : (3 : Fin 4) ∉ X := by
    have hm := mem_fullTransversal.mp (hsub (by decide : (3, false) ∈ insert (3, false) duchampP))
    simpa using hm
  have hXeq : X = {0, 1, 2} := by
    ext j; fin_cases j <;> simp [h0, h1, h2, h3]
  subst hXeq
  have hnot : ({0, 1, 2} : Finset (Fin 4)) ∉ duchampFeasible := by decide
  exact hnot hX

private lemma duchamp_no_singleton_trace (i : Fin 4) (hi : i ∈ ({0, 1, 2} : Finset (Fin 4)))
    (Y : Finset (Fin 4)) (hY : Y ∈ duchampFeasible)
    (hiY : i ∈ Y) (hother : ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)), j ≠ i → j ∉ Y) : False := by
  revert hi hiY hother
  simp only [duchampFeasible, Finset.mem_insert, Finset.mem_singleton] at hY
  rcases hY with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases i <;> decide

private lemma duchampBi_adm (i : Fin 4) (hi : i ∈ ({0, 1, 2} : Finset (Fin 4))) :
    IsAdmissible (insert (i, true) (duchampB.erase (i, false))) := by
  revert hi; fin_cases i <;> decide

private lemma duchampBi_not_indep (i : Fin 4) (hi : i ∈ ({0, 1, 2} : Finset (Fin 4))) :
    ¬ duchamp.IsIndep (insert (i, true) (duchampB.erase (i, false))) := by
  intro h
  rcases (duchamp.isIndep_iff_exists_feasible _).mp h with ⟨X, hX, hsub⟩
  have hiX : i ∈ X := by
    have hm := mem_fullTransversal.mp (hsub (Finset.mem_insert_self (i, true) _))
    simpa using hm
  have hnotX : ∀ j : Fin 4, j ∈ ({0, 1, 2} : Finset (Fin 4)) → j ≠ i → j ∉ X := by
    intro j hj hji
    have hmemB : (j, false) ∈ duchampB := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> simp [duchampB]
    have hmemE : (j, false) ∈ insert (i, true) (duchampB.erase (i, false)) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp [hji], hmemB⟩)
    have hm := mem_fullTransversal.mp (hsub hmemE)
    simpa using hm
  exact duchamp_no_singleton_trace i hi X hX hiX hnotX

private lemma duchampBi_union (i : Fin 4) :
    duchampB ∪ insert (i, true) (duchampB.erase (i, false)) = insert (i, true) duchampB := by
  fin_cases i <;> decide

private lemma duchampBi_inter (i : Fin 4) :
    duchampB ∩ insert (i, true) (duchampB.erase (i, false)) = duchampB.erase (i, false) := by
  fin_cases i <;> decide

private lemma duchampBi_card (i : Fin 4) (hi : i ∈ ({0, 1, 2} : Finset (Fin 4))) :
    (duchampB.erase (i, false)).card = 2 ∧
    (insert (i, true) (duchampB.erase (i, false))).card = 3 := by
  revert hi; fin_cases i <;> decide

private lemma duchamp_card_facts :
    duchampB.card = 3 ∧
    duchampP.card = 3 ∧
    (insert ((3 : Fin 4), false) duchampB).card = 4 ∧
    (insert ((3 : Fin 4), false) duchampP).card = 4 ∧
    insert ((3 : Fin 4), false) duchampB ⊆
      (duchampB ∪ duchampP) ∪ insert ((3 : Fin 4), false) duchampP := by
  decide

private lemma duchamp_rk_add_pos (M : FinMatroid (SignedElem 4))
    (hM : IsShelteringMatroid duchamp M)
    (hB_ind : M.Indep duchampB) (hB_rk : M.rk duchampB = 3)
    (i : Fin 4) (hi : i ∈ ({0, 1, 2} : Finset (Fin 4))) :
    M.rk (insert (i, true) duchampB) = 3 := by
  have hBi_ind : M.Indep (duchampB.erase (i, false)) :=
    M.indep_subset hB_ind (Finset.erase_subset _ duchampB)
  have hcards := duchampBi_card i hi
  have hBi_rk : M.rk (duchampB.erase (i, false)) = 2 := hBi_ind.trans hcards.1
  have hBi_dep : ¬ M.Indep (insert (i, true) (duchampB.erase (i, false))) :=
    fun h => duchampBi_not_indep i hi ((hM _ (duchampBi_adm i hi)).mp h)
  have hBi_ins_rk : M.rk (insert (i, true) (duchampB.erase (i, false))) ≤ 2 := by
    have hle : M.rk (insert (i, true) (duchampB.erase (i, false))) ≤ 3 :=
      hcards.2 ▸ M.rk_le_card _
    have hne : M.rk (insert (i, true) (duchampB.erase (i, false))) ≠ 3 :=
      fun h => hBi_dep (h.trans hcards.2.symm)
    exact Nat.lt_succ_iff.mp (lt_of_le_of_ne hle hne)
  have hsub := M.rk_submod duchampB (insert (i, true) (duchampB.erase (i, false)))
  rw [duchampBi_union i, duchampBi_inter i, hB_rk, hBi_rk] at hsub
  have hge : 3 ≤ M.rk (insert (i, true) duchampB) :=
    hB_rk ▸ M.rk_mono (Finset.subset_insert _ duchampB)
  exact le_antisymm (Nat.le_of_add_le_add_right (hsub.trans (Nat.add_le_add_left hBi_ins_rk 3))) hge

private lemma duchamp_rk_union (M : FinMatroid (SignedElem 4))
    (hB_rk : M.rk duchampB = 3)
    (hadd : ∀ i : Fin 4, i ∈ ({0, 1, 2} : Finset (Fin 4)) →
      M.rk (insert (i, true) duchampB) = 3) :
    M.rk (duchampB ∪ duchampP) = 3 := by
  have hstep := M.rk_union_eq_of_forall_insert_eq (I := duchampB) (U := duchampB ∪ duchampP)
    Finset.subset_union_left (fun x hx => by
      have hxP : x ∈ duchampP := (Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left
        (Finset.mem_sdiff.mp hx).2
      simp only [duchampP, Finset.mem_insert, Finset.mem_singleton] at hxP
      rcases hxP with rfl | rfl | rfl
      · rw [hadd 0 (by decide), hB_rk]
      · rw [hadd 1 (by decide), hB_rk]
      · rw [hadd 2 (by decide), hB_rk])
  rw [hstep, hB_rk]

private lemma rk_submod_step {α : Type*} [Fintype α] [DecidableEq α]
    (M : FinMatroid α) (U P B3 P3 : Finset α)
    (hBP_rk : M.rk U = 3) (hP_rk : M.rk P = 3) (hB3_rk : M.rk B3 = 4)
    (hP_sub : P ⊆ U ∩ P3) (hB3_sub : B3 ⊆ U ∪ P3)
    (hP3_card : P3.card = 4) (hP3_dep : ¬ M.Indep P3) : False := by
  have hsub := M.rk_submod U P3
  rw [hBP_rk] at hsub
  have h1 : 4 ≤ M.rk (U ∪ P3) := hB3_rk ▸ M.rk_mono hB3_sub
  have h2 : 3 ≤ M.rk (U ∩ P3) := hP_rk ▸ M.rk_mono hP_sub
  have hP3_le : M.rk P3 ≤ 4 := hP3_card ▸ M.rk_le_card P3
  have hP3_ge : 4 ≤ M.rk P3 := by
    have h7 : 7 ≤ 3 + M.rk P3 := (Nat.add_le_add h1 h2).trans hsub
    exact Nat.le_of_add_le_add_left (a := 3) h7
  exact hP3_dep ((le_antisymm hP3_le hP3_ge).trans hP3_card.symm)

/-- **Section 5.2 Theorem:** Duchamp's 4-element delta-matroid admits NO sheltering matroid. -/
theorem duchamp_not_sheltered : ¬ ∃ M : FinMatroid (SignedElem 4), IsShelteringMatroid duchamp M := by
  rintro ⟨M, hM⟩
  rcases duchamp_card_facts with ⟨hB_card, hP_card, hB3_card, hP3_card, hB3_sub⟩
  have hB_ind : M.Indep duchampB := (hM _ duchampB_adm).mpr duchampB_indep
  have hP_ind : M.Indep duchampP := (hM _ duchampP_adm).mpr duchampP_indep
  have hB3_ind : M.Indep (insert (3, false) duchampB) := (hM _ duchampB3_adm).mpr duchampB3_indep
  have hP3_dep : ¬ M.Indep (insert (3, false) duchampP) :=
    fun h => duchampP3_not_indep ((hM _ duchampP3_adm).mp h)
  have hB_rk : M.rk duchampB = 3 := hB_ind.trans hB_card
  have hP_rk : M.rk duchampP = 3 := hP_ind.trans hP_card
  have hB3_rk : M.rk (insert (3, false) duchampB) = 4 := hB3_ind.trans hB3_card
  have hBP_rk : M.rk (duchampB ∪ duchampP) = 3 :=
    duchamp_rk_union M hB_rk (duchamp_rk_add_pos M hM hB_ind hB_rk)
  have hP_sub : duchampP ⊆ (duchampB ∪ duchampP) ∩ insert (3, false) duchampP :=
    Finset.subset_inter Finset.subset_union_right (Finset.subset_insert _ duchampP)
  exact rk_submod_step M (duchampB ∪ duchampP) duchampP (insert (3, false) duchampB)
    (insert (3, false) duchampP) hBP_rk hP_rk hB3_rk hP_sub hB3_sub hP3_card hP3_dep

/-- Duchamp's delta-matroid admits NO enveloping matroid. -/
theorem duchamp_not_enveloped : ¬ ∃ M : FinMatroid (SignedElem 4), IsEnvelopingMatroid duchamp M :=
  fun ⟨M, hM⟩ => duchamp_not_sheltered ⟨M, hM.isSheltering⟩

/-- Twisting preserves the existence of a sheltering matroid. -/
lemma sheltered_of_twist {n : ℕ} {D : DeltaMatroid n} {T : Finset (Fin n)}
    (h : ∃ M : FinMatroid (SignedElem n), IsShelteringMatroid (D.twist T) M) :
    ∃ M : FinMatroid (SignedElem n), IsShelteringMatroid D M := by
  rcases h with ⟨M, hM⟩
  let φ : SignedElem n → SignedElem n := fun s => if s.1 ∈ T then s.flip else s
  have hφ_inv : Function.Involutive φ := by
    intro ⟨i, b⟩
    dsimp only [φ]
    by_cases hi : i ∈ T <;> simp [hi, SignedElem.flip]
  have hφ_inj : Function.Injective φ := hφ_inv.injective
  let M' : FinMatroid (SignedElem n) :=
    { rk := fun S => M.rk (S.image φ)
      rk_empty := by simp [M.rk_empty]
      rk_mono := fun _ _ hsub => M.rk_mono (Finset.image_subset_image hsub)
      rk_insert_le := fun S x => by rw [Finset.image_insert]; exact M.rk_insert_le _ _
      rk_submod := fun S₁ S₂ => by
        rw [Finset.image_union, Finset.image_inter _ _ hφ_inj]
        exact M.rk_submod _ _ }
  refine ⟨M', fun S hSadm => ?_⟩
  have hSφ_adm : IsAdmissible (S.image φ) := by
    rw [isAdmissible_iff_inj] at hSadm ⊢
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have hab : a.1 = b.1 := by
      dsimp only [φ] at hxy
      by_cases haT : a.1 ∈ T <;> by_cases hbT : b.1 ∈ T <;> simp_all
    rw [hSadm a ha b hb hab]
  have hM'_ind : M'.Indep S ↔ M.Indep (S.image φ) := by
    unfold FinMatroid.Indep
    change M.rk (S.image φ) = S.card ↔ M.rk (S.image φ) = (S.image φ).card
    rw [Finset.card_image_of_injective S hφ_inj]
  rw [hM'_ind, hM (S.image φ) hSφ_adm, (D.twist T).isIndep_iff_exists_feasible,
    D.isIndep_iff_exists_feasible]
  constructor
  · rintro ⟨X', hX', hsub⟩
    rcases Finset.mem_image.mp hX' with ⟨X, hX, rfl⟩
    refine ⟨X, hX, fun s hs => ?_⟩
    have h1 := mem_fullTransversal.mp (hsub (Finset.mem_image.mpr ⟨s, hs, rfl⟩))
    rw [mem_fullTransversal]
    rcases s with ⟨i, b⟩
    dsimp only [φ] at h1
    by_cases hiT : i ∈ T <;> by_cases hiX : i ∈ X <;> cases b <;>
      simp [SignedElem.flip, Finset.mem_symmDiff, hiT, hiX] at h1 ⊢
  · rintro ⟨X, hX, hsub⟩
    refine ⟨symmDiff X T, Finset.mem_image.mpr ⟨X, hX, rfl⟩, fun u hu => ?_⟩
    rcases Finset.mem_image.mp hu with ⟨s, hs, rfl⟩
    have h1 := mem_fullTransversal.mp (hsub hs)
    rw [mem_fullTransversal]
    rcases s with ⟨i, b⟩
    dsimp only [φ]
    by_cases hiT : i ∈ T <;> by_cases hiX : i ∈ X <;> cases b <;>
      simp [SignedElem.flip, Finset.mem_symmDiff, hiT, hiX] at h1 ⊢

/-- Direct sum with any delta-matroid preserves non-existence of a sheltering matroid. -/
lemma sheltered_of_directSum_left {n₁ n₂ : ℕ} {D₁ : DeltaMatroid n₁} {D₂ : DeltaMatroid n₂}
    (h : ∃ M : FinMatroid (SignedElem (n₁ + n₂)), IsShelteringMatroid (D₁.directSum D₂) M) :
    ∃ M₁ : FinMatroid (SignedElem n₁), IsShelteringMatroid D₁ M₁ := by
  rcases h with ⟨M, hM⟩
  let emb : SignedElem n₁ → SignedElem (n₁ + n₂) := fun s => (Fin.castAdd n₂ s.1, s.2)
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    exact Prod.ext
      (Fin.castAdd_injective n₁ n₂ (congrArg (fun p : SignedElem (n₁ + n₂) => p.1) hab))
      (congrArg (fun p : SignedElem (n₁ + n₂) => p.2) hab)
  let M₁ : FinMatroid (SignedElem n₁) :=
    { rk := fun S => M.rk (S.image emb)
      rk_empty := by simp [M.rk_empty]
      rk_mono := fun _ _ hsub => M.rk_mono (Finset.image_subset_image hsub)
      rk_insert_le := fun S x => by rw [Finset.image_insert]; exact M.rk_insert_le _ _
      rk_submod := fun S₁ S₂ => by
        rw [Finset.image_union, Finset.image_inter _ _ hemb_inj]
        exact M.rk_submod _ _ }
  refine ⟨M₁, fun S hSadm => ?_⟩
  have hSemb_adm : IsAdmissible (S.image emb) := by
    rw [isAdmissible_iff_inj] at hSadm ⊢
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    rw [hSadm a ha b hb (Fin.castAdd_injective n₁ n₂ hxy)]
  have hM1_ind : M₁.Indep S ↔ M.Indep (S.image emb) := by
    unfold FinMatroid.Indep
    change M.rk (S.image emb) = S.card ↔ M.rk (S.image emb) = (S.image emb).card
    rw [Finset.card_image_of_injective S hemb_inj]
  rw [hM1_ind, hM (S.image emb) hSemb_adm, (D₁.directSum D₂).isIndep_iff_exists_feasible,
    D₁.isIndep_iff_exists_feasible]
  constructor
  · rintro ⟨X, hX, hsub⟩
    rcases Finset.mem_image.mp hX with ⟨⟨X₁, X₂⟩, hX12, rfl⟩
    refine ⟨X₁, (Finset.mem_product.mp hX12).1, fun s hs => ?_⟩
    have h1 := mem_fullTransversal.mp (hsub (Finset.mem_image.mpr ⟨s, hs, rfl⟩))
    rw [mem_fullTransversal]
    have hmem_iff : Fin.castAdd n₂ s.1 ∈
        X₁.map ⟨Fin.castAdd n₂, Fin.castAdd_injective n₁ n₂⟩ ∪
        X₂.map ⟨Fin.natAdd n₁, Fin.natAdd_injective n₂ n₁⟩ ↔ s.1 ∈ X₁ := by
      simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro (⟨a, ha, h⟩ | ⟨b, _, h⟩)
        · exact Fin.castAdd_injective n₁ n₂ h ▸ ha
        · have hv := congrArg Fin.val h; simp at hv; omega
      · intro h; exact Or.inl ⟨s.1, h, rfl⟩
    simpa [emb, hmem_iff] using h1
  · rintro ⟨X₁, hX₁, hsub⟩
    rcases D₂.nonempty with ⟨X₂, hX₂⟩
    refine ⟨X₁.map ⟨Fin.castAdd n₂, Fin.castAdd_injective n₁ n₂⟩ ∪
        X₂.map ⟨Fin.natAdd n₁, Fin.natAdd_injective n₂ n₁⟩,
      Finset.mem_image.mpr ⟨(X₁, X₂), Finset.mem_product.mpr ⟨hX₁, hX₂⟩, rfl⟩, fun u hu => ?_⟩
    rcases Finset.mem_image.mp hu with ⟨s, hs, rfl⟩
    have h1 := mem_fullTransversal.mp (hsub hs)
    rw [mem_fullTransversal]
    have hmem_iff : Fin.castAdd n₂ s.1 ∈
        X₁.map ⟨Fin.castAdd n₂, Fin.castAdd_injective n₁ n₂⟩ ∪
        X₂.map ⟨Fin.natAdd n₁, Fin.natAdd_injective n₂ n₁⟩ ↔ s.1 ∈ X₁ := by
      simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro (⟨a, ha, h⟩ | ⟨b, _, h⟩)
        · exact Fin.castAdd_injective n₁ n₂ h ▸ ha
        · have hv := congrArg Fin.val h; simp at hv; omega
      · intro h; exact Or.inl ⟨s.1, h, rfl⟩
    simpa [emb, hmem_iff] using h1

/-- Every twist of Duchamp's delta-matroid admits neither a sheltering nor an enveloping matroid. -/
theorem duchamp_twist_not_sheltered (T : Finset (Fin 4)) :
    (¬ ∃ M, IsShelteringMatroid (duchamp.twist T) M) ∧
    (¬ ∃ M, IsEnvelopingMatroid (duchamp.twist T) M) :=
  ⟨fun h => duchamp_not_sheltered (sheltered_of_twist h),
   fun ⟨M, hM⟩ => duchamp_not_sheltered (sheltered_of_twist ⟨M, hM.isSheltering⟩)⟩

/-- Every direct sum `duchamp ⊕ D'` admits neither a sheltering nor an enveloping matroid. -/
theorem duchamp_directSum_not_sheltered {m : ℕ} (D' : DeltaMatroid m) :
    (¬ ∃ M, IsShelteringMatroid (duchamp.directSum D') M) ∧
    (¬ ∃ M, IsEnvelopingMatroid (duchamp.directSum D') M) :=
  ⟨fun h => duchamp_not_sheltered (sheltered_of_directSum_left h),
   fun ⟨M, hM⟩ => duchamp_not_sheltered (sheltered_of_directSum_left ⟨M, hM.isSheltering⟩)⟩

end Duchamp

end DeltaMatroidULC

end
