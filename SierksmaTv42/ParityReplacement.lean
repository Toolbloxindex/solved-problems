module

public import SierksmaTv42.Defs
public import SierksmaTv42.F4Field
public import SierksmaTv42.HomologyRank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Regular Arrays, Parity Replacement Lemma (Lemma 4.1), and Invariant Bilinear Form

This module formalizes Section 4 of the paper:

1. Determinant characterizations (`linDet`, `affDet`) of linear and affine
   independence in `E m` (`dim = 3m`) and the `IsRegular` predicate on arrays
   `u : Fin (3m + 1) → E m`.
2. Unified polynomial-density theorems proving that both `IsRegular` and every
   auxiliary-array determinant family form open dense subsets of `(E m)^{3m + 1}`.
3. The elementary 1D simplex/line even-parity lemma (`even_card_zero_mem_convexHull_omit`).
4. **Lemma 4.1 (`lemma_parity_replacement`)**: For any `W : (Fin (3m) → F_4) → F_4`
   with zero single-coordinate sums and zero simultaneous-translation orbit sums,
   `∑ c, hInd u c * W c` is independent of the regular array `u` (for `m ≥ 1`).
5. Invariance of the symmetric `F_4`-bilinear form `formB u` on `ker (L_op (3m))`
   and the general rank bound `rank(formB u* |_W) ≤ 6 * tverbergCount 4 a` for
   every (possibly degenerate) point configuration `a : Fin (3(d+1) + 1) → ℝ^d`.
-/

@[expose] public section

namespace SierksmaTv42

open scoped BigOperators Matrix

/-! ### 1. Determinant characterizations of linear and affine independence in `E m` -/

/-- `n × n` coordinate determinant (`n = 3m`) of `n` vectors in `E m`. -/
noncomputable def linDet {m : ℕ} (v : Fin (3 * m) → E m) : ℝ :=
  Matrix.det (fun i j : Fin (3 * m) => eCoordEquiv m (v i) j)

/-- `(n + 1) × (n + 1)` homogenized determinant (`n = 3m`) of `n + 1` vectors in `E m`. -/
noncomputable def affDet {m : ℕ} (v : Fin (3 * m + 1) → E m) : ℝ :=
  Matrix.det (fun i j : Fin (3 * m + 1) => Fin.cons (α := fun _ => ℝ) (1 : ℝ) (eCoordEquiv m (v i)) j)

/-- A regular array `u : Fin (3m + 1) → E m`: for every choice of translates `c_j ∈ F_4`,
every `3m` selected vectors are linearly independent and all `3m + 1` are affinely independent. -/
def IsRegular {m : ℕ} (u : Fin (3 * m + 1) → E m) : Prop :=
  (∀ (c : Fin (3 * m + 1) → F4) (k : Fin (3 * m + 1)),
    linDet (fun i : Fin (3 * m) => rho m (c (k.succAbove i)) (u (k.succAbove i))) ≠ 0) ∧
  (∀ (c : Fin (3 * m + 1) → F4),
    affDet (fun j : Fin (3 * m + 1) => rho m (c j) (u j)) ≠ 0)

private theorem matrix_det_ne_zero_iff_vecMul_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det ≠ 0 ↔ ∀ w : Fin n → ℝ, w ᵥ* M = 0 → w = 0 := by
  constructor
  · intro hdet w hw
    have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
    have h1 := congrArg (fun x => x ᵥ* M⁻¹) hw
    rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one, Matrix.zero_vecMul] at h1
    exact h1
  · intro hinj hdet
    let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun w => w ᵥ* M
        map_add' := fun w1 w2 => by funext j; simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r w => by funext j; simp [Matrix.vecMul, dotProduct, mul_assoc, Finset.mul_sum] }
    have hfinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      exact hinj
    have hfsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hfinj
    choose row hrow using fun i : Fin n => hfsurj (Pi.single i (1 : ℝ))
    let N : Matrix (Fin n) (Fin n) ℝ := fun i j => row i j
    have hNM : N * M = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hi := congrFun (hrow i) j
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul, dotProduct,
        Pi.single_apply] at hi
      change ∑ k : Fin n, row i k * M k j = if i = j then 1 else 0
      rw [hi]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have h1 : (N * M).det = (1 : ℝ) := by rw [hNM, Matrix.det_one]
    rw [Matrix.det_mul, hdet, mul_zero] at h1
    exact zero_ne_one h1

theorem linDet_ne_zero_iff_eq_zero {m : ℕ} (v : Fin (3 * m) → E m) :
    linDet v ≠ 0 ↔ ∀ w : Fin (3 * m) → ℝ, (∑ i, w i • v i = 0) → w = 0 := by
  let M : Matrix (Fin (3 * m)) (Fin (3 * m)) ℝ := fun i j => eCoordEquiv m (v i) j
  have hvecMul : ∀ w : Fin (3 * m) → ℝ, (w ᵥ* M = 0) ↔ (∑ i, w i • v i = 0) := by
    intro w
    constructor
    · intro h
      apply (eCoordEquiv m).injective
      rw [map_sum, map_zero]
      funext j
      have hj := congrFun h j
      simpa [M, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    · intro h
      funext j
      have h' := congrFun (congrArg (eCoordEquiv m) h) j
      rw [map_sum, map_zero] at h'
      simpa [M, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h'
  rw [linDet, matrix_det_ne_zero_iff_vecMul_eq_zero M]
  constructor
  · intro h w hw; exact h w ((hvecMul w).mpr hw)
  · intro h w hw; exact h w ((hvecMul w).mp hw)

theorem affDet_ne_zero_iff_eq_zero {m : ℕ} (v : Fin (3 * m + 1) → E m) :
    affDet v ≠ 0 ↔
      ∀ w : Fin (3 * m + 1) → ℝ, (∑ i, w i = 0) → (∑ i, w i • v i = 0) → w = 0 := by
  let M : Matrix (Fin (3 * m + 1)) (Fin (3 * m + 1)) ℝ :=
    fun i j => Fin.cons (α := fun _ => ℝ) (1 : ℝ) (eCoordEquiv m (v i)) j
  have hvecMul : ∀ w : Fin (3 * m + 1) → ℝ,
      (w ᵥ* M = 0) ↔ ((∑ i, w i = 0) ∧ (∑ i, w i • v i = 0)) := by
    intro w
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have h0 := congrFun h 0
        simpa [M, Matrix.vecMul, dotProduct] using h0
      · apply (eCoordEquiv m).injective
        rw [map_sum, map_zero]
        funext j
        have hj := congrFun h j.succ
        simpa [M, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    · rintro ⟨hsum, hvec⟩
      funext j
      refine Fin.cases ?_ ?_ j
      · simpa [M, Matrix.vecMul, dotProduct] using hsum
      · intro k
        have hk := congrFun (congrArg (eCoordEquiv m) hvec) k
        rw [map_sum, map_zero] at hk
        simpa [M, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk
  rw [affDet, matrix_det_ne_zero_iff_vecMul_eq_zero M]
  constructor
  · intro h w hsum hvec; exact h w ((hvecMul w).mpr ⟨hsum, hvec⟩)
  · intro h w hw; rcases (hvecMul w).mp hw with ⟨hs, hv⟩; exact h w hs hv

/-! ### 2. Elementary finite basis-completion helpers -/

/-- Any linearly independent family of vectors indexed by a subset `F ⊆ Fin r` in `Fin r → ℝ`
extends to a linearly independent family indexed by all of `Fin r`. -/
private theorem exists_complete_linIndep {r : ℕ} (F : Finset (Fin r))
    (v : Fin r → (Fin r → ℝ))
    (hind : ∀ w : Fin r → ℝ, (∀ i ∉ F, w i = 0) → (∑ i, w i • v i = 0) → w = 0) :
    ∃ v' : Fin r → (Fin r → ℝ),
      (∀ i ∈ F, v' i = v i) ∧
      (∀ w : Fin r → ℝ, (∑ i, w i • v' i = 0) → w = 0) := by
  induction hk : (Finset.univ \ F).card generalizing F v with
  | zero =>
    have hF : F = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      by_contra hni
      have hpos : 0 < (Finset.univ \ F).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hni⟩⟩
      omega
    refine ⟨v, fun _ _ => rfl, fun w hw => hind w (fun i hi => by rw [hF] at hi; simp at hi) hw⟩
  | succ k ih =>
    have hne : (Finset.univ \ F).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨i0, hi0⟩
    have hi0_not : i0 ∉ F := (Finset.mem_sdiff.mp hi0).2
    have hF_lt : F.card < r := by
      have hsub : F ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => hi0_not (h ▸ Finset.mem_univ _))
      have := Finset.card_lt_card hsub
      simpa using this
    let S : Submodule ℝ (Fin r → ℝ) := Submodule.span ℝ (v '' (F : Set (Fin r)))
    have hS_ne_top : S ≠ ⊤ := by
      intro htop
      have hfin_top : Module.finrank ℝ (Fin r → ℝ) = r := by
        rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin r)), Fintype.card_fin]
      have hle : Module.finrank ℝ S ≤ (F.image v).card := by
        have hcoe : ((F.image v : Finset (Fin r → ℝ)) : Set (Fin r → ℝ)) = v '' (F : Set (Fin r)) := by
          ext x; simp
        rw [show S = Submodule.span ℝ ((F.image v : Finset (Fin r → ℝ)) : Set (Fin r → ℝ)) by rw [hcoe]]
        exact finrank_span_finset_le_card (F.image v)
      have hcard_le : (F.image v).card ≤ F.card := Finset.card_image_le
      have hS_eq : Module.finrank ℝ S = r := by rw [htop, finrank_top, hfin_top]
      omega
    have hex : ∃ x : Fin r → ℝ, x ∉ S := by
      by_contra hall
      push Not at hall
      exact hS_ne_top (eq_top_iff.mpr fun x _ => hall x)
    rcases hex with ⟨x, hx⟩
    let v1 : Fin r → (Fin r → ℝ) := Function.update v i0 x
    let F1 : Finset (Fin r) := insert i0 F
    have hcard1 : (Finset.univ \ F1).card = k := by
      have hset : Finset.univ \ F1 = (Finset.univ \ F).erase i0 := by
        ext j; simp [F1, Finset.mem_erase, Finset.mem_sdiff]
      rw [hset]
      have := Finset.card_erase_add_one hi0
      omega
    have hind1 : ∀ w : Fin r → ℝ, (∀ i ∉ F1, w i = 0) → (∑ i, w i • v1 i = 0) → w = 0 := by
      intro w hw_out hw_sum
      have hwi0 : w i0 = 0 := by
        by_contra hne0
        have hsum_split : w i0 • x + ∑ i ∈ F, w i • v i = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hw_sum
          have hv1_i0 : v1 i0 = x := Function.update_self i0 x v
          rw [hv1_i0] at hw_sum
          have hrest : ∑ i ∈ Finset.univ.erase i0, w i • v1 i = ∑ i ∈ F, w i • v i := by
            have hsub : F ⊆ Finset.univ.erase i0 := fun j hj =>
              Finset.mem_erase.mpr ⟨fun h => hi0_not (h ▸ hj), Finset.mem_univ _⟩
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl fun j hj => ?_
              have hne_j : j ≠ i0 := fun h => hi0_not (h ▸ hj)
              simp [v1, hne_j]
            · intro j _ hjF
              have hjF1 : j ∉ F1 := by
                intro h
                rcases Finset.mem_insert.mp h with rfl | h2
                · exact (Finset.ne_of_mem_erase ‹_›) rfl
                · exact hjF h2
              rw [hw_out j hjF1, zero_smul]
          rwa [hrest] at hw_sum
        have hx_eq : x = ∑ i ∈ F, (-(w i0)⁻¹ * w i) • v i := by
          have h1 : w i0 • x = -(∑ i ∈ F, w i • v i) := eq_neg_of_add_eq_zero_left hsum_split
          have h2 := congrArg (fun y => (w i0)⁻¹ • y) h1
          simp only [smul_smul, inv_mul_cancel₀ hne0, one_smul, smul_neg, Finset.smul_sum] at h2
          rw [h2, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp [neg_smul, mul_comm]
        apply hx
        rw [hx_eq]
        refine Submodule.sum_mem S fun i hi => Submodule.smul_mem S _
          (Submodule.subset_span ⟨i, hi, rfl⟩)
      apply hind w
      · intro i hiF
        by_cases hi : i = i0
        · exact hi ▸ hwi0
        · exact hw_out i (by simp [F1, hi, hiF])
      · rw [← hw_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i = i0
        · subst hi; simp [hwi0]
        · simp [v1, hi]
    obtain ⟨v', hv'_eq, hv'_ind⟩ := ih F1 v1 hind1 hcard1
    refine ⟨v', fun i hi => ?_, hv'_ind⟩
    have hiF1 : i ∈ F1 := Finset.mem_insert_of_mem hi
    have hne_i : i ≠ i0 := fun h => hi0_not (h ▸ hi)
    rw [hv'_eq i hiF1]
    simp [v1, hne_i]

/-- Any proper subspace `S < ⊤` of `Fin (n + 1) → ℝ` misses some affine vector `Fin.cons 1 x`. -/
private theorem exists_cons_one_notMem {n : ℕ} (S : Submodule ℝ (Fin (n + 1) → ℝ))
    (hS : S ≠ ⊤) :
    ∃ x : Fin n → ℝ, Fin.cons (1 : ℝ) x ∉ S := by
  have hex : ∃ z : Fin (n + 1) → ℝ, z ∉ S := by
    by_contra hall
    push Not at hall
    exact hS (eq_top_iff.mpr fun z _ => hall z)
  rcases hex with ⟨z, hz⟩
  by_cases hz0 : z 0 = 0
  · let e0 : Fin (n + 1) → ℝ := Fin.cons 1 (0 : Fin n → ℝ)
    by_cases he0 : e0 ∈ S
    · refine ⟨fun i => z i.succ, ?_⟩
      have heq : Fin.cons (1 : ℝ) (fun i => z i.succ) = e0 + z := by
        funext j
        refine Fin.cases ?_ ?_ j
        · simp [e0, hz0]
        · intro k; simp [e0]
      rw [heq]
      intro hmem
      have hz_in : z = (e0 + z) - e0 := by abel
      exact hz (hz_in ▸ Submodule.sub_mem S hmem he0)
    · exact ⟨0, he0⟩
  · refine ⟨fun i => (z 0)⁻¹ * z i.succ, ?_⟩
    have heq : Fin.cons (1 : ℝ) (fun i => (z 0)⁻¹ * z i.succ) = (z 0)⁻¹ • z := by
      funext j
      refine Fin.cases ?_ ?_ j
      · simp [inv_mul_cancel₀ hz0]
      · intro k; simp
    rw [heq]
    intro hmem
    have hz_eq : z = z 0 • ((z 0)⁻¹ • z) := by
      rw [smul_smul, mul_inv_cancel₀ hz0, one_smul]
    exact hz (hz_eq ▸ Submodule.smul_mem S (z 0) hmem)

/-- Affine version: any affinely independent family indexed by `F ⊆ Fin (n + 1)` in `Fin n → ℝ`
extends to an affinely independent family indexed by all of `Fin (n + 1)`. -/
private theorem exists_complete_affIndep {n : ℕ} (F : Finset (Fin (n + 1)))
    (v : Fin (n + 1) → (Fin n → ℝ))
    (hind : ∀ w : Fin (n + 1) → ℝ, (∀ i ∉ F, w i = 0) →
      (∑ i, w i = 0) → (∑ i, w i • v i = 0) → w = 0) :
    ∃ v' : Fin (n + 1) → (Fin n → ℝ),
      (∀ i ∈ F, v' i = v i) ∧
      (∀ w : Fin (n + 1) → ℝ, (∑ i, w i = 0) → (∑ i, w i • v' i = 0) → w = 0) := by
  induction hk : (Finset.univ \ F).card generalizing F v with
  | zero =>
    have hF : F = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      by_contra hni
      have hpos : 0 < (Finset.univ \ F).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hni⟩⟩
      omega
    refine ⟨v, fun _ _ => rfl, fun w hs hv =>
      hind w (fun i hi => by rw [hF] at hi; simp at hi) hs hv⟩
  | succ k ih =>
    have hne : (Finset.univ \ F).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨i0, hi0⟩
    have hi0_not : i0 ∉ F := (Finset.mem_sdiff.mp hi0).2
    have hF_lt : F.card < n + 1 := by
      have hsub : F ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => hi0_not (h ▸ Finset.mem_univ _))
      have := Finset.card_lt_card hsub
      simpa using this
    let hv : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun i => Fin.cons 1 (v i)
    let S : Submodule ℝ (Fin (n + 1) → ℝ) := Submodule.span ℝ (hv '' (F : Set (Fin (n + 1))))
    have hS_ne_top : S ≠ ⊤ := by
      intro htop
      have hfin_top : Module.finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := by
        rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin (n + 1))), Fintype.card_fin]
      have hle : Module.finrank ℝ S ≤ (F.image hv).card := by
        have hcoe : ((F.image hv : Finset (Fin (n + 1) → ℝ)) : Set (Fin (n + 1) → ℝ)) =
            hv '' (F : Set (Fin (n + 1))) := by ext x; simp
        rw [show S = Submodule.span ℝ ((F.image hv : Finset (Fin (n + 1) → ℝ)) : Set (Fin (n + 1) → ℝ))
          by rw [hcoe]]
        exact finrank_span_finset_le_card (F.image hv)
      have hcard_le : (F.image hv).card ≤ F.card := Finset.card_image_le
      have hS_eq : Module.finrank ℝ S = n + 1 := by rw [htop, finrank_top, hfin_top]
      omega
    obtain ⟨x, hx⟩ := exists_cons_one_notMem S hS_ne_top
    let v1 : Fin (n + 1) → (Fin n → ℝ) := Function.update v i0 x
    let F1 : Finset (Fin (n + 1)) := insert i0 F
    have hcard1 : (Finset.univ \ F1).card = k := by
      have hset : Finset.univ \ F1 = (Finset.univ \ F).erase i0 := by
        ext j; simp [F1, Finset.mem_erase, Finset.mem_sdiff]
      rw [hset]
      have := Finset.card_erase_add_one hi0
      omega
    have hind1 : ∀ w : Fin (n + 1) → ℝ, (∀ i ∉ F1, w i = 0) →
        (∑ i, w i = 0) → (∑ i, w i • v1 i = 0) → w = 0 := by
      intro w hw_out hw_sum hw_vec
      have hwi0 : w i0 = 0 := by
        by_contra hne0
        have hcomb : w i0 • Fin.cons (1 : ℝ) x + ∑ i ∈ F, w i • hv i = 0 := by
          funext j
          have hsub : F ⊆ Finset.univ.erase i0 := fun l hl =>
            Finset.mem_erase.mpr ⟨fun h => hi0_not (h ▸ hl), Finset.mem_univ _⟩
          refine Fin.cases ?_ ?_ j
          · simp only [Pi.add_apply, Pi.smul_apply, Fin.cons_zero, smul_eq_mul, mul_one,
              Finset.sum_apply, Pi.zero_apply, hv]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hw_sum
            rw [← hw_sum]; congr 1
            symm
            rw [← Finset.sum_subset hsub]
            intro l _ hlF
            have hlF1 : l ∉ F1 := by
              intro h; rcases Finset.mem_insert.mp h with rfl | h2
              · exact (Finset.ne_of_mem_erase ‹_›) rfl
              · exact hlF h2
            exact hw_out l hlF1
          · intro r
            simp only [Pi.add_apply, Pi.smul_apply, Fin.cons_succ, smul_eq_mul,
              Finset.sum_apply, Pi.zero_apply, hv]
            have hr := congrFun hw_vec r
            rw [Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hr
            simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v1, Function.update_self] at hr
            rw [← hr]; congr 1
            symm
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl fun l hl => ?_
              have hne_l : l ≠ i0 := fun h => hi0_not (h ▸ hl)
              simp [hne_l]
            · intro l _ hlF
              have hlF1 : l ∉ F1 := by
                intro h; rcases Finset.mem_insert.mp h with rfl | h2
                · exact (Finset.ne_of_mem_erase ‹_›) rfl
                · exact hlF h2
              simp [hw_out l hlF1]
        have hx_eq : Fin.cons (1 : ℝ) x = ∑ i ∈ F, (-(w i0)⁻¹ * w i) • hv i := by
          have h1 : w i0 • Fin.cons (1 : ℝ) x = -(∑ i ∈ F, w i • hv i) :=
            eq_neg_of_add_eq_zero_left hcomb
          have h2 := congrArg (fun y => (w i0)⁻¹ • y) h1
          simp only [smul_smul, inv_mul_cancel₀ hne0, one_smul, smul_neg, Finset.smul_sum] at h2
          rw [h2, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp [neg_smul, mul_comm]
        apply hx
        rw [hx_eq]
        exact Submodule.sum_mem S fun i hi => Submodule.smul_mem S _
          (Submodule.subset_span ⟨i, hi, rfl⟩)
      apply hind w
      · intro i hiF
        by_cases hi : i = i0
        · exact hi ▸ hwi0
        · exact hw_out i (by simp [F1, hi, hiF])
      · exact hw_sum
      · rw [← hw_vec]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i = i0
        · subst hi; simp [hwi0]
        · simp [v1, hi]
    obtain ⟨v', hv'_eq, hv'_ind⟩ := ih F1 v1 hind1 hcard1
    refine ⟨v', fun i hi => ?_, hv'_ind⟩
    have hiF1 : i ∈ F1 := Finset.mem_insert_of_mem hi
    have hne_i : i ≠ i0 := fun h => hi0_not (h ▸ hi)
    rw [hv'_eq i hiF1]
    simp [v1, hne_i]

/-! ### 3. Openness and density of mixed determinants, `IsRegular`, and auxiliary arrays -/

/-- Coordinate homeomorphism `(Fin (3m + 1) → E m) ≃ₜ (Fin (3m + 1) × Fin (3m) → ℝ)`. -/
def arrayCoordHomeomorph (m : ℕ) :
    (Fin (3 * m + 1) → E m) ≃ₜ (Fin (3 * m + 1) × Fin (3 * m) → ℝ) where
  toFun u p := eCoordEquiv m (u p.1) p.2
  invFun x j := (eCoordEquiv m).symm (fun k => x (j, k))
  left_inv u := by
    funext j
    exact (eCoordEquiv m).symm_apply_apply (u j)
  right_inv x := by
    funext ⟨j, k⟩
    exact congrFun ((eCoordEquiv m).apply_symm_apply (fun l => x (j, l))) k
  continuous_toFun := continuous_pi fun p =>
    (continuous_apply p.2).comp ((continuous_eCoordEquiv m).comp (continuous_apply p.1))
  continuous_invFun := continuous_pi fun j =>
    (continuous_eCoordEquiv_symm m).comp (continuous_pi fun k => continuous_apply (j, k))

/-- Explicit linear `MvPolynomial` giving the `k`-th coordinate of `eCoordEquiv m (rho m t (u idx))`. -/
noncomputable def rhoCoordPoly (m : ℕ) (t : F4) (idx : Fin (3 * m + 1)) (k : Fin (3 * m)) :
    MvPolynomial (Fin (3 * m + 1) × Fin (3 * m)) ℝ :=
  let rc := (tripleCoordEquiv m).symm k
  let c : F4 := (F4.nonzeroEquiv rc.2).1 + t
  match c with
  | F4.z0 =>
    -(MvPolynomial.X (idx, tripleCoordEquiv m (rc.1, 0)) +
      MvPolynomial.X (idx, tripleCoordEquiv m (rc.1, 1)) +
      MvPolynomial.X (idx, tripleCoordEquiv m (rc.1, 2)))
  | F4.z1 => MvPolynomial.X (idx, tripleCoordEquiv m (rc.1, 0))
  | F4.w => MvPolynomial.X (idx, tripleCoordEquiv m (rc.1, 1))
  | F4.w2 => MvPolynomial.X (idx, tripleCoordEquiv m (rc.1, 2))

theorem eval_rhoCoordPoly (m : ℕ) (t : F4) (idx : Fin (3 * m + 1)) (k : Fin (3 * m))
    (u : Fin (3 * m + 1) → E m) :
    MvPolynomial.eval (arrayCoordHomeomorph m u) (rhoCoordPoly m t idx k) =
      eCoordEquiv m (rho m t (u idx)) k := by
  set rc := (tripleCoordEquiv m).symm k
  have hsum : (u idx).1 rc.1 F4.z0 + (u idx).1 rc.1 F4.z1 +
      (u idx).1 rc.1 F4.w + (u idx).1 rc.1 F4.w2 = 0 := by
    have h := (u idx).2 rc.1
    rwa [F4.sum_univ_real] at h
  simp only [rhoCoordPoly]
  change MvPolynomial.eval (arrayCoordHomeomorph m u)
    (match (F4.nonzeroEquiv rc.2).1 + t with
      | F4.z0 =>
        -(MvPolynomial.X (idx, tripleCoordEquiv m (rc.1, 0)) +
          MvPolynomial.X (idx, tripleCoordEquiv m (rc.1, 1)) +
          MvPolynomial.X (idx, tripleCoordEquiv m (rc.1, 2)))
      | F4.z1 => MvPolynomial.X (idx, tripleCoordEquiv m (rc.1, 0))
      | F4.w => MvPolynomial.X (idx, tripleCoordEquiv m (rc.1, 1))
      | F4.w2 => MvPolynomial.X (idx, tripleCoordEquiv m (rc.1, 2))) =
    (u idx).1 rc.1 ((F4.nonzeroEquiv rc.2).1 + t)
  have hvar : ∀ (a : Fin 3),
      MvPolynomial.eval (arrayCoordHomeomorph m u)
        (MvPolynomial.X (idx, tripleCoordEquiv m (rc.1, a))) =
      (u idx).1 rc.1 (F4.nonzeroEquiv a).1 := by
    intro a
    rw [MvPolynomial.eval_X]
    change eCoordEquiv m (u idx) (tripleCoordEquiv m (rc.1, a)) = _
    simp [eCoordEquiv, eToGrid]
  cases hc : (F4.nonzeroEquiv rc.2).1 + t
  · simp only [map_neg, map_add, hvar]
    change -((u idx).1 rc.1 F4.z1 + (u idx).1 rc.1 F4.w + (u idx).1 rc.1 F4.w2) = (u idx).1 rc.1 F4.z0
    linarith
  · exact hvar 0
  · exact hvar 1
  · exact hvar 2

theorem isOpen_and_dense_array_poly {m : ℕ}
    (p : MvPolynomial (Fin (3 * m + 1) × Fin (3 * m)) ℝ)
    (hwit : ∃ u : Fin (3 * m + 1) → E m, MvPolynomial.eval (arrayCoordHomeomorph m u) p ≠ 0) :
    IsOpen { u : Fin (3 * m + 1) → E m | MvPolynomial.eval (arrayCoordHomeomorph m u) p ≠ 0 } ∧
    Dense { u : Fin (3 * m + 1) → E m | MvPolynomial.eval (arrayCoordHomeomorph m u) p ≠ 0 } := by
  have hp_ne : p ≠ 0 := by
    intro h0
    rcases hwit with ⟨u, hu⟩
    rw [h0, map_zero] at hu
    exact hu rfl
  have hopen := isOpen_mvPolynomial_ne_zero p
  have hdense := dense_mvPolynomial_ne_zero p hp_ne
  refine ⟨hopen.preimage (arrayCoordHomeomorph m).continuous, ?_⟩
  have himg : (arrayCoordHomeomorph m).symm '' { x | MvPolynomial.eval x p ≠ 0 } =
      { u | MvPolynomial.eval (arrayCoordHomeomorph m u) p ≠ 0 } := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hu
      exact ⟨arrayCoordHomeomorph m u, hu, by simp⟩
  rw [← himg]
  exact (arrayCoordHomeomorph m).symm.surjective.denseRange.dense_image
    (arrayCoordHomeomorph m).symm.continuous hdense

/-- Unified density lemma for mixed `linDet` conditions (free rows from `w`, fixed linearly
independent rows from a regular array). -/
theorem isOpen_and_dense_mixed_linDet {m : ℕ}
    (isFree : Fin (3 * m) → Bool)
    (freeIdx : Fin (3 * m) → Fin (3 * m + 1))
    (freeTrans : Fin (3 * m) → F4)
    (fixedVec : Fin (3 * m) → E m)
    (hinj_free : ∀ i j, isFree i = true → isFree j = true → freeIdx i = freeIdx j → i = j)
    (hfixed_ind : ∀ w : Fin (3 * m) → ℝ,
      (∀ i, isFree i = true → w i = 0) → (∑ i, w i • fixedVec i = 0) → w = 0) :
    let rowOf (u : Fin (3 * m + 1) → E m) (i : Fin (3 * m)) : E m :=
      if isFree i then rho m (freeTrans i) (u (freeIdx i)) else fixedVec i
    IsOpen { u : Fin (3 * m + 1) → E m | linDet (rowOf u) ≠ 0 } ∧
    Dense { u : Fin (3 * m + 1) → E m | linDet (rowOf u) ≠ 0 } := by
  intro rowOf
  let Pmat : Matrix (Fin (3 * m)) (Fin (3 * m)) (MvPolynomial (Fin (3 * m + 1) × Fin (3 * m)) ℝ) :=
    fun i j =>
      if isFree i then rhoCoordPoly m (freeTrans i) (freeIdx i) j
      else MvPolynomial.C (eCoordEquiv m (fixedVec i) j)
  let p : MvPolynomial (Fin (3 * m + 1) × Fin (3 * m)) ℝ := Matrix.det Pmat
  have heval : ∀ u : Fin (3 * m + 1) → E m,
      MvPolynomial.eval (arrayCoordHomeomorph m u) p = linDet (rowOf u) := by
    intro u
    rw [show p = Matrix.det Pmat from rfl, RingHom.map_det, linDet]
    congr 1
    ext i j
    change MvPolynomial.eval (arrayCoordHomeomorph m u) (Pmat i j) = eCoordEquiv m (rowOf u i) j
    simp only [Pmat, rowOf]
    split_ifs
    · exact eval_rhoCoordPoly m (freeTrans i) (freeIdx i) j u
    · exact MvPolynomial.eval_C _
  have hset : { u : Fin (3 * m + 1) → E m | linDet (rowOf u) ≠ 0 } =
      { u : Fin (3 * m + 1) → E m | MvPolynomial.eval (arrayCoordHomeomorph m u) p ≠ 0 } := by
    ext u; simp [heval]
  rw [hset]
  apply isOpen_and_dense_array_poly p
  -- Extend the fixed rows to a full linearly independent family in `Fin (3m) → ℝ`.
  let F : Finset (Fin (3 * m)) := Finset.univ.filter (fun i => isFree i = false)
  have hF_ind : ∀ w : Fin (3 * m) → ℝ, (∀ i ∉ F, w i = 0) →
      (∑ i, w i • eCoordEquiv m (fixedVec i) = 0) → w = 0 := by
    intro w hw hsum
    apply hfixed_ind w (fun i hi => hw i (by simp [F, hi]))
    apply (eCoordEquiv m).injective
    rw [map_sum, map_zero]
    simpa [map_smul] using hsum
  obtain ⟨v', hv'_eq, hv'_ind⟩ := exists_complete_linIndep F (fun i => eCoordEquiv m (fixedVec i)) hF_ind
  let u : Fin (3 * m + 1) → E m := fun idx =>
    if h : ∃ i : Fin (3 * m), isFree i = true ∧ freeIdx i = idx then
      let i := Classical.choose h
      rho m (freeTrans i) ((eCoordEquiv m).symm (v' i))
    else 0
  refine ⟨u, ?_⟩
  rw [heval, linDet_ne_zero_iff_eq_zero]
  have hrow_eq : ∀ i : Fin (3 * m), eCoordEquiv m (rowOf u i) = v' i := by
    intro i
    simp only [rowOf]
    split_ifs with hf
    · have hex : ∃ j : Fin (3 * m), isFree j = true ∧ freeIdx j = freeIdx i := ⟨i, hf, rfl⟩
      have hch : Classical.choose hex = i :=
        hinj_free _ i (Classical.choose_spec hex).1 hf (Classical.choose_spec hex).2
      simp only [u, hex, ↓reduceDIte, hch, rho_invol, LinearEquiv.apply_symm_apply]
    · have hf0 : isFree i = false := Bool.eq_false_iff.mpr hf
      exact (hv'_eq i (by simp [F, hf0])).symm
  intro w hw
  apply hv'_ind w
  have h' := congrArg (eCoordEquiv m) hw
  rw [map_sum, map_zero] at h'
  simpa [map_smul, hrow_eq] using h'

/-- Unified density lemma for mixed `affDet` conditions (free rows from `w`, fixed affinely
independent rows from a regular array). -/
theorem isOpen_and_dense_mixed_affDet {m : ℕ}
    (isFree : Fin (3 * m + 1) → Bool)
    (freeIdx : Fin (3 * m + 1) → Fin (3 * m + 1))
    (freeTrans : Fin (3 * m + 1) → F4)
    (fixedVec : Fin (3 * m + 1) → E m)
    (hinj_free : ∀ i j, isFree i = true → isFree j = true → freeIdx i = freeIdx j → i = j)
    (hfixed_ind : ∀ w : Fin (3 * m + 1) → ℝ,
      (∀ i, isFree i = true → w i = 0) →
      (∑ i, w i = 0) → (∑ i, w i • fixedVec i = 0) → w = 0) :
    let rowOf (u : Fin (3 * m + 1) → E m) (i : Fin (3 * m + 1)) : E m :=
      if isFree i then rho m (freeTrans i) (u (freeIdx i)) else fixedVec i
    IsOpen { u : Fin (3 * m + 1) → E m | affDet (rowOf u) ≠ 0 } ∧
    Dense { u : Fin (3 * m + 1) → E m | affDet (rowOf u) ≠ 0 } := by
  intro rowOf
  let Pmat : Matrix (Fin (3 * m + 1)) (Fin (3 * m + 1))
      (MvPolynomial (Fin (3 * m + 1) × Fin (3 * m)) ℝ) :=
    fun i j =>
      Fin.cases (1 : MvPolynomial (Fin (3 * m + 1) × Fin (3 * m)) ℝ)
        (fun k =>
          if isFree i then rhoCoordPoly m (freeTrans i) (freeIdx i) k
          else MvPolynomial.C (eCoordEquiv m (fixedVec i) k)) j
  let p : MvPolynomial (Fin (3 * m + 1) × Fin (3 * m)) ℝ := Matrix.det Pmat
  have heval : ∀ u : Fin (3 * m + 1) → E m,
      MvPolynomial.eval (arrayCoordHomeomorph m u) p = affDet (rowOf u) := by
    intro u
    rw [show p = Matrix.det Pmat from rfl, RingHom.map_det, affDet]
    congr 1
    ext i j
    change MvPolynomial.eval (arrayCoordHomeomorph m u) (Pmat i j) =
      Fin.cons (α := fun _ => ℝ) (1 : ℝ) (eCoordEquiv m (rowOf u i)) j
    simp only [Pmat, rowOf]
    refine Fin.cases ?_ ?_ j
    · simp
    · intro k
      simp only [Fin.cases_succ, Fin.cons_succ]
      split_ifs
      · exact eval_rhoCoordPoly m (freeTrans i) (freeIdx i) k u
      · exact MvPolynomial.eval_C _
  have hset : { u : Fin (3 * m + 1) → E m | affDet (rowOf u) ≠ 0 } =
      { u : Fin (3 * m + 1) → E m | MvPolynomial.eval (arrayCoordHomeomorph m u) p ≠ 0 } := by
    ext u; simp [heval]
  rw [hset]
  apply isOpen_and_dense_array_poly p
  let F : Finset (Fin (3 * m + 1)) := Finset.univ.filter (fun i => isFree i = false)
  have hF_ind : ∀ w : Fin (3 * m + 1) → ℝ, (∀ i ∉ F, w i = 0) →
      (∑ i, w i = 0) → (∑ i, w i • eCoordEquiv m (fixedVec i) = 0) → w = 0 := by
    intro w hw hsum hvec
    apply hfixed_ind w (fun i hi => hw i (by simp [F, hi])) hsum
    apply (eCoordEquiv m).injective
    rw [map_sum, map_zero]
    simpa [map_smul] using hvec
  obtain ⟨v', hv'_eq, hv'_ind⟩ := exists_complete_affIndep F (fun i => eCoordEquiv m (fixedVec i)) hF_ind
  let u : Fin (3 * m + 1) → E m := fun idx =>
    if h : ∃ i : Fin (3 * m + 1), isFree i = true ∧ freeIdx i = idx then
      let i := Classical.choose h
      rho m (freeTrans i) ((eCoordEquiv m).symm (v' i))
    else 0
  refine ⟨u, ?_⟩
  rw [heval, affDet_ne_zero_iff_eq_zero]
  have hrow_eq : ∀ i : Fin (3 * m + 1), eCoordEquiv m (rowOf u i) = v' i := by
    intro i
    simp only [rowOf]
    split_ifs with hf
    · have hex : ∃ j : Fin (3 * m + 1), isFree j = true ∧ freeIdx j = freeIdx i := ⟨i, hf, rfl⟩
      have hch : Classical.choose hex = i :=
        hinj_free _ i (Classical.choose_spec hex).1 hf (Classical.choose_spec hex).2
      simp only [u, hex, ↓reduceDIte, hch, rho_invol, LinearEquiv.apply_symm_apply]
    · have hf0 : isFree i = false := Bool.eq_false_iff.mpr hf
      exact (hv'_eq i (by simp [F, hf0])).symm
  intro w hsum hw
  apply hv'_ind w hsum
  have h' := congrArg (eCoordEquiv m) hw
  rw [map_sum, map_zero] at h'
  simpa [map_smul, hrow_eq] using h'

/-- Regular arrays form an open dense subset of `(E m)^{3m + 1}` (Section 4). -/
theorem isOpen_and_dense_isRegular (m : ℕ) :
    IsOpen { u : Fin (3 * m + 1) → E m | IsRegular u } ∧
    Dense { u : Fin (3 * m + 1) → E m | IsRegular u } := by
  let U1 : (Fin (3 * m + 1) → F4) × Fin (3 * m + 1) → Set (Fin (3 * m + 1) → E m) :=
    fun ck => { u | linDet (fun i : Fin (3 * m) => rho m (ck.1 (ck.2.succAbove i)) (u (ck.2.succAbove i))) ≠ 0 }
  let U2 : (Fin (3 * m + 1) → F4) → Set (Fin (3 * m + 1) → E m) :=
    fun c => { u | affDet (fun j : Fin (3 * m + 1) => rho m (c j) (u j)) ≠ 0 }
  have h1 := dense_biInter_open (Finset.univ : Finset ((Fin (3 * m + 1) → F4) × Fin (3 * m + 1))) U1
    (fun ck _ =>
      (isOpen_and_dense_mixed_linDet (fun _ => true) (fun i => ck.2.succAbove i)
        (fun i => ck.1 (ck.2.succAbove i)) (fun _ => 0)
        (fun _ _ _ _ h => ck.2.succAbove_right_injective h)
        (fun w hw _ => funext fun i => hw i rfl)).1)
    (fun ck _ =>
      (isOpen_and_dense_mixed_linDet (fun _ => true) (fun i => ck.2.succAbove i)
        (fun i => ck.1 (ck.2.succAbove i)) (fun _ => 0)
        (fun _ _ _ _ h => ck.2.succAbove_right_injective h)
        (fun w hw _ => funext fun i => hw i rfl)).2)
  have h2 := dense_biInter_open (Finset.univ : Finset (Fin (3 * m + 1) → F4)) U2
    (fun c _ =>
      (isOpen_and_dense_mixed_affDet (fun _ => true) id c (fun _ => 0)
        (fun _ _ _ _ h => h)
        (fun w hw _ _ => funext fun i => hw i rfl)).1)
    (fun c _ =>
      (isOpen_and_dense_mixed_affDet (fun _ => true) id c (fun _ => 0)
        (fun _ _ _ _ h => h)
        (fun w hw _ _ => funext fun i => hw i rfl)).2)
  have heq : { u : Fin (3 * m + 1) → E m | IsRegular u } =
      (⋂ ck ∈ (Finset.univ : Finset ((Fin (3 * m + 1) → F4) × Fin (3 * m + 1))), U1 ck) ∩
      (⋂ c ∈ (Finset.univ : Finset (Fin (3 * m + 1) → F4)), U2 c) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ,
      forall_const, U1, U2, IsRegular]
    constructor
    · rintro ⟨hA, hB⟩; exact ⟨fun ⟨c, k⟩ => hA c k, hB⟩
    · rintro ⟨hA, hB⟩; exact ⟨fun c k => hA (c, k), hB⟩
  rw [heq]
  exact ⟨h1.1.inter h2.1, h1.2.inter_of_isOpen_left h2.2 h1.1⟩

/-! ### 4. Elementary 1D simplex/line even-parity lemma -/

/-- General position for `3m + 2` vectors in `E m`: every `3m` vectors are linearly independent
and every `3m + 1` vectors are affinely independent. -/
def PairStepRegular {m : ℕ} (v : Fin (3 * m + 2) → E m) : Prop :=
  (∀ (k1 : Fin (3 * m + 2)) (k2 : Fin (3 * m + 1)),
    linDet (fun i : Fin (3 * m) => v (k1.succAbove (k2.succAbove i))) ≠ 0) ∧
  (∀ (k : Fin (3 * m + 2)),
    affDet (fun i : Fin (3 * m + 1) => v (k.succAbove i)) ≠ 0)

/-- Any zero combination of `v : Fin (3m + 2) → E m` under `PairStepRegular` that vanishes at
two distinct indices must be identically zero. -/
private theorem pairStep_linIndep_two_zeros {m : ℕ} {v : Fin (3 * m + 2) → E m}
    (hreg : PairStepRegular v) {k1 k2 : Fin (3 * m + 2)} (hne : k1 ≠ k2)
    {w : Fin (3 * m + 2) → ℝ} (hw1 : w k1 = 0) (hw2 : w k2 = 0)
    (hsum : ∑ r, w r • v r = 0) : w = 0 := by
  obtain ⟨j2, hj2⟩ := Fin.exists_succAbove_eq hne.symm
  have hdet := hreg.1 k1 j2
  rw [linDet_ne_zero_iff_eq_zero] at hdet
  have hsub_sum : ∑ i : Fin (3 * m), w (k1.succAbove (j2.succAbove i)) •
      v (k1.succAbove (j2.succAbove i)) = 0 := by
    rw [Fin.sum_univ_succAbove (fun r => w r • v r) k1, hw1, zero_smul, zero_add] at hsum
    rw [Fin.sum_univ_succAbove (fun r => w (k1.succAbove r) • v (k1.succAbove r)) j2,
      hj2, hw2, zero_smul, zero_add] at hsum
    exact hsum
  have h0 := hdet (fun i => w (k1.succAbove (j2.succAbove i))) hsub_sum
  funext r
  by_cases hr1 : r = k1
  · exact hr1 ▸ hw1
  · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hr1
    by_cases hs2 : s = j2
    · exact hs2 ▸ hj2 ▸ hw2
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hs2
      exact congrFun h0 i

/-- Any zero-sum zero combination of `v : Fin (3m + 2) → E m` under `PairStepRegular` that
vanishes at even one index must be identically zero. -/
private theorem pairStep_affIndep_one_zero {m : ℕ} {v : Fin (3 * m + 2) → E m}
    (hreg : PairStepRegular v) {k : Fin (3 * m + 2)}
    {w : Fin (3 * m + 2) → ℝ} (hwk : w k = 0)
    (hsum1 : ∑ r, w r = 0) (hsumv : ∑ r, w r • v r = 0) : w = 0 := by
  have hdet := hreg.2 k
  rw [affDet_ne_zero_iff_eq_zero] at hdet
  rw [Fin.sum_univ_succAbove (fun r => w r) k, hwk, zero_add] at hsum1
  rw [Fin.sum_univ_succAbove (fun r => w r • v r) k, hwk, zero_smul, zero_add] at hsumv
  have h0 := hdet (fun i => w (k.succAbove i)) hsum1 hsumv
  funext r
  by_cases hr : r = k
  · exact hr ▸ hwk
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hr
    exact congrFun h0 i

/-- **1D simplex/line even-parity lemma**: For any `3m + 2` vectors in `E m` satisfying
`PairStepRegular v`, the number of omitted indices `k : Fin (3m + 2)` such that
`0 ∈ convexHull ℝ (range (v ∘ k.succAbove))` is even (in fact `0` or `2`). -/
theorem even_card_zero_mem_convexHull_omit {m : ℕ} {v : Fin (3 * m + 2) → E m}
    (hreg : PairStepRegular v)
    [DecidablePred (fun k : Fin (3 * m + 2) =>
      (0 : E m) ∈ convexHull ℝ (Set.range (fun i : Fin (3 * m + 1) => v (k.succAbove i))))] :
    Even (Finset.univ.filter (fun k : Fin (3 * m + 2) =>
      (0 : E m) ∈ convexHull ℝ (Set.range (fun i : Fin (3 * m + 1) => v (k.succAbove i))))).card := by
  let P (k : Fin (3 * m + 2)) : Prop :=
    (0 : E m) ∈ convexHull ℝ (Set.range (fun i : Fin (3 * m + 1) => v (k.succAbove i)))
  let S_zero : Finset (Fin (3 * m + 2)) := Finset.univ.filter P
  change Even S_zero.card
  -- Helper: `P k` iff there exists a convex combination supported outside `k`.
  have hP_iff : ∀ k, P k ↔ ∃ w : Fin (3 * m + 2) → ℝ,
      w k = 0 ∧ (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧ (∑ r, w r • v r = 0) := by
    intro k
    rw [show P k ↔ (0 : E m) ∈ convexHull ℝ (Set.range (fun i : Fin (3 * m + 1) => v (k.succAbove i))) from Iff.rfl,
      mem_convexHull_range_iff_exists_weights]
    constructor
    · rintro ⟨u, hu0, hu1, huv⟩
      let w : Fin (3 * m + 2) → ℝ := fun r =>
        if h : r = k then 0 else u (Classical.choose (Fin.exists_succAbove_eq h))
      have hw_succ : ∀ i : Fin (3 * m + 1), w (k.succAbove i) = u i := by
        intro i
        have hne : k.succAbove i ≠ k := Fin.succAbove_ne k i
        simp only [w, hne, ↓reduceDIte]
        have hch : Classical.choose (Fin.exists_succAbove_eq hne) = i :=
          k.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))
        rw [hch]
      refine ⟨w, by simp [w], fun r => ?_, ?_, ?_⟩
      · by_cases hr : r = k
        · simp [w, hr]
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hr
          rw [hw_succ i]; exact hu0 i
      · rw [Fin.sum_univ_succAbove w k]
        simp only [w, ↓reduceDIte, zero_add]
        have : ∑ i : Fin (3 * m + 1),
            (if h : k.succAbove i = k then 0 else u (Classical.choose (Fin.exists_succAbove_eq h))) =
            ∑ i : Fin (3 * m + 1), u i :=
          Finset.sum_congr rfl fun i _ => hw_succ i
        rw [this, hu1]
      · rw [Fin.sum_univ_succAbove (fun r => w r • v r) k]
        simp only [w, ↓reduceDIte, zero_smul, zero_add]
        have : ∑ i : Fin (3 * m + 1),
            (if h : k.succAbove i = k then 0 else u (Classical.choose (Fin.exists_succAbove_eq h))) •
              v (k.succAbove i) = ∑ i : Fin (3 * m + 1), u i • v (k.succAbove i) :=
          Finset.sum_congr rfl fun i _ => congrArg (· • v (k.succAbove i)) (hw_succ i)
        rw [this, huv]
    · rintro ⟨w, hwk, hw0, hw1, hwv⟩
      refine ⟨fun i => w (k.succAbove i), fun i => hw0 _, ?_, ?_⟩
      · rw [Fin.sum_univ_succAbove w k, hwk, zero_add] at hw1; exact hw1
      · rw [Fin.sum_univ_succAbove (fun r => w r • v r) k, hwk, zero_smul, zero_add] at hwv; exact hwv
  by_cases hempty : S_zero = ∅
  · rw [hempty, Finset.card_empty]; exact ⟨0, rfl⟩
  · obtain ⟨k0, hk0⟩ := Finset.ne_empty_iff_nonempty.mp hempty
    have hPk0 : P k0 := (Finset.mem_filter.mp hk0).2
    rcases (hP_iff k0).mp hPk0 with ⟨lam, hlam_k0, hlam_nn, hlam_sum, hlam_vec⟩
    -- Every `r ≠ k0` has strictly positive weight `0 < lam r`.
    have hlam_pos : ∀ r, r ≠ k0 → 0 < lam r := by
      intro r hr
      refine lt_of_le_of_ne (hlam_nn r) (fun h0 => ?_)
      have hzero := pairStep_linIndep_two_zeros hreg hr h0.symm hlam_k0 hlam_vec
      have : (∑ j, lam j) = 0 := by simp [hzero]
      linarith
    -- Construct a nontrivial affine dependence `d ≠ 0` with `∑ d = 0` and `∑ d • v = 0`.
    let M : (Fin (3 * m + 2) → ℝ) →ₗ[ℝ] (Fin (3 * m + 1) → ℝ) :=
      { toFun := fun d => Fin.cons (∑ r, d r) (∑ r, d r • eCoordEquiv m (v r))
        map_add' := fun d1 d2 => by
          funext j
          refine Fin.cases ?_ ?_ j
          · simp [Finset.sum_add_distrib]
          · intro k; simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a d => by
          funext j
          refine Fin.cases ?_ ?_ j
          · simp [Finset.mul_sum]
          · intro k; simp [mul_assoc, Finset.mul_sum] }
    have hker_ne_bot : LinearMap.ker M ≠ ⊥ := by
      intro hbot
      have hrn := LinearMap.finrank_range_add_finrank_ker M
      rw [hbot, finrank_bot, add_zero] at hrn
      have hdom : Module.finrank ℝ (Fin (3 * m + 2) → ℝ) = 3 * m + 2 := by
        rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin (3 * m + 2))), Fintype.card_fin]
      have hcod : Module.finrank ℝ (Fin (3 * m + 1) → ℝ) = 3 * m + 1 := by
        rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin (3 * m + 1))), Fintype.card_fin]
      have hle : Module.finrank ℝ (LinearMap.range M) ≤ Module.finrank ℝ (Fin (3 * m + 1) → ℝ) :=
        Submodule.finrank_le _
      omega
    obtain ⟨d0, hd0_ker, hd0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
    have hd0_props : (∑ r, d0 r = 0) ∧ (∑ r, d0 r • v r = 0) := by
      have h0 : M d0 = 0 := hd0_ker
      refine ⟨?_, ?_⟩
      · have := congrFun h0 0; simpa [M] using this
      · apply (eCoordEquiv m).injective
        rw [map_sum, map_zero]
        funext k
        have := congrFun h0 k.succ
        simpa [M, map_smul] using this
    have hd0_k0_ne : d0 k0 ≠ 0 := fun h0 =>
      hd0_ne (pairStep_affIndep_one_zero hreg h0 hd0_props.1 hd0_props.2)
    -- Orient `d` so `0 < d k0`.
    let d : Fin (3 * m + 2) → ℝ := if 0 < d0 k0 then d0 else -d0
    have hd_sum : ∑ r, d r = 0 := by
      simp only [d]; split_ifs
      · exact hd0_props.1
      · simp [hd0_props.1]
    have hd_vec : ∑ r, d r • v r = 0 := by
      simp only [d]; split_ifs
      · exact hd0_props.2
      · have hneg : ∑ r, (-d0) r • v r = -(∑ r, d0 r • v r) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => neg_smul (d0 r) (v r)
        rw [hneg, hd0_props.2, neg_zero]
    have hd_k0_pos : 0 < d k0 := by
      simp only [d]; split_ifs with h
      · exact h
      · have hlt : d0 k0 < 0 := lt_of_le_of_ne (not_lt.mp h) hd0_k0_ne
        simp; linarith
    have hd_all_ne : ∀ r, d r ≠ 0 := by
      intro r hr
      have hzero := pairStep_affIndep_one_zero hreg hr hd_sum hd_vec
      have : d k0 = 0 := congrFun hzero k0
      linarith
    -- Every affine relation `w` is a scalar multiple of `d`!
    have hker_span : ∀ w : Fin (3 * m + 2) → ℝ,
        (∑ r, w r = 0) → (∑ r, w r • v r = 0) →
        ∃ t : ℝ, w = t • d := by
      intro w hws hwv
      let t := w k0 / d k0
      refine ⟨t, ?_⟩
      have hdiff0 : (w - t • d) k0 = 0 := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t]
        field_simp [ne_of_gt hd_k0_pos]; ring
      have hdiff_s : ∑ r, (w - t • d) r = 0 := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hws, hd_sum, mul_zero, sub_zero]
      have hdiff_v : ∑ r, (w - t • d) r • v r = 0 := by
        have hrew : ∑ r, (w - t • d) r • v r = (∑ r, w r • v r) - t • (∑ r, d r • v r) := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => by
            rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul (w r) (t * d r) (v r), mul_smul]
        rw [hrew, hwv, hd_vec, smul_zero, sub_zero]
      exact sub_eq_zero.mp (pairStep_affIndep_one_zero hreg hdiff0 hdiff_s hdiff_v)
    -- Collect indices `N = { r | d r < 0 }`; `N` is nonempty since `∑ d = 0` and `d k0 > 0`.
    let N : Finset (Fin (3 * m + 2)) := Finset.univ.filter (fun r => d r < 0)
    have hN_ne : N.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have hge : ∀ r, 0 ≤ d r := fun r => by
        by_contra hlt
        have hm : r ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩
        rw [hem] at hm; exact Finset.notMem_empty _ hm
      have hpos_sum : 0 < ∑ r, d r := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
        have hrest : 0 ≤ ∑ r ∈ Finset.univ.erase k0, d r := Finset.sum_nonneg fun r _ => hge r
        linarith
      linarith
    -- Pick `k1 ∈ N` minimizing `-lam r / d r`.
    obtain ⟨k1, hk1_N, hk1_min⟩ := Finset.exists_min_image N (fun r => -lam r / d r) hN_ne
    have hdk1_neg : d k1 < 0 := (Finset.mem_filter.mp hk1_N).2
    have hk1_ne_k0 : k1 ≠ k0 := fun h => by rw [h] at hdk1_neg; linarith
    set tStar : ℝ := -lam k1 / d k1
    have htStar_pos : 0 < tStar :=
      div_pos_of_neg_of_neg (neg_lt_zero.mpr (hlam_pos k1 hk1_ne_k0)) hdk1_neg
    -- Show `k1 ∈ S_zero` via `mu = lam + tStar • d`.
    have hk1_in : k1 ∈ S_zero := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP_iff k1).mpr ⟨lam + tStar • d, ?_, ?_, ?_, ?_⟩⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tStar]
        field_simp [ne_of_lt hdk1_neg]; ring
      · intro r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hdr : d r < 0
        · have hrN : r ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdr⟩
          have hle : tStar ≤ -lam r / d r := hk1_min r hrN
          have hmul : (-lam r / d r) * d r ≤ tStar * d r := mul_le_mul_of_nonpos_right hle (le_of_lt hdr)
          have hsimp : (-lam r / d r) * d r = -lam r := by field_simp [ne_of_lt hdr]
          linarith
        · have hge : 0 ≤ d r := not_lt.mp hdr
          nlinarith [hlam_nn r]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hlam_sum, hd_sum, mul_zero, add_zero]
      · simp only [Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib,
          smul_eq_mul, mul_smul, ← Finset.smul_sum, hlam_vec, hd_vec, smul_zero, add_zero]
    -- Show `S_zero = {k0, k1}`!
    have hS_eq : S_zero = {k0, k1} := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hk
        rcases (hP_iff k).mp (Finset.mem_filter.mp hk).2 with ⟨nu, hnu_k, hnu_nn, hnu_sum, hnu_vec⟩
        have hdiff_s : ∑ r, (nu - lam) r = 0 := by
          simp only [Pi.sub_apply, Finset.sum_sub_distrib, hnu_sum, hlam_sum, sub_self]
        have hdiff_v : ∑ r, (nu - lam) r • v r = 0 := by
          have hrew : ∑ r, (nu - lam) r • v r = (∑ r, nu r • v r) - (∑ r, lam r • v r) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => sub_smul (nu r) (lam r) (v r)
          rw [hrew, hnu_vec, hlam_vec, sub_self]
        obtain ⟨t, ht⟩ := hker_span (nu - lam) hdiff_s hdiff_v
        have hnu_eq : ∀ r, nu r = lam r + t * d r := fun r => by
          have h := congrFun ht r
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
          linarith
        have ht_ge0 : 0 ≤ t := by
          have h0 := hnu_nn k0
          rw [hnu_eq k0, hlam_k0, zero_add] at h0
          nlinarith
        have ht_le : t ≤ tStar := by
          have h1 := hnu_nn k1
          rw [hnu_eq k1] at h1
          have htStar_mul : tStar * d k1 = -lam k1 := by
            simp only [tStar]; field_simp [ne_of_lt hdk1_neg]
          nlinarith
        by_cases ht0 : t = 0
        · left
          by_contra hne
          have hpos := hlam_pos k hne
          have := hnu_eq k
          rw [ht0, zero_mul, add_zero, hnu_k] at this
          linarith
        · by_cases ht1 : t = tStar
          · right
            by_contra hne
            -- Both `k` and `k1` have zero weight in `nu = lam + tStar • d`, contradicting `PairStepRegular`!
            have hnu_k1 : nu k1 = 0 := by
              rw [hnu_eq k1, ht1]
              simp only [tStar]; field_simp [ne_of_lt hdk1_neg]; ring
            have hzero := pairStep_linIndep_two_zeros hreg hne hnu_k hnu_k1 hnu_vec
            have : ∑ r, nu r = 0 := by simp [hzero]
            linarith
          · -- Strictly `0 < t < tStar`, so every `nu r > 0`, contradicting `nu k = 0`!
            exfalso
            have ht_pos : 0 < t := lt_of_le_of_ne ht_ge0 (Ne.symm ht0)
            have ht_lt : t < tStar := lt_of_le_of_ne ht_le ht1
            have hnu_k_pos : 0 < nu k := by
              rw [hnu_eq k]
              rcases lt_or_gt_of_ne (hd_all_ne k) with hdk_neg | hdk_pos
              · have hkN : k ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdk_neg⟩
                have hle : tStar ≤ -lam k / d k := hk1_min k hkN
                have hlt' : t < -lam k / d k := lt_of_lt_of_le ht_lt hle
                have hmul : (-lam k / d k) * d k < t * d k := mul_lt_mul_of_neg_right hlt' hdk_neg
                have hsimp : (-lam k / d k) * d k = -lam k := by field_simp [ne_of_lt hdk_neg]
                linarith
              · nlinarith [hlam_nn k]
            linarith
      · rintro (rfl | rfl)
        · exact hk0
        · exact hk1_in
    rw [hS_eq, Finset.card_pair hk1_ne_k0.symm]
    exact even_two

/-! ### 5. Single-index replacement, auxiliary-array bridge, and Lemma 4.1 (`lem:replace`) -/

/-- Replacing index `i0` in `u` by `w0` gives `Function.update u i0 w0`. -/
def PairReplaceAdmissible {m : ℕ} (u : Fin (3 * m + 1) → E m) (i0 : Fin (3 * m + 1)) (w0 : E m) : Prop :=
  ∀ c : Fin (3 * m) → F4,
    PairStepRegular (Fin.snoc (fun j : Fin (3 * m + 1) => rho m (rootExt c j) (u j))
      (rho m (rootExt c i0) w0))

/-- In `F_4` (characteristic 2), summing `if P k then 1 else 0` over `k` equals `0` whenever
`|{ k | P k }|` is even. -/
private theorem sum_ind_eq_zero_of_even {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (heven : Even (Finset.univ.filter P).card) :
    (∑ k : α, if P k then (1 : F4) else 0) = 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rcases heven with ⟨r, hr⟩
  have hcast : (((Finset.univ.filter P).card : ℕ) : F4) = ((r + r : ℕ) : F4) := by rw [hr]
  rw [hcast, Nat.cast_add, F4.add_self]

/-- Single-index parity replacement step (first two paragraphs of proof of Lemma 4.1). -/
theorem parity_replace_single {m : ℕ} (hm : 1 ≤ m)
    {u : Fin (3 * m + 1) → E m} {i0 : Fin (3 * m + 1)} {w0 : E m}
    (hadm : PairReplaceAdmissible u i0 w0)
    (W : (Fin (3 * m) → F4) → F4)
    (hcoord : ∀ (j : Fin (3 * m)) (c : Fin (3 * m) → F4), ∑ x : F4, W (Function.update c j x) = 0)
    (horbit : ∀ c : Fin (3 * m) → F4, ∑ t : F4, W (fun j => c j + t) = 0) :
    ∑ c : Fin (3 * m) → F4, hInd u c * W c =
    ∑ c : Fin (3 * m) → F4, hInd (Function.update u i0 w0) c * W c := by
  classical
  let v (c : Fin (3 * m) → F4) : Fin (3 * m + 2) → E m :=
    Fin.snoc (fun j : Fin (3 * m + 1) => rho m (rootExt c j) (u j)) (rho m (rootExt c i0) w0)
  let ind (c : Fin (3 * m) → F4) (k : Fin (3 * m + 2)) : F4 :=
    if (0 : E m) ∈ convexHull ℝ (Set.range (fun i : Fin (3 * m + 1) => v c (k.succAbove i)))
    then 1 else 0
  -- For every `c`, `∑ k, ind c k = 0` in `F_4` by the 1D simplex/line parity lemma.
  have hsum_zero : ∑ c : Fin (3 * m) → F4, (∑ k : Fin (3 * m + 2), ind c k) * W c = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    have hk0 : ∑ k : Fin (3 * m + 2), ind c k = 0 :=
      sum_ind_eq_zero_of_even _ (even_card_zero_mem_convexHull_omit (hadm c))
    rw [hk0, zero_mul]
  -- Swap sums over `c` and `k`.
  have hswap : ∑ k : Fin (3 * m + 2), ∑ c : Fin (3 * m) → F4, ind c k * W c = 0 := by
    rw [Finset.sum_comm]
    simpa [Finset.sum_mul] using hsum_zero
  -- Evaluate each `k : Fin (3m + 2)`!
  -- 1. `k = Fin.last (3 * m + 1)` omits `w0`, leaving `u`.
  have hk_last : ∀ c, ind c (Fin.last (3 * m + 1)) = hInd u c := by
    intro c
    simp only [ind, hInd, Qualifies]
    congr 2
    have hfun : (fun i : Fin (3 * m + 1) => v c ((Fin.last (3 * m + 1)).succAbove i)) =
        (fun i : Fin (3 * m + 1) => rho m (rootExt c i) (u i)) := by
      funext i
      simp [v, Fin.succAbove_last]
    rw [hfun]
  -- 2. `k = i0.castSucc` omits `u i0`, leaving `Function.update u i0 w0` (up to index permutation).
  have hk_i0 : ∀ c, ind c i0.castSucc = hInd (Function.update u i0 w0) c := by
    intro c
    simp only [ind, hInd, Qualifies]
    congr 2
    have hrange : Set.range (fun i : Fin (3 * m + 1) => v c (i0.castSucc.succAbove i)) =
        Set.range (fun j : Fin (3 * m + 1) => rho m (rootExt c j) (Function.update u i0 w0 j)) := by
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i0.castSucc.succAbove i = Fin.last (3 * m + 1)
        · refine ⟨i0, ?_⟩
          rw [hi, Function.update_self]
          simp [v]
        · obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hi
          have hji0 : j ≠ i0 := fun h =>
            Fin.succAbove_ne i0.castSucc i (hj.symm.trans (congrArg Fin.castSucc h))
          refine ⟨j, ?_⟩
          rw [← hj, Function.update_of_ne hji0]
          simp [v]
      · rintro ⟨j, rfl⟩
        by_cases hji0 : j = i0
        · subst hji0
          obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Fin.castSucc_ne_last j).symm
          refine ⟨i, ?_⟩
          rw [hi, Function.update_self]
          simp [v]
        · have hne : j.castSucc ≠ i0.castSucc := fun h => hji0 (Fin.castSucc_inj.mp h)
          obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
          refine ⟨i, ?_⟩
          rw [hi, Function.update_of_ne hji0]
          simp [v]
    rw [hrange]
  -- 3. Any `k = j.succ.castSucc` with `j.succ ≠ i0`: independent of `c j`, so vanishes by `hcoord`.
  have hk_other_nonroot : ∀ j : Fin (3 * m), j.succ ≠ i0 →
      ∑ c : Fin (3 * m) → F4, ind c j.succ.castSucc * W c = 0 := by
    intro j hj
    have hind_indep : ∀ (c : Fin (3 * m) → F4) (x : F4),
        ind (Function.update c j x) j.succ.castSucc = ind c j.succ.castSucc := by
      intro c x
      simp only [ind]
      congr 2
      have hfun : (fun i : Fin (3 * m + 1) =>
            v (Function.update c j x) (j.succ.castSucc.succAbove i)) =
          (fun i : Fin (3 * m + 1) => v c (j.succ.castSucc.succAbove i)) := by
        funext i
        by_cases hi : j.succ.castSucc.succAbove i = Fin.last (3 * m + 1)
        · rw [hi]; simp only [v, Fin.snoc_last]
          congr 1
          have hrt : ∀ (k : Fin (3 * m + 1)), j.succ ≠ k →
              rootExt (Function.update c j x) k = rootExt c k := fun k =>
            Fin.cases (motive := fun k => j.succ ≠ k → rootExt (Function.update c j x) k = rootExt c k)
              (fun _ => rfl)
              (fun r hr => by
                have hrj : r ≠ j := fun h => hr (by rw [h])
                simp [rootExt, Function.update_of_ne hrj]) k
          exact congrArg (rho m) (hrt i0 hj)
        · obtain ⟨l, hl⟩ := Fin.eq_castSucc_of_ne_last hi
          have hlj : l ≠ j.succ := fun h =>
            Fin.succAbove_ne j.succ.castSucc i (hl.symm.trans (congrArg Fin.castSucc h))
          rw [← hl]; simp only [v, Fin.snoc_castSucc]
          congr 1
          have hrt : ∀ (k : Fin (3 * m + 1)), k ≠ j.succ →
              rootExt (Function.update c j x) k = rootExt c k := fun k =>
            Fin.cases (motive := fun k => k ≠ j.succ → rootExt (Function.update c j x) k = rootExt c k)
              (fun _ => rfl)
              (fun r hr => by
                have hrj : r ≠ j := fun h => hr (congrArg Fin.succ h)
                simp [rootExt, Function.update_of_ne hrj]) k
          exact congrArg (rho m) (hrt l hlj)
      rw [hfun]
    -- Group sum by fixing coordinate `j` to `0` and summing `x : F_4` via `Function.update c j x`.
    -- Even simpler: `∑ c, f c = ∑ c' : Fin (3m) → F4 with c' j = 0, ∑ x : F4, f (update c' j x)`.
    let fib0 : Finset (Fin (3 * m) → F4) := Finset.univ.filter (fun c => c j = 0)
    have hdecomp : ∑ c : Fin (3 * m) → F4, ind c j.succ.castSucc * W c =
        ∑ c0 ∈ fib0, ∑ x : F4, ind (Function.update c0 j x) j.succ.castSucc * W (Function.update c0 j x) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun c _ => ⟨Function.update c j 0, c j⟩) ?_ ?_ ?_ ?_
      · intro c _
        simp [fib0]
      · intro c1 _ c2 _ heq
        simp only [Sigma.mk.inj_iff] at heq
        rcases heq with ⟨hupd, hxj⟩
        have hxj' : c1 j = c2 j := eq_of_heq hxj
        funext r
        by_cases hr : r = j
        · exact hr ▸ hxj'
        · have := congrFun hupd r
          simpa [hr] using this
      · rintro ⟨c0, x⟩ hmem
        simp only [Finset.mem_sigma, Finset.mem_univ, and_true, fib0, Finset.mem_filter, true_and] at hmem
        refine ⟨Function.update c0 j x, Finset.mem_univ _, ?_⟩
        refine Sigma.ext ?_ (heq_of_eq (Function.update_self j x c0))
        funext r
        by_cases hr : r = j
        · subst hr; simp [hmem]
        · simp [hr]
      · intro c _
        have hupd : Function.update (Function.update c j 0) j (c j) = c := by
          funext r; by_cases hr : r = j <;> simp [hr]
        rw [hupd]
    rw [hdecomp]
    refine Finset.sum_eq_zero fun c0 _ => ?_
    simp_rw [hind_indep c0, ← Finset.mul_sum, hcoord j c0, mul_zero]
  -- 4. `k = (0 : Fin (3 * m + 1)).castSucc` when `i0 ≠ 0`: invariant under `c ↦ c + t`, vanishes by `horbit`.
  have hk_root : i0 ≠ 0 → ∑ c : Fin (3 * m) → F4, ind c (0 : Fin (3 * m + 1)).castSucc * W c = 0 := by
    intro hi0_ne0
    have hind_orbit : ∀ (c : Fin (3 * m) → F4) (t : F4),
        ind (fun r => c r + t) (0 : Fin (3 * m + 1)).castSucc =
        ind c (0 : Fin (3 * m + 1)).castSucc := by
      intro c t
      simp only [ind]
      have hfun : (fun i : Fin (3 * m + 1) =>
            v (fun r => c r + t) ((0 : Fin (3 * m + 1)).castSucc.succAbove i)) =
          (fun i : Fin (3 * m + 1) =>
            rho m t (v c ((0 : Fin (3 * m + 1)).castSucc.succAbove i))) := by
        funext i
        by_cases hi : (0 : Fin (3 * m + 1)).castSucc.succAbove i = Fin.last (3 * m + 1)
        · rw [hi]; simp only [v, Fin.snoc_last, rho_add]
          have hrt : rootExt (fun r => c r + t) i0 = t + rootExt c i0 := by
            obtain ⟨i0', rfl⟩ := Fin.exists_succ_eq.mpr hi0_ne0
            simp [rootExt, add_comm]
          rw [hrt]
        · obtain ⟨l, hl⟩ := Fin.eq_castSucc_of_ne_last hi
          have hl0 : l ≠ 0 := fun h =>
            Fin.succAbove_ne (0 : Fin (3 * m + 1)).castSucc i (hl.symm.trans (congrArg Fin.castSucc h))
          rw [← hl]; simp only [v, Fin.snoc_castSucc, rho_add]
          obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.mpr hl0
          simp [rootExt, add_comm]
      have hiff : ((0 : E m) ∈ convexHull ℝ (Set.range (fun i : Fin (3 * m + 1) =>
            v (fun r => c r + t) ((0 : Fin (3 * m + 1)).castSucc.succAbove i)))) ↔
          ((0 : E m) ∈ convexHull ℝ (Set.range (fun i : Fin (3 * m + 1) =>
            v c ((0 : Fin (3 * m + 1)).castSucc.succAbove i)))) := by
        rw [hfun]
        have hrange : Set.range (fun i : Fin (3 * m + 1) =>
              rho m t (v c ((0 : Fin (3 * m + 1)).castSucc.succAbove i))) =
            (rho m t).toLinearMap '' Set.range (fun i : Fin (3 * m + 1) =>
              v c ((0 : Fin (3 * m + 1)).castSucc.succAbove i)) := by
          ext x; simp
        rw [hrange]
        constructor
        · intro h0
          have h1 := LinearMap.image_convexHull (rho m t).toLinearMap
            (Set.range (fun i : Fin (3 * m + 1) => v c ((0 : Fin (3 * m + 1)).castSucc.succAbove i)))
          rw [← h1] at h0
          rcases h0 with ⟨y, hy, hy0⟩
          have hy_eq : y = 0 := (rho m t).injective (by simpa using hy0)
          rwa [hy_eq] at hy
        · intro h0
          have h1 := LinearMap.image_convexHull (rho m t).toLinearMap
            (Set.range (fun i : Fin (3 * m + 1) => v c ((0 : Fin (3 * m + 1)).castSucc.succAbove i)))
          rw [← h1]
          exact ⟨0, h0, map_zero _⟩
      simp only [hiff]
    -- Since `3 * m ≥ 3 ≥ 1`, index `0 : Fin (3 * m)` exists; group into orbits `{ c0 + t | c0 0 = 0 }`.
    let idx0 : Fin (3 * m) := ⟨0, by omega⟩
    let orbRep : Finset (Fin (3 * m) → F4) := Finset.univ.filter (fun c => c idx0 = 0)
    have hdecomp : ∑ c : Fin (3 * m) → F4, ind c (0 : Fin (3 * m + 1)).castSucc * W c =
        ∑ c0 ∈ orbRep, ∑ t : F4,
          ind (fun r => c0 r + t) (0 : Fin (3 * m + 1)).castSucc * W (fun r => c0 r + t) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun c _ => ⟨fun r => c r + c idx0, c idx0⟩) ?_ ?_ ?_ ?_
      · intro c _
        simp [orbRep]
      · intro c1 _ c2 _ heq
        simp only [Sigma.mk.inj_iff] at heq
        rcases heq with ⟨hsh, ht⟩
        have ht' : c1 idx0 = c2 idx0 := eq_of_heq ht
        funext r
        have hr := congrFun hsh r
        rw [ht'] at hr
        calc c1 r = c1 r + (c2 idx0 + c2 idx0) := by rw [F4.add_self, add_zero]
          _ = (c1 r + c2 idx0) + c2 idx0 := by rw [add_assoc]
          _ = (c2 r + c2 idx0) + c2 idx0 := by rw [hr]
          _ = c2 r := by rw [add_assoc, F4.add_self, add_zero]
      · rintro ⟨c0, t⟩ hmem
        simp only [Finset.mem_sigma, Finset.mem_univ, and_true, orbRep, Finset.mem_filter, true_and] at hmem
        refine ⟨fun r => c0 r + t, Finset.mem_univ _, ?_⟩
        refine Sigma.ext ?_ (heq_of_eq (by simp [hmem]))
        funext r
        dsimp only
        rw [hmem, zero_add, add_assoc, F4.add_self, add_zero]
      · intro c _
        have heq : (fun r => (c r + c idx0) + c idx0) = c := by
          funext r; rw [add_assoc, F4.add_self, add_zero]
        rw [heq]
    rw [hdecomp]
    refine Finset.sum_eq_zero fun c0 _ => ?_
    simp_rw [hind_orbit c0, ← Finset.mul_sum, horbit c0, mul_zero]
  -- Extract the two surviving terms `k = Fin.last` and `k = i0.castSucc` from `hswap`!
  have hne_pair : i0.castSucc ≠ Fin.last (3 * m + 1) := Fin.castSucc_ne_last i0
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last (3 * m + 1))),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_pair, Finset.mem_univ _⟩)] at hswap
  have hrest : ∑ k ∈ (Finset.univ.erase (Fin.last (3 * m + 1))).erase i0.castSucc,
      ∑ c : Fin (3 * m) → F4, ind c k * W c = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_ne_i0 : k ≠ i0.castSucc := Finset.ne_of_mem_erase hk
    have hk_ne_last : k ≠ Fin.last (3 * m + 1) := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    obtain ⟨l, rfl⟩ := Fin.eq_castSucc_of_ne_last hk_ne_last
    have hli0 : l ≠ i0 := fun h => hk_ne_i0 (congrArg Fin.castSucc h)
    refine Fin.cases ?_ ?_ l hli0
    · intro h0_ne; exact hk_root h0_ne.symm
    · intro j hj; exact hk_other_nonroot j hj
  rw [hrest, add_zero] at hswap
  simp_rw [hk_last, hk_i0] at hswap
  set S1 := ∑ c : Fin (3 * m) → F4, hInd u c * W c
  set S2 := ∑ c : Fin (3 * m) → F4, hInd (Function.update u i0 w0) c * W c
  calc S1 = S1 + (S2 + S2) := by rw [F4.add_self, add_zero]
    _ = (S1 + S2) + S2 := by rw [add_assoc]
    _ = S2 := by rw [hswap, zero_add]

/-- Prefix-replacement array `blendArray u w k`: uses `w j` for `j.val < k` and `u j` for `j.val ≥ k`. -/
def blendArray {m : ℕ} (u w : Fin (3 * m + 1) → E m) (k : ℕ) : Fin (3 * m + 1) → E m :=
  fun j => if j.val < k then w j else u j

theorem blendArray_zero {m : ℕ} (u w : Fin (3 * m + 1) → E m) :
    blendArray u w 0 = u := by
  funext j; simp [blendArray]

theorem blendArray_full {m : ℕ} (u w : Fin (3 * m + 1) → E m) :
    blendArray u w (3 * m + 1) = w := by
  funext j; simp [blendArray, j.isLt]

theorem blendArray_succ {m : ℕ} (u w : Fin (3 * m + 1) → E m) (k : Fin (3 * m + 1)) :
    blendArray u w (k.val + 1) = Function.update (blendArray u w k.val) k (w k) := by
  funext j
  by_cases hj : j = k
  · subst hj; simp [blendArray]
  · have hlt_iff : j.val < k.val + 1 ↔ j.val < k.val := by
      have : j.val ≠ k.val := fun h => hj (Fin.ext h)
      omega
    simp [blendArray, hj, hlt_iff]

/-- Existence of an auxiliary array `w` validating every single-index replacement step along
`u → w` and `u' → w` for any two regular arrays `u, u'`. -/
theorem exists_auxiliary_bridge {m : ℕ} {u u' : Fin (3 * m + 1) → E m}
    (hu : IsRegular u) (hu' : IsRegular u') :
    ∃ w : Fin (3 * m + 1) → E m,
      (∀ k : Fin (3 * m + 1), PairReplaceAdmissible (blendArray u w k.val) k (w k)) ∧
      (∀ k : Fin (3 * m + 1), PairReplaceAdmissible (blendArray u' w k.val) k (w k)) := by
  -- For ANY regular array `x`, the set of `w` validating all steps along `x → w` is open & dense!
  have hbridge_open_dense : ∀ x : Fin (3 * m + 1) → E m, IsRegular x →
      IsOpen { w : Fin (3 * m + 1) → E m |
        ∀ k : Fin (3 * m + 1), PairReplaceAdmissible (blendArray x w k.val) k (w k) } ∧
      Dense { w : Fin (3 * m + 1) → E m |
        ∀ k : Fin (3 * m + 1), PairReplaceAdmissible (blendArray x w k.val) k (w k) } := by
    intro x hx
    -- Helper: given a step `k`, rooted word `c`, an entry `r : Fin (3m + 2)` in the combined list
    -- `snoc (blendArray x w k) (w k)` is either free (coming from `w` with index `< k` or `= k`)
    -- or fixed (coming from `x` with index `≥ k`).
    let isFreeEntry (k : Fin (3 * m + 1)) (r : Fin (3 * m + 2)) : Bool :=
      if h : r = Fin.last (3 * m + 1) then true
      else decide ((Fin.castPred r h).val < k.val)
    let entryIdx (k : Fin (3 * m + 1)) (r : Fin (3 * m + 2)) : Fin (3 * m + 1) :=
      if h : r = Fin.last (3 * m + 1) then k
      else Fin.castPred r h
    have hentry_free_inj : ∀ k r1 r2, isFreeEntry k r1 = true → isFreeEntry k r2 = true →
        entryIdx k r1 = entryIdx k r2 → r1 = r2 := by
      intro k r1 r2 hf1 hf2 heq
      by_cases h1 : r1 = Fin.last (3 * m + 1) <;> by_cases h2 : r2 = Fin.last (3 * m + 1)
      · exact h1.trans h2.symm
      · simp only [isFreeEntry, h2, ↓reduceDIte, decide_eq_true_eq] at hf2
        simp only [entryIdx, h1, h2, ↓reduceDIte] at heq
        rw [← heq] at hf2; exact (lt_irrefl _ hf2).elim
      · simp only [isFreeEntry, h1, ↓reduceDIte, decide_eq_true_eq] at hf1
        simp only [entryIdx, h1, h2, ↓reduceDIte] at heq
        rw [heq] at hf1; exact (lt_irrefl _ hf1).elim
      · simp only [entryIdx, h1, h2, ↓reduceDIte] at heq
        have : r1.val = r2.val := by
          have hv := congrArg Fin.val heq
          simpa [Fin.castPred] using hv
        exact Fin.ext this
    have hentry_fixed_inj : ∀ k r1 r2, isFreeEntry k r1 = false → isFreeEntry k r2 = false →
        entryIdx k r1 = entryIdx k r2 → r1 = r2 := by
      intro k r1 r2 hf1 hf2 heq
      have h1 : r1 ≠ Fin.last (3 * m + 1) := by intro h; simp [isFreeEntry, h] at hf1
      have h2 : r2 ≠ Fin.last (3 * m + 1) := by intro h; simp [isFreeEntry, h] at hf2
      simp only [entryIdx, h1, h2, ↓reduceDIte] at heq
      have : r1.val = r2.val := by
        have hv := congrArg Fin.val heq
        simpa [Fin.castPred] using hv
      exact Fin.ext this
    have hentry_vec : ∀ k c w r,
        Fin.snoc (α := fun _ => E m)
          (fun j : Fin (3 * m + 1) => rho m (rootExt c j) (blendArray x w k.val j))
          (rho m (rootExt c k) (w k)) r =
        if isFreeEntry k r then
          rho m (rootExt c (entryIdx k r)) (w (entryIdx k r))
        else
          rho m (rootExt c (entryIdx k r)) (x (entryIdx k r)) := by
      intro k c w r
      by_cases hr : r = Fin.last (3 * m + 1)
      · subst hr; simp [isFreeEntry, entryIdx]
      · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hr
        have hcast : Fin.castPred j.castSucc hr = j := Fin.castPred_castSucc
        simp only [Fin.snoc_castSucc, isFreeEntry, entryIdx, hr, ↓reduceDIte, hcast, blendArray]
        by_cases hlt : j.val < k.val <;> simp [hlt]
    -- Type of all `linDet` conditions `(k, c, k1, k2)` and `affDet` conditions `(k, c, k1)`.
    let I1 := Fin (3 * m + 1) × (Fin (3 * m) → F4) × Fin (3 * m + 2) × Fin (3 * m + 1)
    let I2 := Fin (3 * m + 1) × (Fin (3 * m) → F4) × Fin (3 * m + 2)
    let U1 : I1 → Set (Fin (3 * m + 1) → E m) := fun ⟨k, c, k1, k2⟩ =>
      { w | linDet (fun i : Fin (3 * m) =>
        Fin.snoc (α := fun _ => E m)
          (fun j => rho m (rootExt c j) (blendArray x w k.val j))
          (rho m (rootExt c k) (w k)) (k1.succAbove (k2.succAbove i))) ≠ 0 }
    let U2 : I2 → Set (Fin (3 * m + 1) → E m) := fun ⟨k, c, k1⟩ =>
      { w | affDet (fun i : Fin (3 * m + 1) =>
        Fin.snoc (α := fun _ => E m)
          (fun j => rho m (rootExt c j) (blendArray x w k.val j))
          (rho m (rootExt c k) (w k)) (k1.succAbove i)) ≠ 0 }
    have hU1_od : ∀ idx : I1, IsOpen (U1 idx) ∧ Dense (U1 idx) := by
      rintro ⟨k, c, k1, k2⟩
      let sel (i : Fin (3 * m)) : Fin (3 * m + 2) := k1.succAbove (k2.succAbove i)
      have hsel_inj : Function.Injective sel :=
        k1.succAbove_right_injective.comp k2.succAbove_right_injective
      have hU_eq : U1 (k, c, k1, k2) =
          { w | linDet (fun i : Fin (3 * m) =>
            if isFreeEntry k (sel i) then
              rho m (rootExt c (entryIdx k (sel i))) (w (entryIdx k (sel i)))
            else
              rho m (rootExt c (entryIdx k (sel i))) (x (entryIdx k (sel i)))) ≠ 0 } := by
        ext w; simp only [Set.mem_ofPred_eq, U1, sel, hentry_vec]
      rw [hU_eq]
      apply isOpen_and_dense_mixed_linDet
        (fun i => isFreeEntry k (sel i))
        (fun i => entryIdx k (sel i))
        (fun i => rootExt c (entryIdx k (sel i)))
        (fun i => rho m (rootExt c (entryIdx k (sel i))) (x (entryIdx k (sel i))))
      · intro i j hfi hfj heq
        exact hsel_inj (hentry_free_inj k _ _ hfi hfj heq)
      · intro lam hlam_free hsum
        -- Map fixed rows injectively into `Fin (3m + 1)`; since there are `≤ 3m` of them,
        -- they omit at least one index `j_miss`, hence are linearly independent by `hx.1`!
        let F := Finset.univ.filter (fun i : Fin (3 * m) => isFreeEntry k (sel i) = false)
        have hF_inj : Set.InjOn (fun i => entryIdx k (sel i)) (F : Set (Fin (3 * m))) := by
          intro i1 hi1 i2 hi2 heq
          exact hsel_inj (hentry_fixed_inj k _ _
            (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2 heq)
        have hcard_img : (F.image (fun i => entryIdx k (sel i))).card < (Finset.univ : Finset (Fin (3 * m + 1))).card := by
          calc (F.image (fun i => entryIdx k (sel i))).card ≤ F.card := Finset.card_image_le
            _ ≤ (Finset.univ : Finset (Fin (3 * m))).card := Finset.card_le_univ F
            _ = 3 * m := by simp
            _ < 3 * m + 1 := Nat.lt_succ_self _
            _ = (Finset.univ : Finset (Fin (3 * m + 1))).card := by simp
        obtain ⟨j_miss, _, hj_miss⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_img
        -- Push coefficients `lam` onto `Fin (3m)` via `j_miss.succAbove`!
        let g : Fin (3 * m) → ℝ := fun t =>
          if h : ∃ i ∈ F, entryIdx k (sel i) = j_miss.succAbove t then lam (Classical.choose h) else 0
        have hg_sum : ∑ t : Fin (3 * m),
            g t • rho m (rootExt c (j_miss.succAbove t)) (x (j_miss.succAbove t)) = 0 := by
          have h1 : ∑ i : Fin (3 * m), lam i • rho m (rootExt c (entryIdx k (sel i))) (x (entryIdx k (sel i))) =
              ∑ i ∈ F, lam i • rho m (rootExt c (entryIdx k (sel i))) (x (entryIdx k (sel i))) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hf : isFreeEntry k (sel i) = false
            · simp [hf]
            · have ht : isFreeEntry k (sel i) = true := Bool.eq_true_of_not_eq_false hf
              simp [hf, hlam_free i ht]
          rw [h1] at hsum
          rw [← hsum]
          symm
          let F' := Finset.univ.filter (fun t : Fin (3 * m) =>
            ∃ i ∈ F, entryIdx k (sel i) = j_miss.succAbove t)
          have hsub_sum : ∑ t : Fin (3 * m),
                g t • rho m (rootExt c (j_miss.succAbove t)) (x (j_miss.succAbove t)) =
              ∑ t ∈ F', g t • rho m (rootExt c (j_miss.succAbove t)) (x (j_miss.succAbove t)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht : ∃ i ∈ F, entryIdx k (sel i) = j_miss.succAbove t
            · simp [ht]
            · simp [g, ht]
          rw [hsub_sum]
          refine Finset.sum_bij (fun i hi =>
            Classical.choose (Fin.exists_succAbove_eq (fun heq : entryIdx k (sel i) = j_miss =>
              hj_miss (Finset.mem_image.mpr ⟨i, hi, heq⟩)))) ?_ ?_ ?_ ?_
          · intro i hi
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, ?_⟩
            exact (Classical.choose_spec (Fin.exists_succAbove_eq (fun heq : entryIdx k (sel i) = j_miss =>
              hj_miss (Finset.mem_image.mpr ⟨i, hi, heq⟩)))).symm
          · intro i1 hi1 i2 hi2 heq
            have h1' := Classical.choose_spec (Fin.exists_succAbove_eq (fun h : entryIdx k (sel i1) = j_miss =>
              hj_miss (Finset.mem_image.mpr ⟨i1, hi1, h⟩)))
            have h2' := Classical.choose_spec (Fin.exists_succAbove_eq (fun h : entryIdx k (sel i2) = j_miss =>
              hj_miss (Finset.mem_image.mpr ⟨i2, hi2, h⟩)))
            exact hF_inj hi1 hi2 (h1'.symm.trans ((congrArg j_miss.succAbove heq).trans h2'))
          · intro t ht
            rcases (Finset.mem_filter.mp ht).2 with ⟨i, hiF, hidx⟩
            refine ⟨i, hiF, ?_⟩
            apply j_miss.succAbove_right_injective
            rw [Classical.choose_spec (Fin.exists_succAbove_eq (fun heq : entryIdx k (sel i) = j_miss =>
              hj_miss (Finset.mem_image.mpr ⟨i, hiF, heq⟩))), hidx]
          · intro i hi
            set t := Classical.choose (Fin.exists_succAbove_eq (fun heq : entryIdx k (sel i) = j_miss =>
              hj_miss (Finset.mem_image.mpr ⟨i, hi, heq⟩)))
            have ht_eq : j_miss.succAbove t = entryIdx k (sel i) :=
              Classical.choose_spec (Fin.exists_succAbove_eq (fun heq : entryIdx k (sel i) = j_miss =>
                hj_miss (Finset.mem_image.mpr ⟨i, hi, heq⟩)))
            have hex : ∃ i' ∈ F, entryIdx k (sel i') = j_miss.succAbove t := ⟨i, hi, ht_eq.symm⟩
            have hch : Classical.choose hex = i :=
              hF_inj (Classical.choose_spec hex).1 hi ((Classical.choose_spec hex).2.trans ht_eq)
            have hg_t : g t = lam i := by simp only [g, hex, ↓reduceDIte, hch]
            rw [hg_t, ht_eq]
        have hg0 := (linDet_ne_zero_iff_eq_zero _).mp (hx.1 (rootExt c) j_miss) g hg_sum
        funext i
        by_cases hf : isFreeEntry k (sel i) = true
        · exact hlam_free i hf
        · have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hf⟩
          obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq (fun heq : entryIdx k (sel i) = j_miss =>
            hj_miss (Finset.mem_image.mpr ⟨i, hiF, heq⟩))
          have hgt : g t = 0 := congrFun hg0 t
          have hex : ∃ i' ∈ F, entryIdx k (sel i') = j_miss.succAbove t := ⟨i, hiF, ht.symm⟩
          have hch : Classical.choose hex = i :=
            hF_inj (Classical.choose_spec hex).1 hiF ((Classical.choose_spec hex).2.trans ht)
          simpa [g, hex, hch] using hgt
    have hU2_od : ∀ idx : I2, IsOpen (U2 idx) ∧ Dense (U2 idx) := by
      rintro ⟨k, c, k1⟩
      let sel (i : Fin (3 * m + 1)) : Fin (3 * m + 2) := k1.succAbove i
      have hsel_inj : Function.Injective sel := k1.succAbove_right_injective
      have hU_eq : U2 (k, c, k1) =
          { w | affDet (fun i : Fin (3 * m + 1) =>
            if isFreeEntry k (sel i) then
              rho m (rootExt c (entryIdx k (sel i))) (w (entryIdx k (sel i)))
            else
              rho m (rootExt c (entryIdx k (sel i))) (x (entryIdx k (sel i)))) ≠ 0 } := by
        ext w; simp only [Set.mem_ofPred_eq, U2, sel, hentry_vec]
      rw [hU_eq]
      apply isOpen_and_dense_mixed_affDet
        (fun i => isFreeEntry k (sel i))
        (fun i => entryIdx k (sel i))
        (fun i => rootExt c (entryIdx k (sel i)))
        (fun i => rho m (rootExt c (entryIdx k (sel i))) (x (entryIdx k (sel i))))
      · intro i j hfi hfj heq
        exact hsel_inj (hentry_free_inj k _ _ hfi hfj heq)
      · intro lam hlam_free hsum1 hsumv
        let F := Finset.univ.filter (fun i : Fin (3 * m + 1) => isFreeEntry k (sel i) = false)
        have hF_inj : Set.InjOn (fun i => entryIdx k (sel i)) (F : Set (Fin (3 * m + 1))) := by
          intro i1 hi1 i2 hi2 heq
          exact hsel_inj (hentry_fixed_inj k _ _
            (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2 heq)
        let g : Fin (3 * m + 1) → ℝ := fun j =>
          if h : ∃ i ∈ F, entryIdx k (sel i) = j then lam (Classical.choose h) else 0
        have hF'_eq : ∀ (f : Fin (3 * m + 1) → E m),
            (∑ j : Fin (3 * m + 1), g j • f j) = ∑ i ∈ F, lam i • f (entryIdx k (sel i)) := by
          intro f
          let F' := Finset.univ.filter (fun j : Fin (3 * m + 1) => ∃ i ∈ F, entryIdx k (sel i) = j)
          have h1 : ∑ j : Fin (3 * m + 1), g j • f j = ∑ j ∈ F', g j • f j := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : ∃ i ∈ F, entryIdx k (sel i) = j <;> simp [g, hj]
          rw [h1]
          symm
          refine Finset.sum_bij (fun i _ => entryIdx k (sel i)) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, rfl⟩
          · intro i1 hi1 i2 hi2 heq; exact hF_inj hi1 hi2 heq
          · intro j hj; rcases (Finset.mem_filter.mp hj).2 with ⟨i, hiF, rfl⟩; exact ⟨i, hiF, rfl⟩
          · intro i hi
            have hex : ∃ i' ∈ F, entryIdx k (sel i') = entryIdx k (sel i) := ⟨i, hi, rfl⟩
            have hch : Classical.choose hex = i :=
              hF_inj (Classical.choose_spec hex).1 hi (Classical.choose_spec hex).2
            simp only [g, hex, ↓reduceDIte, hch]
        have hg_sum1 : ∑ j : Fin (3 * m + 1), g j = 0 := by
          let F' := Finset.univ.filter (fun j : Fin (3 * m + 1) => ∃ i ∈ F, entryIdx k (sel i) = j)
          have h1 : ∑ j : Fin (3 * m + 1), g j = ∑ j ∈ F', g j := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : ∃ i ∈ F, entryIdx k (sel i) = j <;> simp [g, hj]
          have h2 : ∑ j ∈ F', g j = ∑ i ∈ F, lam i := by
            symm
            refine Finset.sum_bij (fun i _ => entryIdx k (sel i)) ?_ ?_ ?_ ?_
            · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, rfl⟩
            · intro i1 hi1 i2 hi2 heq; exact hF_inj hi1 hi2 heq
            · intro j hj; rcases (Finset.mem_filter.mp hj).2 with ⟨i, hiF, rfl⟩; exact ⟨i, hiF, rfl⟩
            · intro i hi
              have hex : ∃ i' ∈ F, entryIdx k (sel i') = entryIdx k (sel i) := ⟨i, hi, rfl⟩
              have hch : Classical.choose hex = i :=
                hF_inj (Classical.choose_spec hex).1 hi (Classical.choose_spec hex).2
              simp only [g, hex, ↓reduceDIte, hch]
          rw [h1, h2, ← hsum1]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hf : isFreeEntry k (sel i) = false
          · simp [hf]
          · simp [hf, hlam_free i (Bool.eq_true_of_not_eq_false hf)]
        have hg_sumv : ∑ j : Fin (3 * m + 1), g j • rho m (rootExt c j) (x j) = 0 := by
          rw [hF'_eq, ← hsumv, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hf : isFreeEntry k (sel i) = false
          · simp [hf]
          · simp [hf, hlam_free i (Bool.eq_true_of_not_eq_false hf)]
        have hg0 := (affDet_ne_zero_iff_eq_zero _).mp (hx.2 (rootExt c)) g hg_sum1 hg_sumv
        funext i
        by_cases hf : isFreeEntry k (sel i) = true
        · exact hlam_free i hf
        · have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hf⟩
          have hgj : g (entryIdx k (sel i)) = 0 := congrFun hg0 (entryIdx k (sel i))
          have hex : ∃ i' ∈ F, entryIdx k (sel i') = entryIdx k (sel i) := ⟨i, hiF, rfl⟩
          have hch : Classical.choose hex = i :=
            hF_inj (Classical.choose_spec hex).1 hiF (Classical.choose_spec hex).2
          simpa [g, hex, hch] using hgj
    have hI1 := dense_biInter_open (Finset.univ : Finset I1) U1
      (fun idx _ => (hU1_od idx).1) (fun idx _ => (hU1_od idx).2)
    have hI2 := dense_biInter_open (Finset.univ : Finset I2) U2
      (fun idx _ => (hU2_od idx).1) (fun idx _ => (hU2_od idx).2)
    have heq : { w : Fin (3 * m + 1) → E m |
        ∀ k : Fin (3 * m + 1), PairReplaceAdmissible (blendArray x w k.val) k (w k) } =
        (⋂ idx ∈ (Finset.univ : Finset I1), U1 idx) ∩ (⋂ idx ∈ (Finset.univ : Finset I2), U2 idx) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ,
        forall_const, U1, U2, PairReplaceAdmissible, PairStepRegular]
      constructor
      · intro h
        exact ⟨fun ⟨k, c, k1, k2⟩ => (h k c).1 k1 k2, fun ⟨k, c, k1⟩ => (h k c).2 k1⟩
      · rintro ⟨h1, h2⟩ k c
        exact ⟨fun k1 k2 => h1 (k, c, k1, k2), fun k1 => h2 (k, c, k1)⟩
    rw [heq]
    exact ⟨hI1.1.inter hI2.1, hI1.2.inter_of_isOpen_left hI2.2 hI1.1⟩
  have hA := hbridge_open_dense u hu
  have hB := hbridge_open_dense u' hu'
  have hAB_dense : Dense ({ w | ∀ k, PairReplaceAdmissible (blendArray u w k.val) k (w k) } ∩
      { w | ∀ k, PairReplaceAdmissible (blendArray u' w k.val) k (w k) }) :=
    hA.2.inter_of_isOpen_left hB.2 hA.1
  rcases hAB_dense.nonempty with ⟨w, hw1, hw2⟩
  exact ⟨w, hw1, hw2⟩

/-- **Lemma 4.1 (`lem:replace`, Parity replacement lemma)**:
If `W : (Fin (3m) → F_4) → F_4` (`m ≥ 1`) has zero single-coordinate sums and zero simultaneous
translation orbit sums, then `∑ c, hInd u c * W c` takes the same value for all regular arrays `u`. -/
theorem lemma_parity_replacement {m : ℕ} (hm : 1 ≤ m)
    (W : (Fin (3 * m) → F4) → F4)
    (hcoord : ∀ (j : Fin (3 * m)) (c : Fin (3 * m) → F4), ∑ x : F4, W (Function.update c j x) = 0)
    (horbit : ∀ c : Fin (3 * m) → F4, ∑ t : F4, W (fun j => c j + t) = 0)
    {u u' : Fin (3 * m + 1) → E m} (hu : IsRegular u) (hu' : IsRegular u') :
    ∑ c : Fin (3 * m) → F4, hInd u c * W c =
    ∑ c : Fin (3 * m) → F4, hInd u' c * W c := by
  obtain ⟨w, hw1, hw2⟩ := exists_auxiliary_bridge hu hu'
  have hchain : ∀ (x : Fin (3 * m + 1) → E m),
      (∀ k : Fin (3 * m + 1), PairReplaceAdmissible (blendArray x w k.val) k (w k)) →
      ∀ n : ℕ, n ≤ 3 * m + 1 →
      ∑ c : Fin (3 * m) → F4, hInd x c * W c =
      ∑ c : Fin (3 * m) → F4, hInd (blendArray x w n) c * W c := by
    intro x hx n hn
    induction n with
    | zero => rw [blendArray_zero]
    | succ k ih =>
      rw [ih (Nat.le_of_succ_le hn)]
      let kfin : Fin (3 * m + 1) := ⟨k, hn⟩
      rw [blendArray_succ x w kfin]
      exact parity_replace_single hm (hx kfin) W hcoord horbit
  have h1 := hchain u hw1 (3 * m + 1) le_rfl
  have h2 := hchain u' hw2 (3 * m + 1) le_rfl
  rw [blendArray_full] at h1 h2
  exact h1.trans h2.symm

/-! ### 6. Invariant bilinear form `B_u` on `ker L` and general rank bound -/

/-- The symmetric `F_4`-bilinear form `B_u(P, R) = ∑ c, h_u(c) P(c) R(c)` of Eq. (4.4). -/
noncomputable def formB {m : ℕ} (u : Fin (3 * m + 1) → E m) (P R : MLPoly (3 * m)) : F4 :=
  ∑ c : Fin (3 * m) → F4, hInd u c * evalML P c * evalML R c

theorem formB_symm {m : ℕ} (u : Fin (3 * m + 1) → E m) (P R : MLPoly (3 * m)) :
    formB u P R = formB u R P := by
  refine Finset.sum_congr rfl fun c _ => by ring

/-- Every `P : MLPoly n` is affine-linear in each single variable `c j`:
`P(update c j x) = a * x + b`. -/
theorem evalML_single_var_affine {n : ℕ} (P : MLPoly n) (j : Fin n) (c : Fin n → F4) :
    ∃ a b : F4, ∀ x : F4, evalML P (Function.update c j x) = a * x + b := by
  refine ⟨∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S), P S * ∏ i ∈ S.erase j, c i,
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∉ S), P S * ∏ i ∈ S, c i,
          fun x => ?_⟩
  rw [evalML, Finset.sum_mul]
  have hpart : (Finset.univ : Finset (Finset (Fin n))) =
      Finset.univ.filter (fun S => j ∈ S) ∪ Finset.univ.filter (fun S => j ∉ S) := by
    ext S; simp [em]
  have hdisj : Disjoint (Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S))
      (Finset.univ.filter (fun S : Finset (Fin n) => j ∉ S)) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hjS : j ∈ S := (Finset.mem_filter.mp hS).2
    rw [← Finset.mul_prod_erase S _ hjS, Function.update_self]
    have hrest : ∏ i ∈ S.erase j, Function.update c j x i = ∏ i ∈ S.erase j, c i :=
      Finset.prod_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) x c
    rw [hrest]; ring
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hjS : j ∉ S := (Finset.mem_filter.mp hS).2
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ j := fun h => hjS (h ▸ hi)
    exact Function.update_of_ne hne x c

/-- **Invariance of `B_u` across all regular arrays** (Section 4):
For `m ≥ 1` and `P, R ∈ ker (L_op (3m))`, `formB u P R = formB u' P R` for all regular `u, u'`. -/
theorem formB_eq_of_isRegular {m : ℕ} (hm : 1 ≤ m)
    {u u' : Fin (3 * m + 1) → E m} (hu : IsRegular u) (hu' : IsRegular u')
    {P R : MLPoly (3 * m)} (hP : L_op (3 * m) P = 0) (hR : L_op (3 * m) R = 0) :
    formB u P R = formB u' P R := by
  have hrew : ∀ (x : Fin (3 * m + 1) → E m),
      formB x P R = ∑ c : Fin (3 * m) → F4, hInd x c * (evalML P c * evalML R c) := fun x =>
    Finset.sum_congr rfl fun c _ => mul_assoc _ _ _
  rw [hrew u, hrew u']
  apply lemma_parity_replacement hm (fun c => evalML P c * evalML R c) _ _ hu hu'
  · intro j c
    rcases evalML_single_var_affine P j c with ⟨a1, b1, h1⟩
    rcases evalML_single_var_affine R j c with ⟨a2, b2, h2⟩
    have hquad : ∀ x : F4, evalML P (Function.update c j x) * evalML R (Function.update c j x) =
        (a1 * a2) * (x * x) + (a1 * b2 + b1 * a2) * x + (b1 * b2) := fun x => by
      rw [h1 x, h2 x]; ring
    simp_rw [hquad]
    exact F4.sum_quad _ _ _
  · intro c
    have hquad : ∀ t : F4,
        evalML P (fun j => c j + t) * evalML R (fun j => c j + t) =
        ((evalML P (fun j => c j + F4.z1) + evalML P c) *
          (evalML R (fun j => c j + F4.z1) + evalML R c)) * (t * t) +
        (evalML P c * (evalML R (fun j => c j + F4.z1) + evalML R c) +
          (evalML P (fun j => c j + F4.z1) + evalML P c) * evalML R c) * t +
        (evalML P c * evalML R c) := fun t => by
      rw [evalML_affine_orbit hP c t, evalML_affine_orbit hR c t]; ring
    simp_rw [hquad]
    exact F4.sum_quad _ _ _

/-- Linear map associated to the restriction of `formB u` to a subspace `W ≤ MLPoly (3m)`:
maps `P ∈ W` to the linear functional `R ↦ formB u P R` on `W`. -/
noncomputable def formBMap {m : ℕ} (u : Fin (3 * m + 1) → E m) (W : Submodule F4 (MLPoly (3 * m))) :
    W →ₗ[F4] (W →ₗ[F4] F4) where
  toFun P :=
    { toFun := fun R => formB u P.1 R.1
      map_add' := fun R1 R2 => by
        simp only [formB, Submodule.coe_add, evalML_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r R => by
        simp only [formB, SetLike.val_smul, evalML_smul, RingHom.id_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring }
  map_add' P1 P2 := by
    ext R
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, formB,
      Submodule.coe_add, evalML_add, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r P := by
    ext R
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, formB, SetLike.val_smul, evalML_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring

/-- Rank upper bound for any array `u`: `rank (formBMap u W) ≤ |qualifyingWords u|`. -/
theorem rank_formBMap_le_card_qualifyingWords {m : ℕ} (u : Fin (3 * m + 1) → E m)
    (W : Submodule F4 (MLPoly (3 * m))) :
    Module.finrank F4 (LinearMap.range (formBMap u W)) ≤ (qualifyingWords u).card := by
  classical
  let evalMap : W →ₗ[F4] ({ c : Fin (3 * m) → F4 // c ∈ qualifyingWords u } → F4) :=
    { toFun := fun P c => evalML P.1 c.1
      map_add' := fun P1 P2 => by funext c; exact evalML_add P1.1 P2.1 c.1
      map_smul' := fun r P => by funext c; exact evalML_smul r P.1 c.1 }
  have hker_le : LinearMap.ker evalMap ≤ LinearMap.ker (formBMap u W) := by
    intro P hP
    rw [LinearMap.mem_ker] at hP ⊢
    ext R
    simp only [formBMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, formB]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hq : Qualifies u c
    · have hcm : c ∈ qualifyingWords u := mem_qualifyingWords_iff.mpr hq
      have h0 : evalML P.1 c = 0 := congrFun hP ⟨c, hcm⟩
      rw [h0, mul_zero, zero_mul]
    · have h0 : hInd u c = 0 := by simp [hInd, hq]
      rw [h0, zero_mul, zero_mul]
  have hker_fin : Module.finrank F4 (LinearMap.ker evalMap) ≤
      Module.finrank F4 (LinearMap.ker (formBMap u W)) := Submodule.finrank_mono hker_le
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (formBMap u W)
  have hrn2 := LinearMap.finrank_range_add_finrank_ker evalMap
  have hle_eval : Module.finrank F4 (LinearMap.range (formBMap u W)) ≤
      Module.finrank F4 (LinearMap.range evalMap) := by omega
  have hcod : Module.finrank F4 ({ c : Fin (3 * m) → F4 // c ∈ qualifyingWords u } → F4) =
      (qualifyingWords u).card := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun F4 _), Fintype.card_coe]
  exact hle_eval.trans ((Submodule.finrank_le _).trans_eq hcod)

/-- For any fixed rooted word `c`, `{ u | Qualifies u c }` is closed in `(E m)^{3m + 1}`. -/
theorem isClosed_qualifies {m : ℕ} (c : Fin (3 * m) → F4) :
    IsClosed { u : Fin (3 * m + 1) → E m | Qualifies u c } := by
  let f : (Fin (3 * m + 1) → E m) → (Fin (3 * m + 1) → E m) :=
    fun u j => rho m (rootExt c j) (u j)
  have hf_cont : Continuous f :=
    continuous_pi fun j => (continuous_rho m (rootExt c j)).comp (continuous_apply j)
  exact (isClosed_zero_mem_convexHull (ι := Fin (3 * m + 1)) (E := E m)).preimage hf_cont

/-- **Master rank bound of Section 4**: For every `d ≥ 0`, every regular array
`u* : Fin (3(d+1) + 1) → E (d + 1)`, every subspace `W ≤ ker (L_op (3(d+1)))`, and EVERY
(possibly degenerate) configuration `a : Fin (3(d+1) + 1) → ℝ^d`,
`rank (formBMap u* W) ≤ 6 * tverbergCount 4 a`. -/
theorem rank_formBMap_le_six_mul_tverbergCount {d : ℕ}
    {uStar : Fin (3 * (d + 1) + 1) → E (d + 1)} (huStar : IsRegular uStar)
    {W : Submodule F4 (MLPoly (3 * (d + 1)))} (hW : W ≤ LinearMap.ker (L_op (3 * (d + 1))))
    (a : Fin (3 * (d + 1) + 1) → (Fin d → ℝ)) :
    Module.finrank F4 (LinearMap.range (formBMap uStar W)) ≤ 6 * tverbergCount 4 a := by
  classical
  -- Open neighborhood of `liftConfig a` where no failing word becomes qualifying.
  let failing : Finset (Fin (3 * (d + 1)) → F4) :=
    Finset.univ.filter (fun c => ¬ Qualifies (liftConfig a) c)
  let U : Set (Fin (3 * (d + 1) + 1) → E (d + 1)) :=
    ⋂ c ∈ failing, { u | ¬ Qualifies u c }
  have hU_open : IsOpen U :=
    isOpen_biInter_finset fun c _ => (isClosed_qualifies c).isOpen_compl
  have hU_mem : liftConfig a ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, failing, Finset.mem_filter, Finset.mem_univ,
      true_and]
    intro c hc; exact hc
  -- Pick a regular array `u_reg ∈ U`.
  have hreg_dense := (isOpen_and_dense_isRegular (d + 1)).2
  obtain ⟨u_reg, hu_reg_U, hu_reg⟩ := hreg_dense.inter_open_nonempty U hU_open ⟨liftConfig a, hU_mem⟩
  -- `formBMap uStar W = formBMap u_reg W` by invariance of `formB` on `ker L`.
  have hmap_eq : formBMap uStar W = formBMap u_reg W := by
    ext P R
    exact formB_eq_of_isRegular (Nat.succ_pos d) huStar hu_reg (hW P.2) (hW R.2)
  -- `qualifyingWords u_reg ⊆ qualifyingWords (liftConfig a)`.
  have hsub : qualifyingWords u_reg ⊆ qualifyingWords (liftConfig a) := by
    intro c hc
    rw [mem_qualifyingWords_iff] at hc ⊢
    by_contra hfail
    have hc_fail : c ∈ failing := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail⟩
    have hnot : ¬ Qualifies u_reg c := Set.mem_iInter₂.mp hu_reg_U c hc_fail
    exact hnot hc
  calc Module.finrank F4 (LinearMap.range (formBMap uStar W))
      = Module.finrank F4 (LinearMap.range (formBMap u_reg W)) := by rw [hmap_eq]
    _ ≤ (qualifyingWords u_reg).card := rank_formBMap_le_card_qualifyingWords u_reg W
    _ ≤ (qualifyingWords (liftConfig a)).card := Finset.card_le_card hsub
    _ = 6 * tverbergCount 4 a := card_qualifyingWords_liftConfig a

end SierksmaTv42
