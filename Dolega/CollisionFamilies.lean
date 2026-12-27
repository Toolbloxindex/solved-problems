module

public import Dolega.Partitions
public import Dolega.SymmetricFunctions
public import Dolega.DepthAcyclicity
public import Dolega.Procesi
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# Centered Collision Families, Global Freeness (Lemma 4), and Functorial Inclusions (Lemma 5)

This module formalizes Section 3 of `paper.tex` (`lem:free` and `lem:inclusions`) and packages
Haiman's Procesi bundle theorem (`[Hai01]`, Theorems 3.1–3.2 and Propositions 3.7.2–3.7.4) as a
minimal 2-field Lean `structure` hypothesis `HaimanProcesiBundle` (with ZERO global postulates;
concrete unconditional witnesses for small orders are constructed in `Dolega/Examples.lean`).

## Contents
1. Centered `S_r`-symmetric base ring `BaseRing r = ℂ[z_1, …, z_r] / (z_1 + ⋯ + z_r)`,
   isomorphism `baseRingEquivPolyBase : BaseRing r ≃ₐ[ℂ] PolyBase (r - 1)`, `q`-grading,
   maximal ideal `baseMaxIdeal r`, `S_r`-action `baseRingPermAction`, and prime partition
   `primePartition p` with `primePartition p = ⊤ ↔ p = baseMaxIdeal r`.
2. Abstract bigraded `BaseRing r`-modules (`Bigrading`), bihomogeneous quotients/products,
   and 10-line graded Nakayama lemmas (`graded_nakayama_top`, `graded_nakayama_bot`).
3. Collision polynomials `gPoly λ B j`, tautological algebras `TautAlg S g` and
   `BlockTautAlg λ B = R[u, v] / (v^j g_{B, j}(u))`, explicit `CellsOf (blockSum λ B)` basis,
   base-change equivalence, monomial fiber `MonomialTautAlg α` at `𝔪`, and CRT splitting
   `tautAlgCRTEquiv`.
4. `GarsiaHaimanMod α` (with unconditional finiteness and `t`-degree bound `α.nStat`),
   minimal 2-field `HaimanProcesiBundle`, block Procesi algebras `P(B; L_B)`, and partition
   algebras `A_π` (`eq:Api`).
5. **Lemma 4 (`lem:free`)**: Reynolds averaging + graded Nakayama + free splitting proving
   `P_B ≃ R ⊗_ℂ R_{λ_B}`, `A_π ≃ R ⊗_ℂ Ind(⊠ R_{λ_B})`, Frobenius series
   `Frob_{q,t}(A_π) = geomQSymm ^ (r - 1) * ∏ H̃_{λ_B}`, and `HasTDegreeBound (∑ i, n(λ_i))`.
6. **Lemma 5 (`lem:inclusions`)**: canonical injective bigraded `S_n`-equivariant `R`-algebra
   homomorphisms `ι_{τ, π} : A_τ ↪ A_π` via localization at `f_B = ∏ (z_i - z_j)` + CRT + Lemma 3,
   functoriality `ι_{π, ρ} ∘ ι_{τ, π} = ι_{τ, ρ}`, and stratum collapse
   `A_{π, p} = A_{π ⊓ σ, p}` at every prime ideal `p ⊂ R`.
-/

open scoped BigOperators TensorProduct
open scoped Classical

namespace Dolega

/-! ## Section 1: Centered Base Ring `BaseRing r`, `S_r`-Action, and Prime Partitions -/

/-- The centering linear relation `z_1 + ⋯ + z_r` in `ℂ[z_1, …, z_r]`. -/
noncomputable def centerRel (r : ℕ) : MvPolynomial (Fin r) ℂ :=
  ∑ i : Fin r, MvPolynomial.X i

/-- The centering ideal `(z_1 + ⋯ + z_r)` in `ℂ[z_1, …, z_r]`. -/
noncomputable def centerIdeal (r : ℕ) : Ideal (MvPolynomial (Fin r) ℂ) :=
  Ideal.span {centerRel r}

/-- The centered `S_r`-symmetric base ring `R = ℂ[z_1, …, z_r] / (z_1 + ⋯ + z_r)`. -/
abbrev BaseRing (r : ℕ) :=
  MvPolynomial (Fin r) ℂ ⧸ centerIdeal r

/-- Canonical quotient algebra surjection `ℂ[z_1, …, z_r] ↠ BaseRing r`. -/
noncomputable def baseRingMk (r : ℕ) : MvPolynomial (Fin r) ℂ →ₐ[ℂ] BaseRing r :=
  Ideal.Quotient.mkₐ ℂ (centerIdeal r)

/-- The `i`-th collision parameter `z_i ∈ BaseRing r`. -/
noncomputable def zVar {r : ℕ} (i : Fin r) : BaseRing r :=
  baseRingMk r (MvPolynomial.X i)

lemma sum_zVar (r : ℕ) : ∑ i : Fin r, zVar i = 0 := by
  simp only [zVar, ← map_sum]
  change Ideal.Quotient.mk (centerIdeal r) (centerRel r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- Evaluation of `BaseRing r` at `z_i = 0` (`BaseRing r →ₐ[ℂ] ℂ`). -/
noncomputable def baseRingEv0 (r : ℕ) : BaseRing r →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (centerIdeal r) (MvPolynomial.aeval (fun _ : Fin r => (0 : ℂ))) (by
    intro f hf
    rw [centerIdeal, Ideal.mem_span_singleton] at hf
    obtain ⟨g, rfl⟩ := hf
    simp [centerRel])

@[simp] lemma baseRingEv0_zVar {r : ℕ} (i : Fin r) : baseRingEv0 r (zVar i) = 0 := by
  simp [baseRingEv0, zVar, baseRingMk]

/-- Distinct collision parameters satisfy `z_i - z_j ≠ 0` in `BaseRing r`. -/
lemma zVar_sub_ne_zero {r : ℕ} {i j : Fin r} (hij : i ≠ j) : zVar i - zVar j ≠ 0 := by
  -- Evaluate `z_i ↦ 1`, `z_j ↦ -1`, all other `z_k ↦ 0` (sum is `0`, so descends to `BaseRing r`).
  let val : Fin r → ℂ := fun k => if k = i then 1 else if k = j then -1 else 0
  have hsum : ∑ k : Fin r, val k = 0 := by
    have h1 : ∀ k : Fin r, val k = (if k = i then (1 : ℂ) else 0) + (if k = j then (-1 : ℂ) else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [val, hij]
      · simp [val, hki]
    simp_rw [h1, Finset.sum_add_distrib]
    simp
  let ev : BaseRing r →ₐ[ℂ] ℂ :=
    Ideal.Quotient.liftₐ (centerIdeal r) (MvPolynomial.aeval val) (by
      intro f hf
      rw [centerIdeal, Ideal.mem_span_singleton] at hf
      obtain ⟨g, rfl⟩ := hf
      simp [centerRel, hsum])
  intro h0
  have hev : ev (zVar i - zVar j) = 0 := by rw [h0, map_zero]
  have hcalc : ev (zVar i - zVar j) = 2 := by
    rw [map_sub]
    change MvPolynomial.aeval val (MvPolynomial.X i : MvPolynomial (Fin r) ℂ) -
      MvPolynomial.aeval val (MvPolynomial.X j : MvPolynomial (Fin r) ℂ) = 2
    simp only [MvPolynomial.aeval_X, val, ↓reduceIte, hij.symm]
    norm_num
  rw [hcalc] at hev
  norm_num at hev

/-- Forward `ℂ`-algebra map `BaseRing r →ₐ[ℂ] PolyBase (r - 1)` for `r ≥ 1`:
sends `z_i ↦ X_i` for `i < r - 1` and `z_{r-1} ↦ - ∑_{j < r - 1} X_j`. -/
noncomputable def baseRingToPolyBase {r : ℕ} (hr : 1 ≤ r) : BaseRing r →ₐ[ℂ] PolyBase (r - 1) :=
  Ideal.Quotient.liftₐ (centerIdeal r)
    (MvPolynomial.aeval (fun i : Fin r =>
      if h : i.1 < r - 1 then MvPolynomial.X ⟨i.1, h⟩
      else - ∑ j : Fin (r - 1), MvPolynomial.X j))
    (by
      intro f hf
      rw [centerIdeal, Ideal.mem_span_singleton] at hf
      obtain ⟨g, rfl⟩ := hf
      rw [map_mul, centerRel, map_sum]
      have hzero : ∑ i : Fin r, (if h : i.1 < r - 1 then (MvPolynomial.X ⟨i.1, h⟩ : PolyBase (r - 1))
          else - ∑ j : Fin (r - 1), MvPolynomial.X j) = 0 := by
        let lastIdx : Fin r := ⟨r - 1, by omega⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)]
        have hlast : (if h : lastIdx.1 < r - 1 then (MvPolynomial.X ⟨lastIdx.1, h⟩ : PolyBase (r - 1))
            else - ∑ j : Fin (r - 1), MvPolynomial.X j) = - ∑ j : Fin (r - 1), MvPolynomial.X j := by
          simp [lastIdx]
        rw [hlast]
        have hrest : ∑ i ∈ Finset.univ.erase lastIdx,
            (if h : i.1 < r - 1 then (MvPolynomial.X ⟨i.1, h⟩ : PolyBase (r - 1))
             else - ∑ j : Fin (r - 1), MvPolynomial.X j) =
            ∑ j : Fin (r - 1), MvPolynomial.X j := by
          refine Finset.sum_bij (fun i hi => ⟨i.1, by
            have hne : i ≠ lastIdx := (Finset.mem_erase.mp hi).1
            have : i.1 ≠ r - 1 := fun h => hne (Fin.ext h)
            omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _
            refine ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
              have := congrArg Fin.val h; dsimp [lastIdx] at this; omega, Finset.mem_univ _⟩,
              Fin.ext rfl⟩
          · intro i hi
            have hlt : i.1 < r - 1 := by
              have hne : i ≠ lastIdx := (Finset.mem_erase.mp hi).1
              have : i.1 ≠ r - 1 := fun h => hne (Fin.ext h)
              omega
            rw [dite_eq_left hlt]
        rw [hrest, neg_add_cancel]
      simp [hzero])

/-- Backward `ℂ`-algebra map `PolyBase (r - 1) →ₐ[ℂ] BaseRing r` sending `X_j ↦ z_j`. -/
noncomputable def polyBaseToBaseRing {r : ℕ} (hr : 1 ≤ r) : PolyBase (r - 1) →ₐ[ℂ] BaseRing r :=
  MvPolynomial.aeval (fun j : Fin (r - 1) => zVar ⟨j.1, by omega⟩)

@[simp] lemma baseRingToPolyBase_zVar {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    baseRingToPolyBase hr (zVar i) =
      if h : i.1 < r - 1 then MvPolynomial.X ⟨i.1, h⟩
      else - ∑ j : Fin (r - 1), MvPolynomial.X j := by
  change MvPolynomial.aeval (fun i : Fin r =>
      if h : i.1 < r - 1 then (MvPolynomial.X ⟨i.1, h⟩ : PolyBase (r - 1))
      else - ∑ j : Fin (r - 1), MvPolynomial.X j) (MvPolynomial.X i) = _
  rw [MvPolynomial.aeval_X]

/-- **Canonical `ℂ`-algebra isomorphism `BaseRing r ≃ₐ[ℂ] PolyBase (r - 1)`** for every `r ≥ 1`. -/
noncomputable def baseRingEquivPolyBase {r : ℕ} (hr : 1 ≤ r) :
    BaseRing r ≃ₐ[ℂ] PolyBase (r - 1) :=
  AlgEquiv.ofAlgHom (baseRingToPolyBase hr) (polyBaseToBaseRing hr)
    (by
      apply MvPolynomial.algHom_ext
      intro j
      change baseRingToPolyBase hr (polyBaseToBaseRing hr (MvPolynomial.X j)) = MvPolynomial.X j
      simp only [polyBaseToBaseRing, MvPolynomial.aeval_X, baseRingToPolyBase_zVar, dite_eq_left j.2])
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      change polyBaseToBaseRing hr (baseRingToPolyBase hr (zVar i)) = zVar i
      rw [baseRingToPolyBase_zVar]
      split_ifs with hi
      · simp only [polyBaseToBaseRing, MvPolynomial.aeval_X]
      · simp only [polyBaseToBaseRing, map_neg, map_sum, MvPolynomial.aeval_X]
        have hi_val : i.1 = r - 1 := by have := i.2; omega
        have hsum := sum_zVar r
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
        have hrest : ∑ j : Fin (r - 1), zVar ⟨j.1, by omega⟩ =
            ∑ k ∈ Finset.univ.erase i, zVar k := by
          refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_
          · intro j _
            exact Finset.mem_erase.mpr ⟨fun h => by
              have hv : j.1 = i.1 := congrArg Fin.val h
              have := j.2; omega, Finset.mem_univ _⟩
          · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro k hk
            have hne : k ≠ i := (Finset.mem_erase.mp hk).1
            have hk_lt : k.1 < r - 1 := by
              have : k.1 ≠ r - 1 := fun h => hne (Fin.ext (h.trans hi_val.symm))
              have := k.2; omega
            exact ⟨⟨k.1, hk_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro _ _; rfl
        rw [hrest]
        rw [add_comm] at hsum
        exact neg_eq_of_add_eq_zero_right hsum)

lemma baseRing_isDomain {r : ℕ} (hr : 1 ≤ r) : IsDomain (BaseRing r) := by
  have : Nontrivial (BaseRing r) := (baseRingEquivPolyBase hr).symm.injective.nontrivial
  have : NoZeroDivisors (BaseRing r) := ⟨fun {a b} hab => by
    have h := congrArg (baseRingEquivPolyBase hr) hab
    rw [map_mul, map_zero, mul_eq_zero] at h
    exact h.imp
      (fun ha => (baseRingEquivPolyBase hr).injective (ha.trans (map_zero _).symm))
      (fun hb => (baseRingEquivPolyBase hr).injective (hb.trans (map_zero _).symm))⟩
  exact NoZeroDivisors.to_isDomain (BaseRing r)

lemma baseRing_isNoetherian {r : ℕ} (hr : 1 ≤ r) : IsNoetherianRing (BaseRing r) :=
  isNoetherianRing_of_ringEquiv (PolyBase (r - 1)) (baseRingEquivPolyBase hr).symm.toRingEquiv

/-- The `S_r`-symmetry of `BaseRing r` permuting `z_i ↦ z_{σ i}` (used in Remark 1). -/
noncomputable def baseRingPermAction (r : ℕ) (σ : Equiv.Perm (Fin r)) :
    BaseRing r ≃ₐ[ℂ] BaseRing r :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (centerIdeal r) ((baseRingMk r).comp (MvPolynomial.rename σ)) (by
      intro f hf
      rw [centerIdeal, Ideal.mem_span_singleton] at hf
      obtain ⟨g, rfl⟩ := hf
      rw [AlgHom.comp_apply, map_mul, map_mul, centerRel, map_sum]
      have hsum : ∑ i : Fin r, (MvPolynomial.rename σ) (MvPolynomial.X i : MvPolynomial (Fin r) ℂ) =
          centerRel r := by
        simp only [MvPolynomial.rename_X, centerRel]
        exact Fintype.sum_equiv σ _ _ (fun _ => rfl)
      have h0 : baseRingMk r (centerRel r) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hsum, h0, zero_mul]))
    (Ideal.Quotient.liftₐ (centerIdeal r) ((baseRingMk r).comp (MvPolynomial.rename σ.symm)) (by
      intro f hf
      rw [centerIdeal, Ideal.mem_span_singleton] at hf
      obtain ⟨g, rfl⟩ := hf
      rw [AlgHom.comp_apply, map_mul, map_mul, centerRel, map_sum]
      have hsum : ∑ i : Fin r, (MvPolynomial.rename σ.symm) (MvPolynomial.X i : MvPolynomial (Fin r) ℂ) =
          centerRel r := by
        simp only [MvPolynomial.rename_X, centerRel]
        exact Fintype.sum_equiv σ.symm _ _ (fun _ => rfl)
      have h0 : baseRingMk r (centerRel r) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hsum, h0, zero_mul]))
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      change baseRingMk r (MvPolynomial.rename σ (MvPolynomial.rename σ.symm (MvPolynomial.X i : MvPolynomial (Fin r) ℂ))) =
        baseRingMk r (MvPolynomial.X i)
      simp)
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      change baseRingMk r (MvPolynomial.rename σ.symm (MvPolynomial.rename σ (MvPolynomial.X i : MvPolynomial (Fin r) ℂ))) =
        baseRingMk r (MvPolynomial.X i)
      simp)

@[simp] lemma baseRingPermAction_zVar {r : ℕ} (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    baseRingPermAction r σ (zVar i) = zVar (σ i) := by
  change baseRingMk r (MvPolynomial.rename σ (MvPolynomial.X i : MvPolynomial (Fin r) ℂ)) = zVar (σ i)
  rw [MvPolynomial.rename_X]
  rfl

/-- Homogeneous `q`-degree `k` subspace of `BaseRing r` (for `r ≥ 1`), transferred from
`PolyBase (r - 1)`. -/
noncomputable def baseRingDeg {r : ℕ} (hr : 1 ≤ r) (k : ℕ) : Submodule ℂ (BaseRing r) :=
  (MvPolynomial.homogeneousSubmodule (Fin (r - 1)) ℂ k).comap
    (baseRingEquivPolyBase hr).toLinearMap

/-- Homogeneous `q`-degree `k` projection on `BaseRing r`. -/
noncomputable def baseRingComp {r : ℕ} (hr : 1 ≤ r) (k : ℕ) : BaseRing r →ₗ[ℂ] BaseRing r :=
  (baseRingEquivPolyBase hr).symm.toLinearMap.comp
    ((MvPolynomial.homogeneousComponent k).comp (baseRingEquivPolyBase hr).toLinearMap)

lemma baseRingComp_mem {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (x : BaseRing r) :
    baseRingComp hr k x ∈ baseRingDeg hr k := by
  change (baseRingEquivPolyBase hr) (baseRingComp hr k x) ∈
    MvPolynomial.homogeneousSubmodule (Fin (r - 1)) ℂ k
  simp only [baseRingComp, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.apply_symm_apply, MvPolynomial.mem_homogeneousSubmodule]
  exact MvPolynomial.homogeneousComponent_isHomogeneous k _

lemma baseRingComp_of_mem {r : ℕ} (hr : 1 ≤ r) {k₁ k₂ : ℕ} {x : BaseRing r}
    (hx : x ∈ baseRingDeg hr k₁) :
    baseRingComp hr k₂ x = if k₁ = k₂ then x else 0 := by
  have hhom : (baseRingEquivPolyBase hr x).IsHomogeneous k₁ := hx
  simp only [baseRingComp, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
  split_ifs with h
  · subst h
    have hself : MvPolynomial.homogeneousComponent k₁ (baseRingEquivPolyBase hr x) =
        baseRingEquivPolyBase hr x := by
      ext e
      rw [MvPolynomial.coeff_homogeneousComponent]
      split_ifs with he
      · rfl
      · symm; by_contra hne
        rw [Finsupp.degree_eq_weight_one] at he
        exact he (hhom hne)
    rw [hself, AlgEquiv.symm_apply_apply]
  · have hzero : MvPolynomial.homogeneousComponent k₂ (baseRingEquivPolyBase hr x) = 0 := by
      ext e
      rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with he
      · by_contra hne
        rw [Finsupp.degree_eq_weight_one] at he
        exact h ((hhom hne).symm.trans he)
      · rfl
    rw [hzero, map_zero]

lemma baseRing_sum_comp {r : ℕ} (hr : 1 ≤ r) (x : BaseRing r) :
    ∃ N : ℕ, x = ∑ k ∈ Finset.range N, baseRingComp hr k x := by
  let p := baseRingEquivPolyBase hr x
  refine ⟨p.totalDegree + 1, ?_⟩
  apply (baseRingEquivPolyBase hr).injective
  rw [map_sum]
  have hterm : ∀ k ∈ Finset.range (p.totalDegree + 1),
      baseRingEquivPolyBase hr (baseRingComp hr k x) = MvPolynomial.homogeneousComponent k p := by
    intro k _
    simp [baseRingComp, p]
  rw [Finset.sum_congr rfl hterm]
  exact (MvPolynomial.sum_homogeneousComponent p).symm

lemma baseRingDeg_mul {r : ℕ} (hr : 1 ≤ r) {a b : ℕ} {x y : BaseRing r}
    (hx : x ∈ baseRingDeg hr a) (hy : y ∈ baseRingDeg hr b) :
    x * y ∈ baseRingDeg hr (a + b) := by
  change (baseRingEquivPolyBase hr (x * y)).IsHomogeneous (a + b)
  rw [map_mul]
  exact MvPolynomial.IsHomogeneous.mul hx hy

lemma zVar_mem_baseRingDeg_one {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    zVar i ∈ baseRingDeg hr 1 := by
  change (baseRingToPolyBase hr (zVar i)).IsHomogeneous 1
  rw [baseRingToPolyBase_zVar]
  split_ifs
  · exact MvPolynomial.isHomogeneous_X ℂ _
  · exact MvPolynomial.IsHomogeneous.neg (MvPolynomial.IsHomogeneous.sum _ _ _
      (fun j _ => MvPolynomial.isHomogeneous_X ℂ j))

lemma algebraMap_mem_baseRingDeg_zero {r : ℕ} (hr : 1 ≤ r) (c : ℂ) :
    algebraMap ℂ (BaseRing r) c ∈ baseRingDeg hr 0 := by
  change (baseRingEquivPolyBase hr (algebraMap ℂ (BaseRing r) c)).IsHomogeneous 0
  rw [AlgEquiv.commutes]
  exact MvPolynomial.isHomogeneous_C _ c

/-- The homogeneous maximal ideal `𝔪 = (z_1, …, z_r)` of `BaseRing r`. -/
noncomputable def baseMaxIdeal (r : ℕ) : Ideal (BaseRing r) :=
  Ideal.span (Set.range (zVar (r := r)))

lemma baseMaxIdeal_map_equiv {r : ℕ} (hr : 1 ≤ r) :
    (baseMaxIdeal r).map (baseRingEquivPolyBase hr).toRingHom = maxIdeal (r - 1) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, baseMaxIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    change baseRingToPolyBase hr (zVar i) ∈ maxIdeal (r - 1)
    rw [baseRingToPolyBase_zVar]
    split_ifs with hi
    · exact Ideal.subset_span ⟨⟨i.1, hi⟩, rfl⟩
    · exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => Ideal.subset_span ⟨j, rfl⟩)
  · rw [maxIdeal, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe]
    have hmem : zVar (r := r) ⟨j.1, by omega⟩ ∈ baseMaxIdeal r :=
      Ideal.subset_span ⟨⟨j.1, by omega⟩, rfl⟩
    have hmap : (baseRingEquivPolyBase hr) (zVar ⟨j.1, by omega⟩) = MvPolynomial.X j := by
      change baseRingToPolyBase hr (zVar ⟨j.1, by omega⟩) = MvPolynomial.X j
      rw [baseRingToPolyBase_zVar, dite_eq_left j.2]
    rw [← hmap]
    exact Ideal.mem_map_of_mem _ hmem

lemma ker_baseRingEv0 {r : ℕ} (hr : 1 ≤ r) :
    RingHom.ker (baseRingEv0 r).toRingHom = baseMaxIdeal r := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hx
    let p := baseRingEquivPolyBase hr x
    have hp0 : MvPolynomial.eval (fun _ : Fin (r - 1) => (0 : ℂ)) p = 0 := by
      have hcomp : (MvPolynomial.aeval (fun _ : Fin (r - 1) => (0 : ℂ))).comp
          (baseRingToPolyBase hr) = baseRingEv0 r := by
        apply Ideal.Quotient.algHom_ext
        apply MvPolynomial.algHom_ext
        intro i
        change MvPolynomial.aeval (fun _ : Fin (r - 1) => (0 : ℂ)) (baseRingToPolyBase hr (zVar i)) =
          baseRingEv0 r (zVar i)
        rw [baseRingEv0_zVar, baseRingToPolyBase_zVar]
        split_ifs <;> simp
      have := AlgHom.congr_fun hcomp x
      simpa [p, baseRingEquivPolyBase, hx] using this
    have hp_mem : p ∈ maxIdeal (r - 1) := by
      have hp0' : p.coeff 0 = 0 := by
        rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]; exact hp0
      rw [maxIdeal]
      have hsum : p = ∑ e ∈ p.support, MvPolynomial.monomial e (p.coeff e) := p.as_sum
      rw [hsum]
      refine Ideal.sum_mem _ fun e he => ?_
      have he_ne : e ≠ 0 := by
        intro h0; subst h0; exact (MvPolynomial.mem_support_iff.mp he) hp0'
      obtain ⟨j, hj⟩ : ∃ j : Fin (r - 1), e j ≠ 0 := by
        by_contra hall; push Not at hall; exact he_ne (Finsupp.ext hall)
      have hfac : MvPolynomial.monomial e (p.coeff e) =
          MvPolynomial.monomial (e - Finsupp.single j 1) (p.coeff e) * MvPolynomial.X j := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        refine congrArg (fun d => MvPolynomial.monomial d (p.coeff e)) ?_
        ext k
        by_cases hkj : k = j
        · subst hkj; simp; omega
        · simp [hkj]
      rw [hfac]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    rw [← baseMaxIdeal_map_equiv hr] at hp_mem
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ (baseRingEquivPolyBase hr).surjective).mp hp_mem
    have hy_eq : y = x := (baseRingEquivPolyBase hr).injective hyx
    exact hy_eq ▸ hy
  · rw [baseMaxIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    exact baseRingEv0_zVar i

lemma baseMaxIdeal_isMaximal {r : ℕ} (hr : 1 ≤ r) : (baseMaxIdeal r).IsMaximal := by
  rw [← ker_baseRingEv0 hr]
  have hsurj : Function.Surjective (baseRingEv0 r).toRingHom := fun c =>
    ⟨algebraMap ℂ (BaseRing r) c, (baseRingEv0 r).commutes c⟩
  exact RingHom.ker_isMaximal_of_surjective _ hsurj

/-- Explicit `ℂ`-basis of `baseRingDeg hr k` indexed by monomial exponents of total degree `k`. -/
noncomputable def baseRingDegBasis {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    Module.Basis {α : Fin (r - 1) → ℕ // ∑ j, α j = k} ℂ (baseRingDeg hr k) := by
  let eSub : baseRingDeg hr k ≃ₗ[ℂ] MvPolynomial.homogeneousSubmodule (Fin (r - 1)) ℂ k :=
    { toFun := fun x => ⟨baseRingEquivPolyBase hr x.1, x.2⟩
      invFun := fun y => ⟨(baseRingEquivPolyBase hr).symm y.1, by
        change (baseRingEquivPolyBase hr ((baseRingEquivPolyBase hr).symm y.1)) ∈
          MvPolynomial.homogeneousSubmodule (Fin (r - 1)) ℂ k
        simp [y.2]⟩
      left_inv := fun x => Subtype.ext ((baseRingEquivPolyBase hr).symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext ((baseRingEquivPolyBase hr).apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul _ c x.1) }
  let ι := {α : Fin (r - 1) → ℕ // ∑ j, α j = k}
  let toExp : ι → (Fin (r - 1) →₀ ℕ) := fun α => Finsupp.equivFunOnFinite.symm α.1
  have hwt : ∀ e : Fin (r - 1) →₀ ℕ, e.degree = ∑ j : Fin (r - 1), e j := fun e => by
    change ∑ j ∈ e.support, e j = ∑ j : Fin (r - 1), e j
    exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simpa using hj)
  have hdeg : ∀ α : ι, (toExp α).degree = k := fun α => by
    rw [hwt]
    exact α.2
  let bFun : ι → MvPolynomial.homogeneousSubmodule (Fin (r - 1)) ℂ k := fun α =>
    ⟨MvPolynomial.monomial (toExp α) 1, by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.isHomogeneous_monomial _ (hdeg α)⟩
  have hli : LinearIndependent ℂ bFun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc α
    have hval := congrArg (fun p : MvPolynomial.homogeneousSubmodule (Fin (r - 1)) ℂ k =>
      p.1.coeff (toExp α)) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      bFun, MvPolynomial.coeff_monomial] at hval
    rw [Finset.sum_eq_single α] at hval
    · simpa using hval
    · intro β _ hne
      have hinj : toExp β ≠ toExp α := fun h => hne (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h))
      simp [hinj]
    · intro hnot; exact absurd (Finset.mem_univ α) hnot
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range bFun) := by
    intro ⟨p, hp⟩ _
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun α => p.coeff (toExp α), ?_⟩
    apply Subtype.ext
    ext e
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, MvPolynomial.coeff_sum,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, bFun, MvPolynomial.coeff_monomial]
    by_cases he : e.degree = k
    · let α₀ : ι := ⟨fun j => e j, (hwt e).symm.trans he⟩
      have hto : toExp α₀ = e := by ext j; simp [toExp, α₀]
      rw [Finset.sum_eq_single α₀]
      · simp [hto]
      · intro β _ hne
        have hinj : toExp β ≠ e := fun h => hne (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective (h.trans hto.symm)))
        simp [hinj]
      · intro hnot; exact absurd (Finset.mem_univ α₀) hnot
    · have hcoeff0 : p.coeff e = 0 := by
        by_contra hne
        rw [Finsupp.degree_eq_weight_one] at he
        exact he (hp hne)
      rw [hcoeff0]
      refine Finset.sum_eq_zero fun β _ => ?_
      have hne : toExp β ≠ e := fun h => he (h ▸ hdeg β)
      simp [hne]
  exact (Module.Basis.mk hli hsp).map eSub.symm

/-- The `ℂ`-dimension of the `q`-degree `k` piece `baseRingDeg hr k` equals the number of
monomials of degree `k` in `r - 1` variables. -/
lemma finrank_baseRingDeg {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    Module.finrank ℂ (baseRingDeg hr k) =
      Fintype.card {α : Fin (r - 1) → ℕ // ∑ j, α j = k} :=
  Module.finrank_eq_card_basis (baseRingDegBasis hr k)

lemma finite_baseRingDeg {r : ℕ} (hr : 1 ≤ r) (k : ℕ) : Module.Finite ℂ (baseRingDeg hr k) :=
  Module.Finite.of_basis (baseRingDegBasis hr k)

/-- The prime partition `σ = primePartition p ∈ Π_r` associated with a prime ideal `p ⊂ BaseRing r`:
`i ~_σ j ↔ z_i - z_j ∈ p` (Lemma 5 / `lem:inclusions`). -/
noncomputable def primePartition {r : ℕ} (p : Ideal (BaseRing r)) : SetPart r where
  parts := Finset.univ.image (fun i : Fin r => Finset.univ.filter (fun j : Fin r => zVar i - zVar j ∈ p))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro x hxi hxk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxk
    apply hAB
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hyi
      have h1 : zVar k - zVar y = (zVar k - zVar x) - (zVar i - zVar x) + (zVar i - zVar y) := by ring
      rw [h1]
      exact p.add_mem (p.sub_mem hxk hxi) hyi
    · intro hyk
      have h1 : zVar i - zVar y = (zVar i - zVar x) - (zVar k - zVar x) + (zVar k - zVar y) := by ring
      rw [h1]
      exact p.add_mem (p.sub_mem hxi hxk) hyk
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    refine ⟨Finset.univ.filter (fun j : Fin r => zVar x - zVar j ∈ p), ⟨x, rfl⟩, ?_⟩
    simp [p.zero_mem]
  bot_notMem := by
    intro hbot
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbot
    have hmem : i ∈ Finset.univ.filter (fun j : Fin r => zVar i - zVar j ∈ p) := by
      simp [p.zero_mem]
    rw [hi] at hmem
    exact Finset.notMem_empty i hmem

lemma same_block_primePartition_iff {r : ℕ} (p : Ideal (BaseRing r)) {i j : Fin r} :
    (∃ B ∈ (primePartition p).parts, i ∈ B ∧ j ∈ B) ↔ zVar i - zVar j ∈ p := by
  constructor
  · rintro ⟨B, hB, hi, hj⟩
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have h1 : zVar i - zVar j = (zVar k - zVar j) - (zVar k - zVar i) := by ring
    rw [h1]
    exact p.sub_mem hj hi
  · intro hij
    refine ⟨Finset.univ.filter (fun k : Fin r => zVar i - zVar k ∈ p),
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_, ?_⟩
    · simp [p.zero_mem]
    · simp [hij]

/-- **Lemma 5 (second claim)**: For `r ≥ 1` and any prime ideal `p ⊂ BaseRing r`,
`primePartition p = ⊤ ↔ p = baseMaxIdeal r`. -/
theorem primePartition_eq_top_iff {r : ℕ} (hr : 1 ≤ r) (p : Ideal (BaseRing r)) [hp : p.IsPrime] :
    primePartition p = ⊤ ↔ p = baseMaxIdeal r := by
  constructor
  · intro htop
    have hdiff : ∀ i j : Fin r, zVar i - zVar j ∈ p := by
      intro i j
      rw [← same_block_primePartition_iff p, htop]
      obtain ⟨B, hB, hi⟩ := (⊤ : SetPart r).exists_mem (Finset.mem_univ i)
      have hBeq : B = Finset.univ := Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hB)
      exact ⟨B, hB, hi, hBeq ▸ Finset.mem_univ j⟩
    have hm_le : baseMaxIdeal r ≤ p := by
      rw [baseMaxIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe]
      have hsum : ∑ j : Fin r, (zVar i - zVar j) ∈ p := p.sum_mem fun j _ => hdiff i j
      have heq : ∑ j : Fin r, (zVar i - zVar j) =
          algebraMap ℂ (BaseRing r) (r : ℂ) * zVar i := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          sum_zVar, sub_zero, nsmul_eq_mul, map_natCast]
      rw [heq] at hsum
      have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hscale : algebraMap ℂ (BaseRing r) ((r : ℂ)⁻¹) *
          (algebraMap ℂ (BaseRing r) (r : ℂ) * zVar i) ∈ p :=
        p.mul_mem_left _ hsum
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hr_ne, map_one, one_mul] at hscale
      exact hscale
    exact ((baseMaxIdeal_isMaximal hr).eq_of_le hp.ne_top hm_le).symm
  · intro hpm
    subst hpm
    apply Finpartition.ext
    ext B
    constructor
    · intro hB
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
      have hfull : Finset.univ.filter (fun j : Fin r => zVar i - zVar j ∈ baseMaxIdeal r) =
          Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (baseMaxIdeal r).sub_mem (Ideal.subset_span ⟨i, rfl⟩) (Ideal.subset_span ⟨j, rfl⟩)
      rw [hfull]
      obtain ⟨C, hC, _⟩ := (⊤ : SetPart r).exists_mem (Finset.mem_univ (⟨0, hr⟩ : Fin r))
      have hCeq : C = Finset.univ := Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hC)
      exact hCeq ▸ hC
    · intro hB
      have hBeq : B = Finset.univ := Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hB)
      subst hBeq
      refine Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (baseMaxIdeal r).sub_mem (Ideal.subset_span ⟨⟨0, hr⟩, rfl⟩) (Ideal.subset_span ⟨j, rfl⟩)

/-! ## Section 2: Bigraded `BaseRing r`-Modules and Graded Nakayama -/

/-- A `ℕ × ℕ`-bigrading on a `BaseRing r`-module `M` (for `r ≥ 1`) with homogeneous projections
`comp q t` compatible with the `q`-grading `baseRingDeg hr` on `BaseRing r`. -/
structure Bigrading {r : ℕ} (hr : 1 ≤ r) (M : Type*) [AddCommGroup M]
    [Module (BaseRing r) M] [Module ℂ M] [IsScalarTower ℂ (BaseRing r) M] where
  piece : ℕ → ℕ → Submodule ℂ M
  comp : ℕ → ℕ → M →ₗ[ℂ] M
  comp_mem : ∀ q t x, comp q t x ∈ piece q t
  comp_of_mem : ∀ {q₁ t₁ q₂ t₂ : ℕ} {x : M}, x ∈ piece q₁ t₁ →
    comp q₂ t₂ x = if q₁ = q₂ ∧ t₁ = t₂ then x else 0
  sum_comp : ∀ x : M, ∃ S : Finset (ℕ × ℕ), x = ∑ p ∈ S, comp p.1 p.2 x
  smul_mem : ∀ {k q t : ℕ} {a : BaseRing r} {x : M},
    a ∈ baseRingDeg hr k → x ∈ piece q t → a • x ∈ piece (k + q) t

lemma Bigrading.comp_smul_zVar {r : ℕ} {hr : 1 ≤ r} {M : Type*} [AddCommGroup M]
    [Module (BaseRing r) M] [Module ℂ M] [IsScalarTower ℂ (BaseRing r) M]
    (G : Bigrading hr M) (i : Fin r) (q t : ℕ) (x : M) :
    G.comp q t (zVar i • x) = if 1 ≤ q then zVar i • G.comp (q - 1) t x else 0 := by
  obtain ⟨S, hx⟩ := G.sum_comp x
  conv_lhs => rw [hx, Finset.smul_sum, map_sum]
  have hterm : ∀ p ∈ S, G.comp q t (zVar i • G.comp p.1 p.2 x) =
      if 1 + p.1 = q ∧ p.2 = t then zVar i • G.comp p.1 p.2 x else 0 := fun p _ =>
    G.comp_of_mem (G.smul_mem (zVar_mem_baseRingDeg_one hr i) (G.comp_mem p.1 p.2 x))
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hq
  · by_cases hmem : (q - 1, t) ∈ S
    · rw [Finset.sum_eq_single (q - 1, t)]
      · simp [Nat.add_sub_cancel' hq]
      · intro p _ hne
        rw [ite_eq_right]
        rintro ⟨h1, h2⟩
        exact hne (Prod.ext (by omega) h2)
      · intro hnot; exact absurd hmem hnot
    · have h0 : G.comp (q - 1) t x = 0 := by
        conv_lhs => rw [hx, map_sum]
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [G.comp_of_mem (G.comp_mem p.1 p.2 x), ite_eq_right]
        rcases p with ⟨a, b⟩
        rintro ⟨rfl, rfl⟩
        exact hmem hp
      rw [h0, smul_zero]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [ite_eq_right]
      rcases p with ⟨a, b⟩
      rintro ⟨h1, rfl⟩
      have ha : a = q - 1 := by omega
      subst ha
      exact hmem hp
  · refine Finset.sum_eq_zero fun p _ => ?_
    rw [ite_eq_right]
    rintro ⟨h1, _⟩
    omega

/-- **Graded Nakayama (surjectivity version)**: if `S` is a bihomogeneous `BaseRing r`-submodule
of `M` such that every element of `M` agrees with an element of `S` modulo `baseMaxIdeal r • ⊤`,
then `S = ⊤`. -/
theorem Bigrading.graded_nakayama_top {r : ℕ} {hr : 1 ≤ r} {M : Type*} [AddCommGroup M]
    [Module (BaseRing r) M] [Module ℂ M] [IsScalarTower ℂ (BaseRing r) M]
    (G : Bigrading hr M) (S : Submodule (BaseRing r) M)
    (hS_hom : ∀ q t x, x ∈ S → G.comp q t x ∈ S)
    (hmod : ∀ x : M, ∃ s ∈ S, x - s ∈ (baseMaxIdeal r) • (⊤ : Submodule (BaseRing r) M)) :
    S = ⊤ := by
  have hpiece : ∀ q t (x : M), x ∈ G.piece q t → x ∈ S := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro t x hx
      obtain ⟨s, hs, hdiff⟩ := hmod x
      -- Decompose `x - s ∈ 𝔪 • ⊤` as a finite sum `∑ z_i • w_i` and project to `(q, t)`.
      have hcomp_diff : G.comp q t (x - s) ∈ S := by
        have hmem_span : ∀ y ∈ (baseMaxIdeal r) • (⊤ : Submodule (BaseRing r) M),
            G.comp q t y ∈ S := by
          intro y hy
          refine Submodule.smul_induction_on hy ?_ ?_
          · intro a ha w _
            have ha_all : ∀ u : M, G.comp q t (a • u) ∈ S := by
              refine Submodule.span_induction (p := fun a _ => ∀ u : M, G.comp q t (a • u) ∈ S)
                ?_ ?_ ?_ ?_ ha
              · rintro _ ⟨i, rfl⟩ u
                rw [G.comp_smul_zVar]
                split_ifs with hq
                · exact S.smul_mem (zVar i) (ih (q - 1) (by omega) t _ (G.comp_mem _ _ _))
                · exact S.zero_mem
              · intro u; rw [zero_smul (BaseRing r) u, map_zero]; exact S.zero_mem
              · intro a₁ a₂ _ _ h1 h2 u
                rw [add_smul, map_add]
                exact S.add_mem (h1 u) (h2 u)
              · intro b a₁ _ h1 u
                change G.comp q t ((b * a₁) • u) ∈ S
                rw [mul_comm, mul_smul]
                exact h1 (b • u)
            exact ha_all w
          · intro y₁ y₂ h1 h2; rw [map_add]; exact S.add_mem h1 h2
        exact hmem_span _ hdiff
      have hcx : G.comp q t x = x := by rw [G.comp_of_mem hx]; simp
      rw [map_sub, hcx] at hcomp_diff
      have := S.add_mem hcomp_diff (hS_hom q t s hs)
      simpa using this
  rw [eq_top_iff]
  intro x _
  obtain ⟨F, hx⟩ := G.sum_comp x
  rw [hx]
  exact S.sum_mem fun p _ => hpiece p.1 p.2 _ (G.comp_mem p.1 p.2 x)

/-- **Graded Nakayama (injectivity version)**: if `K` is a bihomogeneous `BaseRing r`-submodule
of `M` satisfying `K ≤ baseMaxIdeal r • K`, then `K = ⊥`. -/
theorem Bigrading.graded_nakayama_bot {r : ℕ} {hr : 1 ≤ r} {M : Type*} [AddCommGroup M]
    [Module (BaseRing r) M] [Module ℂ M] [IsScalarTower ℂ (BaseRing r) M]
    (G : Bigrading hr M) (K : Submodule (BaseRing r) M)
    (hK_hom : ∀ q t x, x ∈ K → G.comp q t x ∈ K)
    (hle : K ≤ (baseMaxIdeal r) • K) :
    K = ⊥ := by
  have hpiece : ∀ q t (x : M), x ∈ K → x ∈ G.piece q t → x = 0 := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro t x hxK hxP
      have hmem : x ∈ (baseMaxIdeal r) • K := hle hxK
      have hcomp0 : G.comp q t x = 0 := by
        refine Submodule.smul_induction_on hmem ?_ ?_
        · intro a ha w hwK
          have ha_all : ∀ u ∈ K, G.comp q t (a • u) = 0 := by
            refine Submodule.span_induction (p := fun a _ => ∀ u ∈ K, G.comp q t (a • u) = 0)
              ?_ ?_ ?_ ?_ ha
            · rintro _ ⟨i, rfl⟩ u huK
              rw [G.comp_smul_zVar]
              split_ifs with hq
              · have hu0 := ih (q - 1) (by omega) t _ (hK_hom (q - 1) t u huK) (G.comp_mem _ _ _)
                rw [hu0, smul_zero]
              · rfl
            · intro u _; rw [zero_smul (BaseRing r) u, map_zero]
            · intro a₁ a₂ _ _ h1 h2 u huK
              rw [add_smul, map_add, h1 u huK, h2 u huK, add_zero]
            · intro b a₁ _ h1 u huK
              change G.comp q t ((b * a₁) • u) = 0
              rw [mul_comm, mul_smul]
              exact h1 (b • u) (K.smul_mem b huK)
          exact ha_all w hwK
        · intro y₁ y₂ h1 h2; rw [map_add, h1, h2, add_zero]
      have hcx : G.comp q t x = x := by rw [G.comp_of_mem hxP]; simp
      exact hcx.symm.trans hcomp0
  rw [eq_bot_iff]
  intro x hxK
  obtain ⟨F, hx⟩ := G.sum_comp x
  rw [hx]
  exact Finset.sum_eq_zero fun p _ =>
    hpiece p.1 p.2 _ (hK_hom p.1 p.2 x hxK) (G.comp_mem p.1 p.2 x)

/-- Quotient of a bigraded `BaseRing r`-module by a bihomogeneous `BaseRing r`-submodule inherits
a canonical `Bigrading`. -/
noncomputable def Bigrading.quotient {r : ℕ} {hr : 1 ≤ r} {M : Type*} [AddCommGroup M]
    [Module (BaseRing r) M] [Module ℂ M] [IsScalarTower ℂ (BaseRing r) M]
    (G : Bigrading hr M) (K : Submodule (BaseRing r) M)
    (hK_hom : ∀ q t x, x ∈ K → G.comp q t x ∈ K) :
    Bigrading hr (M ⧸ K) where
  piece q t := (G.piece q t).map ((K.mkQ).restrictScalars ℂ)
  comp q t := Submodule.liftQ (K.restrictScalars ℂ)
    (((K.mkQ).restrictScalars ℂ).comp (G.comp q t)) (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      change Submodule.Quotient.mk (G.comp q t x) = (0 : M ⧸ K)
      rw [Submodule.Quotient.mk_eq_zero]
      exact hK_hom q t x hx)
  comp_mem q t x := by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective K x
    exact ⟨G.comp q t a, G.comp_mem q t a, rfl⟩
  comp_of_mem {q₁ t₁ q₂ t₂ x} hx := by
    obtain ⟨a, ha, rfl⟩ := hx
    change Submodule.Quotient.mk (G.comp q₂ t₂ a) = _
    rw [G.comp_of_mem ha]
    split_ifs <;> rfl
  sum_comp x := by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective K x
    obtain ⟨S, ha⟩ := G.sum_comp a
    refine ⟨S, ?_⟩
    change K.mkQ a = _
    conv_lhs => rw [ha]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    change Submodule.Quotient.mk (G.comp p.1 p.2 a) =
      Submodule.liftQ (K.restrictScalars ℂ) (((K.mkQ).restrictScalars ℂ).comp (G.comp p.1 p.2)) _
        (Submodule.Quotient.mk a)
    rw [Submodule.liftQ_apply]
    rfl
  smul_mem {k q t a x} ha hx := by
    obtain ⟨m, hm, rfl⟩ := hx
    exact ⟨a • m, G.smul_mem ha hm, rfl⟩

/-- Quotient of a bigraded `BaseRing r`-algebra by a bihomogeneous ideal `I` inherits a canonical
`Bigrading` (without needing `IsScalarTower (BaseRing r) A A`). -/
noncomputable def Bigrading.quotientIdeal {r : ℕ} {hr : 1 ≤ r} {A : Type*} [CommRing A]
    [Algebra (BaseRing r) A] [Module ℂ A] [IsScalarTower ℂ (BaseRing r) A]
    (G : Bigrading hr A) (I : Ideal A)
    [Module ℂ (A ⧸ I)] [IsScalarTower ℂ (BaseRing r) (A ⧸ I)]
    (hI_hom : ∀ q t x, x ∈ I → G.comp q t x ∈ I) :
    Bigrading hr (A ⧸ I) :=
  let mkCLin : A →ₗ[ℂ] (A ⧸ I) :=
    { toFun := Ideal.Quotient.mk I
      map_add' := fun a b => map_add (Ideal.Quotient.mk I) a b
      map_smul' := fun c a => by
        change Ideal.Quotient.mk I (c • a) = c • Ideal.Quotient.mk I a
        rw [← algebraMap_smul (BaseRing r) c a,
          ← algebraMap_smul (BaseRing r) c (Ideal.Quotient.mk I a)]
        exact map_smul (Ideal.Quotient.mkₐ (BaseRing r) I) (algebraMap ℂ (BaseRing r) c) a }
  { piece := fun q t => (G.piece q t).map mkCLin
    comp := fun q t =>
      { toFun := fun x => Quotient.liftOn' x (fun a => Ideal.Quotient.mk I (G.comp q t a))
          (fun a₁ a₂ hab => by
            have hmem : -a₁ + a₂ ∈ I := QuotientAddGroup.leftRel_apply.mp hab
            have hcomp : G.comp q t (-a₁ + a₂) ∈ I := hI_hom q t _ hmem
            rw [map_add, map_neg] at hcomp
            have hsub : G.comp q t a₁ - G.comp q t a₂ ∈ I := by
              have := I.neg_mem hcomp
              simpa [sub_eq_add_neg, add_comm] using this
            exact Ideal.Quotient.eq.mpr hsub)
        map_add' := fun x y => Quotient.inductionOn₂' x y (fun a b => by
          change Ideal.Quotient.mk I (G.comp q t (a + b)) =
            Ideal.Quotient.mk I (G.comp q t a) + Ideal.Quotient.mk I (G.comp q t b)
          rw [map_add, map_add])
        map_smul' := fun c x => Quotient.inductionOn' x (fun a => by
          have hsm : c • Ideal.Quotient.mk I a = Ideal.Quotient.mk I (c • a) :=
            (mkCLin.map_smul c a).symm
          change Quotient.liftOn' (c • Ideal.Quotient.mk I a) _ _ =
            c • Ideal.Quotient.mk I (G.comp q t a)
          rw [hsm]
          change Ideal.Quotient.mk I (G.comp q t (c • a)) =
            c • Ideal.Quotient.mk I (G.comp q t a)
          rw [map_smul]
          exact mkCLin.map_smul c (G.comp q t a)) }
    comp_mem := fun q t x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Submodule.mem_map.mpr ⟨G.comp q t a, G.comp_mem q t a, rfl⟩
    comp_of_mem := fun {q₁ t₁ q₂ t₂ x} hx => by
      obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx
      change Ideal.Quotient.mk I (G.comp q₂ t₂ a) = _
      rw [G.comp_of_mem ha]
      split_ifs <;> rfl
    sum_comp := fun x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨S, ha⟩ := G.sum_comp a
      refine ⟨S, ?_⟩
      change Ideal.Quotient.mk I a = _
      conv_lhs => rw [ha]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => rfl
    smul_mem := fun {k q t a x} ha hx => by
      obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.mp hx
      refine Submodule.mem_map.mpr ⟨a • m, G.smul_mem ha hm, ?_⟩
      exact map_smul (Ideal.Quotient.mkₐ (BaseRing r) I) a m }

/-- Finite product of bigraded `BaseRing r`-modules inherits a canonical `Bigrading`. -/
noncomputable def Bigrading.pi {r : ℕ} {hr : 1 ≤ r} {J : Type*} [Fintype J]
    (M : J → Type*) [∀ j, AddCommGroup (M j)] [∀ j, Module (BaseRing r) (M j)]
    [∀ j, Module ℂ (M j)] [∀ j, IsScalarTower ℂ (BaseRing r) (M j)]
    (G : ∀ j, Bigrading hr (M j)) :
    Bigrading hr (∀ j : J, M j) where
  piece q t :=
    { carrier := {f | ∀ j, f j ∈ (G j).piece q t}
      add_mem' := fun hf hg j => ((G j).piece q t).add_mem (hf j) (hg j)
      zero_mem' := fun j => ((G j).piece q t).zero_mem
      smul_mem' := fun c _ hf j => ((G j).piece q t).smul_mem c (hf j) }
  comp q t :=
    { toFun := fun f j => (G j).comp q t (f j)
      map_add' := fun f g => funext fun j => map_add ((G j).comp q t) (f j) (g j)
      map_smul' := fun c f => funext fun j => map_smul ((G j).comp q t) c (f j) }
  comp_mem q t f j := (G j).comp_mem q t (f j)
  comp_of_mem {q₁ t₁ q₂ t₂ f} hf := by
    funext j
    change (G j).comp q₂ t₂ (f j) = _
    rw [(G j).comp_of_mem (hf j)]
    split_ifs <;> rfl
  sum_comp f := by
    choose Sf hSf using fun j : J => (G j).sum_comp (f j)
    refine ⟨Finset.univ.biUnion Sf, ?_⟩
    funext j
    rw [Finset.sum_apply]
    conv_lhs => rw [hSf j]
    refine Finset.sum_subset (Finset.subset_iff.mpr fun p hp => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hp⟩) ?_
    intro p _ hp_not
    change (G j).comp p.1 p.2 (f j) = 0
    rw [hSf j, map_sum]
    refine Finset.sum_eq_zero fun p' hp' => ?_
    rw [(G j).comp_of_mem ((G j).comp_mem p'.1 p'.2 (f j)), ite_eq_right]
    rcases p with ⟨a, b⟩; rcases p' with ⟨a', b'⟩
    rintro ⟨rfl, rfl⟩
    exact hp_not hp'
  smul_mem {k q t a f} ha hf j := (G j).smul_mem ha (hf j)

/-- A finite-dimensional bigraded `BaseRing r`-module over `ℂ` vanishes outside finitely many
bidegrees `q ≤ Q, t ≤ T`. -/
lemma Bigrading.exists_bounds_of_finite_complex {r : ℕ} {hr : 1 ≤ r} {M : Type*} [AddCommGroup M]
    [Module (BaseRing r) M] [Module ℂ M] [IsScalarTower ℂ (BaseRing r) M]
    (G : Bigrading hr M) [hfin : Module.Finite ℂ M] :
    ∃ Q T : ℕ, ∀ q t : ℕ, Q < q ∨ T < t → Subsingleton (G.piece q t) := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℂ) (M := M)
  choose F hF using fun s : S => G.sum_comp s.1
  let allDegs : Finset (ℕ × ℕ) := Finset.univ.biUnion F
  refine ⟨allDegs.sup Prod.fst, allDegs.sup Prod.snd, ?_⟩
  intro q t hgt
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩
  have hzero : ∀ z : M, z ∈ G.piece q t → z = 0 := by
    intro z hz
    have hcomp_all : ∀ w : M, G.comp q t w = 0 := by
      intro w
      have hw : w ∈ Submodule.span ℂ (S : Set M) := by rw [hS]; trivial
      refine Submodule.span_induction (p := fun w _ => G.comp q t w = 0) ?_ ?_ ?_ ?_ hw
      · intro s hs
        have hs' := hF ⟨s, hs⟩
        dsimp only at hs'
        rw [hs', map_sum]
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [G.comp_of_mem (G.comp_mem p.1 p.2 s), ite_eq_right]
        rintro ⟨rfl, rfl⟩
        have hmem : (p.1, p.2) ∈ allDegs :=
          Finset.mem_biUnion.mpr ⟨⟨s, hs⟩, Finset.mem_univ _, hp⟩
        have h1 : p.1 ≤ allDegs.sup Prod.fst := Finset.le_sup (f := Prod.fst) hmem
        have h2 : p.2 ≤ allDegs.sup Prod.snd := Finset.le_sup (f := Prod.snd) hmem
        omega
      · simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
      · intro c a _ ha; rw [map_smul, ha, smul_zero]
    have hcz : G.comp q t z = z := by rw [G.comp_of_mem hz]; simp
    exact hcz.symm.trans (hcomp_all z)
  change x = y
  rw [hzero x hx, hzero y hy]

/-! ## Section 3: Collision Polynomials, Tautological Algebras, Monomial Fiber, and CRT Splitting -/

/-- The Young diagram cells of a partition `α`: pairs `(j, a)` with `0 ≤ a < α.part j`,
where `j` is the `v`-degree (`t`-degree) and `a` is the `u`-degree (`q`-degree). -/
abbrev CellsOf (α : IntPartition) :=
  { c : ℕ × ℕ // c.2 < α.part c.1 }

instance instFintypeCellsOf (α : IntPartition) : Fintype (CellsOf α) :=
  Fintype.subtype α.diag.cells (fun c => Iff.trans (YoungDiagram.mem_cells c) α.mem_diag_iff)

lemma card_cellsOf (α : IntPartition) : Fintype.card (CellsOf α) = α.size := by
  rw [Fintype.card_of_subtype α.diag.cells]
  · rfl
  · intro c; rw [YoungDiagram.mem_cells]; exact α.mem_diag_iff

lemma sum_cellsOf_tDeg (α : IntPartition) :
    ∑ c : CellsOf α, c.1.1 = α.nStat :=
  (Finset.sum_subtype (p := fun c : ℕ × ℕ => c.2 < α.part c.1) α.diag.cells
    (fun c => by rw [YoungDiagram.mem_cells]; exact α.mem_diag_iff) (fun c => c.1)).symm

/-- Bivariate polynomial ring `S[u][v]` (outer variable `v`, inner variable `u`). -/
abbrev PolyUV (S : Type*) [CommRing S] := Polynomial (Polynomial S)

/-- Collision ideal `I_g = (v^j g_j(u) : j ≥ 0)` in `PolyUV S`. -/
noncomputable def collisionIdeal (S : Type*) [CommRing S] (g : ℕ → Polynomial S) :
    Ideal (PolyUV S) :=
  Ideal.span (Set.range fun j : ℕ => Polynomial.monomial j (g j))

/-- **Key divisibility characterization**: whenever `g_{j+1} ∣ g_j` (equivalently `j₁ ≤ j₂ → g j₂ ∣ g j₁`),
`f ∈ collisionIdeal S g ↔ ∀ j, g j ∣ f.coeff j`. -/
theorem mem_collisionIdeal_iff {S : Type*} [CommRing S] {g : ℕ → Polynomial S}
    (hdvd : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → g j₂ ∣ g j₁) (f : PolyUV S) :
    f ∈ collisionIdeal S g ↔ ∀ j : ℕ, g j ∣ f.coeff j := by
  constructor
  · intro hf
    let J : Ideal (PolyUV S) :=
      { carrier := {p | ∀ j : ℕ, g j ∣ p.coeff j}
        add_mem' := fun {p₁ p₂} h₁ h₂ j => by rw [Polynomial.coeff_add]; exact dvd_add (h₁ j) (h₂ j)
        zero_mem' := fun j => by simp
        smul_mem' := fun h {p} hp j => by
          change g j ∣ (h * p).coeff j
          rw [Polynomial.coeff_mul]
          refine Finset.dvd_sum fun k hk => ?_
          have hle : k.2 ≤ j := by
            have := Finset.mem_antidiagonal.mp hk; omega
          exact dvd_mul_of_dvd_right ((hdvd k.2 j hle).trans (hp k.2)) _ }
    have hle : collisionIdeal S g ≤ J := by
      rw [collisionIdeal, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      intro j
      rw [Polynomial.coeff_monomial_apply]
      split_ifs with h
      · subst h; exact dvd_refl _
      · exact dvd_zero _
    exact hle hf
  · intro hdiv
    rw [f.as_sum_support]
    refine Ideal.sum_mem _ fun j _ => ?_
    obtain ⟨q, hq⟩ := hdiv j
    have hmon : Polynomial.monomial j (f.coeff j) = Polynomial.C q * Polynomial.monomial j (g j) := by
      ext k
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
      split_ifs
      · rw [hq, mul_comm]
      · simp
    rw [hmon]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- Tautological quotient `S`-algebra `TautAlg S g = S[u][v] / (v^j g_j(u))`,
wrapped as a fresh structure so `Algebra.toModule` has zero typeclass diamonds with
`Submodule.Quotient.module'` or `PiTensorProduct.instMul`. -/
structure TautAlg (S : Type*) [CommRing S] (g : ℕ → Polynomial S) where
  toQuot : PolyUV S ⧸ collisionIdeal S g

lemma TautAlg.ext {S : Type*} [CommRing S] {g : ℕ → Polynomial S} {x y : TautAlg S g}
    (h : x.toQuot = y.toQuot) : x = y := by
  cases x; cases y; congr

noncomputable instance instCommRingTautAlg (S : Type*) [CommRing S] (g : ℕ → Polynomial S) :
    CommRing (TautAlg S g) :=
  letI : Zero (TautAlg S g) := ⟨⟨0⟩⟩
  letI : One (TautAlg S g) := ⟨⟨1⟩⟩
  letI : Add (TautAlg S g) := ⟨fun a b => ⟨a.1 + b.1⟩⟩
  letI : Mul (TautAlg S g) := ⟨fun a b => ⟨a.1 * b.1⟩⟩
  letI : Neg (TautAlg S g) := ⟨fun a => ⟨-a.1⟩⟩
  letI : Sub (TautAlg S g) := ⟨fun a b => ⟨a.1 - b.1⟩⟩
  letI : SMul ℕ (TautAlg S g) := ⟨fun n a => ⟨n • a.1⟩⟩
  letI : SMul ℤ (TautAlg S g) := ⟨fun n a => ⟨n • a.1⟩⟩
  letI : Pow (TautAlg S g) ℕ := ⟨fun a n => ⟨a.1 ^ n⟩⟩
  letI : NatCast (TautAlg S g) := ⟨fun n => ⟨n⟩⟩
  letI : IntCast (TautAlg S g) := ⟨fun n => ⟨n⟩⟩
  Function.Injective.commRing TautAlg.toQuot (fun _ _ => TautAlg.ext)
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

noncomputable instance instAlgebraTautAlg (S : Type*) [CommRing S] (g : ℕ → Polynomial S) :
    Algebra S (TautAlg S g) :=
  RingHom.toAlgebra
    { toFun := fun s => ⟨algebraMap S (PolyUV S ⧸ collisionIdeal S g) s⟩
      map_one' := congrArg TautAlg.mk (map_one _)
      map_mul' := fun a b => congrArg TautAlg.mk (map_mul _ a b)
      map_zero' := congrArg TautAlg.mk (map_zero _)
      map_add' := fun a b => congrArg TautAlg.mk (map_add _ a b) }

noncomputable def tautAlgToQuot (S : Type*) [CommRing S] (g : ℕ → Polynomial S) :
    TautAlg S g ≃ₐ[S] (PolyUV S ⧸ collisionIdeal S g) where
  toFun := TautAlg.toQuot
  invFun := TautAlg.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Canonical `S`-algebra quotient map `PolyUV S ↠ TautAlg S g`. -/
noncomputable def tautMk (S : Type*) [CommRing S] (g : ℕ → Polynomial S) :
    PolyUV S →ₐ[S] TautAlg S g :=
  (tautAlgToQuot S g).symm.toAlgHom.comp (Ideal.Quotient.mkₐ S (collisionIdeal S g))

lemma tautMk_surjective (S : Type*) [CommRing S] (g : ℕ → Polynomial S) :
    Function.Surjective (tautMk S g) := fun ⟨q⟩ => by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨f, rfl⟩

lemma tautMk_eq_zero_iff {S : Type*} [CommRing S] (g : ℕ → Polynomial S) (f : PolyUV S) :
    tautMk S g f = 0 ↔ f ∈ collisionIdeal S g := by
  constructor
  · intro h; exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg TautAlg.toQuot h)
  · intro h; exact TautAlg.ext (Ideal.Quotient.eq_zero_iff_mem.mpr h)

lemma tautMk_eq_iff {S : Type*} [CommRing S] (g : ℕ → Polynomial S) (f₁ f₂ : PolyUV S) :
    tautMk S g f₁ = tautMk S g f₂ ↔ f₁ - f₂ ∈ collisionIdeal S g := by
  rw [← sub_eq_zero, ← map_sub, tautMk_eq_zero_iff]

noncomputable def tautLiftₐ {S A : Type*} [CommRing S] [CommRing A] [Algebra S A]
    (g : ℕ → Polynomial S) (f : PolyUV S →ₐ[S] A)
    (hf : ∀ x ∈ collisionIdeal S g, f x = 0) :
    TautAlg S g →ₐ[S] A :=
  (Ideal.Quotient.liftₐ (collisionIdeal S g) f hf).comp (tautAlgToQuot S g).toAlgHom

lemma tautLiftₐ_mk {S A : Type*} [CommRing S] [CommRing A] [Algebra S A]
    (g : ℕ → Polynomial S) (f : PolyUV S →ₐ[S] A)
    (hf : ∀ x ∈ collisionIdeal S g, f x = 0) (p : PolyUV S) :
    tautLiftₐ g f hf (tautMk S g p) = f p := rfl

lemma tautAlgHom_ext {S A : Type*} [CommRing S] [CommRing A] [Algebra S A]
    {g : ℕ → Polynomial S} {f₁ f₂ : TautAlg S g →ₐ[S] A}
    (h : f₁.comp (tautMk S g) = f₂.comp (tautMk S g)) : f₁ = f₂ := by
  apply AlgHom.ext; intro x
  obtain ⟨p, rfl⟩ := tautMk_surjective S g x
  exact AlgHom.congr_fun h p

/-- Standard monomial generator `u^a v^j` in `TautAlg S g`. -/
noncomputable def tautMonom {S : Type*} [CommRing S] (g : ℕ → Polynomial S) (j a : ℕ) :
    TautAlg S g :=
  tautMk S g (Polynomial.monomial j (Polynomial.X ^ a))

/-- **Explicit free `S`-basis of `TautAlg S g`** indexed by `CellsOf α`, whenever each `g j` is
monic of degree `α.part j` with `j₁ ≤ j₂ → g j₂ ∣ g j₁`. -/
noncomputable def tautAlgBasis {S : Type*} [CommRing S] {g : ℕ → Polynomial S} {α : IntPartition}
    (hmonic : ∀ j, (g j).Monic)
    (hdeg : ∀ j, (g j).natDegree = α.part j)
    (hdvd : ∀ j₁ j₂, j₁ ≤ j₂ → g j₂ ∣ g j₁) :
    Module.Basis (CellsOf α) S (TautAlg S g) := by
  let toCoord : PolyUV S →ₗ[S] (CellsOf α → S) :=
    { toFun := fun f c => ((f.coeff c.1.1) %ₘ (g c.1.1)).coeff c.1.2
      map_add' := fun f₁ f₂ => funext fun c => by
        rw [Polynomial.coeff_add, Polynomial.add_modByMonic, Polynomial.coeff_add]; rfl
      map_smul' := fun s f => funext fun c => by
        change (((s • f).coeff c.1.1) %ₘ g c.1.1).coeff c.1.2 =
          s * ((f.coeff c.1.1 %ₘ g c.1.1).coeff c.1.2)
        rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.smul_modByMonic, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] }
  have hker : ∀ f : PolyUV S, toCoord f = 0 ↔ f ∈ collisionIdeal S g := by
    intro f
    rw [mem_collisionIdeal_iff hdvd]
    constructor
    · intro h0 j
      rw [← Polynomial.modByMonic_eq_zero_iff_dvd (hmonic j)]
      ext a
      rw [Polynomial.coeff_zero]
      by_cases ha : a < α.part j
      · exact congrFun h0 ⟨(j, a), ha⟩
      · by_cases h1 : g j = 1
        · rw [h1, Polynomial.modByMonic_one, Polynomial.coeff_zero]
        · have hlt : (f.coeff j %ₘ g j).natDegree < (g j).natDegree :=
            Polynomial.natDegree_modByMonic_lt (f.coeff j) (hmonic j) h1
          rw [hdeg j] at hlt
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (not_lt.mp ha))
    · intro hdiv
      funext c
      change ((f.coeff c.1.1) %ₘ (g c.1.1)).coeff c.1.2 = 0
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hmonic c.1.1)).mpr (hdiv c.1.1),
        Polynomial.coeff_zero]
  let toCoordQ : TautAlg S g →ₗ[S] (CellsOf α → S) :=
    { toFun := fun x => Quotient.liftOn' x.toQuot toCoord (fun f₁ f₂ hab => by
        have hmem : -f₁ + f₂ ∈ collisionIdeal S g := QuotientAddGroup.leftRel_apply.mp hab
        have h0 : toCoord (-f₁ + f₂) = 0 := (hker (-f₁ + f₂)).mpr hmem
        rw [map_add, map_neg] at h0
        exact neg_add_eq_zero.mp h0)
      map_add' := fun ⟨x⟩ ⟨y⟩ => Quotient.inductionOn₂' x y (fun f₁ f₂ => toCoord.map_add f₁ f₂)
      map_smul' := fun s ⟨x⟩ => Quotient.inductionOn' x (fun f => by
        change toCoord (Polynomial.C (Polynomial.C s) * f) = s • toCoord f
        have hsmul : Polynomial.C (Polynomial.C s) * f = s • f := by
          rw [Algebra.smul_def]; rfl
        rw [hsmul]
        exact toCoord.map_smul s f) }
  let fromCoord : (CellsOf α → S) → TautAlg S g := fun c =>
    tautMk S g (∑ cell : CellsOf α,
      Polynomial.monomial cell.1.1 (Polynomial.C (c cell) * Polynomial.X ^ cell.1.2))
  have hinj : Function.Injective toCoordQ := by
    intro ⟨x⟩ ⟨y⟩ hxy
    apply TautAlg.ext
    refine Quotient.inductionOn₂' x y (fun f₁ f₂ h => ?_) hxy
    have h0 : toCoord (f₁ - f₂) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr h
    exact Ideal.Quotient.eq.mpr ((hker (f₁ - f₂)).mp h0)
  have hright : ∀ c : CellsOf α → S, toCoordQ (fromCoord c) = c := by
    intro c
    rcases subsingleton_or_nontrivial S with hsub | hnt
    · exact Subsingleton.elim _ _
    · funext c₀
      change ((∑ cell : CellsOf α,
        Polynomial.monomial cell.1.1 (Polynomial.C (c cell) * Polynomial.X ^ cell.1.2)).coeff c₀.1.1 %ₘ
          g c₀.1.1).coeff c₀.1.2 = c c₀
      set P : Polynomial S := (∑ cell : CellsOf α,
        Polynomial.monomial cell.1.1 (Polynomial.C (c cell) * Polynomial.X ^ cell.1.2)).coeff c₀.1.1
      have hP_eq : P = ∑ cell : CellsOf α,
          if cell.1.1 = c₀.1.1 then Polynomial.C (c cell) * Polynomial.X ^ cell.1.2 else 0 := by
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
      have hdeg_lt : P.degree < (g c₀.1.1).degree := by
        rw [Polynomial.degree_eq_natDegree (hmonic c₀.1.1).ne_zero, hdeg c₀.1.1, hP_eq]
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro cell _
        split_ifs with h
        · calc (Polynomial.C (c cell) * Polynomial.X ^ cell.1.2).degree
              ≤ (cell.1.2 : WithBot ℕ) := Polynomial.degree_C_mul_X_pow_le cell.1.2 (c cell)
            _ < (α.part c₀.1.1 : WithBot ℕ) := by
                exact_mod_cast (h ▸ cell.2)
        · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      rw [(Polynomial.modByMonic_eq_self_iff (hmonic c₀.1.1)).mpr hdeg_lt, hP_eq,
        Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single c₀]
      · simp
      · intro cell _ hne
        split_ifs with h1
        · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
          intro h2
          exact hne (Subtype.ext (Prod.ext h1 h2.symm))
        · simp
      · intro h; exact absurd (Finset.mem_univ c₀) h
  let equiv : TautAlg S g ≃ₗ[S] (CellsOf α → S) :=
    LinearEquiv.ofBijective toCoordQ ⟨hinj, fun c => ⟨fromCoord c, hright c⟩⟩
  exact Module.Basis.ofEquivFun equiv

lemma tautAlgBasis_repr_mk {S : Type*} [CommRing S] {g : ℕ → Polynomial S} {α : IntPartition}
    (hmonic : ∀ j, (g j).Monic) (hdeg : ∀ j, (g j).natDegree = α.part j)
    (hdvd : ∀ j₁ j₂, j₁ ≤ j₂ → g j₂ ∣ g j₁) (f : PolyUV S) (c : CellsOf α) :
    (tautAlgBasis hmonic hdeg hdvd).repr (tautMk S g f) c =
      ((f.coeff c.1.1) %ₘ (g c.1.1)).coeff c.1.2 :=
  rfl

lemma tautAlgBasis_apply {S : Type*} [CommRing S] {g : ℕ → Polynomial S} {α : IntPartition}
    (hmonic : ∀ j, (g j).Monic) (hdeg : ∀ j, (g j).natDegree = α.part j)
    (hdvd : ∀ j₁ j₂, j₁ ≤ j₂ → g j₂ ∣ g j₁) (c : CellsOf α) :
    tautAlgBasis hmonic hdeg hdvd c = tautMonom g c.1.1 c.1.2 := by
  apply (tautAlgBasis hmonic hdeg hdvd).repr.injective
  ext c₀
  rw [Module.Basis.repr_self, Finsupp.single_apply, tautMonom, tautAlgBasis_repr_mk]
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · exact Subsingleton.elim _ _
  · rw [Polynomial.coeff_monomial_apply]
    by_cases h2 : c = c₀
    · subst h2
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have hdeg_lt : (Polynomial.X ^ c.1.2 : Polynomial S).degree < (g c.1.1).degree := by
        rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree (hmonic c.1.1).ne_zero, hdeg c.1.1]
        exact_mod_cast c.2
      rw [(Polynomial.modByMonic_eq_self_iff (hmonic c.1.1)).mpr hdeg_lt,
        Polynomial.coeff_X_pow, ite_eq_left rfl]
    · rw [ite_eq_right h2]
      by_cases h1 : c.1.1 = c₀.1.1
      · rw [ite_eq_left h1]
        have hne : c.1.2 ≠ c₀.1.2 := fun h => h2 (Subtype.ext (Prod.ext h1 h))
        have hdeg_lt : (Polynomial.X ^ c.1.2 : Polynomial S).degree < (g c₀.1.1).degree := by
          rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree (hmonic c₀.1.1).ne_zero, hdeg c₀.1.1]
          exact_mod_cast (h1 ▸ c.2)
        rw [(Polynomial.modByMonic_eq_self_iff (hmonic c₀.1.1)).mpr hdeg_lt,
          Polynomial.coeff_X_pow, ite_eq_right hne.symm]
      · rw [ite_eq_right h1, Polynomial.zero_modByMonic, Polynomial.coeff_zero]

lemma tautAlgBasis_tDeg_mul {S : Type*} [CommRing S] {g : ℕ → Polynomial S} {α : IntPartition}
    (hmonic : ∀ j, (g j).Monic) (hdeg : ∀ j, (g j).natDegree = α.part j)
    (hdvd : ∀ j₁ j₂, j₁ ≤ j₂ → g j₂ ∣ g j₁) (c₁ c₂ c₃ : CellsOf α)
    (hne : (tautAlgBasis hmonic hdeg hdvd).repr
      (tautAlgBasis hmonic hdeg hdvd c₁ * tautAlgBasis hmonic hdeg hdvd c₂) c₃ ≠ 0) :
    c₃.1.1 = c₁.1.1 + c₂.1.1 := by
  by_contra h
  apply hne
  rw [tautAlgBasis_apply, tautAlgBasis_apply, tautMonom, tautMonom, ← map_mul,
    Polynomial.monomial_mul_monomial, ← pow_add, tautAlgBasis_repr_mk, Polynomial.coeff_monomial_apply,
    ite_eq_right (Ne.symm h), Polynomial.zero_modByMonic, Polynomial.coeff_zero]

/-- Collision polynomial `g_{B, j}(u) = ∏_{i ∈ B} (u - z_i)^{(λ_i)_{j+1}}` (`paper.tex`, §3). -/
noncomputable def gPoly {r : ℕ} (lam : Fin r → IntPartition) (B : Finset (Fin r)) (j : ℕ) :
    Polynomial (BaseRing r) :=
  ∏ i ∈ B, (Polynomial.X - Polynomial.C (zVar i)) ^ (lam i).part j

lemma gPoly_monic {r : ℕ} (lam : Fin r → IntPartition) (B : Finset (Fin r)) (j : ℕ) :
    (gPoly lam B j).Monic :=
  Polynomial.monic_prod_of_monic B _ (fun i _ => (Polynomial.monic_X_sub_C (zVar i)).pow _)

lemma gPoly_natDegree {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) (B : Finset (Fin r))
    (j : ℕ) :
    (gPoly lam B j).natDegree = (blockSum lam B).part j := by
  have : IsDomain (BaseRing r) := baseRing_isDomain hr
  rw [gPoly, Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)]
  simp only [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_sub_C _),
    Polynomial.natDegree_X_sub_C, mul_one]
  rw [blockSum, IntPartition.part_sum]

lemma gPoly_dvd_of_le {r : ℕ} (lam : Fin r → IntPartition) (B : Finset (Fin r))
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    gPoly lam B j₂ ∣ gPoly lam B j₁ :=
  Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ ((lam i).part_anti hle)

lemma gPoly_map_baseRingEv0 {r : ℕ} (lam : Fin r → IntPartition)
    (B : Finset (Fin r)) (j : ℕ) :
    (gPoly lam B j).map (baseRingEv0 r).toRingHom = Polynomial.X ^ (blockSum lam B).part j := by
  rw [gPoly, Polynomial.map_prod]
  have hterm : ∀ i ∈ B,
      ((Polynomial.X - Polynomial.C (zVar i)) ^ (lam i).part j).map (baseRingEv0 r).toRingHom =
        Polynomial.X ^ (lam i).part j := fun i _ => by
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, baseRingEv0_zVar, map_zero, sub_zero]
  rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum, blockSum, IntPartition.part_sum]

lemma gPoly_biUnion {r : ℕ} (lam : Fin r → IntPartition) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Finset (Fin r))
    (hdisj : (s : Set ι).PairwiseDisjoint f) (j : ℕ) :
    gPoly lam (s.biUnion f) j = ∏ k ∈ s, gPoly lam (f k) j :=
  Finset.prod_biUnion hdisj

/-- Tautological block algebra `B(B) = R[u, v] / (v^j g_{B, j}(u))`. -/
abbrev BlockTautAlg {r : ℕ} (lam : Fin r → IntPartition) (B : Finset (Fin r)) :=
  TautAlg (BaseRing r) (gPoly lam B)

/-- Explicit free `BaseRing r`-basis of `BlockTautAlg lam B` indexed by `CellsOf (blockSum lam B)`. -/
noncomputable def blockTautAlgBasis {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (B : Finset (Fin r)) :
    Module.Basis (CellsOf (blockSum lam B)) (BaseRing r) (BlockTautAlg lam B) :=
  tautAlgBasis (gPoly_monic lam B) (gPoly_natDegree hr lam B) (fun _ _ h => gPoly_dvd_of_le lam B h)

/-- Monomial collision polynomial `u^{α_{j+1}}` in `ℂ[u]`. -/
noncomputable def monomialG (α : IntPartition) (j : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ α.part j

lemma monomialG_monic (α : IntPartition) (j : ℕ) : (monomialG α j).Monic :=
  Polynomial.monic_X_pow (α.part j)

lemma monomialG_natDegree (α : IntPartition) (j : ℕ) : (monomialG α j).natDegree = α.part j :=
  Polynomial.natDegree_X_pow (α.part j)

lemma monomialG_dvd_of_le (α : IntPartition) {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    monomialG α j₂ ∣ monomialG α j₁ :=
  pow_dvd_pow _ (α.part_anti hle)

/-- Monomial fiber algebra `ℂ[u, v] / I_α` at the origin `𝔪`. -/
abbrev MonomialTautAlg (α : IntPartition) :=
  TautAlg ℂ (monomialG α)

/-- Explicit `ℂ`-basis of `MonomialTautAlg α` indexed by `CellsOf α`. -/
noncomputable def monomialTautAlgBasis (α : IntPartition) :
    Module.Basis (CellsOf α) ℂ (MonomialTautAlg α) :=
  tautAlgBasis (monomialG_monic α) (monomialG_natDegree α) (fun _ _ h => monomialG_dvd_of_le α h)

/-- Arbitrary base change of a tautological algebra:
`S ⊗[R] TautAlg R g ≃ₐ[S] TautAlg S (fun j => (g j).map (algebraMap R S))`. -/
noncomputable def tautAlgBaseChangeEquiv (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (g : ℕ → Polynomial R) :
    S ⊗[R] TautAlg R g ≃ₐ[S] TautAlg S (fun j => (g j).map (algebraMap R S)) := by
  set gS : ℕ → Polynomial S := fun j => (g j).map (algebraMap R S)
  let polyMap : PolyUV R →ₐ[R] PolyUV S :=
    Polynomial.mapAlgHom (Polynomial.mapAlgHom (Algebra.ofId R S))
  have hpolyMap_mon : ∀ (j : ℕ) (p : Polynomial R),
      polyMap (Polynomial.monomial j p) =
        Polynomial.monomial j (p.map (algebraMap R S)) := by
    intro j p
    change (Polynomial.monomial j p).map (Polynomial.mapRingHom (algebraMap R S)) = _
    rw [Polynomial.map_monomial]
    rfl
  letI : Algebra R (TautAlg S gS) := Algebra.compHom (TautAlg S gS) (algebraMap R S)
  letI : IsScalarTower R S (TautAlg S gS) := IsScalarTower.of_algebraMap_eq (R := R) (S := S) (fun _ => rfl)
  let toTautS : TautAlg R g →ₐ[R] TautAlg S gS :=
    tautLiftₐ g
      (((tautMk S gS).restrictScalars R).comp polyMap) (by
        intro f hf
        change ((tautMk S gS) (polyMap f)) = 0
        rw [tautMk_eq_zero_iff]
        have hle : Ideal.map polyMap.toRingHom (collisionIdeal R g) ≤ collisionIdeal S gS := by
          rw [collisionIdeal, Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          change polyMap (Polynomial.monomial j (g j)) ∈ collisionIdeal S gS
          rw [hpolyMap_mon]
          exact Ideal.subset_span ⟨j, rfl⟩
        exact hle (Ideal.mem_map_of_mem polyMap.toRingHom hf))
  let toFun : S ⊗[R] TautAlg R g →ₐ[S] TautAlg S gS :=
    Algebra.TensorProduct.lift (Algebra.ofId S (TautAlg S gS)) toTautS
      (fun _ _ => Commute.all _ _)
  let uImg : S ⊗[R] TautAlg R g := (1 : S) ⊗ₜ[R] tautMonom g 0 1
  let vImg : S ⊗[R] TautAlg R g := (1 : S) ⊗ₜ[R] tautMonom g 1 0
  let evalU : Polynomial S →ₐ[S] S ⊗[R] TautAlg R g := Polynomial.aeval uImg
  let evalUV : PolyUV S →ₐ[S] S ⊗[R] TautAlg R g :=
    Polynomial.eval₂AlgHom evalU vImg (fun _ => Commute.all _ _)
  have htmul : ∀ (s₁ s₂ : S) (x₁ x₂ : TautAlg R g),
      ((s₁ ⊗ₜ[R] x₁ : S ⊗[R] TautAlg R g) * (s₂ ⊗ₜ[R] x₂ : S ⊗[R] TautAlg R g)) =
        (s₁ * s₂) ⊗ₜ[R] (x₁ * x₂) :=
    fun s₁ s₂ x₁ x₂ => Algebra.TensorProduct.tmul_mul_tmul s₁ s₂ x₁ x₂
  have hevalU_map : ∀ p : Polynomial R,
      evalU (p.map (algebraMap R S)) = (1 : S) ⊗ₜ[R] tautMk R g (Polynomial.C p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [Polynomial.map_add, map_add, hp₁, hp₂, Polynomial.C_add, map_add, TensorProduct.tmul_add]
    | monomial a r =>
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X]
      have hpow : uImg ^ a = (1 : S) ⊗ₜ[R] tautMonom g 0 a := by
        induction a with
        | zero =>
          simp only [pow_zero, tautMonom, Polynomial.monomial_zero_left, map_one]; rfl
        | succ a iha =>
          rw [pow_succ, iha]
          change ((1 : S) ⊗ₜ[R] tautMonom g 0 a) * ((1 : S) ⊗ₜ[R] tautMonom g 0 1) = _
          rw [htmul, one_mul, tautMonom, tautMonom, ← map_mul,
            Polynomial.monomial_mul_monomial, zero_add, ← pow_add]
          rfl
      rw [hpow, Algebra.TensorProduct.algebraMap_apply, htmul, mul_one, one_mul]
      rw [← mul_one (algebraMap R S r), ← Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply,
        TensorProduct.smul_tmul, tautMonom, ← map_smul]
      congr 2
      ext k
      rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial_apply, Polynomial.coeff_C]
      by_cases hk : k = 0
      · subst hk; simp [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
      · simp [hk, Ne.symm hk]
  have hvImg_pow : ∀ j : ℕ, vImg ^ j = (1 : S) ⊗ₜ[R] tautMonom g j 0 := by
    intro j
    induction j with
    | zero => simp only [pow_zero, tautMonom, Polynomial.monomial_zero_left, map_one]; rfl
    | succ j ihj =>
      rw [pow_succ, ihj]
      change ((1 : S) ⊗ₜ[R] tautMonom g j 0) * ((1 : S) ⊗ₜ[R] tautMonom g 1 0) = _
      rw [htmul, one_mul, tautMonom, tautMonom, ← map_mul,
        Polynomial.monomial_mul_monomial, pow_zero, one_mul]
      rfl
  let invFun : TautAlg S gS →ₐ[S] S ⊗[R] TautAlg R g :=
    tautLiftₐ gS evalUV (by
      intro f hf
      have hle : collisionIdeal S gS ≤ RingHom.ker evalUV.toRingHom := by
        rw [collisionIdeal, Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        change evalUV (Polynomial.monomial j (gS j)) = 0
        rw [show evalUV (Polynomial.monomial j (gS j)) = evalU (gS j) * vImg ^ j by
          exact Polynomial.eval₂_monomial _ _]
        rw [hevalU_map (g j), hvImg_pow j, htmul, one_mul,
          tautMonom, ← map_mul]
        have hmul : Polynomial.C (g j) * Polynomial.monomial j (Polynomial.X ^ 0) =
            Polynomial.monomial j (g j) := by
          ext k
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
          split_ifs <;> simp
        rw [hmul]
        have h0 : tautMk R g (Polynomial.monomial j (g j)) = 0 := by
          rw [tautMk_eq_zero_iff]
          exact Ideal.subset_span ⟨j, rfl⟩
        rw [h0, TensorProduct.tmul_zero]
      exact hle hf)
  have hleft : invFun.comp toFun = AlgHom.id S (S ⊗[R] TautAlg R g) := by
    apply Algebra.TensorProduct.ext (by ext)
    apply tautAlgHom_ext
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      change invFun (toFun ((1 : S) ⊗ₜ[R] tautMk R g (Polynomial.C Polynomial.X))) =
        (1 : S) ⊗ₜ[R] tautMk R g (Polynomial.C Polynomial.X)
      have h1 : toFun ((1 : S) ⊗ₜ[R] tautMk R g (Polynomial.C Polynomial.X)) =
          tautMk S gS (Polynomial.C Polynomial.X) := by
        change (Algebra.ofId S (TautAlg S gS) 1) *
          tautMk S gS ((Polynomial.C Polynomial.X).map (Polynomial.mapRingHom (algebraMap R S))) = _
        rw [map_one, one_mul, Polynomial.map_C]
        change tautMk S gS (Polynomial.C (Polynomial.X.map (algebraMap R S))) = _
        rw [Polynomial.map_X]
      rw [h1]
      change evalUV (Polynomial.C Polynomial.X) = _
      simp only [evalUV, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C, AlgHom.coe_toRingHom,
        evalU, Polynomial.aeval_X, uImg, tautMonom, Polynomial.monomial_zero_left, pow_one]
    · change invFun (toFun ((1 : S) ⊗ₜ[R] tautMk R g Polynomial.X)) =
        (1 : S) ⊗ₜ[R] tautMk R g Polynomial.X
      have h1 : toFun ((1 : S) ⊗ₜ[R] tautMk R g Polynomial.X) = tautMk S gS Polynomial.X := by
        change (Algebra.ofId S (TautAlg S gS) 1) *
          tautMk S gS (Polynomial.X.map (Polynomial.mapRingHom (algebraMap R S))) = _
        rw [map_one, one_mul, Polynomial.map_X]
      rw [h1]
      change evalUV Polynomial.X = _
      simp only [evalUV, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_X, vImg, tautMonom,
        pow_zero, Polynomial.monomial_one_one_eq_X]
  have hright : toFun.comp invFun = AlgHom.id S (TautAlg S gS) := by
    apply tautAlgHom_ext
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      change toFun (evalUV (Polynomial.C Polynomial.X)) = tautMk S gS (Polynomial.C Polynomial.X)
      have he1 : evalUV (Polynomial.C Polynomial.X) = (1 : S) ⊗ₜ[R] tautMk R g (Polynomial.C Polynomial.X) := by
        simp only [evalUV, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C, AlgHom.coe_toRingHom,
          evalU, Polynomial.aeval_X, uImg, tautMonom, Polynomial.monomial_zero_left, pow_one]
      rw [he1]
      change (Algebra.ofId S (TautAlg S gS) 1) *
        tautMk S gS ((Polynomial.C Polynomial.X).map (Polynomial.mapRingHom (algebraMap R S))) = _
      rw [map_one, one_mul, Polynomial.map_C]
      change tautMk S gS (Polynomial.C (Polynomial.X.map (algebraMap R S))) = _
      rw [Polynomial.map_X]
    · change toFun (evalUV Polynomial.X) = tautMk S gS Polynomial.X
      have he2 : evalUV Polynomial.X = (1 : S) ⊗ₜ[R] tautMk R g Polynomial.X := by
        simp only [evalUV, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_X, vImg, tautMonom,
          pow_zero, Polynomial.monomial_one_one_eq_X]
      rw [he2]
      change (Algebra.ofId S (TautAlg S gS) 1) *
        tautMk S gS (Polynomial.X.map (Polynomial.mapRingHom (algebraMap R S))) = _
      rw [map_one, one_mul, Polynomial.map_X]
  exact AlgEquiv.ofAlgHom toFun invFun hright hleft

lemma tautAlgBaseChangeEquiv_tmul_monom (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (g : ℕ → Polynomial R) (s : S) (j a : ℕ) :
    tautAlgBaseChangeEquiv R S g (s ⊗ₜ[R] tautMonom g j a) =
      s • tautMonom (fun k => (g k).map (algebraMap R S)) j a := by
  change (Algebra.ofId S _ s) * tautMk S _
    ((Polynomial.monomial j (Polynomial.X ^ a : Polynomial R)).map
      (Polynomial.mapRingHom (algebraMap R S))) = _
  rw [Polynomial.map_monomial, show (Polynomial.mapRingHom (algebraMap R S)) (Polynomial.X ^ a) =
    Polynomial.X ^ a by simp, Algebra.smul_def]
  rfl

/-- **Chinese Remainder Theorem splitting of tautological algebras**:
if `g i j` are pairwise coprime in `S[u]` for every `j` and antitone under divisibility in `j`,
then `TautAlg S (fun j => ∏ i, g i j) ≃ₐ[S] ∀ i, TautAlg S (g i)`. -/
noncomputable def tautAlgCRTEquiv {S I : Type*} [CommRing S] [Fintype I] [DecidableEq I]
    (g : I → ℕ → Polynomial S)
    (hcop : ∀ j : ℕ, Pairwise (fun i₁ i₂ => IsCoprime (g i₁ j) (g i₂ j)))
    (hdvd : ∀ i j₁ j₂, j₁ ≤ j₂ → g i j₂ ∣ g i j₁) :
    TautAlg S (fun j => ∏ i : I, g i j) ≃ₐ[S] (∀ i : I, TautAlg S (g i)) := by
  set gTot : ℕ → Polynomial S := fun j => ∏ i : I, g i j
  have hdvdTot : ∀ j₁ j₂, j₁ ≤ j₂ → gTot j₂ ∣ gTot j₁ := fun j₁ j₂ hle =>
    Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hdvd i j₁ j₂ hle
  let proj : ∀ i : I, TautAlg S gTot →ₐ[S] TautAlg S (g i) := fun i =>
    tautLiftₐ gTot (tautMk S (g i)) (by
      intro f hf
      rw [tautMk_eq_zero_iff]
      rw [mem_collisionIdeal_iff hdvdTot] at hf
      rw [mem_collisionIdeal_iff (hdvd i)]
      intro j
      exact (Finset.dvd_prod_of_mem (fun k => g k j) (Finset.mem_univ i)).trans (hf j))
  let φ : TautAlg S gTot →ₐ[S] (∀ i : I, TautAlg S (g i)) := AlgHom.pi proj
  have hinj : Function.Injective φ := by
    intro x y hxy
    obtain ⟨f₁, rfl⟩ := tautMk_surjective S gTot x
    obtain ⟨f₂, rfl⟩ := tautMk_surjective S gTot y
    rw [tautMk_eq_iff, mem_collisionIdeal_iff hdvdTot]
    intro j
    refine Finset.prod_dvd_of_coprime (fun i₁ _ i₂ _ hne => hcop j hne) (fun i _ => ?_)
    have hi : tautMk S (g i) f₁ = tautMk S (g i) f₂ := congrFun hxy i
    have hmem : f₁ - f₂ ∈ collisionIdeal S (g i) := (tautMk_eq_iff (g i) f₁ f₂).mp hi
    exact (mem_collisionIdeal_iff (hdvd i) _).mp hmem j
  have hsurj : Function.Surjective φ := by
    intro y
    choose f hf using fun i : I => tautMk_surjective S (g i) (y i)
    let N : ℕ := Finset.univ.sup (fun i : I => (f i).natDegree) + 1
    have hcoeff : ∀ j : ℕ, ∃ p : Polynomial S, ∀ i : I, g i j ∣ p - (f i).coeff j := by
      intro j
      let J : I → Ideal (Polynomial S) := fun i => Ideal.span {g i j}
      have hcopJ : Pairwise (fun i₁ i₂ => IsCoprime (J i₁) (J i₂)) := by
        intro i₁ i₂ hne
        obtain ⟨u, v, huv⟩ := hcop j hne
        refine ⟨1, 1, ?_⟩
        rw [one_mul, one_mul, Ideal.one_eq_top, Ideal.eq_top_iff_one, ← huv]
        exact Submodule.add_mem_sup
          (Ideal.mul_mem_left _ u (Ideal.subset_span rfl))
          (Ideal.mul_mem_left _ v (Ideal.subset_span rfl))
      let crt := Ideal.quotientInfRingEquivPiQuotient J hcopJ
      obtain ⟨q, hq⟩ := crt.surjective (fun i => Ideal.Quotient.mk (J i) ((f i).coeff j))
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨p, fun i => ?_⟩
      have hi : Ideal.Quotient.mk (J i) p = Ideal.Quotient.mk (J i) ((f i).coeff j) :=
        congrFun hq i
      have hmem : p - (f i).coeff j ∈ J i := Ideal.Quotient.eq.mp hi
      exact Ideal.mem_span_singleton.mp hmem
    choose p hp using hcoeff
    let F : PolyUV S := ∑ j ∈ Finset.range N, Polynomial.monomial j (p j)
    refine ⟨tautMk S gTot F, funext fun i => ?_⟩
    rw [← hf i]
    change tautMk S (g i) F = tautMk S (g i) (f i)
    rw [tautMk_eq_iff, mem_collisionIdeal_iff (hdvd i)]
    intro j
    rw [Polynomial.coeff_sub]
    by_cases hj : j < N
    · have hFj : F.coeff j = p j := by
        simp only [F, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
      rw [hFj]
      exact hp j i
    · have hFj : F.coeff j = 0 := by
        simp only [F, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        simp [show k ≠ j by omega]
      have hfj : (f i).coeff j = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hle : (f i).natDegree ≤ Finset.univ.sup (fun k : I => (f k).natDegree) :=
          Finset.le_sup (f := fun k : I => (f k).natDegree) (Finset.mem_univ i)
        omega
      rw [hFj, hfj, sub_self]
      exact dvd_zero _
  exact AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-- Pairwise coprimality of `(X - a)^m` and `(X - b)^k` whenever `a - b` is a unit in `S`. -/
lemma isCoprime_X_sub_C_of_isUnit {S : Type*} [CommRing S] {a b : S} (hu : IsUnit (a - b)) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  obtain ⟨u, hu_eq⟩ := hu
  refine ⟨Polynomial.C (-(u⁻¹ : Sˣ) : S), Polynomial.C ((u⁻¹ : Sˣ) : S), ?_⟩
  calc Polynomial.C (-(u⁻¹ : Sˣ) : S) * (Polynomial.X - Polynomial.C a) +
        Polynomial.C ((u⁻¹ : Sˣ) : S) * (Polynomial.X - Polynomial.C b)
      = Polynomial.C (((u⁻¹ : Sˣ) : S) * (a - b)) := by
          simp only [map_neg, map_mul, map_sub]; ring
    _ = Polynomial.C 1 := by rw [← hu_eq]; simp
    _ = 1 := map_one _

lemma isCoprime_gPoly_map {r : ℕ} {S : Type*} [CommRing S] [Algebra (BaseRing r) S]
    (lam : Fin r → IntPartition) {C₁ C₂ : Finset (Fin r)}
    (hunit : ∀ i₁ ∈ C₁, ∀ i₂ ∈ C₂, IsUnit (algebraMap (BaseRing r) S (zVar i₁ - zVar i₂)))
    (j : ℕ) :
    IsCoprime ((gPoly lam C₁ j).map (algebraMap (BaseRing r) S))
      ((gPoly lam C₂ j).map (algebraMap (BaseRing r) S)) := by
  simp only [gPoly, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  refine IsCoprime.prod_left fun i₁ hi₁ => IsCoprime.prod_right fun i₂ hi₂ => ?_
  have hu : IsUnit (algebraMap (BaseRing r) S (zVar i₁) - algebraMap (BaseRing r) S (zVar i₂)) := by
    rw [← map_sub]; exact hunit i₁ hi₁ i₂ hi₂
  exact ((isCoprime_X_sub_C_of_isUnit hu).pow_left).pow_right

/-! ## Section 4: Bigrading, `S_L`-Action, `GarsiaHaimanMod`, `HaimanProcesiBundle`, and `PartAlg` -/

/-- Construct a `Bigrading hr M` from any finite free `BaseRing r`-basis `b : Basis ι (BaseRing r) M`
with generator bidegrees `qDeg tDeg : ι → ℕ`. -/
noncomputable def Bigrading.ofBasis {r : ℕ} (hr : 1 ≤ r) {M ι : Type*} [AddCommGroup M]
    [Module (BaseRing r) M] [Module ℂ M] [IsScalarTower ℂ (BaseRing r) M]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (BaseRing r) M) (qDeg tDeg : ι → ℕ) :
    Bigrading hr M where
  piece q t :=
    { carrier := {x | ∀ i : ι, b.repr x i ∈
        if tDeg i = t ∧ qDeg i ≤ q then baseRingDeg hr (q - qDeg i) else ⊥}
      add_mem' := fun {x y} hx hy i => by
        rw [map_add, Finsupp.add_apply]
        exact Submodule.add_mem _ (hx i) (hy i)
      zero_mem' := fun i => by
        rw [map_zero, Finsupp.zero_apply]
        exact Submodule.zero_mem _
      smul_mem' := fun c {x} hx i => by
        rw [← algebraMap_smul (BaseRing r) c x, map_smul, Finsupp.smul_apply, algebraMap_smul]
        exact Submodule.smul_mem _ c (hx i) }
  comp q t :=
    { toFun := fun x =>
        ∑ i : ι, (if tDeg i = t ∧ qDeg i ≤ q then
          baseRingComp hr (q - qDeg i) (b.repr x i) else 0) • b i
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_add, Finsupp.add_apply]
        split_ifs
        · rw [map_add, add_smul]
        · rw [zero_smul (BaseRing r) (b i), add_zero]
      map_smul' := fun c x => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← algebraMap_smul (BaseRing r) c x, map_smul, Finsupp.smul_apply, algebraMap_smul]
        split_ifs
        · rw [map_smul, smul_assoc]; rfl
        · rw [zero_smul (BaseRing r) (b i), smul_zero] }
  comp_mem q t x i := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finsupp.coe_finsetSum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    split_ifs with h
    · exact baseRingComp_mem hr (q - qDeg i) _
    · exact Submodule.zero_mem _
  comp_of_mem {q₁ t₁ q₂ t₂ x} hx := by
    change ∑ i : ι, (if tDeg i = t₂ ∧ qDeg i ≤ q₂ then
      baseRingComp hr (q₂ - qDeg i) (b.repr x i) else 0) • b i = _
    split_ifs with heq
    · rcases heq with ⟨rfl, rfl⟩
      conv_rhs => rw [← b.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := hx i
      split_ifs at hi with h
      · rw [ite_eq_left h, baseRingComp_of_mem hr hi, ite_eq_left rfl]
      · rw [Submodule.mem_bot] at hi; rw [ite_eq_right h, hi]
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hi := hx i
      split_ifs with h2
      · split_ifs at hi with h1
        · rw [baseRingComp_of_mem hr hi, ite_eq_right]
          · exact zero_smul (BaseRing r) (b i)
          · intro hsub
            apply heq
            exact ⟨by omega, h1.1.symm.trans h2.1⟩
        · rw [Submodule.mem_bot] at hi; rw [hi, map_zero, zero_smul (BaseRing r) (b i)]
      · exact zero_smul (BaseRing r) (b i)
  sum_comp x := by
    choose Ni hNi using fun i : ι => baseRing_sum_comp hr (b.repr x i)
    let Qmax : ℕ := Finset.univ.sup (fun i : ι => qDeg i + Ni i) + 1
    let Tmax : ℕ := Finset.univ.sup tDeg + 1
    refine ⟨Finset.range Qmax ×ˢ Finset.range Tmax, ?_⟩
    conv_lhs => rw [← b.sum_repr x]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [Finset.sum_product]
    have hT : tDeg i ∈ Finset.range Tmax := by
      rw [Finset.mem_range]
      have := Finset.le_sup (f := tDeg) (Finset.mem_univ i)
      omega
    have hinner : ∀ q ∈ Finset.range Qmax,
        (∑ t ∈ Finset.range Tmax,
          if tDeg i = t ∧ qDeg i ≤ q then baseRingComp hr (q - qDeg i) (b.repr x i) else 0) =
        if qDeg i ≤ q then baseRingComp hr (q - qDeg i) (b.repr x i) else 0 := by
      intro q _
      rw [Finset.sum_eq_single (tDeg i)]
      · by_cases hq : qDeg i ≤ q <;> simp [hq]
      · intro t _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hT hnot
    rw [Finset.sum_congr rfl hinner]
    conv_lhs => rw [hNi i]
    symm
    have hsub : (Finset.range (Ni i)).image (fun k => qDeg i + k) ⊆ Finset.range Qmax := by
      intro q hq
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
      rw [Finset.mem_range] at hk ⊢
      have := Finset.le_sup (f := fun j : ι => qDeg j + Ni j) (Finset.mem_univ i)
      omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · intro q _ hq_not
      split_ifs with hq
      · have hgt : Ni i ≤ q - qDeg i := by
          by_contra hlt
          push Not at hlt
          exact hq_not (Finset.mem_image.mpr ⟨q - qDeg i, Finset.mem_range.mpr hlt, by omega⟩)
        conv_lhs => rw [hNi i]
        rw [map_sum]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [baseRingComp_of_mem hr (baseRingComp_mem hr k _), ite_eq_right (by omega)]
      · rfl
  smul_mem {k q t a x} ha hx i := by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hi := hx i
    split_ifs with h2
    · split_ifs at hi with h1
      · have hmul := baseRingDeg_mul hr ha hi
        have heq : k + (q - qDeg i) = k + q - qDeg i := by omega
        exact heq ▸ hmul
      · rw [Submodule.mem_bot] at hi; rw [hi, mul_zero]
        exact Submodule.zero_mem _
    · split_ifs at hi with h1
      · exfalso; exact h2 ⟨h1.1, by omega⟩
      · rw [Submodule.mem_bot] at hi; rw [hi, mul_zero]
        exact Submodule.zero_mem _

lemma Bigrading.ofBasis_basis_mem {r : ℕ} (hr : 1 ≤ r) {M ι : Type*} [AddCommGroup M]
    [Module (BaseRing r) M] [Module ℂ M] [IsScalarTower ℂ (BaseRing r) M]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (BaseRing r) M) (qDeg tDeg : ι → ℕ) (i : ι) :
    b i ∈ (Bigrading.ofBasis hr b qDeg tDeg).piece (qDeg i) (tDeg i) := by
  intro j
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left ⟨rfl, le_refl _⟩, Nat.sub_self]
    simpa only [map_one] using algebraMap_mem_baseRingDeg_zero hr 1
  · rw [ite_eq_right hij]
    exact Submodule.zero_mem _

/-- Multiplicativity criterion for `Bigrading.ofBasis` on a `BaseRing r`-algebra. -/
lemma Bigrading.ofBasis_mul_mem {r : ℕ} (hr : 1 ≤ r) {A ι : Type*} [CommRing A]
    [Algebra (BaseRing r) A] [Module ℂ A] [IsScalarTower ℂ (BaseRing r) A]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (BaseRing r) A) (qDeg tDeg : ι → ℕ)
    (hstruct : ∀ i j k : ι, b.repr (b i * b j) k ∈
      if tDeg k = tDeg i + tDeg j ∧ qDeg k ≤ qDeg i + qDeg j
      then baseRingDeg hr (qDeg i + qDeg j - qDeg k) else ⊥)
    {q₁ t₁ q₂ t₂ : ℕ} {x y : A}
    (hx : x ∈ (Bigrading.ofBasis hr b qDeg tDeg).piece q₁ t₁)
    (hy : y ∈ (Bigrading.ofBasis hr b qDeg tDeg).piece q₂ t₂) :
    x * y ∈ (Bigrading.ofBasis hr b qDeg tDeg).piece (q₁ + q₂) (t₁ + t₂) := by
  intro k
  rw [← b.sum_repr x, ← b.sum_repr y, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  rw [map_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hi := hx i
  have hj := hy j
  have hk := hstruct i j k
  split_ifs at hi with h1
  · split_ifs at hj with h2
    · split_ifs at hk with h3
      · rw [ite_eq_left ⟨by omega, by omega⟩]
        have hmul := baseRingDeg_mul hr (baseRingDeg_mul hr hi hj) hk
        have heq : q₁ - qDeg i + (q₂ - qDeg j) + (qDeg i + qDeg j - qDeg k) =
            q₁ + q₂ - qDeg k := by omega
        exact heq ▸ hmul
      · rw [Submodule.mem_bot] at hk; rw [hk, mul_zero]; exact Submodule.zero_mem _
    · rw [Submodule.mem_bot] at hj; rw [hj, mul_zero, zero_mul]; exact Submodule.zero_mem _
  · rw [Submodule.mem_bot] at hi; rw [hi, zero_mul, zero_mul]; exact Submodule.zero_mem _

/-- A polynomial `f ∈ (BaseRing r)[u]` is `d`-homogeneous (where `deg(u) = 1` and `deg(z_i) = 1`)
iff `f.coeff k ∈ baseRingDeg hr (d - k)` for `k ≤ d` and `f.coeff k = 0` for `k > d`. -/
def IsPolyDegHomog {r : ℕ} (hr : 1 ≤ r) (d : ℕ) (f : Polynomial (BaseRing r)) : Prop :=
  ∀ k : ℕ, f.coeff k ∈ if k ≤ d then baseRingDeg hr (d - k) else ⊥

lemma isPolyDegHomog_zero {r : ℕ} (hr : 1 ≤ r) (d : ℕ) : IsPolyDegHomog hr d 0 := fun k => by
  rw [Polynomial.coeff_zero]; exact Submodule.zero_mem _

lemma isPolyDegHomog_one {r : ℕ} (hr : 1 ≤ r) : IsPolyDegHomog hr 0 1 := fun k => by
  rw [Polynomial.coeff_one]
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left rfl, ite_eq_left (le_refl 0), Nat.sub_self]
    simpa only [map_one] using algebraMap_mem_baseRingDeg_zero hr 1
  · rw [ite_eq_right hk]; exact Submodule.zero_mem _

lemma isPolyDegHomog_sub {r : ℕ} {hr : 1 ≤ r} {d : ℕ} {f g : Polynomial (BaseRing r)}
    (hf : IsPolyDegHomog hr d f) (hg : IsPolyDegHomog hr d g) :
    IsPolyDegHomog hr d (f - g) := fun k => by
  rw [Polynomial.coeff_sub]; exact Submodule.sub_mem _ (hf k) (hg k)

lemma isPolyDegHomog_mul {r : ℕ} {hr : 1 ≤ r} {d₁ d₂ : ℕ} {f g : Polynomial (BaseRing r)}
    (hf : IsPolyDegHomog hr d₁ f) (hg : IsPolyDegHomog hr d₂ g) :
    IsPolyDegHomog hr (d₁ + d₂) (f * g) := fun k => by
  rw [Polynomial.coeff_mul]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
  have h1 := hf p.1
  have h2 := hg p.2
  split_ifs at h1 with hp1
  · split_ifs at h2 with hp2
    · rw [ite_eq_left (by omega)]
      have hmul := baseRingDeg_mul hr h1 h2
      have heq : d₁ - p.1 + (d₂ - p.2) = d₁ + d₂ - k := by omega
      exact heq ▸ hmul
    · rw [Submodule.mem_bot] at h2; rw [h2, mul_zero]; exact Submodule.zero_mem _
  · rw [Submodule.mem_bot] at h1; rw [h1, zero_mul]; exact Submodule.zero_mem _

lemma isPolyDegHomog_X_pow {r : ℕ} (hr : 1 ≤ r) (a : ℕ) :
    IsPolyDegHomog hr a (Polynomial.X ^ a) := fun k => by
  rw [Polynomial.coeff_X_pow]
  by_cases hk : k = a
  · subst hk
    rw [ite_eq_left rfl, ite_eq_left (le_refl _), Nat.sub_self]
    simpa only [map_one] using algebraMap_mem_baseRingDeg_zero hr 1
  · rw [ite_eq_right hk]; exact Submodule.zero_mem _

lemma isPolyDegHomog_X_sub_C_zVar {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    IsPolyDegHomog hr 1 (Polynomial.X - Polynomial.C (zVar i)) := fun k => by
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  match k with
  | 0 =>
    simp only [one_ne_zero, ↓reduceIte, zero_sub, Nat.zero_le, Nat.sub_zero]
    exact Submodule.neg_mem _ (zVar_mem_baseRingDeg_one hr i)
  | 1 =>
    simp only [↓reduceIte, Nat.one_ne_zero, sub_zero, le_refl, Nat.sub_self]
    simpa only [map_one] using algebraMap_mem_baseRingDeg_zero hr 1
  | k + 2 =>
    simp only [show (1 : ℕ) ≠ k + 2 by omega, show k + 2 ≠ 0 by omega, ↓reduceIte, sub_self]
    exact Submodule.zero_mem _

lemma isPolyDegHomog_pow {r : ℕ} {hr : 1 ≤ r} {d : ℕ} {f : Polynomial (BaseRing r)}
    (hf : IsPolyDegHomog hr d f) (m : ℕ) :
    IsPolyDegHomog hr (m * d) (f ^ m) := by
  induction m with
  | zero => simpa using isPolyDegHomog_one hr
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact isPolyDegHomog_mul ih hf

lemma isPolyDegHomog_gPoly {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (B : Finset (Fin r)) (j : ℕ) :
    IsPolyDegHomog hr ((blockSum lam B).part j) (gPoly lam B j) := by
  rw [blockSum, IntPartition.part_sum, gPoly]
  induction B using Finset.induction_on with
  | empty => simpa using isPolyDegHomog_one hr
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h1 := isPolyDegHomog_pow (isPolyDegHomog_X_sub_C_zVar hr i) ((lam i).part j)
    rw [mul_one] at h1
    exact isPolyDegHomog_mul h1 ih

lemma isPolyDegHomog_C_mul_X_pow {r : ℕ} {hr : 1 ≤ r} {a b : ℕ} {c : BaseRing r}
    (hc : c ∈ baseRingDeg hr a) :
    IsPolyDegHomog hr (a + b) (Polynomial.C c * Polynomial.X ^ b) := fun k => by
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k = b
  · subst hk
    rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.add_sub_cancel]
    exact hc
  · rw [ite_eq_right hk]; exact Submodule.zero_mem _

/-- Remainder modulo a monic homogeneous polynomial preserves polynomial homogeneity. -/
lemma isPolyDegHomog_modByMonic {r : ℕ} {hr : 1 ≤ r} {g : Polynomial (BaseRing r)}
    (hg_monic : g.Monic) (hg_hom : IsPolyDegHomog hr g.natDegree g) :
    ∀ (n : ℕ) (d : ℕ) (f : Polynomial (BaseRing r)),
      f.natDegree ≤ n → IsPolyDegHomog hr d f → IsPolyDegHomog hr d (f %ₘ g) := by
  have : IsDomain (BaseRing r) := baseRing_isDomain hr
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d f hdeg hf
    by_cases hf0 : f = 0
    · subst hf0; rw [Polynomial.zero_modByMonic]; exact isPolyDegHomog_zero hr d
    · by_cases hlt : f.natDegree < g.natDegree
      · have hdeg_lt : f.degree < g.degree := by
          rw [Polynomial.degree_eq_natDegree hf0, Polynomial.degree_eq_natDegree hg_monic.ne_zero]
          exact_mod_cast hlt
        rw [(Polynomial.modByMonic_eq_self_iff hg_monic).mpr hdeg_lt]
        exact hf
      · have hge : g.natDegree ≤ f.natDegree := not_lt.mp hlt
        set m := f.natDegree
        have hm_le_d : m ≤ d := by
          by_contra hgt
          have hmem := hf m
          rw [ite_eq_right hgt, Submodule.mem_bot] at hmem
          exact (Polynomial.leadingCoeff_ne_zero.mpr hf0) hmem
        have hlc : f.leadingCoeff ∈ baseRingDeg hr (d - m) := by
          have hmem := hf m
          rw [ite_eq_left hm_le_d] at hmem
          exact hmem
        let q := Polynomial.C f.leadingCoeff * Polynomial.X ^ (m - g.natDegree)
        let f₁ := f - q * g
        have hmod_eq : f₁ %ₘ g = f %ₘ g := by
          rw [Polynomial.sub_modByMonic,
            (Polynomial.modByMonic_eq_zero_iff_dvd hg_monic).mpr (dvd_mul_left g q), sub_zero]
        have hf1_hom : IsPolyDegHomog hr d f₁ := by
          apply isPolyDegHomog_sub hf
          have hqg := isPolyDegHomog_mul (isPolyDegHomog_C_mul_X_pow (b := m - g.natDegree) hlc) hg_hom
          have heq : (d - m) + (m - g.natDegree) + g.natDegree = d := by omega
          exact heq ▸ hqg
        by_cases hf1_0 : f₁ = 0
        · rw [← hmod_eq, hf1_0, Polynomial.zero_modByMonic]; exact isPolyDegHomog_zero hr d
        · have hf1_lt : f₁.natDegree < m := by
            have hdeg_lt : f₁.degree < (m : WithBot ℕ) := by
              rw [Polynomial.degree_lt_iff_coeff_zero]
              intro k hk
              rw [show f₁ = f - q * g from rfl, Polynomial.coeff_sub]
              by_cases hkm : k = m
              · subst hkm
                have hq_coeff : (q * g).coeff m = f.leadingCoeff := by
                  have hq_ne : q ≠ 0 := by
                    intro hq0
                    have hc0 := congrArg (fun p => p.coeff (m - g.natDegree)) hq0
                    rw [Polynomial.coeff_zero, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hc0
                    exact (Polynomial.leadingCoeff_ne_zero.mpr hf0) hc0
                  have hdeg_q : q.natDegree = m - g.natDegree := by
                    rw [Polynomial.natDegree_C_mul_X_pow (m - g.natDegree) f.leadingCoeff
                      (Polynomial.leadingCoeff_ne_zero.mpr hf0)]
                  have hdeg_qg : (q * g).natDegree = m := by
                    rw [mul_comm q g, hg_monic.natDegree_mul' hq_ne, hdeg_q]
                    omega
                  have hlc_qg : (q * g).leadingCoeff = f.leadingCoeff := by
                    rw [Polynomial.leadingCoeff_mul, hg_monic.leadingCoeff, mul_one,
                      Polynomial.leadingCoeff_C_mul_X_pow]
                  rw [← hdeg_qg]; exact hlc_qg
                rw [hq_coeff]
                exact sub_self _
              · have hgt_m : m < k := lt_of_le_of_ne hk (Ne.symm hkm)
                have hf_k : f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt_m
                have hqg_k : (q * g).coeff k = 0 := by
                  apply Polynomial.coeff_eq_zero_of_natDegree_lt
                  have hle_qg : (q * g).natDegree ≤ m := by
                    calc (q * g).natDegree ≤ q.natDegree + g.natDegree := Polynomial.natDegree_mul_le
                      _ ≤ (m - g.natDegree) + g.natDegree := by
                          gcongr; exact Polynomial.natDegree_C_mul_X_pow_le _ _
                      _ = m := Nat.sub_add_cancel hge
                  omega
                rw [hf_k, hqg_k, sub_zero]
            rw [Polynomial.degree_eq_natDegree hf1_0] at hdeg_lt
            exact_mod_cast hdeg_lt
          rw [← hmod_eq]
          exact ih f₁.natDegree (lt_of_lt_of_le hf1_lt hdeg) d f₁ (le_refl _) hf1_hom

/-- Complex algebra structure on `BlockTautAlg lam B` via `ℂ → BaseRing r → BlockTautAlg lam B`.
Note: Mathlib automatically lifts `Module ℂ` and `IsScalarTower ℂ (BaseRing r)` to `TensorPow`,
`ProcesiQuot`, and `PartAlg` via `PiTensorProduct.module'` and `Submodule.Quotient.module'`. -/
noncomputable instance instAlgebraComplexBlockTautAlg {r : ℕ} (lam : Fin r → IntPartition)
    (B : Finset (Fin r)) : Algebra ℂ (BlockTautAlg lam B) :=
  Algebra.compHom (BlockTautAlg lam B) (algebraMap ℂ (BaseRing r))

instance instIsScalarTowerComplexBlockTautAlg {r : ℕ} (lam : Fin r → IntPartition)
    (B : Finset (Fin r)) : IsScalarTower ℂ (BaseRing r) (BlockTautAlg lam B) :=
  IsScalarTower.of_algebraMap_eq (R := ℂ) (S := BaseRing r) (fun _ => rfl)

/-- Canonical `ℕ × ℕ`-bigrading on `BlockTautAlg lam B` (`deg(u) = (1, 0)`, `deg(v) = (0, 1)`). -/
noncomputable def blockTautBigrading {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (B : Finset (Fin r)) : Bigrading hr (BlockTautAlg lam B) :=
  Bigrading.ofBasis hr (blockTautAlgBasis hr lam B) (fun c => c.1.2) (fun c => c.1.1)

lemma blockTautAlgBasis_struct_homog {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (B : Finset (Fin r)) (c₁ c₂ c₃ : CellsOf (blockSum lam B)) :
    (blockTautAlgBasis hr lam B).repr
        (blockTautAlgBasis hr lam B c₁ * blockTautAlgBasis hr lam B c₂) c₃ ∈
      if c₃.1.1 = c₁.1.1 + c₂.1.1 ∧ c₃.1.2 ≤ c₁.1.2 + c₂.1.2
      then baseRingDeg hr (c₁.1.2 + c₂.1.2 - c₃.1.2) else ⊥ := by
  rw [blockTautAlgBasis, tautAlgBasis_apply, tautAlgBasis_apply, tautMonom, tautMonom,
    ← map_mul, Polynomial.monomial_mul_monomial, ← pow_add, tautAlgBasis_repr_mk,
    Polynomial.coeff_monomial_apply]
  by_cases ht : c₁.1.1 + c₂.1.1 = c₃.1.1
  · rw [ite_eq_left ht]
    have hg_hom : IsPolyDegHomog hr (gPoly lam B c₃.1.1).natDegree (gPoly lam B c₃.1.1) := by
      rw [gPoly_natDegree hr lam B c₃.1.1]
      exact isPolyDegHomog_gPoly hr lam B c₃.1.1
    have hrem := isPolyDegHomog_modByMonic (gPoly_monic lam B c₃.1.1) hg_hom
      (Polynomial.X ^ (c₁.1.2 + c₂.1.2) : Polynomial (BaseRing r)).natDegree
      (c₁.1.2 + c₂.1.2) _ (le_refl _) (isPolyDegHomog_X_pow hr (c₁.1.2 + c₂.1.2)) c₃.1.2
    by_cases hq : c₃.1.2 ≤ c₁.1.2 + c₂.1.2
    · rw [ite_eq_left ⟨ht.symm, hq⟩]
      simpa [hq] using hrem
    · rw [ite_eq_right (by rintro ⟨_, h⟩; exact hq h)]
      simpa [hq] using hrem
  · rw [ite_eq_right ht, Polynomial.zero_modByMonic, Polynomial.coeff_zero]
    exact Submodule.zero_mem _

/-- Canonical `ℕ × ℕ`-bigrading on `TensorPow (BaseRing r) (BlockTautAlg lam B) L`. -/
noncomputable def blockTensorPowBigrading {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (B : Finset (Fin r)) (L : Type*) [Fintype L] [DecidableEq L] :
    Bigrading hr (TensorPow (BaseRing r) (BlockTautAlg lam B) L) :=
  Bigrading.ofBasis hr (_root_.Basis.piTensorProduct (fun _ : L => blockTautAlgBasis hr lam B))
    (fun f => ∑ l : L, (f l).1.2) (fun f => ∑ l : L, (f l).1.1)

lemma blockTensorPowBigrading_mul_mem {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (B : Finset (Fin r)) (L : Type*) [Fintype L] [DecidableEq L]
    {q₁ t₁ q₂ t₂ : ℕ} {x y : TensorPow (BaseRing r) (BlockTautAlg lam B) L}
    (hx : x ∈ (blockTensorPowBigrading hr lam B L).piece q₁ t₁)
    (hy : y ∈ (blockTensorPowBigrading hr lam B L).piece q₂ t₂) :
    x * y ∈ (blockTensorPowBigrading hr lam B L).piece (q₁ + q₂) (t₁ + t₂) := by
  apply Bigrading.ofBasis_mul_mem hr _ _ _ (fun f g h => ?_) hx hy
  rw [_root_.Basis.piTensorProduct_apply, _root_.Basis.piTensorProduct_apply,
    PiTensorProduct.tprod_mul_tprod, _root_.Basis.piTensorProduct_repr_tprod_apply]
  -- Product over `l : L` of `(blockTautAlgBasis hr lam B).repr (b (f l) * b (g l)) (h l)`!
  by_cases hall : ∀ l : L, (h l).1.1 = (f l).1.1 + (g l).1.1 ∧ (h l).1.2 ≤ (f l).1.2 + (g l).1.2
  · have ht_eq : ∑ l : L, (h l).1.1 = (∑ l : L, (f l).1.1) + ∑ l : L, (g l).1.1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => (hall l).1
    have hq_le : ∑ l : L, (h l).1.2 ≤ (∑ l : L, (f l).1.2) + ∑ l : L, (g l).1.2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun l _ => (hall l).2
    rw [ite_eq_left ⟨ht_eq, hq_le⟩]
    have hprod_deg : ∀ s : Finset L,
        (∏ l ∈ s, (blockTautAlgBasis hr lam B).repr
          (blockTautAlgBasis hr lam B (f l) * blockTautAlgBasis hr lam B (g l)) (h l)) ∈
        baseRingDeg hr (∑ l ∈ s, ((f l).1.2 + (g l).1.2 - (h l).1.2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty]
        simpa only [map_one] using algebraMap_mem_baseRingDeg_zero hr 1
      | insert l s hl ih =>
        rw [Finset.prod_insert hl, Finset.sum_insert hl]
        have hl_mem := blockTautAlgBasis_struct_homog hr lam B (f l) (g l) (h l)
        rw [ite_eq_left (hall l)] at hl_mem
        exact baseRingDeg_mul hr hl_mem ih
    have hsum_sub : ∑ l : L, ((f l).1.2 + (g l).1.2 - (h l).1.2) =
        (∑ l : L, (f l).1.2) + (∑ l : L, (g l).1.2) - ∑ l : L, (h l).1.2 := by
      have h1 : (∑ l : L, ((f l).1.2 + (g l).1.2 - (h l).1.2)) + ∑ l : L, (h l).1.2 =
          (∑ l : L, (f l).1.2) + ∑ l : L, (g l).1.2 := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => Nat.sub_add_cancel (hall l).2
      omega
    exact hsum_sub ▸ hprod_deg Finset.univ
  · push Not at hall
    obtain ⟨l₀, hl₀⟩ := hall
    have h0 : (blockTautAlgBasis hr lam B).repr
        (blockTautAlgBasis hr lam B (f l₀) * blockTautAlgBasis hr lam B (g l₀)) (h l₀) = 0 := by
      have hm := blockTautAlgBasis_struct_homog hr lam B (f l₀) (g l₀) (h l₀)
      rw [ite_eq_right (fun ⟨h1, h2⟩ => (not_le_of_gt (hl₀ h1)) h2), Submodule.mem_bot] at hm
      exact hm
    rw [Finset.prod_eq_zero (Finset.mem_univ l₀) h0]
    exact Submodule.zero_mem _

/-- `altMap` on `TensorPow (BaseRing r) (BlockTautAlg lam B) L` maps bidegree `(q, t)` into
`baseRingDeg hr (q - Q₀)` when `t = T₀` and `Q₀ ≤ q`, and to `0` otherwise. -/
lemma altMap_blockTensorPow_mem {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (B : Finset (Fin r)) {L : Type*} [Fintype L] [DecidableEq L]
    (e : L ≃ CellsOf (blockSum lam B)) {q t : ℕ}
    {z : TensorPow (BaseRing r) (BlockTautAlg lam B) L}
    (hz : z ∈ (blockTensorPowBigrading hr lam B L).piece q t) :
    altMap (blockTautAlgBasis hr lam B) e z ∈
      if t = ∑ c : CellsOf (blockSum lam B), c.1.1 ∧
         ∑ c : CellsOf (blockSum lam B), c.1.2 ≤ q
      then baseRingDeg hr (q - ∑ c : CellsOf (blockSum lam B), c.1.2) else ⊥ := by
  let bT := _root_.Basis.piTensorProduct (fun _ : L => blockTautAlgBasis hr lam B)
  rw [← bT.sum_repr z, map_sum]
  refine Submodule.sum_mem _ fun f _ => ?_
  rw [map_smul, smul_eq_mul, _root_.Basis.piTensorProduct_apply, altMap_tprod]
  -- Evaluate `det (δ_{f i, e j})`: nonzero only when `f` is bijective (`L ≃ CellsOf`), hence preserves sums!
  by_cases hbij : Function.Bijective f
  · have hsum_t : ∑ l : L, (f l).1.1 = ∑ c : CellsOf (blockSum lam B), c.1.1 :=
      Fintype.sum_equiv (Equiv.ofBijective f hbij) _ _ (fun _ => rfl)
    have hsum_q : ∑ l : L, (f l).1.2 = ∑ c : CellsOf (blockSum lam B), c.1.2 :=
      Fintype.sum_equiv (Equiv.ofBijective f hbij) _ _ (fun _ => rfl)
    have hf := hz f
    dsimp only at hf
    simp only [hsum_t, hsum_q] at hf
    -- Moreover, `det (δ_{f i, e j}) ∈ baseRingDeg hr 0` (every entry is `0` or `1`).
    have hdet0 : Matrix.det (Matrix.of fun i j : L =>
        (blockTautAlgBasis hr lam B).repr (blockTautAlgBasis hr lam B (f i)) (e j)) ∈
        baseRingDeg hr 0 := by
      rw [Matrix.det_apply]
      refine Submodule.sum_mem _ fun σ _ => ?_
      have hprod : ∏ i : L, (Matrix.of fun i j : L =>
          (blockTautAlgBasis hr lam B).repr (blockTautAlgBasis hr lam B (f i)) (e j)) (σ i) i ∈
          baseRingDeg hr 0 := by
        have hrec : ∀ s : Finset L,
            ∏ i ∈ s, (blockTautAlgBasis hr lam B).repr (blockTautAlgBasis hr lam B (f (σ i))) (e i) ∈
            baseRingDeg hr 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa only [Finset.prod_empty, map_one] using algebraMap_mem_baseRingDeg_zero hr 1
          | insert i s hi ih =>
            rw [Finset.prod_insert hi, Module.Basis.repr_self, Finsupp.single_apply]
            split_ifs
            · rw [one_mul]; exact ih
            · rw [zero_mul]; exact Submodule.zero_mem _
        exact hrec Finset.univ
      rw [Units.smul_def, zsmul_eq_mul]
      have hsign : ((Equiv.Perm.sign σ : ℤ) : BaseRing r) ∈ baseRingDeg hr 0 := by
        simpa only [map_intCast] using algebraMap_mem_baseRingDeg_zero hr (Equiv.Perm.sign σ : ℂ)
      simpa only [zero_add] using baseRingDeg_mul hr hsign hprod
    split_ifs at hf with hcond
    · rw [ite_eq_left ⟨hcond.1.symm, hcond.2⟩]
      simpa only [add_zero] using baseRingDeg_mul hr hf hdet0
    · rw [Submodule.mem_bot] at hf; rw [hf, zero_mul]; exact Submodule.zero_mem _
  · -- Non-bijective `f` on finite sets of equal cardinality is not injective, so determinant has two equal rows!
    have hnot_inj : ¬ Function.Injective f := by
      intro hinj
      have hcard : Fintype.card L = Fintype.card (CellsOf (blockSum lam B)) := Fintype.card_congr e
      exact hbij ⟨hinj, (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩ |>.2⟩
    simp only [Function.Injective, not_forall] at hnot_inj
    obtain ⟨i₁, i₂, hfeq, hne⟩ := hnot_inj
    have hdet0 : Matrix.det (Matrix.of fun i j : L =>
        (blockTautAlgBasis hr lam B).repr (blockTautAlgBasis hr lam B (f i)) (e j)) = 0 :=
      Matrix.det_zero_of_row_eq hne (funext fun j => by simp [hfeq])
    rw [hdet0, mul_zero]
    exact Submodule.zero_mem _

/-- **Bihomogeneity of `altRadical`**: for every `x ∈ altRadical`, every bihomogeneous component
`comp q t x` also lies in `altRadical`. -/
lemma altRadical_bihomog {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (B : Finset (Fin r)) {L : Type*} [Fintype L] [DecidableEq L]
    (e : L ≃ CellsOf (blockSum lam B)) (q t : ℕ)
    (x : TensorPow (BaseRing r) (BlockTautAlg lam B) L)
    (hx : x ∈ altRadical (blockTautAlgBasis hr lam B) e) :
    (blockTensorPowBigrading hr lam B L).comp q t x ∈
      altRadical (blockTautAlgBasis hr lam B) e := by
  let G := blockTensorPowBigrading hr lam B L
  let Q₀ := ∑ c : CellsOf (blockSum lam B), c.1.2
  let T₀ := ∑ c : CellsOf (blockSum lam B), c.1.1
  rw [mem_altRadical_iff] at hx ⊢
  intro y
  obtain ⟨Sy, hy⟩ := G.sum_comp y
  rw [hy, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun py _ => ?_
  set y' := G.comp py.1 py.2 y
  have hy' : y' ∈ G.piece py.1 py.2 := G.comp_mem py.1 py.2 y
  -- If `t + py.2 ≠ T₀` or `q + py.1 < Q₀`, then `altMap (comp q t x * y') = 0` directly!
  have hprod_mem : G.comp q t x * y' ∈ G.piece (q + py.1) (t + py.2) :=
    blockTensorPowBigrading_mul_mem hr lam B L (G.comp_mem q t x) hy'
  have halt_mem := altMap_blockTensorPow_mem hr lam B e hprod_mem
  by_cases hcond : t + py.2 = T₀ ∧ Q₀ ≤ q + py.1
  · -- Extract the `(q + py.1 - Q₀)`-homogeneous component of `0 = altMap (x * y')`!
    obtain ⟨Sx, hx_sum⟩ := G.sum_comp x
    have h0 : altMap (blockTautAlgBasis hr lam B) e (x * y') = 0 := hx y'
    have hcomp0 : baseRingComp hr (q + py.1 - Q₀) (altMap (blockTautAlgBasis hr lam B) e (x * y')) = 0 := by
      rw [h0, map_zero]
    rw [hx_sum, Finset.sum_mul, map_sum, map_sum] at hcomp0
    -- Every term `px ∈ Sx` with `px ≠ (q, t)` has `baseRingComp (q + py.1 - Q₀) (altMap (comp px * y')) = 0`!
    have hother : ∀ px ∈ Sx, px ≠ (q, t) →
        baseRingComp hr (q + py.1 - Q₀)
          (altMap (blockTautAlgBasis hr lam B) e (G.comp px.1 px.2 x * y')) = 0 := by
      intro px _ hne
      have hpm := altMap_blockTensorPow_mem hr lam B e
        (blockTensorPowBigrading_mul_mem hr lam B L (G.comp_mem px.1 px.2 x) hy')
      split_ifs at hpm with hc
      · rw [baseRingComp_of_mem hr hpm, ite_eq_right]
        intro hqeq
        apply hne
        exact Prod.ext (by omega) (by omega)
      · rw [Submodule.mem_bot] at hpm; rw [hpm, map_zero]
    by_cases hqt : (q, t) ∈ Sx
    · rw [Finset.sum_eq_single (q, t) hother (fun h => absurd hqt h)] at hcomp0
      rw [ite_eq_left hcond] at halt_mem
      have hself := baseRingComp_of_mem hr (k₂ := q + py.1 - Q₀) halt_mem
      rw [ite_eq_left rfl] at hself
      exact hself.symm.trans hcomp0
    · -- If `(q, t) ∉ Sx`, then `G.comp q t x = 0`!
      have hcq0 : G.comp q t x = 0 := by
        conv_lhs => rw [hx_sum, map_sum]
        refine Finset.sum_eq_zero fun px hpx => ?_
        rw [G.comp_of_mem (G.comp_mem px.1 px.2 x), ite_eq_right]
        rcases px with ⟨a, b⟩
        rintro ⟨rfl, rfl⟩
        exact hqt hpx
      rw [hcq0, zero_mul, map_zero]
  · rw [ite_eq_right hcond, Submodule.mem_bot] at halt_mem
    exact halt_mem

/-- Canonical `ℕ × ℕ`-bigrading on the block Procesi algebra `ProcesiQuot (BaseRing r) (BlockTautAlg lam B) L`. -/
noncomputable def blockProcesiBigrading {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (B : Finset (Fin r)) {L : Type*} [Fintype L] [DecidableEq L]
    (e : L ≃ CellsOf (blockSum lam B)) :
    Bigrading hr (ProcesiQuot (BaseRing r) (BlockTautAlg lam B) L (blockTautAlgBasis hr lam B) e) :=
  (blockTensorPowBigrading hr lam B L).quotientIdeal
    (altRadical (blockTautAlgBasis hr lam B) e)
    (altRadical_bihomog hr lam B e)

/-! ### Coordinate Relabeling and `S_L`-Action on Procesi Algebras -/

/-- Relabeling isomorphism `TensorPow S B L₁ ≃ₐ[S] TensorPow S B L₂` induced by `σ : L₁ ≃ L₂`,
sending `tprod S x ↦ tprod S (x ∘ σ.symm)` (a left action when `L₁ = L₂`). -/
noncomputable def tensorPowRelabel {S B L₁ L₂ : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] (σ : L₁ ≃ L₂) :
    TensorPow S B L₁ ≃ₐ[S] TensorPow S B L₂ :=
  let fwd : TensorPow S B L₁ →ₐ[S] TensorPow S B L₂ :=
    PiTensorProduct.liftAlgHom
      ((MultilinearMap.mkPiAlgebra S L₁ (TensorPow S B L₂)).compLinearMap
        (fun l => (coordIncl S B (σ l)).toLinearMap))
      (by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          Pi.one_apply, AlgHom.coe_toLinearMap]
        exact Finset.prod_eq_one fun l _ => (coordIncl S B (σ l)).map_one)
      (fun x y => by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          Pi.mul_apply, AlgHom.coe_toLinearMap]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun l _ => (coordIncl S B (σ l)).map_mul (x l) (y l))
  let bwd : TensorPow S B L₂ →ₐ[S] TensorPow S B L₁ :=
    PiTensorProduct.liftAlgHom
      ((MultilinearMap.mkPiAlgebra S L₂ (TensorPow S B L₁)).compLinearMap
        (fun l => (coordIncl S B (σ.symm l)).toLinearMap))
      (by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          Pi.one_apply, AlgHom.coe_toLinearMap]
        exact Finset.prod_eq_one fun l _ => (coordIncl S B (σ.symm l)).map_one)
      (fun x y => by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          Pi.mul_apply, AlgHom.coe_toLinearMap]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun l _ => (coordIncl S B (σ.symm l)).map_mul (x l) (y l))
  have hfwd_tprod : ∀ x : L₁ → B, fwd (PiTensorProduct.tprod S x) =
      PiTensorProduct.tprod S (fun l₂ => x (σ.symm l₂)) := fun x => by
    simp only [fwd, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply]
    refine (Fintype.prod_equiv σ _ (fun l₂ => coordIncl S B l₂ (x (σ.symm l₂)))
      (fun l₁ => by simp)).trans ?_
    simp only [coordIncl, PiTensorProduct.singleAlgHom_apply, ← PiTensorProduct.tprod_prod]
    congr 1; funext l₂
    rw [Finset.prod_apply, Finset.prod_eq_single l₂]
    · simp
    · intro l' _ hne; simp [MonoidHom.mulSingle_apply, hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ l₂) hnot
  have hbwd_tprod : ∀ y : L₂ → B, bwd (PiTensorProduct.tprod S y) =
      PiTensorProduct.tprod S (fun l₁ => y (σ l₁)) := fun y => by
    simp only [bwd, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply]
    refine (Fintype.prod_equiv σ.symm _ (fun l₁ => coordIncl S B l₁ (y (σ l₁)))
      (fun l₂ => by simp)).trans ?_
    simp only [coordIncl, PiTensorProduct.singleAlgHom_apply, ← PiTensorProduct.tprod_prod]
    congr 1; funext l₁
    rw [Finset.prod_apply, Finset.prod_eq_single l₁]
    · simp
    · intro l' _ hne; simp [MonoidHom.mulSingle_apply, hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ l₁) hnot
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply AlgHom.toLinearMap_injective
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro y
      change fwd (bwd (PiTensorProduct.tprod S y)) = PiTensorProduct.tprod S y
      rw [hbwd_tprod, hfwd_tprod]
      congr 1; funext l₂; exact congrArg y (Equiv.apply_symm_apply σ l₂))
    (by
      apply AlgHom.toLinearMap_injective
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro x
      change bwd (fwd (PiTensorProduct.tprod S x)) = PiTensorProduct.tprod S x
      rw [hfwd_tprod, hbwd_tprod]
      congr 1; funext l₁; exact congrArg x (Equiv.symm_apply_apply σ l₁))

lemma tensorPowRelabel_tprod {S B L₁ L₂ : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] (σ : L₁ ≃ L₂) (x : L₁ → B) :
    tensorPowRelabel (S := S) (B := B) σ (PiTensorProduct.tprod S x) =
      PiTensorProduct.tprod S (fun l₂ => x (σ.symm l₂)) := by
  simp only [tensorPowRelabel, AlgEquiv.ofAlgHom_apply, PiTensorProduct.liftAlgHom_apply,
    PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    AlgHom.toLinearMap_apply]
  refine (Fintype.prod_equiv σ _ (fun l₂ => coordIncl S B l₂ (x (σ.symm l₂)))
    (fun l₁ => by simp)).trans ?_
  simp only [coordIncl, PiTensorProduct.singleAlgHom_apply, ← PiTensorProduct.tprod_prod]
  congr 1; funext l₂
  rw [Finset.prod_apply, Finset.prod_eq_single l₂]
  · simp
  · intro l' _ hne; simp [MonoidHom.mulSingle_apply, hne.symm]
  · intro hnot; exact absurd (Finset.mem_univ l₂) hnot

/-- `altMap` transforms by a sign `±1 ∈ Sˣ` under coordinate relabeling `σ : L₁ ≃ L₂`. -/
lemma altMap_tensorPowRelabel {S B ι L₁ L₂ : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e₁ : L₁ ≃ ι) (e₂ : L₂ ≃ ι) (σ : L₁ ≃ L₂)
    (x : TensorPow S B L₁) :
    altMap b e₂ (tensorPowRelabel σ x) =
      ((Equiv.Perm.sign ((σ.trans e₂).trans e₁.symm) : ℤ) : S) * altMap b e₁ x := by
  let τ : Equiv.Perm L₁ := (σ.trans e₂).trans e₁.symm
  induction x using PiTensorProduct.induction_on with
  | smul_tprod s f =>
    rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
    congr 1
    rw [tensorPowRelabel_tprod, altMap_tprod, altMap_tprod]
    let M₁ : Matrix L₁ L₁ S := Matrix.of fun i j => b.repr (f i) (e₁ j)
    have hsub : (Matrix.of fun i j : L₂ => b.repr (f (σ.symm i)) (e₂ j)) =
        (M₁.submatrix id τ).submatrix σ.symm σ.symm := by
      ext i j
      simp [M₁, τ, Matrix.submatrix_apply]
    rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute']
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, h₁, h₂, mul_add]

/-- Canonical relabeling isomorphism of Procesi quotients induced by any bijection `σ : L₁ ≃ L₂`
and arbitrary indexings `e₁ : L₁ ≃ ι`, `e₂ : L₂ ≃ ι`. -/
noncomputable def procesiRelabel {S B ι L₁ L₂ : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e₁ : L₁ ≃ ι) (e₂ : L₂ ≃ ι) (σ : L₁ ≃ L₂) :
    ProcesiQuot S B L₁ b e₁ ≃ₐ[S] ProcesiQuot S B L₂ b e₂ := by
  have hker_fwd : ∀ x ∈ altRadical b e₁,
      (procesiMk b e₂).comp (tensorPowRelabel σ).toAlgHom x = 0 := by
    intro x hx
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, procesiMk, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem, mem_altRadical_iff]
    rw [mem_altRadical_iff] at hx
    intro y
    have hy : y = tensorPowRelabel σ ((tensorPowRelabel σ).symm y) :=
      ((tensorPowRelabel σ).apply_symm_apply y).symm
    rw [hy, ← map_mul, altMap_tensorPowRelabel b e₁ e₂ σ, hx, mul_zero]
  have hker_bwd : ∀ y ∈ altRadical b e₂,
      (procesiMk b e₁).comp (tensorPowRelabel σ.symm).toAlgHom y = 0 := by
    intro y hy
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, procesiMk, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem, mem_altRadical_iff]
    rw [mem_altRadical_iff] at hy
    intro x
    have hx : x = tensorPowRelabel σ.symm ((tensorPowRelabel σ.symm).symm x) :=
      ((tensorPowRelabel σ.symm).apply_symm_apply x).symm
    rw [hx, ← map_mul, altMap_tensorPowRelabel b e₂ e₁ σ.symm, hy, mul_zero]
  let fwd : ProcesiQuot S B L₁ b e₁ →ₐ[S] ProcesiQuot S B L₂ b e₂ :=
    Ideal.Quotient.liftₐ (altRadical b e₁) ((procesiMk b e₂).comp (tensorPowRelabel σ).toAlgHom) hker_fwd
  let bwd : ProcesiQuot S B L₂ b e₂ →ₐ[S] ProcesiQuot S B L₁ b e₁ :=
    Ideal.Quotient.liftₐ (altRadical b e₂) ((procesiMk b e₁).comp (tensorPowRelabel σ.symm).toAlgHom) hker_bwd
  have hright : fwd.comp bwd = AlgHom.id S _ := by
    apply Ideal.Quotient.algHom_ext
    apply AlgHom.toLinearMap_injective
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro y
    change procesiMk b e₂ (tensorPowRelabel σ (tensorPowRelabel σ.symm (PiTensorProduct.tprod S y))) =
      procesiMk b e₂ (PiTensorProduct.tprod S y)
    rw [tensorPowRelabel_tprod, tensorPowRelabel_tprod]
    simp only [Equiv.symm_symm]
    congr 1; congr 1; funext l₂; exact congrArg y (Equiv.apply_symm_apply σ l₂)
  have hleft : bwd.comp fwd = AlgHom.id S _ := by
    apply Ideal.Quotient.algHom_ext
    apply AlgHom.toLinearMap_injective
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro x
    change procesiMk b e₁ (tensorPowRelabel σ.symm (tensorPowRelabel σ (PiTensorProduct.tprod S x))) =
      procesiMk b e₁ (PiTensorProduct.tprod S x)
    rw [tensorPowRelabel_tprod, tensorPowRelabel_tprod]
    simp only [Equiv.symm_symm]
    congr 1; congr 1; funext l₁; exact congrArg x (Equiv.symm_apply_apply σ l₁)
  exact AlgEquiv.ofAlgHom fwd bwd hright hleft

@[simp] lemma procesiRelabel_mk_tprod {S B ι L₁ L₂ : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e₁ : L₁ ≃ ι) (e₂ : L₂ ≃ ι) (σ : L₁ ≃ L₂) (x : L₁ → B) :
    procesiRelabel b e₁ e₂ σ (procesiMk b e₁ (PiTensorProduct.tprod S x)) =
      procesiMk b e₂ (PiTensorProduct.tprod S (fun l₂ => x (σ.symm l₂))) := by
  change procesiMk b e₂ (tensorPowRelabel σ (PiTensorProduct.tprod S x)) = _
  rw [tensorPowRelabel_tprod]

lemma procesiRelabel_refl {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) (x : ProcesiQuot S B L b e) :
    procesiRelabel b e e (Equiv.refl L) x = x := by
  obtain ⟨t, rfl⟩ := procesiMk_surjective b e x
  induction t using PiTensorProduct.induction_on with
  | smul_tprod s f =>
    rw [map_smul, map_smul, procesiRelabel_mk_tprod]; rfl
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂]

lemma procesiRelabel_trans {S B ι L₁ L₂ L₃ : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] [Fintype L₃] [DecidableEq L₃]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e₁ : L₁ ≃ ι) (e₂ : L₂ ≃ ι) (e₃ : L₃ ≃ ι)
    (σ₁ : L₁ ≃ L₂) (σ₂ : L₂ ≃ L₃) (x : ProcesiQuot S B L₁ b e₁) :
    procesiRelabel b e₂ e₃ σ₂ (procesiRelabel b e₁ e₂ σ₁ x) =
      procesiRelabel b e₁ e₃ (σ₁.trans σ₂) x := by
  obtain ⟨t, rfl⟩ := procesiMk_surjective b e₁ x
  induction t using PiTensorProduct.induction_on with
  | smul_tprod s f =>
    rw [map_smul, map_smul, map_smul, map_smul, procesiRelabel_mk_tprod, procesiRelabel_mk_tprod,
      procesiRelabel_mk_tprod]
    rfl
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, h₁, h₂]

/-- `procesiRelabel` preserves the `blockProcesiBigrading` pieces. -/
lemma procesiRelabel_mem_piece {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    (B : Finset (Fin r)) {L₁ L₂ : Type*} [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (e₁ : L₁ ≃ CellsOf (blockSum lam B)) (e₂ : L₂ ≃ CellsOf (blockSum lam B))
    (σ : L₁ ≃ L₂) {q t : ℕ}
    {x : ProcesiQuot (BaseRing r) (BlockTautAlg lam B) L₁ (blockTautAlgBasis hr lam B) e₁}
    (hx : x ∈ (blockProcesiBigrading hr lam B e₁).piece q t) :
    procesiRelabel (blockTautAlgBasis hr lam B) e₁ e₂ σ x ∈
      (blockProcesiBigrading hr lam B e₂).piece q t := by
  dsimp only [blockProcesiBigrading, Bigrading.quotientIdeal] at hx ⊢
  rcases Submodule.mem_map.mp hx with ⟨u, hu, rfl⟩
  refine Submodule.mem_map.mpr ⟨tensorPowRelabel σ u, ?_, rfl⟩
  let b₁ := _root_.Basis.piTensorProduct (fun _ : L₁ => blockTautAlgBasis hr lam B)
  let b₂ := _root_.Basis.piTensorProduct (fun _ : L₂ => blockTautAlgBasis hr lam B)
  intro g
  have hrepr : b₂.repr (tensorPowRelabel σ u) g = b₁.repr u (fun l₁ => g (σ l₁)) := by
    conv_lhs => rw [← b₁.sum_repr u]
    rw [map_sum, map_sum]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_eq_single (fun l₁ => g (σ l₁))]
    · rw [map_smul, map_smul, _root_.Basis.piTensorProduct_apply, tensorPowRelabel_tprod]
      have harg : (fun l₂ => blockTautAlgBasis hr lam B (g (σ (σ.symm l₂)))) =
          (fun l₂ => blockTautAlgBasis hr lam B (g l₂)) := funext fun l₂ => by simp
      rw [harg, ← _root_.Basis.piTensorProduct_apply, Module.Basis.repr_self]
      simp
    · intro f _ hne
      rw [map_smul, map_smul, _root_.Basis.piTensorProduct_apply, tensorPowRelabel_tprod,
        ← _root_.Basis.piTensorProduct_apply, Module.Basis.repr_self]
      have hne' : (fun l₂ => f (σ.symm l₂)) ≠ g := fun heq =>
        hne (funext fun l₁ => by have := congrFun heq (σ l₁); simpa using this)
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hrepr]
  have hsum_t : ∑ l₂ : L₂, (g l₂).1.1 = ∑ l₁ : L₁, (g (σ l₁)).1.1 :=
    (Fintype.sum_equiv σ _ _ (fun _ => rfl)).symm
  have hsum_q : ∑ l₂ : L₂, (g l₂).1.2 = ∑ l₁ : L₁, (g (σ l₁)).1.2 :=
    (Fintype.sum_equiv σ _ _ (fun _ => rfl)).symm
  dsimp only
  simp only [hsum_t, hsum_q]
  exact hu (fun l₁ => g (σ l₁))

/-! ### Monomial Fiber `GarsiaHaimanMod α` and Minimal 2-Field `HaimanProcesiBundle` -/

/-- Canonical bijection `Fin α.size ≃ CellsOf α`. -/
noncomputable def cellsEquivFin (α : IntPartition) : Fin α.size ≃ CellsOf α :=
  (Fintype.equivFinOfCardEq (card_cellsOf α)).symm

/-- The Garsia–Haiman module `R_α`: the Procesi algebra of the monomial fiber `MonomialTautAlg α`. -/
abbrev GarsiaHaimanMod (α : IntPartition) :=
  ProcesiQuot ℂ (MonomialTautAlg α) (Fin α.size) (monomialTautAlgBasis α) (cellsEquivFin α)

/-- Bigrading on `TensorPow ℂ (MonomialTautAlg α) (Fin α.size)` by total `(u, v)`-degree. -/
noncomputable def ghTensorPiece (α : IntPartition) (q t : ℕ) :
    Submodule ℂ (TensorPow ℂ (MonomialTautAlg α) (Fin α.size)) :=
  Submodule.span ℂ {v | ∃ f : Fin α.size → CellsOf α,
    (∑ l, (f l).1.2) = q ∧ (∑ l, (f l).1.1) = t ∧
    v = PiTensorProduct.tprod ℂ (fun l => monomialTautAlgBasis α (f l))}

/-- Bigraded `(q, t)`-piece of `GarsiaHaimanMod α`. -/
noncomputable def ghPiece (α : IntPartition) (q t : ℕ) : Submodule ℂ (GarsiaHaimanMod α) :=
  (ghTensorPiece α q t).map (procesiMk (monomialTautAlgBasis α) (cellsEquivFin α)).toLinearMap

lemma ghTensor_mem_altRadical_of_tDeg_gt (α : IntPartition) {q t : ℕ}
    (ht : α.nStat < t) {x : TensorPow ℂ (MonomialTautAlg α) (Fin α.size)}
    (hx : x ∈ ghTensorPiece α q t) :
    x ∈ altRadical (monomialTautAlgBasis α) (cellsEquivFin α) := by
  refine Submodule.span_induction ?_ (Ideal.zero_mem _) (fun _ _ _ _ => Ideal.add_mem _)
    (fun c _ _ ha => by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ ha) hx
  rintro _ ⟨f, _, hft, rfl⟩
  exact tprod_mem_altRadical_of_tDeg_gt (monomialTautAlgBasis α) (cellsEquivFin α)
    (fun c => c.1.1)
    (fun c₁ c₂ c₃ hne => tautAlgBasis_tDeg_mul _ _ _ c₁ c₂ c₃ hne)
    f (by rw [sum_cellsOf_tDeg α, hft]; exact ht)

/-- On `MonomialTautAlg α`, `u^{a₁} v^{j₁} * u^{a₂} v^{j₂}` is either `u^{a₁+a₂} v^{j₁+j₂}` or `0`. -/
lemma monomialTautAlgBasis_qDeg_mul (α : IntPartition) (c₁ c₂ c₃ : CellsOf α)
    (hne : (monomialTautAlgBasis α).repr
      (monomialTautAlgBasis α c₁ * monomialTautAlgBasis α c₂) c₃ ≠ 0) :
    c₃.1.2 = c₁.1.2 + c₂.1.2 ∧ c₃.1.1 = c₁.1.1 + c₂.1.1 := by
  have ht := tautAlgBasis_tDeg_mul (monomialG_monic α) (monomialG_natDegree α)
    (fun _ _ h => monomialG_dvd_of_le α h) c₁ c₂ c₃ hne
  refine ⟨?_, ht⟩
  by_contra hq
  apply hne
  rw [monomialTautAlgBasis, tautAlgBasis_apply, tautAlgBasis_apply, tautMonom, tautMonom,
    ← map_mul, Polynomial.monomial_mul_monomial, ← pow_add, tautAlgBasis_repr_mk,
    Polynomial.coeff_monomial_apply, ite_eq_left ht.symm, monomialG]
  by_cases hlt : c₁.1.2 + c₂.1.2 < α.part c₃.1.1
  · have hdeg_lt : (Polynomial.X ^ (c₁.1.2 + c₂.1.2) : Polynomial ℂ).degree <
        (Polynomial.X ^ α.part c₃.1.1 : Polynomial ℂ).degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]; exact_mod_cast hlt
    rw [(Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow _)).mpr hdeg_lt,
      Polynomial.coeff_X_pow, ite_eq_right hq]
  · have hdvd : (Polynomial.X ^ α.part c₃.1.1 : Polynomial ℂ) ∣ Polynomial.X ^ (c₁.1.2 + c₂.1.2) :=
      pow_dvd_pow _ (not_lt.mp hlt)
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow _)).mpr hdvd,
      Polynomial.coeff_zero]

lemma ghTensorPiece_finite (α : IntPartition) (q t : ℕ) : Module.Finite ℂ (ghPiece α q t) := by
  have : Module.Finite ℂ (TensorPow ℂ (MonomialTautAlg α) (Fin α.size)) :=
    Module.Finite.of_basis (_root_.Basis.piTensorProduct (fun _ => monomialTautAlgBasis α))
  have : Module.Finite ℂ (GarsiaHaimanMod α) :=
    Module.Finite.of_surjective (procesiMk (monomialTautAlgBasis α) (cellsEquivFin α)).toLinearMap
      (procesiMk_surjective _ _)
  exact FiniteDimensional.finiteDimensional_submodule _

/-- `S_{|α|}`-action on `ghPiece α q t` via `procesiRelabel`. -/
noncomputable def ghPieceRep (α : IntPartition) (q t : ℕ) :
    Representation ℂ (Equiv.Perm (Fin α.size)) (ghPiece α q t) where
  toFun σ :=
    { toFun := fun v =>
        ⟨procesiRelabel (monomialTautAlgBasis α) (cellsEquivFin α) (cellsEquivFin α) σ v.1, by
          obtain ⟨u, hu, hux⟩ := v.2
          refine ⟨tensorPowRelabel σ u, ?_, by
            rw [← hux]; rfl⟩
          refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
            (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
            (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hu
          rintro _ ⟨f, hfq, hft, rfl⟩
          rw [tensorPowRelabel_tprod]
          exact Submodule.subset_span ⟨fun l => f (σ.symm l),
            (Fintype.sum_equiv σ.symm _ _ (fun _ => rfl)).trans hfq,
            (Fintype.sum_equiv σ.symm _ _ (fun _ => rfl)).trans hft, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (map_add _ a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul _ c a.1) }
  map_one' := by
    apply LinearMap.ext; intro v; apply Subtype.ext
    exact procesiRelabel_refl (monomialTautAlgBasis α) (cellsEquivFin α) v.1
  map_mul' := fun σ₁ σ₂ => by
    apply LinearMap.ext; intro v; apply Subtype.ext
    exact (procesiRelabel_trans (monomialTautAlgBasis α) (cellsEquivFin α) (cellsEquivFin α)
      (cellsEquivFin α) σ₂ σ₁ v.1).symm

/-- The Garsia–Haiman bigraded `S_{|α|}`-representation `R_α : BigradedRep α.size`. -/
noncomputable def garsiaHaimanBigradedRep (α : IntPartition) : BigradedRep.{0} α.size where
  space q t := ghPiece α q t
  finite q t := ghTensorPiece_finite α q t
  rep q t := ghPieceRep α q t

/-- **Unconditional finiteness of `garsiaHaimanBigradedRep α`**: vanishes outside finitely many
bidegrees `(q, t)` (in fact `q ≤ |α| * α.part 0` and `t ≤ α.nStat`). -/
theorem garsiaHaimanBigradedRep_isFiniteDim (α : IntPartition) :
    (garsiaHaimanBigradedRep α).IsFiniteDim := by
  refine ⟨α.size * (Finset.univ.sup (fun c : CellsOf α => c.1.2)), α.nStat, ?_⟩
  intro q t hgt
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩
  have hzero : ∀ z : GarsiaHaimanMod α, z ∈ ghPiece α q t → z = 0 := by
    rintro z ⟨u, hu, rfl⟩
    rcases hgt with hq | ht
    · have hu0 : u = 0 := by
        refine Submodule.span_induction ?_ rfl
          (fun a b _ _ ha hb => by rw [ha, hb, add_zero])
          (fun c a _ ha => by rw [ha, smul_zero]) hu
        rintro _ ⟨f, hfq, _, rfl⟩
        exfalso
        have hle : ∑ l : Fin α.size, (f l).1.2 ≤
            α.size * Finset.univ.sup (fun c : CellsOf α => c.1.2) := by
          calc ∑ l : Fin α.size, (f l).1.2
              ≤ ∑ _ : Fin α.size, Finset.univ.sup (fun c : CellsOf α => c.1.2) :=
                Finset.sum_le_sum fun l _ =>
                  Finset.le_sup (f := fun c : CellsOf α => c.1.2) (Finset.mem_univ (f l))
            _ = α.size * Finset.univ.sup (fun c : CellsOf α => c.1.2) := by simp
        omega
      rw [hu0, map_zero]
    · have hmem := ghTensor_mem_altRadical_of_tDeg_gt α ht hu
      change Ideal.Quotient.mk (altRadical (monomialTautAlgBasis α) (cellsEquivFin α)) u = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  change x = y
  rw [hzero x hx, hzero y hy]

/-- **Unconditional `t`-degree bound for `garsiaHaimanBigradedRep α`**: vanishes for all `t > n(α)`. -/
theorem garsiaHaimanBigradedRep_hasTDegreeBound (α : IntPartition) :
    (garsiaHaimanBigradedRep α).HasTDegreeBound α.nStat := by
  intro q t ht
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩
  have hzero : ∀ z : GarsiaHaimanMod α, z ∈ ghPiece α q t → z = 0 := by
    rintro z ⟨u, hu, rfl⟩
    have hmem := ghTensor_mem_altRadical_of_tDeg_gt α ht hu
    change Ideal.Quotient.mk (altRadical (monomialTautAlgBasis α) (cellsEquivFin α)) u = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  change x = y
  rw [hzero x hx, hzero y hy]

/-- **Unconditional empty-partition character**: `Frob_{q,t}(R_∅) = 1`. -/
theorem garsiaHaimanBigradedRep_empty :
    (garsiaHaimanBigradedRep 0).frobQT (garsiaHaimanBigradedRep_isFiniteDim 0) = 1 := by
  -- For `α = 0`, `α.size = 0`, so `TensorPow ℂ _ (Fin 0)` is 1-dim (`≃ ℂ`), `altRadical = ⊥`,
  -- and `ghPiece 0 0 0` is 1-dim while `ghPiece 0 q t = 0` for `(q, t) ≠ (0, 0)`.
  have h0size : (0 : IntPartition).size = 0 := rfl
  have hseries : (garsiaHaimanBigradedRep 0).frobSeries = 1 := by
    refine MvPowerSeries.ext fun e => ?_
    rw [BigradedRep.coeff_frobSeries, MvPowerSeries.coeff_one]
    by_cases he : e = 0
    · subst he
      rw [ite_eq_left rfl]
      -- In bidegree `(0, 0)`, `ghPiece 0 0 0` has 1-dim basis `[procesiMk 1]`.
      have hne0 : procesiMk (monomialTautAlgBasis 0) (cellsEquivFin 0)
          (PiTensorProduct.tprod ℂ (fun l : Fin (0 : IntPartition).size =>
            monomialTautAlgBasis 0 (cellsEquivFin 0 l))) ≠ 0 := by
        intro h0
        have hmem : PiTensorProduct.tprod ℂ (fun l : Fin (0 : IntPartition).size =>
            monomialTautAlgBasis 0 (cellsEquivFin 0 l)) ∈
            altRadical (monomialTautAlgBasis 0) (cellsEquivFin 0) :=
          Ideal.Quotient.eq_zero_iff_mem.mp h0
        have halt := (mem_altRadical_iff _ _ _).mp hmem 1
        rw [mul_one, altMap_tprod] at halt
        have hdet : Matrix.det (Matrix.of fun i j : Fin (0 : IntPartition).size =>
            (monomialTautAlgBasis 0).repr (monomialTautAlgBasis 0 (cellsEquivFin 0 i))
              (cellsEquivFin 0 j)) = 1 := by
          have : IsEmpty (Fin (0 : IntPartition).size) := by rw [h0size]; infer_instance
          exact Matrix.det_isEmpty
        exact one_ne_zero (hdet.symm.trans halt)
      have hdim : Module.finrank ℂ (ghPiece 0 0 0) = 1 := by
        let v0 : ghPiece 0 0 0 :=
          ⟨procesiMk (monomialTautAlgBasis 0) (cellsEquivFin 0)
            (PiTensorProduct.tprod ℂ (fun l : Fin (0 : IntPartition).size =>
              monomialTautAlgBasis 0 (cellsEquivFin 0 l))),
           ⟨PiTensorProduct.tprod ℂ (fun l => monomialTautAlgBasis 0 (cellsEquivFin 0 l)),
            Submodule.subset_span ⟨cellsEquivFin 0,
              by have : IsEmpty (Fin (0 : IntPartition).size) := by rw [h0size]; infer_instance
                 exact Finset.sum_empty,
              by have : IsEmpty (Fin (0 : IntPartition).size) := by rw [h0size]; infer_instance
                 exact Finset.sum_empty,
              rfl⟩, rfl⟩⟩
        have hv0_ne : v0 ≠ 0 := fun h => hne0 (congrArg Subtype.val h)
        have hsp : ⊤ ≤ Submodule.span ℂ ({v0} : Set (ghPiece 0 0 0)) := by
          intro w _
          obtain ⟨u, hu, huw⟩ := w.2
          have hu_span : ∃ c : ℂ, u = c • PiTensorProduct.tprod ℂ
              (fun l : Fin (0 : IntPartition).size =>
                monomialTautAlgBasis 0 (cellsEquivFin 0 l)) := by
            let bT := _root_.Basis.piTensorProduct (fun _ : Fin (0 : IntPartition).size =>
              monomialTautAlgBasis 0)
            refine ⟨bT.repr u (cellsEquivFin 0), ?_⟩
            conv_lhs => rw [← bT.sum_repr u]
            rw [Finset.sum_eq_single (⇑(cellsEquivFin 0))]
            · rw [_root_.Basis.piTensorProduct_apply]
            · intro f _ hne
              exfalso; apply hne; funext l; exact (h0size ▸ l).elim0
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          obtain ⟨c, rfl⟩ := hu_span
          rw [Submodule.mem_span_singleton]
          refine ⟨c, Subtype.ext ?_⟩
          rw [SetLike.val_smul, ← huw]
          exact (map_smul (procesiMk (monomialTautAlgBasis 0) (cellsEquivFin 0)).toLinearMap c _).symm
        have hli : LinearIndependent ℂ (fun _ : Unit => v0) :=
          linearIndependent_unique_iff.mpr hv0_ne
        have hsp' : ⊤ ≤ Submodule.span ℂ (Set.range (fun _ : Unit => v0)) := by
          simpa [Set.range_const] using hsp
        exact Module.finrank_eq_card_basis (Module.Basis.mk hli hsp')
      -- Compute `frobRep` on `Equiv.Perm (Fin 0)` (which has cardinality 1: only `1`!).
      have hfac0 : (((0 : IntPartition).size.factorial : ℕ) : ℂ) = 1 := by
        rw [h0size]; norm_num
      unfold frobRep frobChar
      rw [hfac0, inv_one, one_smul]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (0 : IntPartition).size))]
      · have htr1 : ((garsiaHaimanBigradedRep 0).rep 0 0).character 1 = 1 := by
          have : Module.Finite ℂ (ghPiece 0 0 0) := ghTensorPiece_finite 0 0 0
          unfold Representation.character
          rw [map_one]
          change LinearMap.trace ℂ (ghPiece 0 0 0) LinearMap.id = 1
          rw [LinearMap.trace_id, hdim, Nat.cast_one]
        have hp1 : pPerm (K := ℂ) (1 : Equiv.Perm (Fin (0 : IntPartition).size)) = 1 := by
          unfold pPerm pPart
          have hparts : (permPartition (1 : Equiv.Perm (Fin (0 : IntPartition).size))).parts = 0 := by
            rw [Multiset.eq_zero_iff_forall_notMem]
            intro a ha
            have hpos : 0 < a := (permPartition _).parts_pos ha
            have hle : a ≤ (permPartition _).parts.sum := Multiset.le_sum_of_mem ha
            rw [(permPartition _).parts_sum, h0size] at hle; omega
          have hfs : partToFinsupp (permPartition (1 : Equiv.Perm (Fin (0 : IntPartition).size))) = 0 := by
            ext k; rw [partToFinsupp_apply, hparts]; simp
          rw [hfs, MvPolynomial.monomial_zero', map_one]
        simp only [Finsupp.zero_apply]
        rw [htr1, hp1, one_smul]
      · intro g _ hne
        exfalso; apply hne; ext l; exact (h0size ▸ l).elim0
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [ite_eq_right he]
      have hsub : Subsingleton ((garsiaHaimanBigradedRep 0).space (e 0) (e 1)) := by
        refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩
        have hzero : ∀ z : GarsiaHaimanMod 0, z ∈ ghPiece 0 (e 0) (e 1) → z = 0 := by
          rintro z ⟨u, hu, rfl⟩
          have hu0 : u = 0 := by
            refine Submodule.span_induction ?_ rfl
              (fun a b _ _ ha hb => by rw [ha, hb, add_zero])
              (fun c a _ ha => by rw [ha, smul_zero]) hu
            rintro _ ⟨f, hfq, hft, rfl⟩
            exfalso
            have : IsEmpty (Fin (0 : IntPartition).size) := by rw [h0size]; infer_instance
            simp at hfq hft
            apply he; ext k; fin_cases k
            · exact hfq.symm
            · exact hft.symm
          rw [hu0, map_zero]
        change x = y
        rw [hzero x hx, hzero y hy]
      exact frobRep_subsingleton ((garsiaHaimanBigradedRep 0).rep (e 0) (e 1))
  -- Convert `frobSeries = 1` to `frobQT = 1` via `BigradedRep.coeff_frobPoly`!
  unfold BigradedRep.frobQT
  have h1 : toSymmFuncQT (1 : MvPolynomial (Fin 2) (SymmFunc ℂ)) = 1 := map_one _
  rw [← h1]
  congr 1
  apply MvPolynomial.ext; intro e
  rw [BigradedRep.coeff_frobPoly, MvPolynomial.coeff_one]
  have hcoeff := congrArg (MvPowerSeries.coeff e) hseries
  rw [BigradedRep.coeff_frobSeries, MvPowerSeries.coeff_one] at hcoeff
  by_cases he : e = 0
  · subst he; simpa using hcoeff
  · rw [ite_eq_right (Ne.symm he)]
    simpa [ite_eq_right he] using hcoeff

/-- **Haiman's Procesi Bundle Theorem (`[Hai01]`, Theorems 3.1–3.2 & Propositions 3.7.2–3.7.4)**
packaged as a minimal 2-field Lean `structure` (ZERO global postulates!):
1. `perfect_pairing`: the pulled-back Procesi algebra `ProcesiQuot (BaseRing r) (BlockTautAlg lam B) L`
   has a perfect alternation pairing over `BaseRing r` (giving `(H1)` and, unconditionally via
   `procesiQuotBaseChangeEquiv`, arbitrary base-change `(H2)`).
2. `frob_garsiaHaiman`: the monomial fiber `GarsiaHaimanMod α` has bigraded Frobenius characteristic
   `H_tilde α` (giving `(H3)`, while finiteness, `t`-degree bound `α.nStat`, and `H_tilde 0 = 1`
   are ALL proved unconditionally!). -/
structure HaimanProcesiBundle (H_tilde : IntPartition → SymmFunc QT) : Type 1 where
  perfect_pairing : ∀ {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) (B : Finset (Fin r))
    {L : Type} [Fintype L] [DecidableEq L] (e : L ≃ CellsOf (blockSum lam B)),
    HasPerfectPairing (BaseRing r)
      (ProcesiQuot (BaseRing r) (BlockTautAlg lam B) L (blockTautAlgBasis hr lam B) e)
      (procesiAlt (blockTautAlgBasis hr lam B) e)
  frob_garsiaHaiman : ∀ α : IntPartition,
    (garsiaHaimanBigradedRep α).frobQT (garsiaHaimanBigradedRep_isFiniteDim α) = H_tilde α

/-- Unconditional consequence of `HaimanProcesiBundle`: `H_tilde ∅ = 1`. -/
theorem HaimanProcesiBundle.H_tilde_zero {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) : H_tilde 0 = 1 :=
  (H.frob_garsiaHaiman 0).symm.trans garsiaHaimanBigradedRep_empty

/-! ### Block Procesi Algebras `P(B; L_B)` and Partition Algebras `A_π` (`eq:Api`) -/

/-- Canonical block size function `m_λ(B) = |λ_B|`. -/
abbrev blockSize {r : ℕ} (lam : Fin r → IntPartition) (B : Finset (Fin r)) : ℕ :=
  (blockSum lam B).size

lemma sum_blockSize {r : ℕ} (lam : Fin r → IntPartition) (π : SetPart r) :
    ∑ B ∈ π.parts, blockSize lam B = ∑ i : Fin r, (lam i).size :=
  sum_size_blockSum lam π

/-- Canonical bijection `Fin (blockSize lam B.1) ≃ L.1 B` for any allocation `L : LabelAlloc`. -/
noncomputable def allocBlockEquiv {r : ℕ} (lam : Fin r → IntPartition) (π : SetPart r)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) (B : π.parts) :
    Fin (blockSize lam B.1) ≃ L.1 B :=
  ((L.1 B).orderIsoOfFin (L.2.1 B)).toEquiv

/-- The block Procesi algebra `P(B; L_B)` on label set `L_B` with bijection `e : L_B ≃ CellsOf λ_B`. -/
abbrev BlockProcesi {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) (B : Finset (Fin r))
    (L : Type) [Fintype L] [DecidableEq L] (e : L ≃ CellsOf (blockSum lam B)) :=
  ProcesiQuot (BaseRing r) (BlockTautAlg lam B) L (blockTautAlgBasis hr lam B) e

/-- The partition algebra `A_π` (`paper.tex`, `eq:Api`):
`A_π = ∏_{L ∈ LabelAlloc} ⨂_{B ∈ π} P(B; L_B)`. -/
abbrev PartAlg {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) (π : SetPart r) :=
  ∀ L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size),
    ⨂[BaseRing r] B : π.parts,
      BlockProcesi hr lam B.1 (L.1 B)
        ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))

/-- Functorial `S`-algebra homomorphism on finite tensor products of commutative `S`-algebras,
built via `AlgHom.ofLinearMap (PiTensorProduct.map ...)` for instant kernel typechecking. -/
noncomputable def piTensorProductMapAlgHom {S : Type*} [CommRing S] {I : Type*} [Fintype I]
    [DecidableEq I] {A B : I → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra S (A i)]
    [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)]
    (f : ∀ i, A i →ₐ[S] B i) :
    (⨂[S] i, A i) →ₐ[S] (⨂[S] i, B i) :=
  AlgHom.ofLinearMap (PiTensorProduct.map (fun i => (f i).toLinearMap))
    (by
      change PiTensorProduct.map (fun i => (f i).toLinearMap) (PiTensorProduct.tprod S (fun _ => 1)) =
        PiTensorProduct.tprod S (fun _ => 1)
      rw [PiTensorProduct.map_tprod]
      congr 1; funext i; exact (f i).map_one)
    (fun x y => by
      induction x using PiTensorProduct.induction_on with
      | smul_tprod s v =>
        induction y using PiTensorProduct.induction_on with
        | smul_tprod t w =>
          rw [smul_mul_smul_comm, map_smul, map_smul, map_smul, smul_mul_smul_comm]
          congr 1
          rw [PiTensorProduct.tprod_mul_tprod, PiTensorProduct.map_tprod,
            PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, PiTensorProduct.tprod_mul_tprod]
          congr 1; funext i; exact (f i).map_mul (v i) (w i)
        | add y₁ y₂ hy₁ hy₂ => rw [mul_add, map_add, map_add, mul_add, hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ => rw [add_mul, map_add, map_add, add_mul, hx₁, hx₂])

@[simp] lemma piTensorProductMapAlgHom_tprod {S : Type*} [CommRing S] {I : Type*} [Fintype I]
    [DecidableEq I] {A B : I → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra S (A i)]
    [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)]
    (f : ∀ i, A i →ₐ[S] B i) (x : ∀ i, A i) :
    piTensorProductMapAlgHom f (PiTensorProduct.tprod S x) =
      PiTensorProduct.tprod S (fun i => f i (x i)) :=
  PiTensorProduct.map_tprod (fun i => (f i).toLinearMap) x

lemma piTensorProductMapAlgHom_id {S : Type*} [CommRing S] {I : Type*} [Fintype I]
    [DecidableEq I] {A : I → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra S (A i)]
    (x : ⨂[S] i, A i) :
    piTensorProductMapAlgHom (fun i => AlgHom.id S (A i)) x = x := by
  change PiTensorProduct.map (fun i => LinearMap.id) x = x
  rw [PiTensorProduct.map_id, LinearMap.id_apply]

lemma piTensorProductMapAlgHom_comp {S : Type*} [CommRing S] {I : Type*} [Fintype I]
    [DecidableEq I] {A B C : I → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra S (A i)]
    [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, CommRing (C i)] [∀ i, Algebra S (C i)]
    (f : ∀ i, A i →ₐ[S] B i) (g : ∀ i, B i →ₐ[S] C i) (x : ⨂[S] i, A i) :
    piTensorProductMapAlgHom g (piTensorProductMapAlgHom f x) =
      piTensorProductMapAlgHom (fun i => (g i).comp (f i)) x := by
  change (PiTensorProduct.map (fun i => (g i).toLinearMap) ∘ₗ
      PiTensorProduct.map (fun i => (f i).toLinearMap)) x =
    PiTensorProduct.map (fun i => ((g i).comp (f i)).toLinearMap) x
  rw [← PiTensorProduct.map_comp]
  rfl

lemma piTensorProductMapAlgHom_congr {S : Type*} [CommRing S] {I : Type*} [Fintype I]
    [DecidableEq I] {A B : I → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra S (A i)]
    [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)]
    {f₁ f₂ : ∀ i, A i →ₐ[S] B i} (h : ∀ i, f₁ i = f₂ i) (x : ⨂[S] i, A i) :
    piTensorProductMapAlgHom f₁ x = piTensorProductMapAlgHom f₂ x := by
  have hfun : f₁ = f₂ := funext h
  subst hfun; rfl

/-- Polymorphic helper relabeling bijection `(actLabelAlloc g⁻¹ L).1 B ≃ L.1 B`. -/
def genLabelEquiv {r : ℕ} {π : SetPart r} {m : Finset (Fin r) → ℕ} {n : ℕ}
    (g : Equiv.Perm (Fin n)) (L : LabelAlloc π m n) (B : π.parts) :
    (actLabelAlloc g⁻¹ L).1 B ≃ L.1 B where
  toFun x := ⟨g x.1, by
    obtain ⟨a, ha, hga⟩ := Finset.mem_map.mp x.2
    have : g x.1 = a := by rw [← hga]; simp
    rwa [this]⟩
  invFun y := ⟨g⁻¹ y.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

/-- Polymorphic `S_n`-action homomorphism on `∀ L : LabelAlloc π m n, ⨂[S] B, ProcesiQuot S (Balg B) (L.1 B)`. -/
noncomputable def genPartAlgPermHom {r : ℕ} {S : Type*} [CommRing S] (π : SetPart r)
    (Balg : π.parts → Type*) [∀ B, CommRing (Balg B)] [∀ B, Algebra S (Balg B)]
    (κ : π.parts → Type*) [∀ B, Fintype (κ B)] [∀ B, DecidableEq (κ B)]
    (b : ∀ B, Module.Basis (κ B) S (Balg B))
    (m : Finset (Fin r) → ℕ) (n : ℕ)
    (e : ∀ (L : LabelAlloc π m n) (B : π.parts), L.1 B ≃ κ B)
    (g : Equiv.Perm (Fin n)) :
    (∀ L : LabelAlloc π m n, ⨂[S] B : π.parts, ProcesiQuot S (Balg B) (L.1 B) (b B) (e L B)) →ₐ[S]
    (∀ L : LabelAlloc π m n, ⨂[S] B : π.parts, ProcesiQuot S (Balg B) (L.1 B) (b B) (e L B)) :=
  AlgHom.pi fun L =>
    (piTensorProductMapAlgHom (fun B : π.parts =>
      (procesiRelabel (b B) (e (actLabelAlloc g⁻¹ L) B) (e L B)
        (genLabelEquiv g L B)).toAlgHom)).comp
      (Pi.evalAlgHom S _ (actLabelAlloc g⁻¹ L))

lemma genPartAlgPermHom_one {r : ℕ} {S : Type*} [CommRing S] (π : SetPart r)
    (Balg : π.parts → Type*) [∀ B, CommRing (Balg B)] [∀ B, Algebra S (Balg B)]
    (κ : π.parts → Type*) [∀ B, Fintype (κ B)] [∀ B, DecidableEq (κ B)]
    (b : ∀ B, Module.Basis (κ B) S (Balg B))
    (m : Finset (Fin r) → ℕ) (n : ℕ)
    (e : ∀ (L : LabelAlloc π m n) (B : π.parts), L.1 B ≃ κ B)
    (f : ∀ L : LabelAlloc π m n, ⨂[S] B : π.parts, ProcesiQuot S (Balg B) (L.1 B) (b B) (e L B)) :
    genPartAlgPermHom π Balg κ b m n e 1 f = f := by
  funext L
  have hL : actLabelAlloc (1 : Equiv.Perm (Fin n))⁻¹ L = L := by
    apply Subtype.ext; funext B; ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, inv_one, Equiv.Perm.one_apply, exists_eq_right]
  change piTensorProductMapAlgHom _ (f (actLabelAlloc (1 : Equiv.Perm (Fin n))⁻¹ L)) = f L
  have hgen : ∀ (M : LabelAlloc π m n) (hM : M = L) (σ : ∀ B, M.1 B ≃ L.1 B)
      (hσ : ∀ B x, (σ B x).1 = x.1),
      piTensorProductMapAlgHom (fun B =>
        (procesiRelabel (b B) (e M B) (e L B) (σ B)).toAlgHom) (f M) = f L := by
    intro M hM σ hσ
    subst hM
    change PiTensorProduct.map _ (f M) = f M
    have h1 : (fun B => (procesiRelabel (b B) (e M B) (e M B) (σ B)).toAlgHom.toLinearMap) =
        (fun _ => LinearMap.id) := by
      funext B
      apply LinearMap.ext; intro x
      have hσ' : σ B = Equiv.refl _ := Equiv.ext fun y => Subtype.ext (hσ B y)
      change procesiRelabel (b B) (e M B) (e M B) (σ B) x = x
      rw [hσ', procesiRelabel_refl]
    rw [h1, PiTensorProduct.map_id, LinearMap.id_apply]
  exact hgen _ hL _ (fun B x => by simp [genLabelEquiv])

lemma genPartAlgPermHom_mul {r : ℕ} {S : Type*} [CommRing S] (π : SetPart r)
    (Balg : π.parts → Type*) [∀ B, CommRing (Balg B)] [∀ B, Algebra S (Balg B)]
    (κ : π.parts → Type*) [∀ B, Fintype (κ B)] [∀ B, DecidableEq (κ B)]
    (b : ∀ B, Module.Basis (κ B) S (Balg B))
    (m : Finset (Fin r) → ℕ) (n : ℕ)
    (e : ∀ (L : LabelAlloc π m n) (B : π.parts), L.1 B ≃ κ B)
    (g₁ g₂ : Equiv.Perm (Fin n))
    (f : ∀ L : LabelAlloc π m n, ⨂[S] B : π.parts, ProcesiQuot S (Balg B) (L.1 B) (b B) (e L B)) :
    genPartAlgPermHom π Balg κ b m n e (g₁ * g₂) f =
      genPartAlgPermHom π Balg κ b m n e g₁ (genPartAlgPermHom π Balg κ b m n e g₂ f) := by
  funext L
  have hact : actLabelAlloc g₂⁻¹ (actLabelAlloc g₁⁻¹ L) = actLabelAlloc (g₁ * g₂)⁻¹ L := by
    apply Subtype.ext; funext B; ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, mul_inv_rev, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨g₁⁻¹ z, ⟨z, hz, rfl⟩, rfl⟩
  change piTensorProductMapAlgHom _ (f (actLabelAlloc (g₁ * g₂)⁻¹ L)) =
    piTensorProductMapAlgHom _ (piTensorProductMapAlgHom _
      (f (actLabelAlloc g₂⁻¹ (actLabelAlloc g₁⁻¹ L))))
  have hgen : ∀ (M : LabelAlloc π m n) (hM : M = actLabelAlloc (g₁ * g₂)⁻¹ L)
      (σ₂ : ∀ B, M.1 B ≃ (actLabelAlloc g₁⁻¹ L).1 B)
      (hσ : ∀ B x, (genLabelEquiv g₁ L B (σ₂ B x)).1 = (g₁ * g₂) x.1),
      piTensorProductMapAlgHom (fun B =>
        (procesiRelabel (b B) (e (actLabelAlloc (g₁ * g₂)⁻¹ L) B) (e L B)
          (genLabelEquiv (g₁ * g₂) L B)).toAlgHom) (f (actLabelAlloc (g₁ * g₂)⁻¹ L)) =
      piTensorProductMapAlgHom (fun B =>
        (procesiRelabel (b B) (e (actLabelAlloc g₁⁻¹ L) B) (e L B)
          (genLabelEquiv g₁ L B)).toAlgHom)
        (piTensorProductMapAlgHom (fun B =>
          (procesiRelabel (b B) (e M B) (e (actLabelAlloc g₁⁻¹ L) B) (σ₂ B)).toAlgHom) (f M)) := by
    intro M hM σ₂ hσ
    subst hM
    rw [piTensorProductMapAlgHom_comp]
    change PiTensorProduct.map _ (f (actLabelAlloc (g₁ * g₂)⁻¹ L)) =
      PiTensorProduct.map _ (f (actLabelAlloc (g₁ * g₂)⁻¹ L))
    congr 1; congr 1
    funext B
    apply LinearMap.ext; intro x
    change procesiRelabel (b B) (e (actLabelAlloc (g₁ * g₂)⁻¹ L) B) (e L B)
        (genLabelEquiv (g₁ * g₂) L B) x =
      procesiRelabel (b B) (e (actLabelAlloc g₁⁻¹ L) B) (e L B) (genLabelEquiv g₁ L B)
        (procesiRelabel (b B) (e (actLabelAlloc (g₁ * g₂)⁻¹ L) B) (e (actLabelAlloc g₁⁻¹ L) B)
          (σ₂ B) x)
    rw [procesiRelabel_trans]
    have h1 : (σ₂ B).trans (genLabelEquiv g₁ L B) = genLabelEquiv (g₁ * g₂) L B :=
      Equiv.ext fun y => Subtype.ext (hσ B y)
    rw [h1]
  exact hgen _ hact _ (fun B x => by simp [genLabelEquiv])

/-- The `S_n`-action homomorphism on `PartAlg hr lam π`. -/
noncomputable def partAlgPermHom {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) (π : SetPart r)
    (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size))) :
    PartAlg hr lam π →ₐ[BaseRing r] PartAlg hr lam π :=
  genPartAlgPermHom π (fun B => BlockTautAlg lam B.1) (fun B => CellsOf (blockSum lam B.1))
    (fun B => blockTautAlgBasis hr lam B.1) (blockSize lam) (∑ i : Fin r, (lam i).size)
    (fun L B => (allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))) g

lemma partAlgPermHom_one {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) (π : SetPart r)
    (f : PartAlg hr lam π) :
    partAlgPermHom hr lam π 1 f = f :=
  genPartAlgPermHom_one π (fun B => BlockTautAlg lam B.1) (fun B => CellsOf (blockSum lam B.1))
    (fun B => blockTautAlgBasis hr lam B.1) (blockSize lam) (∑ i : Fin r, (lam i).size)
    (fun L B => (allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))) f

lemma partAlgPermHom_mul {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) (π : SetPart r)
    (g₁ g₂ : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size))) (f : PartAlg hr lam π) :
    partAlgPermHom hr lam π (g₁ * g₂) f = partAlgPermHom hr lam π g₁ (partAlgPermHom hr lam π g₂ f) :=
  genPartAlgPermHom_mul π (fun B => BlockTautAlg lam B.1) (fun B => CellsOf (blockSum lam B.1))
    (fun B => blockTautAlgBasis hr lam B.1) (blockSize lam) (∑ i : Fin r, (lam i).size)
    (fun L B => (allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1))) g₁ g₂ f

/-- The `S_n`-action on `PartAlg hr lam π` by relabeling coordinates and permuting allocations. -/
noncomputable def partAlgPerm {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) (π : SetPart r)
    (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size))) :
    PartAlg hr lam π ≃ₐ[BaseRing r] PartAlg hr lam π :=
  { partAlgPermHom hr lam π g with
    invFun := partAlgPermHom hr lam π g⁻¹
    left_inv := fun f => by
      change partAlgPermHom hr lam π g⁻¹ (partAlgPermHom hr lam π g f) = f
      rw [← partAlgPermHom_mul, inv_mul_cancel, partAlgPermHom_one]
    right_inv := fun f => by
      change partAlgPermHom hr lam π g (partAlgPermHom hr lam π g⁻¹ f) = f
      rw [← partAlgPermHom_mul, mul_inv_cancel, partAlgPermHom_one] }

/-! ## Section 5: Global Bigraded `S_n`-Equivariant Freeness and Character (Lemma 4 / `lem:free`) -/

/-- An `S`-algebra isomorphism `φ : B₁ ≃ₐ[S] B₂` induces an `S`-algebra isomorphism of Procesi
quotients `ProcesiQuot S B₁ L b₁ e ≃ₐ[S] ProcesiQuot S B₂ L b₂ e` (independent of the choice of
`S`-bases `b₁, b₂` since change of basis scales `altMap` by `det M ∈ Sˣ`). -/
noncomputable def procesiQuotEquivOfAlgEquiv {S B₁ B₂ ι L : Type*} [CommRing S]
    [CommRing B₁] [Algebra S B₁] [CommRing B₂] [Algebra S B₂]
    [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]
    (φ : B₁ ≃ₐ[S] B₂) (b₁ : Module.Basis ι S B₁) (b₂ : Module.Basis ι S B₂) (e : L ≃ ι) :
    ProcesiQuot S B₁ L b₁ e ≃ₐ[S] ProcesiQuot S B₂ L b₂ e := by
  let tφ : TensorPow S B₁ L →ₐ[S] TensorPow S B₂ L :=
    piTensorProductMapAlgHom (fun _ : L => φ.toAlgHom)
  let tφInv : TensorPow S B₂ L →ₐ[S] TensorPow S B₁ L :=
    piTensorProductMapAlgHom (fun _ : L => φ.symm.toAlgHom)
  have ht_left : ∀ x, tφInv (tφ x) = x := fun x => by
    rw [piTensorProductMapAlgHom_comp]
    refine (piTensorProductMapAlgHom_congr (fun _ => ?_) x).trans (piTensorProductMapAlgHom_id x)
    apply AlgHom.ext; intro b; simp
  have ht_right : ∀ y, tφ (tφInv y) = y := fun y => by
    rw [piTensorProductMapAlgHom_comp]
    refine (piTensorProductMapAlgHom_congr (fun _ => ?_) y).trans (piTensorProductMapAlgHom_id y)
    apply AlgHom.ext; intro b; simp
  let M : Matrix L L S := Matrix.of fun k j => b₂.repr (φ (b₁ (e k))) (e j)
  let N : Matrix L L S := Matrix.of fun k j => b₁.repr (φ.symm (b₂ (e k))) (e j)
  have hMN : M * N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ k : L, b₂.repr (φ (b₁ (e i))) (e k) * b₁.repr (φ.symm (b₂ (e k))) (e j) =
        b₁.repr (φ.symm (∑ k : L, b₂.repr (φ (b₁ (e i))) (e k) • b₂ (e k))) (e j) := by
      rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    change ∑ k : L, b₂.repr (φ (b₁ (e i))) (e k) * b₁.repr (φ.symm (b₂ (e k))) (e j) = _
    rw [hsum]
    have hrepr : ∑ k : L, b₂.repr (φ (b₁ (e i))) (e k) • b₂ (e k) = φ (b₁ (e i)) := by
      rw [Fintype.sum_equiv e _ (fun c => b₂.repr (φ (b₁ (e i))) c • b₂ c) (fun _ => rfl)]
      exact b₂.sum_repr _
    rw [hrepr, φ.symm_apply_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have : e i ≠ e j := fun h => hij (e.injective h)
      simp [hij, this]
  have hNM : N * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ k : L, b₁.repr (φ.symm (b₂ (e i))) (e k) * b₂.repr (φ (b₁ (e k))) (e j) =
        b₂.repr (φ (∑ k : L, b₁.repr (φ.symm (b₂ (e i))) (e k) • b₁ (e k))) (e j) := by
      rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    change ∑ k : L, b₁.repr (φ.symm (b₂ (e i))) (e k) * b₂.repr (φ (b₁ (e k))) (e j) = _
    rw [hsum]
    have hrepr : ∑ k : L, b₁.repr (φ.symm (b₂ (e i))) (e k) • b₁ (e k) = φ.symm (b₂ (e i)) := by
      rw [Fintype.sum_equiv e _ (fun c => b₁.repr (φ.symm (b₂ (e i))) c • b₁ c) (fun _ => rfl)]
      exact b₁.sum_repr _
    rw [hrepr, φ.apply_symm_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have : e i ≠ e j := fun h => hij (e.injective h)
      simp [hij, this]
  have halt_tφ : ∀ x : TensorPow S B₁ L, altMap b₂ e (tφ x) = altMap b₁ e x * M.det := by
    intro x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod s f =>
      rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
      congr 1
      change altMap b₂ e (piTensorProductMapAlgHom (fun _ => φ.toAlgHom) (PiTensorProduct.tprod S f)) = _
      rw [piTensorProductMapAlgHom_tprod, altMap_tprod, altMap_tprod]
      have hmat : (Matrix.of fun i j : L => b₂.repr (φ (f i)) (e j)) =
          (Matrix.of fun i k : L => b₁.repr (f i) (e k)) * M := by
        ext i j
        rw [Matrix.mul_apply]
        change b₂.repr (φ (f i)) (e j) =
          ∑ k : L, b₁.repr (f i) (e k) * b₂.repr (φ (b₁ (e k))) (e j)
        conv_lhs => rw [← b₁.sum_repr (f i)]
        rw [← Fintype.sum_equiv e (fun k => b₁.repr (f i) (e k) • b₁ (e k)) _ (fun _ => rfl)]
        rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      simp only [AlgEquiv.coe_toAlgHom]
      rw [hmat, Matrix.det_mul]
    | add x₁ x₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, h₁, h₂, add_mul]
  have halt_tφInv : ∀ y : TensorPow S B₂ L, altMap b₁ e (tφInv y) = altMap b₂ e y * N.det := by
    intro y
    have hdet : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    have h := halt_tφ (tφInv y)
    rw [ht_right] at h
    calc altMap b₁ e (tφInv y) = altMap b₁ e (tφInv y) * (M.det * N.det) := by rw [hdet, mul_one]
      _ = (altMap b₁ e (tφInv y) * M.det) * N.det := by ring
      _ = altMap b₂ e y * N.det := by rw [← h]
  have hker_fwd : ∀ x ∈ altRadical b₁ e, (procesiMk b₂ e).comp tφ x = 0 := by
    intro x hx
    rw [AlgHom.comp_apply, procesiMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      mem_altRadical_iff]
    rw [mem_altRadical_iff] at hx
    intro y
    rw [← ht_right y, ← map_mul, halt_tφ, hx, zero_mul]
  have hker_bwd : ∀ y ∈ altRadical b₂ e, (procesiMk b₁ e).comp tφInv y = 0 := by
    intro y hy
    rw [AlgHom.comp_apply, procesiMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      mem_altRadical_iff]
    rw [mem_altRadical_iff] at hy
    intro x
    rw [← ht_left x, ← map_mul, halt_tφInv, hy, zero_mul]
  let fwd : ProcesiQuot S B₁ L b₁ e →ₐ[S] ProcesiQuot S B₂ L b₂ e :=
    Ideal.Quotient.liftₐ (altRadical b₁ e) ((procesiMk b₂ e).comp tφ) hker_fwd
  let bwd : ProcesiQuot S B₂ L b₂ e →ₐ[S] ProcesiQuot S B₁ L b₁ e :=
    Ideal.Quotient.liftₐ (altRadical b₂ e) ((procesiMk b₁ e).comp tφInv) hker_bwd
  exact
    { fwd with
      invFun := bwd
      left_inv := fun x => by
        obtain ⟨t, rfl⟩ := procesiMk_surjective b₁ e x
        change procesiMk b₁ e (tφInv (tφ t)) = procesiMk b₁ e t
        rw [ht_left]
      right_inv := fun y => by
        obtain ⟨t, rfl⟩ := procesiMk_surjective b₂ e y
        change procesiMk b₂ e (tφ (tφInv t)) = procesiMk b₂ e t
        rw [ht_right] }

@[simp] lemma procesiQuotEquivOfAlgEquiv_mk_tprod {S B₁ B₂ ι L : Type*} [CommRing S]
    [CommRing B₁] [Algebra S B₁] [CommRing B₂] [Algebra S B₂]
    [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]
    (φ : B₁ ≃ₐ[S] B₂) (b₁ : Module.Basis ι S B₁) (b₂ : Module.Basis ι S B₂) (e : L ≃ ι)
    (f : L → B₁) :
    procesiQuotEquivOfAlgEquiv φ b₁ b₂ e (procesiMk b₁ e (PiTensorProduct.tprod S f)) =
      procesiMk b₂ e (PiTensorProduct.tprod S (fun l => φ (f l))) := by
  change procesiMk b₂ e (piTensorProductMapAlgHom (fun _ => φ.toAlgHom) (PiTensorProduct.tprod S f)) = _
  rw [piTensorProductMapAlgHom_tprod]
  rfl

/-! ### Exact Bigrading Projections on `GarsiaHaimanMod α` -/

/-- Finite upper bound on `q`-degree in `TensorPow ℂ (MonomialTautAlg α) (Fin α.size)`. -/
noncomputable def ghQBound (α : IntPartition) : ℕ :=
  Finset.univ.sup (fun f : Fin α.size → CellsOf α => ∑ l, (f l).1.2)

/-- Finite upper bound on `t`-degree in `TensorPow ℂ (MonomialTautAlg α) (Fin α.size)`. -/
noncomputable def ghTBound (α : IntPartition) : ℕ :=
  Finset.univ.sup (fun f : Fin α.size → CellsOf α => ∑ l, (f l).1.1)

/-- Exact `(q, t)`-projection on `TensorPow ℂ (MonomialTautAlg α) (Fin α.size)`. -/
noncomputable def ghTensorComp (α : IntPartition) (q t : ℕ) :
    TensorPow ℂ (MonomialTautAlg α) (Fin α.size) →ₗ[ℂ]
    TensorPow ℂ (MonomialTautAlg α) (Fin α.size) :=
  let bT := _root_.Basis.piTensorProduct (fun _ : Fin α.size => monomialTautAlgBasis α)
  { toFun := fun u =>
      ∑ f : Fin α.size → CellsOf α,
        (if (∑ l, (f l).1.2) = q ∧ (∑ l, (f l).1.1) = t then bT.repr u f else 0) • bT f
    map_add' := fun u₁ u₂ => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_add, Finsupp.add_apply]
      split_ifs
      · rw [add_smul]
      · rw [zero_smul, add_zero]
    map_smul' := fun c u => by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_smul, Finsupp.smul_apply]
      split_ifs
      · rw [smul_assoc]; rfl
      · rw [zero_smul, smul_zero] }

lemma ghTensorComp_mem (α : IntPartition) (q t : ℕ)
    (u : TensorPow ℂ (MonomialTautAlg α) (Fin α.size)) :
    ghTensorComp α q t u ∈ ghTensorPiece α q t := by
  refine Submodule.sum_mem _ fun f _ => ?_
  split_ifs with h
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨f, h.1, h.2, by rw [_root_.Basis.piTensorProduct_apply]⟩
  · rw [zero_smul]; exact Submodule.zero_mem _

lemma ghTensorComp_tprod_basis (α : IntPartition) (q t : ℕ) (f : Fin α.size → CellsOf α) :
    ghTensorComp α q t (PiTensorProduct.tprod ℂ (fun l => monomialTautAlgBasis α (f l))) =
      if (∑ l, (f l).1.2) = q ∧ (∑ l, (f l).1.1) = t
      then PiTensorProduct.tprod ℂ (fun l => monomialTautAlgBasis α (f l)) else 0 := by
  let bT := _root_.Basis.piTensorProduct (fun _ : Fin α.size => monomialTautAlgBasis α)
  rw [← _root_.Basis.piTensorProduct_apply (fun _ : Fin α.size => monomialTautAlgBasis α) f]
  change ∑ g : Fin α.size → CellsOf α,
      (if (∑ l, (g l).1.2) = q ∧ (∑ l, (g l).1.1) = t then bT.repr (bT f) g else 0) • bT g = _
  rw [Finset.sum_eq_single f]
  · rw [Module.Basis.repr_self, Finsupp.single_eq_same]
    split_ifs
    · rw [one_smul]
    · rw [zero_smul]
  · intro g _ hne
    rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne]
    split_ifs <;> rw [zero_smul]
  · intro hnot; exact absurd (Finset.mem_univ f) hnot

lemma ghTensorComp_of_mem (α : IntPartition) {q₁ t₁ q₂ t₂ : ℕ}
    {u : TensorPow ℂ (MonomialTautAlg α) (Fin α.size)}
    (hu : u ∈ ghTensorPiece α q₁ t₁) :
    ghTensorComp α q₂ t₂ u = if q₁ = q₂ ∧ t₁ = t₂ then u else 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add, ha, hb]; split_ifs <;> simp)
    (fun c a _ ha => by rw [map_smul, ha]; split_ifs <;> simp) hu
  rintro _ ⟨f, hfq, hft, rfl⟩
  rw [ghTensorComp_tprod_basis, hfq, hft]

lemma ghTensor_sum_comp (α : IntPartition) (u : TensorPow ℂ (MonomialTautAlg α) (Fin α.size)) :
    u = ∑ q ∈ Finset.range (ghQBound α + 1), ∑ t ∈ Finset.range (ghTBound α + 1),
      ghTensorComp α q t u := by
  let bT := _root_.Basis.piTensorProduct (fun _ : Fin α.size => monomialTautAlgBasis α)
  conv_lhs => rw [← bT.sum_repr u]
  simp_rw [ghTensorComp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  have hswap : ∀ t ∈ Finset.range (ghTBound α + 1),
      ∑ q ∈ Finset.range (ghQBound α + 1),
        ∑ f : Fin α.size → CellsOf α,
          (if (∑ l, (f l).1.2) = q ∧ (∑ l, (f l).1.1) = t then bT.repr u f else 0) • bT f =
      ∑ f : Fin α.size → CellsOf α,
        ∑ q ∈ Finset.range (ghQBound α + 1),
          (if (∑ l, (f l).1.2) = q ∧ (∑ l, (f l).1.1) = t then bT.repr u f else 0) • bT f :=
    fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hq : (∑ l, (f l).1.2) ∈ Finset.range (ghQBound α + 1) := by
    rw [Finset.mem_range, ghQBound]
    have := Finset.le_sup (f := fun g : Fin α.size → CellsOf α => ∑ l, (g l).1.2) (Finset.mem_univ f)
    omega
  have ht : (∑ l, (f l).1.1) ∈ Finset.range (ghTBound α + 1) := by
    rw [Finset.mem_range, ghTBound]
    have := Finset.le_sup (f := fun g : Fin α.size → CellsOf α => ∑ l, (g l).1.1) (Finset.mem_univ f)
    omega
  rw [Finset.sum_eq_single (∑ l, (f l).1.1)]
  · rw [Finset.sum_eq_single (∑ l, (f l).1.2)]
    · rw [ite_eq_left ⟨rfl, rfl⟩]
    · intro q _ hne; rw [ite_eq_right (fun h => hne h.1.symm), zero_smul]
    · intro hnot; exact absurd hq hnot
  · intro t _ hne
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right (fun h => hne h.2.symm), zero_smul]
  · intro hnot; exact absurd ht hnot

lemma ghTensor_mul_mem (α : IntPartition) {q₁ t₁ q₂ t₂ : ℕ}
    {u v : TensorPow ℂ (MonomialTautAlg α) (Fin α.size)}
    (hu : u ∈ ghTensorPiece α q₁ t₁) (hv : v ∈ ghTensorPiece α q₂ t₂) :
    u * v ∈ ghTensorPiece α (q₁ + q₂) (t₁ + t₂) := by
  let bT := _root_.Basis.piTensorProduct (fun _ : Fin α.size => monomialTautAlgBasis α)
  refine Submodule.span_induction (p := fun u _ => u * v ∈ ghTensorPiece α (q₁ + q₂) (t₁ + t₂))
    ?_ (by rw [zero_mul]; exact Submodule.zero_mem _)
    (fun a b _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hu
  rintro _ ⟨f, hfq, hft, rfl⟩
  refine Submodule.span_induction
    (p := fun v _ => PiTensorProduct.tprod ℂ (fun l => monomialTautAlgBasis α (f l)) * v ∈
      ghTensorPiece α (q₁ + q₂) (t₁ + t₂))
    ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
    (fun a b _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hv
  rintro _ ⟨g, hgq, hgt, rfl⟩
  rw [PiTensorProduct.tprod_mul_tprod]
  change PiTensorProduct.tprod ℂ (fun l =>
    monomialTautAlgBasis α (f l) * monomialTautAlgBasis α (g l)) ∈ _
  rw [← bT.sum_repr (PiTensorProduct.tprod ℂ fun l =>
    monomialTautAlgBasis α (f l) * monomialTautAlgBasis α (g l))]
  refine Submodule.sum_mem _ fun h _ => ?_
  rw [_root_.Basis.piTensorProduct_repr_tprod_apply]
  by_cases h0 : (∏ l : Fin α.size, (monomialTautAlgBasis α).repr
      (monomialTautAlgBasis α (f l) * monomialTautAlgBasis α (g l)) (h l)) = 0
  · rw [h0, zero_smul]; exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hall : ∀ l : Fin α.size, (h l).1.2 = (f l).1.2 + (g l).1.2 ∧
        (h l).1.1 = (f l).1.1 + (g l).1.1 := fun l =>
      monomialTautAlgBasis_qDeg_mul α (f l) (g l) (h l)
        (fun hz => h0 (Finset.prod_eq_zero (Finset.mem_univ l) hz))
    refine ⟨h, ?_, ?_, by rw [_root_.Basis.piTensorProduct_apply]⟩
    · rw [← hfq, ← hgq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => (hall l).1
    · rw [← hft, ← hgt, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => (hall l).2

lemma altMap_ghTensor_eq_zero_of_ne (α : IntPartition) {q t : ℕ}
    {u : TensorPow ℂ (MonomialTautAlg α) (Fin α.size)}
    (hu : u ∈ ghTensorPiece α q t)
    (hne : q ≠ ∑ c : CellsOf α, c.1.2 ∨ t ≠ ∑ c : CellsOf α, c.1.1) :
    altMap (monomialTautAlgBasis α) (cellsEquivFin α) u = 0 := by
  refine Submodule.span_induction
    (p := fun u _ => altMap (monomialTautAlgBasis α) (cellsEquivFin α) u = 0)
    ?_ (map_zero _) (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun c _ _ ha => by rw [map_smul, ha, smul_zero]) hu
  rintro _ ⟨f, hfq, hft, rfl⟩
  rw [altMap_tprod]
  have hnot_bij : ¬ Function.Bijective f := by
    intro hbij
    have hq : ∑ l, (f l).1.2 = ∑ c : CellsOf α, c.1.2 :=
      Fintype.sum_equiv (Equiv.ofBijective f hbij) _ _ (fun _ => rfl)
    have ht : ∑ l, (f l).1.1 = ∑ c : CellsOf α, c.1.1 :=
      Fintype.sum_equiv (Equiv.ofBijective f hbij) _ _ (fun _ => rfl)
    rcases hne with hqne | htne
    · exact hqne (hfq.symm.trans hq)
    · exact htne (hft.symm.trans ht)
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have hcard : Fintype.card (Fin α.size) = Fintype.card (CellsOf α) :=
      Fintype.card_congr (cellsEquivFin α)
    exact hnot_bij ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)
  simp only [Function.Injective, not_forall] at hnot_inj
  obtain ⟨i₁, i₂, heq, hne'⟩ := hnot_inj
  exact Matrix.det_zero_of_row_eq hne' (funext fun j => by simp [heq])

lemma ghAltRadical_bihomog (α : IntPartition) (q t : ℕ)
    (x : TensorPow ℂ (MonomialTautAlg α) (Fin α.size))
    (hx : x ∈ altRadical (monomialTautAlgBasis α) (cellsEquivFin α)) :
    ghTensorComp α q t x ∈ altRadical (monomialTautAlgBasis α) (cellsEquivFin α) := by
  rw [mem_altRadical_iff] at hx ⊢
  intro y
  rw [ghTensor_sum_comp α y, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun qy _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun ty _ => ?_
  set y' := ghTensorComp α qy ty y
  have hy' : y' ∈ ghTensorPiece α qy ty := ghTensorComp_mem α qy ty y
  by_cases hcond : q + qy = ∑ c : CellsOf α, c.1.2 ∧ t + ty = ∑ c : CellsOf α, c.1.1
  · have h0 : altMap (monomialTautAlgBasis α) (cellsEquivFin α) (x * y') = 0 := hx y'
    rw [ghTensor_sum_comp α x, Finset.sum_mul, map_sum] at h0
    have houter : ∀ qx ∈ Finset.range (ghQBound α + 1),
        (altMap (monomialTautAlgBasis α) (cellsEquivFin α))
          ((∑ tx ∈ Finset.range (ghTBound α + 1), ghTensorComp α qx tx x) * y') =
        if qx = q ∧ t ∈ Finset.range (ghTBound α + 1) then
          altMap (monomialTautAlgBasis α) (cellsEquivFin α) (ghTensorComp α q t x * y') else 0 := by
      intro qx _
      rw [Finset.sum_mul, map_sum]
      split_ifs with hqt
      · rcases hqt with ⟨hqx, htmem⟩
        rw [hqx, Finset.sum_eq_single t]
        · intro tx _ hne
          exact altMap_ghTensor_eq_zero_of_ne α (ghTensor_mul_mem α (ghTensorComp_mem α q tx x) hy')
            (Or.inr (by omega))
        · intro hnot; exact absurd htmem hnot
      · refine Finset.sum_eq_zero fun tx htx => ?_
        apply altMap_ghTensor_eq_zero_of_ne α (ghTensor_mul_mem α (ghTensorComp_mem α qx tx x) hy')
        by_cases hqx : qx = q
        · subst hqx
          have hnt : t ∉ Finset.range (ghTBound α + 1) := fun ht => hqt ⟨rfl, ht⟩
          have hne : tx ≠ t := fun h => hnt (h ▸ htx)
          exact Or.inr (by omega)
        · exact Or.inl (by omega)
    by_cases hqmem : q ∈ Finset.range (ghQBound α + 1)
    · by_cases htmem : t ∈ Finset.range (ghTBound α + 1)
      · rw [Finset.sum_congr rfl houter] at h0
        rw [Finset.sum_eq_single q] at h0
        · simpa [htmem] using h0
        · intro qx _ hne; simp [hne]
        · intro hnot; exact absurd hqmem hnot
      · have hc0 : ghTensorComp α q t x = 0 := by
          conv_lhs => rw [ghTensor_sum_comp α x, map_sum]
          refine Finset.sum_eq_zero fun qx _ => ?_
          rw [map_sum]
          refine Finset.sum_eq_zero fun tx htx => ?_
          rw [ghTensorComp_of_mem α (ghTensorComp_mem α qx tx x), ite_eq_right]
          rintro ⟨_, rfl⟩; exact htmem htx
        rw [hc0, zero_mul, map_zero]
    · have hc0 : ghTensorComp α q t x = 0 := by
        conv_lhs => rw [ghTensor_sum_comp α x, map_sum]
        refine Finset.sum_eq_zero fun qx hqx => ?_
        rw [map_sum]
        refine Finset.sum_eq_zero fun tx _ => ?_
        rw [ghTensorComp_of_mem α (ghTensorComp_mem α qx tx x), ite_eq_right]
        rintro ⟨rfl, _⟩; exact hqmem hqx
      rw [hc0, zero_mul, map_zero]
  · rw [not_and_or] at hcond
    exact altMap_ghTensor_eq_zero_of_ne α (ghTensor_mul_mem α (ghTensorComp_mem α q t x) hy') hcond

/-- Exact `(q, t)`-projection on `GarsiaHaimanMod α`. -/
noncomputable def ghComp (α : IntPartition) (q t : ℕ) :
    GarsiaHaimanMod α →ₗ[ℂ] GarsiaHaimanMod α :=
  { toFun := fun x => Quotient.liftOn' x
      (fun u => procesiMk (monomialTautAlgBasis α) (cellsEquivFin α) (ghTensorComp α q t u))
      (fun u₁ u₂ hab => by
        have hmem : -u₁ + u₂ ∈ altRadical (monomialTautAlgBasis α) (cellsEquivFin α) :=
          QuotientAddGroup.leftRel_apply.mp hab
        have hcomp := ghAltRadical_bihomog α q t _ hmem
        rw [map_add, map_neg] at hcomp
        have hsub : ghTensorComp α q t u₁ - ghTensorComp α q t u₂ ∈
            altRadical (monomialTautAlgBasis α) (cellsEquivFin α) := by
          have := (altRadical (monomialTautAlgBasis α) (cellsEquivFin α)).neg_mem hcomp
          simpa [sub_eq_add_neg, add_comm] using this
        exact Ideal.Quotient.eq.mpr hsub)
    map_add' := fun x y => Quotient.inductionOn₂' x y (fun u₁ u₂ => by
      change procesiMk (monomialTautAlgBasis α) (cellsEquivFin α) (ghTensorComp α q t (u₁ + u₂)) =
        procesiMk (monomialTautAlgBasis α) (cellsEquivFin α) (ghTensorComp α q t u₁) +
          procesiMk (monomialTautAlgBasis α) (cellsEquivFin α) (ghTensorComp α q t u₂)
      rw [map_add, map_add])
    map_smul' := fun c x => Quotient.inductionOn' x (fun u => by
      have hsm : c • procesiMk (monomialTautAlgBasis α) (cellsEquivFin α) u =
          procesiMk (monomialTautAlgBasis α) (cellsEquivFin α) (c • u) := (map_smul _ c u).symm
      change Quotient.liftOn' (c • procesiMk (monomialTautAlgBasis α) (cellsEquivFin α) u) _ _ =
        c • procesiMk (monomialTautAlgBasis α) (cellsEquivFin α) (ghTensorComp α q t u)
      rw [hsm]
      change procesiMk (monomialTautAlgBasis α) (cellsEquivFin α) (ghTensorComp α q t (c • u)) =
        c • procesiMk (monomialTautAlgBasis α) (cellsEquivFin α) (ghTensorComp α q t u)
      rw [map_smul, map_smul]) }

lemma ghComp_mem (α : IntPartition) (q t : ℕ) (x : GarsiaHaimanMod α) :
    ghComp α q t x ∈ ghPiece α q t := by
  obtain ⟨u, rfl⟩ := procesiMk_surjective (monomialTautAlgBasis α) (cellsEquivFin α) x
  exact ⟨ghTensorComp α q t u, ghTensorComp_mem α q t u, rfl⟩

lemma ghComp_of_mem (α : IntPartition) {q₁ t₁ q₂ t₂ : ℕ} {x : GarsiaHaimanMod α}
    (hx : x ∈ ghPiece α q₁ t₁) :
    ghComp α q₂ t₂ x = if q₁ = q₂ ∧ t₁ = t₂ then x else 0 := by
  obtain ⟨u, hu, rfl⟩ := hx
  change procesiMk (monomialTautAlgBasis α) (cellsEquivFin α) (ghTensorComp α q₂ t₂ u) = _
  rw [ghTensorComp_of_mem α hu]
  split_ifs <;> simp

lemma gh_sum_comp (α : IntPartition) (x : GarsiaHaimanMod α) :
    x = ∑ q ∈ Finset.range (ghQBound α + 1), ∑ t ∈ Finset.range (ghTBound α + 1),
      ghComp α q t x := by
  obtain ⟨u, rfl⟩ := procesiMk_surjective (monomialTautAlgBasis α) (cellsEquivFin α) x
  conv_lhs => rw [ghTensor_sum_comp α u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => rfl

lemma ghComp_procesiRelabel (α : IntPartition) (q t : ℕ) (σ : Equiv.Perm (Fin α.size))
    (x : GarsiaHaimanMod α) :
    ghComp α q t (procesiRelabel (monomialTautAlgBasis α) (cellsEquivFin α) (cellsEquivFin α) σ x) =
      procesiRelabel (monomialTautAlgBasis α) (cellsEquivFin α) (cellsEquivFin α) σ (ghComp α q t x) := by
  conv_lhs => rw [gh_sum_comp α x]
  rw [map_sum, map_sum]
  have hterm : ∀ q' ∈ Finset.range (ghQBound α + 1),
      ghComp α q t (procesiRelabel (monomialTautAlgBasis α) (cellsEquivFin α) (cellsEquivFin α) σ
        (∑ t' ∈ Finset.range (ghTBound α + 1), ghComp α q' t' x)) =
      ∑ t' ∈ Finset.range (ghTBound α + 1),
        if q' = q ∧ t' = t then
          procesiRelabel (monomialTautAlgBasis α) (cellsEquivFin α) (cellsEquivFin α) σ
            (ghComp α q' t' x)
        else 0 := fun q' _ => by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    have hmem : procesiRelabel (monomialTautAlgBasis α) (cellsEquivFin α) (cellsEquivFin α) σ
        (ghComp α q' t' x) ∈ ghPiece α q' t' :=
      (ghPieceRep α q' t' σ ⟨ghComp α q' t' x, ghComp_mem α q' t' x⟩).2
    exact ghComp_of_mem α hmem
  rw [Finset.sum_congr rfl hterm]
  by_cases hq : q ∈ Finset.range (ghQBound α + 1)
  · rw [Finset.sum_eq_single q]
    · by_cases ht : t ∈ Finset.range (ghTBound α + 1)
      · rw [Finset.sum_eq_single t]
        · rw [ite_eq_left ⟨rfl, rfl⟩]
        · intro t' _ hne; rw [ite_eq_right (fun h => hne h.2)]
        · intro hnot; exact absurd ht hnot
      · have h0 : ghComp α q t x = 0 := by
          conv_lhs => rw [gh_sum_comp α x, map_sum]
          refine Finset.sum_eq_zero fun q' _ => ?_
          rw [map_sum]
          refine Finset.sum_eq_zero fun t' ht' => ?_
          rw [ghComp_of_mem α (ghComp_mem α q' t' x), ite_eq_right]
          rintro ⟨_, rfl⟩; exact ht ht'
        rw [h0, map_zero]
        refine Finset.sum_eq_zero fun t' ht' => ?_
        rw [ite_eq_right]; rintro ⟨_, rfl⟩; exact ht ht'
    · intro q' _ hne
      refine Finset.sum_eq_zero fun t' _ => ?_
      rw [ite_eq_right (fun h => hne h.1)]
    · intro hnot; exact absurd hq hnot
  · have h0 : ghComp α q t x = 0 := by
      conv_lhs => rw [gh_sum_comp α x, map_sum]
      refine Finset.sum_eq_zero fun q' hq' => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun t' _ => ?_
      rw [ghComp_of_mem α (ghComp_mem α q' t' x), ite_eq_right]
      rintro ⟨rfl, _⟩; exact hq hq'
    rw [h0, map_zero]
    refine Finset.sum_eq_zero fun q' hq' => ?_
    refine Finset.sum_eq_zero fun t' _ => ?_
    rw [ite_eq_right]; rintro ⟨rfl, _⟩; exact hq hq'

/-! ### Fiber at `𝔪 = baseMaxIdeal r`, Reynolds Section, and Graded Nakayama -/

/-- `baseRingEv0 r` vanishes on `baseRingDeg hr k` for every `k ≥ 1`. -/
lemma baseRingEv0_eq_zero_of_mem_baseRingDeg {r : ℕ} (hr : 1 ≤ r) {k : ℕ} (hk : 1 ≤ k)
    {a : BaseRing r} (ha : a ∈ baseRingDeg hr k) :
    baseRingEv0 r a = 0 := by
  have hcomp : (MvPolynomial.aeval (fun _ : Fin (r - 1) => (0 : ℂ))).comp
      (baseRingToPolyBase hr) = baseRingEv0 r := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change MvPolynomial.aeval (fun _ : Fin (r - 1) => (0 : ℂ)) (baseRingToPolyBase hr (zVar i)) =
      baseRingEv0 r (zVar i)
    rw [baseRingEv0_zVar, baseRingToPolyBase_zVar]
    split_ifs <;> simp
  have hev : baseRingEv0 r a = (baseRingEquivPolyBase hr a).coeff 0 := by
    rw [← AlgHom.congr_fun hcomp a]
    change MvPolynomial.eval (0 : Fin (r - 1) → ℂ) (baseRingEquivPolyBase hr a) = _
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  rw [hev]
  by_contra hne
  have h0 := ha hne
  simp at h0
  omega

lemma baseRingEv0_eq_zero_iff_mem_baseMaxIdeal {r : ℕ} (hr : 1 ≤ r) (a : BaseRing r) :
    baseRingEv0 r a = 0 ↔ a ∈ baseMaxIdeal r := by
  exact SetLike.ext_iff.mp (ker_baseRingEv0 hr) a

/-- Evaluation of `BlockTautAlg lam B` at the origin `z_i = 0` (`BlockTautAlg →ₐ[ℂ] MonomialTautAlg`). -/
noncomputable def blockTautEv0 {r : ℕ} (lam : Fin r → IntPartition) (B : Finset (Fin r)) :
    BlockTautAlg lam B →ₐ[ℂ] MonomialTautAlg (blockSum lam B) :=
  let polyEv0 : PolyUV (BaseRing r) →ₐ[ℂ] PolyUV ℂ :=
    Polynomial.mapAlgHom (Polynomial.mapAlgHom (baseRingEv0 r))
  have hker : ∀ x ∈ collisionIdeal (BaseRing r) (gPoly lam B),
      (tautMk ℂ (monomialG (blockSum lam B))).comp polyEv0 x = 0 := by
    intro x hx
    rw [AlgHom.comp_apply, tautMk_eq_zero_iff]
    have hle : Ideal.map polyEv0.toRingHom (collisionIdeal (BaseRing r) (gPoly lam B)) ≤
        collisionIdeal ℂ (monomialG (blockSum lam B)) := by
      rw [collisionIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      change (Polynomial.monomial j (gPoly lam B j)).map
          (Polynomial.mapRingHom (baseRingEv0 r).toRingHom) ∈ _
      rw [Polynomial.map_monomial]
      have hgj : (Polynomial.mapRingHom (baseRingEv0 r).toRingHom) (gPoly lam B j) =
          monomialG (blockSum lam B) j := gPoly_map_baseRingEv0 lam B j
      rw [hgj]
      exact Ideal.subset_span ⟨j, rfl⟩
    exact hle (Ideal.mem_map_of_mem polyEv0.toRingHom hx)
  -- Lift as a `ℂ`-algebra hom via `Ideal.Quotient.liftₐ` composed with `tautAlgToQuot`!
  let liftC : (PolyUV (BaseRing r) ⧸ collisionIdeal (BaseRing r) (gPoly lam B)) →ₐ[ℂ]
      MonomialTautAlg (blockSum lam B) :=
    Ideal.Quotient.liftₐ (collisionIdeal (BaseRing r) (gPoly lam B))
      ((tautMk ℂ (monomialG (blockSum lam B))).comp polyEv0) hker
  let toQuotC : BlockTautAlg lam B →ₐ[ℂ]
      (PolyUV (BaseRing r) ⧸ collisionIdeal (BaseRing r) (gPoly lam B)) :=
    { toFun := TautAlg.toQuot
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  liftC.comp toQuotC

lemma blockTautEv0_smul {r : ℕ} (lam : Fin r → IntPartition) (B : Finset (Fin r))
    (a : BaseRing r) (x : BlockTautAlg lam B) :
    blockTautEv0 lam B (a • x) = baseRingEv0 r a • blockTautEv0 lam B x := by
  obtain ⟨f, rfl⟩ := tautMk_surjective (BaseRing r) (gPoly lam B) x
  have hsm : a • tautMk (BaseRing r) (gPoly lam B) f =
      tautMk (BaseRing r) (gPoly lam B) (Polynomial.C (Polynomial.C a) * f) := by
    rw [Algebra.smul_def]
    change tautMk (BaseRing r) (gPoly lam B) (Polynomial.C (Polynomial.C a)) *
        tautMk (BaseRing r) (gPoly lam B) f = _
    rw [← map_mul]
  rw [hsm]
  change tautMk ℂ (monomialG (blockSum lam B))
      ((Polynomial.C (Polynomial.C a) * f).map (Polynomial.mapRingHom (baseRingEv0 r).toRingHom)) = _
  rw [Polynomial.map_mul, Polynomial.map_C]
  change tautMk ℂ (monomialG (blockSum lam B))
      (Polynomial.C ((Polynomial.C a).map (baseRingEv0 r).toRingHom) * _) = _
  rw [Polynomial.map_C, map_mul, Algebra.smul_def]; rfl

lemma blockTautEv0_basis {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) (B : Finset (Fin r))
    (c : CellsOf (blockSum lam B)) :
    blockTautEv0 lam B (blockTautAlgBasis hr lam B c) =
      monomialTautAlgBasis (blockSum lam B) c := by
  rw [blockTautAlgBasis, monomialTautAlgBasis, tautAlgBasis_apply, tautAlgBasis_apply,
    tautMonom, tautMonom]
  change tautMk ℂ (monomialG (blockSum lam B))
      ((Polynomial.monomial c.1.1 (Polynomial.X ^ c.1.2 : Polynomial (BaseRing r))).map
        (Polynomial.mapRingHom (baseRingEv0 r).toRingHom)) = _
  rw [Polynomial.map_monomial]
  have hx : (Polynomial.mapRingHom (baseRingEv0 r).toRingHom)
      (Polynomial.X ^ c.1.2 : Polynomial (BaseRing r)) = Polynomial.X ^ c.1.2 := by simp
  rw [hx]

/-- Transport `TautAlg S g₁ ≃ₐ[S] TautAlg S g₂` along an equality `g₁ = g₂`. -/
noncomputable def tautAlgEquivOfEq {S : Type*} [CommRing S] {g₁ g₂ : ℕ → Polynomial S} (h : g₁ = g₂) :
    TautAlg S g₁ ≃ₐ[S] TautAlg S g₂ := by
  subst h; exact AlgEquiv.refl

lemma tautAlgEquivOfEq_monom {S : Type*} [CommRing S] {g₁ g₂ : ℕ → Polynomial S}
    (h : g₁ = g₂) (j a : ℕ) :
    tautAlgEquivOfEq h (tautMonom g₁ j a) = tautMonom g₂ j a := by
  subst h; rfl

/-- Tensor-power `(q, t)`-graded piece for any monomial-cell basis `b` of `MonomialTautAlg α`. -/
noncomputable def ghTensorPieceOf (α : IntPartition)
    (b : Module.Basis (CellsOf α) ℂ (MonomialTautAlg α)) (q t : ℕ) :
    Submodule ℂ (TensorPow ℂ (MonomialTautAlg α) (Fin α.size)) :=
  Submodule.span ℂ {v | ∃ f : Fin α.size → CellsOf α,
    (∑ l, (f l).1.2) = q ∧ (∑ l, (f l).1.1) = t ∧
    v = PiTensorProduct.tprod ℂ (fun l => b (f l))}

/-- Bigraded `(q, t)`-piece of `ProcesiQuot ℂ (MonomialTautAlg α) (Fin α.size) b e`. -/
noncomputable def ghPieceOf (α : IntPartition)
    (b : Module.Basis (CellsOf α) ℂ (MonomialTautAlg α)) (e : Fin α.size ≃ CellsOf α) (q t : ℕ) :
    Submodule ℂ (ProcesiQuot ℂ (MonomialTautAlg α) (Fin α.size) b e) :=
  (ghTensorPieceOf α b q t).map (procesiMk b e).toLinearMap

/-- Basis-independent formulation of Haiman's (2001) 2-field Procesi-bundle input for Comparator:
quantifies over any cell basis `b` taking the standard monomial values `tautMonom`, avoiding
exposing basis-construction internals in `Challenge.lean`. -/
structure HaimanProcesiBundleChallenge (H_tilde : IntPartition → SymmFunc QT) : Type 1 where
  perfect_pairing : ∀ {r : ℕ} (_hr : 1 ≤ r) (lam : Fin r → IntPartition) (B : Finset (Fin r))
    (b : Module.Basis (CellsOf (blockSum lam B)) (BaseRing r) (BlockTautAlg lam B))
    (_hb : ∀ c, b c = tautMonom (gPoly lam B) c.1.1 c.1.2)
    {L : Type} [Fintype L] [DecidableEq L] (e : L ≃ CellsOf (blockSum lam B)),
    HasPerfectPairing (BaseRing r)
      (ProcesiQuot (BaseRing r) (BlockTautAlg lam B) L b e)
      (procesiAlt b e)
  frob_garsiaHaiman : ∀ (α : IntPartition)
    (b : Module.Basis (CellsOf α) ℂ (MonomialTautAlg α))
    (_hb : ∀ c, b c = tautMonom (monomialG α) c.1.1 c.1.2)
    (e : Fin α.size ≃ CellsOf α)
    (M : BigradedRep.{0} α.size)
    (hfin : M.IsFiniteDim),
    (∀ q t, ∃ φ : M.space q t ≃ₗ[ℂ] ghPieceOf α b e q t,
      ∀ (σ : Equiv.Perm (Fin α.size)) (v : M.space q t)
        (u : TensorPow ℂ (MonomialTautAlg α) (Fin α.size)),
        (φ v).1 = procesiMk b e u →
        (φ (M.rep q t σ v)).1 =
          procesiMk b e (PiTensorProduct.reindex ℂ (fun _ : Fin α.size => MonomialTautAlg α) σ u)) →
    M.frobQT hfin = H_tilde α

lemma tensorPowRelabel_eq_reindex {S B L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] (σ : Equiv.Perm L) (u : TensorPow S B L) :
    tensorPowRelabel σ u = PiTensorProduct.reindex S (fun _ : L => B) σ u := by
  induction u using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [map_smul, map_smul, tensorPowRelabel_tprod, PiTensorProduct.reindex_tprod]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Convert `HaimanProcesiBundleChallenge` into `HaimanProcesiBundle`. -/
noncomputable def HaimanProcesiBundleChallenge.toBundle {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundleChallenge H_tilde) : HaimanProcesiBundle H_tilde where
  perfect_pairing := fun {r} hr lam B {L} _ _ e =>
    H.perfect_pairing hr lam B (blockTautAlgBasis hr lam B)
      (fun c => tautAlgBasis_apply (gPoly_monic lam B) (gPoly_natDegree hr lam B)
        (fun _ _ h => gPoly_dvd_of_le lam B h) c) e
  frob_garsiaHaiman α :=
    H.frob_garsiaHaiman α (monomialTautAlgBasis α)
      (fun c => tautAlgBasis_apply (monomialG_monic α) (monomialG_natDegree α)
        (fun _ _ h => monomialG_dvd_of_le α h) c)
      (cellsEquivFin α) (garsiaHaimanBigradedRep α) (garsiaHaimanBigradedRep_isFiniteDim α)
      (fun q t => ⟨LinearEquiv.refl ℂ _, fun σ v u hu => by
        change procesiRelabel (monomialTautAlgBasis α) (cellsEquivFin α) (cellsEquivFin α) σ v.1 = _
        rw [show v.1 = procesiMk (monomialTautAlgBasis α) (cellsEquivFin α) u from hu]
        change procesiMk (monomialTautAlgBasis α) (cellsEquivFin α) (tensorPowRelabel σ u) = _
        rw [tensorPowRelabel_eq_reindex]⟩)

end Dolega
