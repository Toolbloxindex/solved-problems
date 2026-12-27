module

public import Dolega.PartAlgFreeness
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic

@[expose] public section

/-!
# Canonical Inclusions and Stratum Collapse (Lemma 5 / `lem:inclusions`)

This module proves Lemma 5 (`lem:inclusions`) of `paper.tex` at ALL orders `r ≥ 1`:

1. For every refinement `π ≤ τ` in `Π_r`, there is a canonical **injective**, **bigraded**,
   **`S_n`-equivariant** `BaseRing r`-algebra homomorphism
   `partAlgIncl H hr lam (hle : π ≤ τ) : PartAlg hr lam τ →ₐ[BaseRing r] PartAlg hr lam π`
   satisfying strict functoriality `partAlgIncl le_rfl = id` and
   `partAlgIncl h₁₂ ∘ partAlgIncl h₂₃ = partAlgIncl (h₁₂.trans h₂₃)`.
2. For every prime ideal `p ⊂ BaseRing r` with associated prime partition `σ = primePartition p`,
   and every `τ : SetPart r`, the localized map
   `LocalizedModule.map p.primeCompl (partAlgIncl H hr lam (inf_le_left : τ ⊓ σ ≤ τ)).toLinearMap`
   is **bijective** (stratum collapse `A_{τ, p} = A_{τ ∧ σ, p}`), with `σ = ⊤ ↔ p = baseMaxIdeal r`
   (`primePartition_eq_top_iff` from `CollisionFamilies.lean`).

Both injectivity and stratum collapse drop out simultaneously from a single master base-change
splitting theorem `blockProcesiBaseChangeSplitting` over ANY `BaseRing r`-algebra `S` in which
inter-subblock coordinate differences `z_i - z_j` are units, instantiated at:
- `S = FractionRing (BaseRing r)` (generic point -> descent across `altRadical` + injectivity), and
- `S = Localization.AtPrime p` with `π = τ ⊓ primePartition p` (stratum collapse).
-/

open scoped BigOperators TensorProduct
open scoped Classical

namespace Dolega

/-! ## Section 1: Polymorphic Algebraic Equivalences for `PiTensorProduct` and Base Change -/

/-- Direct `CommRing` / `Algebra` instances for base-changed and nested `PiTensorProduct`s,
preventing tabled-resolution cycle cutoffs when `PiTensorProduct` wraps `BlockProcesi`. -/
noncomputable instance instCommRingBaseChangePiTensor {R S I : Type*}
    [CommRing R] [CommRing S] [Algebra R S]
    (M : I → Type*) [∀ i, CommRing (M i)] [∀ i, Algebra R (M i)] :
    CommRing (⨂[S] i : I, S ⊗[R] M i) :=
  PiTensorProduct.instCommRing

noncomputable instance instAlgebraBaseChangePiTensor {R S I : Type*}
    [CommRing R] [CommRing S] [Algebra R S]
    (M : I → Type*) [∀ i, CommRing (M i)] [∀ i, Algebra R (M i)] :
    Algebra S (⨂[S] i : I, S ⊗[R] M i) :=
  PiTensorProduct.instAlgebra

noncomputable instance instCommRingNestedPiTensor {S I : Type*} [CommRing S]
    (J : I → Type*) (M : ∀ i, J i → Type*)
    [∀ i j, CommRing (M i j)] [∀ i j, Algebra S (M i j)] :
    CommRing (⨂[S] i : I, ⨂[S] j : J i, M i j) :=
  PiTensorProduct.instCommRing

noncomputable instance instAlgebraNestedPiTensor {S I : Type*} [CommRing S]
    (J : I → Type*) (M : ∀ i, J i → Type*)
    [∀ i j, CommRing (M i j)] [∀ i j, Algebra S (M i j)] :
    Algebra S (⨂[S] i : I, ⨂[S] j : J i, M i j) :=
  PiTensorProduct.instAlgebra

/-- Polymorphic congruence of `PiTensorProduct` along a family of `S`-algebra equivalences. -/
noncomputable def piTensorProductCongrAlgEquiv {S I : Type*} [CommRing S]
    [Fintype I] [DecidableEq I]
    {A B : I → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra S (A i)]
    [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)]
    (e : ∀ i, A i ≃ₐ[S] B i) :
    (⨂[S] i, A i) ≃ₐ[S] (⨂[S] i, B i) :=
  AlgEquiv.ofAlgHom
    (piTensorProductMapAlgHom fun i => (e i).toAlgHom)
    (piTensorProductMapAlgHom fun i => (e i).symm.toAlgHom)
    (by
      apply AlgHom.toLinearMap_injective
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro y
      change piTensorProductMapAlgHom _ (piTensorProductMapAlgHom _ (PiTensorProduct.tprod S y)) = _
      rw [piTensorProductMapAlgHom_tprod, piTensorProductMapAlgHom_tprod]
      congr 1; funext i; exact (e i).apply_symm_apply (y i))
    (by
      apply AlgHom.toLinearMap_injective
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro x
      change piTensorProductMapAlgHom _ (piTensorProductMapAlgHom _ (PiTensorProduct.tprod S x)) = _
      rw [piTensorProductMapAlgHom_tprod, piTensorProductMapAlgHom_tprod]
      congr 1; funext i; exact (e i).symm_apply_apply (x i))

@[simp] lemma piTensorProductCongrAlgEquiv_tprod {S I : Type*} [CommRing S]
    [Fintype I] [DecidableEq I]
    {A B : I → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra S (A i)]
    [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)]
    (e : ∀ i, A i ≃ₐ[S] B i) (x : ∀ i, A i) :
    piTensorProductCongrAlgEquiv e (PiTensorProduct.tprod S x) =
      PiTensorProduct.tprod S (fun i => e i (x i)) :=
  piTensorProductMapAlgHom_tprod (fun i => (e i).toAlgHom) x

/-- Polymorphic canonical `S`-algebra isomorphism distributing `⨂[S] i, (∀ c : C i, M i c)` over
finite products into `∀ c : (∀ i, C i), ⨂[S] i, M i (c i)`. -/
noncomputable def piTensorPiAlgEquiv {S I : Type*} [CommRing S] [Fintype I] [DecidableEq I]
    (C : I → Type*) [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (M : ∀ i, C i → Type*) [∀ i c, CommRing (M i c)] [∀ i c, Algebra S (M i c)] :
    (⨂[S] i : I, ∀ c : C i, M i c) ≃ₐ[S] (∀ c : (∀ i : I, C i), ⨂[S] i : I, M i (c i)) := by
  let fwd : (⨂[S] i : I, ∀ c : C i, M i c) →ₐ[S] (∀ c : (∀ i : I, C i), ⨂[S] i : I, M i (c i)) :=
    AlgHom.pi fun c => piTensorProductMapAlgHom (fun i => Pi.evalAlgHom S (M i) (c i))
  let singleMap : ∀ (i : I) (c : C i), M i c →ₗ[S] (∀ c' : C i, M i c') := fun i c =>
    { toFun := Pi.single c
      map_add' := Pi.single_add c
      map_smul' := fun s x => Pi.single_smul c s x }
  let bwdLin : (∀ c : (∀ i : I, C i), ⨂[S] i : I, M i (c i)) →ₗ[S] (⨂[S] i : I, ∀ c : C i, M i c) :=
    { toFun := fun f => ∑ c : (∀ i : I, C i), PiTensorProduct.map (fun i => singleMap i (c i)) (f c)
      map_add' := fun f₁ f₂ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => map_add _ (f₁ c) (f₂ c)
      map_smul' := fun s f => by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun c _ => map_smul _ s (f c) }
  have hleft : ∀ x : ⨂[S] i : I, ∀ c : C i, M i c, bwdLin (fwd x) = x := by
    intro x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod s g =>
      rw [map_smul, map_smul]
      congr 1
      change ∑ c : (∀ i : I, C i), PiTensorProduct.map (fun i => singleMap i (c i))
          (piTensorProductMapAlgHom (fun i => Pi.evalAlgHom S (M i) (c i)) (PiTensorProduct.tprod S g)) =
        PiTensorProduct.tprod S g
      have hterm : ∀ c : (∀ i : I, C i),
          PiTensorProduct.map (fun i => singleMap i (c i))
            (piTensorProductMapAlgHom (fun i => Pi.evalAlgHom S (M i) (c i)) (PiTensorProduct.tprod S g)) =
          PiTensorProduct.tprod S (fun i => Pi.single (c i) (g i (c i))) := fun c => by
        rw [piTensorProductMapAlgHom_tprod, PiTensorProduct.map_tprod]
        rfl
      simp_rw [hterm]
      have hg_exp : g = fun i => ∑ c_i : C i, Pi.single c_i (g i c_i) :=
        funext fun i => (Finset.univ_sum_single (g i)).symm
      conv_rhs => rw [hg_exp, MultilinearMap.map_sum_finset]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext c; simp
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hright : ∀ f : (∀ c : (∀ i : I, C i), ⨂[S] i : I, M i (c i)), fwd (bwdLin f) = f := by
    intro f; funext c₀
    change piTensorProductMapAlgHom (fun i => Pi.evalAlgHom S (M i) (c₀ i))
        (∑ c : (∀ i : I, C i), PiTensorProduct.map (fun i => singleMap i (c i)) (f c)) = f c₀
    rw [map_sum, Finset.sum_eq_single c₀]
    · induction (f c₀) using PiTensorProduct.induction_on with
      | smul_tprod s v =>
        rw [map_smul, map_smul, PiTensorProduct.map_tprod, piTensorProductMapAlgHom_tprod]
        congr 1; congr 1; funext i
        exact Pi.single_eq_same (c₀ i) (v i)
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    · intro c _ hne
      have hex : ∃ i₀ : I, c i₀ ≠ c₀ i₀ := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      induction (f c) using PiTensorProduct.induction_on with
      | smul_tprod s v =>
        rw [map_smul, map_smul, PiTensorProduct.map_tprod, piTensorProductMapAlgHom_tprod]
        have h0 : Pi.evalAlgHom S (M i₀) (c₀ i₀) (singleMap i₀ (c i₀) (v i₀)) = 0 :=
          Pi.single_eq_of_ne (Ne.symm hi₀) (v i₀)
        rw [MultilinearMap.map_coord_zero (PiTensorProduct.tprod S) i₀ h0, smul_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    · intro hnot; exact absurd (Finset.mem_univ c₀) hnot
  exact AlgEquiv.ofBijective fwd ⟨Function.LeftInverse.injective hleft,
    Function.RightInverse.surjective hright⟩

@[simp] lemma piTensorPiAlgEquiv_tprod {S I : Type*} [CommRing S] [Fintype I] [DecidableEq I]
    (C : I → Type*) [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (M : ∀ i, C i → Type*) [∀ i c, CommRing (M i c)] [∀ i c, Algebra S (M i c)]
    (g : ∀ i : I, ∀ c : C i, M i c) (c : ∀ i : I, C i) :
    piTensorPiAlgEquiv C M (PiTensorProduct.tprod S g) c =
      PiTensorProduct.tprod S (fun i => g i (c i)) := by
  change piTensorProductMapAlgHom (fun i => Pi.evalAlgHom S (M i) (c i))
    (PiTensorProduct.tprod S g) = _
  rw [piTensorProductMapAlgHom_tprod]
  rfl

/-- Polymorphic `S`-algebra isomorphism flattening nested finite tensor products
`⨂[S] i : I, ⨂[S] j : J i, M ⟨i, j⟩ ≃ₐ[S] ⨂[S] p : (Σ i, J i), M p`. -/
noncomputable def piTensorSigmaAlgEquiv {S I : Type*} [CommRing S] [Fintype I] [DecidableEq I]
    (J : I → Type*) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (M : (Σ i : I, J i) → Type*) [∀ p, CommRing (M p)] [∀ p, Algebra S (M p)] :
    (⨂[S] i : I, ⨂[S] j : J i, M ⟨i, j⟩) ≃ₐ[S] (⨂[S] p : (Σ i : I, J i), M p) := by
  let Ptot := ⨂[S] p : (Σ i : I, J i), M p
  let Pnest := ⨂[S] i : I, ⨂[S] j : J i, M ⟨i, j⟩
  let inclI : ∀ i : I, (⨂[S] j : J i, M ⟨i, j⟩) →ₐ[S] Ptot := fun i =>
    PiTensorProduct.liftAlgHom
      ((MultilinearMap.mkPiAlgebra S (J i) Ptot).compLinearMap
        (fun j => (PiTensorProduct.singleAlgHom (⟨i, j⟩ : Σ i, J i)).toLinearMap))
      (by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          Pi.one_apply, AlgHom.coe_toLinearMap]
        exact Finset.prod_eq_one fun j _ => (PiTensorProduct.singleAlgHom _).map_one)
      (fun x y => by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          Pi.mul_apply, AlgHom.coe_toLinearMap]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => (PiTensorProduct.singleAlgHom _).map_mul (x j) (y j))
  let fwd : Pnest →ₐ[S] Ptot :=
    PiTensorProduct.liftAlgHom
      ((MultilinearMap.mkPiAlgebra S I Ptot).compLinearMap (fun i => (inclI i).toLinearMap))
      (by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          Pi.one_apply, AlgHom.coe_toLinearMap]
        exact Finset.prod_eq_one fun i _ => (inclI i).map_one)
      (fun x y => by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          Pi.mul_apply, AlgHom.coe_toLinearMap]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => (inclI i).map_mul (x i) (y i))
  let slotBwd : ∀ p : (Σ i : I, J i), M p →ₐ[S] Pnest := fun ⟨i, j⟩ =>
    (PiTensorProduct.singleAlgHom (R := S) (A := fun i' : I => ⨂[S] j' : J i', M ⟨i', j'⟩) i).comp
      (PiTensorProduct.singleAlgHom (R := S) (A := fun j' : J i => M ⟨i, j'⟩) j)
  let bwd : Ptot →ₐ[S] Pnest :=
    PiTensorProduct.liftAlgHom
      ((MultilinearMap.mkPiAlgebra S (Σ i : I, J i) Pnest).compLinearMap
        (fun p => (slotBwd p).toLinearMap))
      (by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          Pi.one_apply, AlgHom.coe_toLinearMap]
        exact Finset.prod_eq_one fun p _ => (slotBwd p).map_one)
      (fun x y => by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          Pi.mul_apply, AlgHom.coe_toLinearMap]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p _ => (slotBwd p).map_mul (x p) (y p))
  have hfwd_tprod : ∀ x : ∀ p : (Σ i : I, J i), M p,
      fwd (PiTensorProduct.tprod S (fun i => PiTensorProduct.tprod S (fun j => x ⟨i, j⟩))) =
        PiTensorProduct.tprod S x := fun x => by
    change (PiTensorProduct.lift _)
        (PiTensorProduct.tprod S (fun i => PiTensorProduct.tprod S (fun j => x ⟨i, j⟩))) = _
    rw [PiTensorProduct.lift.tprod]
    simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply]
    have hincl : ∀ i : I, inclI i (PiTensorProduct.tprod S (fun j : J i => x ⟨i, j⟩)) =
        ∏ j : J i, PiTensorProduct.singleAlgHom (R := S) (A := M) ⟨i, j⟩ (x ⟨i, j⟩) := fun i => by
      change (PiTensorProduct.lift _) (PiTensorProduct.tprod S (fun j : J i => x ⟨i, j⟩)) = _
      rw [PiTensorProduct.lift.tprod]
      rfl
    simp_rw [hincl]
    rw [← Fintype.prod_sigma (f := fun p : (Σ i : I, J i) =>
      PiTensorProduct.singleAlgHom (R := S) (A := M) p (x p))]
    dsimp only [Ptot]
    simp only [PiTensorProduct.singleAlgHom_apply]
    rw [← PiTensorProduct.tprod_prod]
    congr 1; funext p
    rw [Finset.prod_apply, Finset.prod_eq_single p]
    · simp
    · intro q _ hne; simp [MonoidHom.mulSingle_apply, hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ p) hnot
  have hbwd_tprod : ∀ x : ∀ p : (Σ i : I, J i), M p,
      bwd (PiTensorProduct.tprod S x) =
        PiTensorProduct.tprod S (fun i => PiTensorProduct.tprod S (fun j => x ⟨i, j⟩)) := fun x => by
    change (PiTensorProduct.lift _) (PiTensorProduct.tprod S x) = _
    rw [PiTensorProduct.lift.tprod]
    simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply]
    rw [Fintype.prod_sigma]
    have hinner : ∀ i : I,
        ∏ j : J i, slotBwd ⟨i, j⟩ (x ⟨i, j⟩) =
        PiTensorProduct.singleAlgHom (R := S) (A := fun i' : I => ⨂[S] j' : J i', M ⟨i', j'⟩) i
          (PiTensorProduct.tprod S (fun j : J i => x ⟨i, j⟩)) := fun i => by
      dsimp only [slotBwd, AlgHom.comp_apply, Pnest]
      rw [← map_prod (PiTensorProduct.singleAlgHom (R := S)
        (A := fun i' : I => ⨂[S] j' : J i', M ⟨i', j'⟩) i)]
      congr 1
      simp only [PiTensorProduct.singleAlgHom_apply]
      rw [← PiTensorProduct.tprod_prod]
      congr 1; funext j
      rw [Finset.prod_apply, Finset.prod_eq_single j]
      · simp
      · intro k _ hne; simp [MonoidHom.mulSingle_apply, hne.symm]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    simp_rw [hinner]
    dsimp only [Pnest]
    simp only [PiTensorProduct.singleAlgHom_apply]
    rw [← PiTensorProduct.tprod_prod]
    congr 1; funext i
    rw [Finset.prod_apply, Finset.prod_eq_single i]
    · simp
    · intro k _ hne; simp [MonoidHom.mulSingle_apply, hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.toLinearMap_injective
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro x
    change fwd (bwd (PiTensorProduct.tprod S x)) = PiTensorProduct.tprod S x
    rw [hbwd_tprod, hfwd_tprod]
  · apply AlgHom.toLinearMap_injective
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro y
    -- Prove `bwd (fwd (tprod S y)) = tprod S y` by `Finset.induction_on` over unexpanded slots `i : I`!
    have hind : ∀ (U : Finset I) (y : ∀ i : I, ⨂[S] j : J i, M ⟨i, j⟩),
        (∀ i ∉ U, ∃ z : ∀ j : J i, M ⟨i, j⟩, y i = PiTensorProduct.tprod S z) →
        bwd (fwd (PiTensorProduct.tprod S y)) = PiTensorProduct.tprod S y := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        intro y hy
        choose z hz using fun i => hy i (Finset.notMem_empty i)
        have hy_eq : y = fun i => PiTensorProduct.tprod S (fun j => z i j) := funext hz
        rw [hy_eq, hfwd_tprod (fun p => z p.1 p.2), hbwd_tprod]
      | insert i₀ s hi₀ ih =>
        intro y hy
        rw [← Function.update_eq_self i₀ y]
        induction (y i₀) using PiTensorProduct.induction_on with
        | smul_tprod c z =>
          rw [MultilinearMap.map_update_smul, RingHom.id_apply, map_smul, map_smul]
          congr 1
          refine ih (Function.update y i₀ (PiTensorProduct.tprod S z)) fun i hi => ?_
          by_cases h : i = i₀
          · subst h; rw [Function.update_self]; exact ⟨z, rfl⟩
          · rw [Function.update_of_ne h]
            exact hy i (fun hm => (Finset.mem_insert.mp hm).elim h hi)
        | add a b ha hb =>
          rw [MultilinearMap.map_update_add, map_add, map_add, ha, hb]
    exact hind Finset.univ y (fun i h => absurd (Finset.mem_univ i) h)

@[simp] lemma piTensorSigmaAlgEquiv_tprod {S I : Type*} [CommRing S] [Fintype I] [DecidableEq I]
    (J : I → Type*) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (M : (Σ i : I, J i) → Type*) [∀ p, CommRing (M p)] [∀ p, Algebra S (M p)]
    (x : ∀ p : (Σ i : I, J i), M p) :
    piTensorSigmaAlgEquiv (S := S) J M
        (PiTensorProduct.tprod S (fun i => PiTensorProduct.tprod S (fun j => x ⟨i, j⟩))) =
      PiTensorProduct.tprod S x := by
  unfold piTensorSigmaAlgEquiv
  simp only [AlgEquiv.ofAlgHom_apply]
  change (PiTensorProduct.lift _)
      (PiTensorProduct.tprod S (fun i => PiTensorProduct.tprod S (fun j => x ⟨i, j⟩))) = _
  rw [PiTensorProduct.lift.tprod]
  simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    AlgHom.toLinearMap_apply]
  rw [Finset.prod_congr rfl fun i _ => by
    change (PiTensorProduct.lift _) (PiTensorProduct.tprod S (fun j : J i => x ⟨i, j⟩)) =
      ∏ j : J i, PiTensorProduct.singleAlgHom (R := S) (A := M) ⟨i, j⟩ (x ⟨i, j⟩)
    rw [PiTensorProduct.lift.tprod]
    rfl]
  rw [← Fintype.prod_sigma (f := fun p : (Σ i : I, J i) =>
    PiTensorProduct.singleAlgHom (R := S) (A := M) p (x p))]
  simp only [PiTensorProduct.singleAlgHom_apply]
  rw [← PiTensorProduct.tprod_prod]
  congr 1; funext p
  rw [Finset.prod_apply, Finset.prod_eq_single p]
  · simp
  · intro q _ hne; simp [MonoidHom.mulSingle_apply, hne.symm]
  · intro hnot; exact absurd (Finset.mem_univ p) hnot

/-- Polymorphic reindexing `S`-algebra isomorphism along `e : I₁ ≃ I₂`. -/
noncomputable def piTensorReindexAlgEquiv {S I₁ I₂ : Type*} [CommRing S]
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    (M : I₂ → Type*) [∀ i, CommRing (M i)] [∀ i, Algebra S (M i)]
    (e : I₁ ≃ I₂) :
    (⨂[S] i₁ : I₁, M (e i₁)) ≃ₐ[S] (⨂[S] i₂ : I₂, M i₂) := by
  let P₁ := ⨂[S] i₁ : I₁, M (e i₁)
  let P₂ := ⨂[S] i₂ : I₂, M i₂
  let fwd : P₁ →ₐ[S] P₂ :=
    PiTensorProduct.liftAlgHom
      ((MultilinearMap.mkPiAlgebra S I₁ P₂).compLinearMap
        (fun i₁ => (PiTensorProduct.singleAlgHom (e i₁)).toLinearMap))
      (by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          Pi.one_apply, AlgHom.coe_toLinearMap]
        exact Finset.prod_eq_one fun i₁ _ => (PiTensorProduct.singleAlgHom (e i₁)).map_one)
      (fun x y => by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          Pi.mul_apply, AlgHom.coe_toLinearMap]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i₁ _ => (PiTensorProduct.singleAlgHom (e i₁)).map_mul (x i₁) (y i₁))
  let castAlg : ∀ {a b : I₂}, a = b → (M a →ₐ[S] M b) := by
    rintro a _ rfl; exact AlgHom.id S (M a)
  let toP₁ : ∀ i₂ : I₂, M i₂ →ₐ[S] P₁ := fun i₂ =>
    (PiTensorProduct.singleAlgHom (R := S) (A := fun i₁ : I₁ => M (e i₁)) (e.symm i₂)).comp
      (castAlg (e.apply_symm_apply i₂).symm)
  let bwd : P₂ →ₐ[S] P₁ :=
    PiTensorProduct.liftAlgHom
      ((MultilinearMap.mkPiAlgebra S I₂ P₁).compLinearMap (fun i₂ => (toP₁ i₂).toLinearMap))
      (by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          Pi.one_apply, AlgHom.coe_toLinearMap]
        exact Finset.prod_eq_one fun i₂ _ => (toP₁ i₂).map_one)
      (fun x y => by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          Pi.mul_apply, AlgHom.coe_toLinearMap]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i₂ _ => (toP₁ i₂).map_mul (x i₂) (y i₂))
  have hfwd : ∀ x : ∀ i₂ : I₂, M i₂,
      fwd (PiTensorProduct.tprod S (fun i₁ => x (e i₁))) = PiTensorProduct.tprod S x := fun x => by
    change (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra S I₁ (⨂[S] i₂ : I₂, M i₂)).compLinearMap
        (fun i₁ => (PiTensorProduct.singleAlgHom (e i₁)).toLinearMap)))
      (PiTensorProduct.tprod S (fun i₁ => x (e i₁))) = _
    rw [PiTensorProduct.lift.tprod]
    simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply]
    refine (Fintype.prod_equiv e _ (fun i₂ => PiTensorProduct.singleAlgHom i₂ (x i₂))
      (fun _ => rfl)).trans ?_
    simp only [PiTensorProduct.singleAlgHom_apply, ← PiTensorProduct.tprod_prod]
    congr 1; funext i₂
    rw [Finset.prod_apply, Finset.prod_eq_single i₂]
    · simp
    · intro k _ hne; simp [MonoidHom.mulSingle_apply, hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ i₂) hnot
  have hbwd : ∀ x : ∀ i₂ : I₂, M i₂,
      bwd (PiTensorProduct.tprod S x) = PiTensorProduct.tprod S (fun i₁ => x (e i₁)) := fun x => by
    change (PiTensorProduct.lift _) (PiTensorProduct.tprod S x) = _
    rw [PiTensorProduct.lift.tprod]
    simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply]
    have hcast : ∀ i₂ : I₂, toP₁ i₂ (x i₂) =
        PiTensorProduct.singleAlgHom (R := S) (A := fun i₁ : I₁ => M (e i₁)) (e.symm i₂)
          (x (e (e.symm i₂))) := fun i₂ => by
      dsimp only [toP₁, AlgHom.comp_apply]
      congr 1
      have hgen : ∀ (a b : I₂) (h : a = b), castAlg h (x a) = x b := by
        rintro a _ rfl; rfl
      exact hgen i₂ (e (e.symm i₂)) (e.apply_symm_apply i₂).symm
    refine (Fintype.prod_equiv e.symm _ (fun i₁ => PiTensorProduct.singleAlgHom i₁ (x (e i₁)))
      (fun i₂ => hcast i₂)).trans ?_
    simp only [PiTensorProduct.singleAlgHom_apply, ← PiTensorProduct.tprod_prod]
    congr 1; funext i₁
    rw [Finset.prod_apply, Finset.prod_eq_single i₁]
    · simp
    · intro k _ hne; simp [MonoidHom.mulSingle_apply, hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ i₁) hnot
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.toLinearMap_injective
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro x
    change fwd (bwd (PiTensorProduct.tprod S x)) = PiTensorProduct.tprod S x
    rw [hbwd, hfwd]
  · apply AlgHom.toLinearMap_injective
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro y
    let x : ∀ i₂ : I₂, M i₂ := fun i₂ => castAlg (e.apply_symm_apply i₂) (y (e.symm i₂))
    have hy : y = fun i₁ => x (e i₁) := funext fun i₁ => by
      dsimp only [x]
      have hgen : ∀ (a b : I₁) (hab : a = b) (he : e a = e b), castAlg he (y a) = y b := by
        rintro a _ rfl _; rfl
      exact (hgen (e.symm (e i₁)) i₁ (e.symm_apply_apply i₁) (e.apply_symm_apply (e i₁))).symm
    change bwd (fwd (PiTensorProduct.tprod S y)) = PiTensorProduct.tprod S y
    rw [hy, hfwd, hbwd]

@[simp] lemma piTensorReindexAlgEquiv_tprod {S I₁ I₂ : Type*} [CommRing S]
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    (M : I₂ → Type*) [∀ i, CommRing (M i)] [∀ i, Algebra S (M i)]
    (e : I₁ ≃ I₂) (x : ∀ i₂ : I₂, M i₂) :
    piTensorReindexAlgEquiv M e (PiTensorProduct.tprod S (fun i₁ => x (e i₁))) =
      PiTensorProduct.tprod S x := by
  unfold piTensorReindexAlgEquiv
  change (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra S I₁ (⨂[S] i₂ : I₂, M i₂)).compLinearMap
        (fun i₁ => (PiTensorProduct.singleAlgHom (e i₁)).toLinearMap)))
      (PiTensorProduct.tprod S (fun i₁ => x (e i₁))) = _
  rw [PiTensorProduct.lift.tprod]
  simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    AlgHom.toLinearMap_apply]
  refine (Fintype.prod_equiv e _ (fun i₂ => PiTensorProduct.singleAlgHom i₂ (x i₂))
    (fun _ => rfl)).trans ?_
  simp only [PiTensorProduct.singleAlgHom_apply, ← PiTensorProduct.tprod_prod]
  congr 1; funext i₂
  rw [Finset.prod_apply, Finset.prod_eq_single i₂]
  · simp
  · intro k _ hne; simp [MonoidHom.mulSingle_apply, hne.symm]
  · intro hnot; exact absurd (Finset.mem_univ i₂) hnot

/-- Polymorphic base-change isomorphism for a finite product of `R`-algebras:
`S ⊗[R] (∀ i : I, M i) ≃ₐ[S] (∀ i : I, S ⊗[R] M i)`. -/
noncomputable def baseChangePiAlgEquiv (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    {I : Type*} [Fintype I] [DecidableEq I]
    (M : I → Type*) [∀ i, CommRing (M i)] [∀ i, Algebra R (M i)] :
    (S ⊗[R] (∀ i : I, M i)) ≃ₐ[S] (∀ i : I, S ⊗[R] M i) := by
  let fwd : (S ⊗[R] (∀ i : I, M i)) →ₐ[S] (∀ i : I, S ⊗[R] M i) :=
    AlgHom.pi fun i =>
      Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
        (Algebra.TensorProduct.includeRight.comp (Pi.evalAlgHom R M i))
        (fun _ _ => Commute.all _ _)
  let singleMap : ∀ i : I, M i →ₗ[R] (∀ j : I, M j) := fun i =>
    { toFun := Pi.single i
      map_add' := Pi.single_add i
      map_smul' := fun r x => Pi.single_smul i r x }
  let bwd : (∀ i : I, S ⊗[R] M i) →ₗ[S] (S ⊗[R] (∀ i : I, M i)) :=
    { toFun := fun f => ∑ i : I, (singleMap i).baseChange S (f i)
      map_add' := fun f₁ f₂ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => map_add _ (f₁ i) (f₂ i)
      map_smul' := fun s f => by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul _ s (f i) }
  have hfwd_tmul : ∀ (s : S) (g : ∀ i : I, M i) (i : I), fwd (s ⊗ₜ[R] g) i = s ⊗ₜ[R] g i :=
    fun s g i => by
      simp only [fwd, AlgHom.pi_apply, Algebra.TensorProduct.lift_tmul,
        Algebra.TensorProduct.includeLeft_apply, AlgHom.comp_apply,
        Algebra.TensorProduct.includeRight_apply, Pi.evalAlgHom_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hleft : ∀ z : S ⊗[R] (∀ i : I, M i), bwd (fwd z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul s g =>
      dsimp only [bwd, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [hfwd_tmul, LinearMap.baseChange_tmul]
      change ∑ i : I, s ⊗ₜ[R] Pi.single i (g i) = s ⊗ₜ[R] g
      rw [← TensorProduct.tmul_sum, Finset.univ_sum_single]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hright : ∀ f : (∀ i : I, S ⊗[R] M i), fwd (bwd f) = f := by
    intro f; funext i₀
    dsimp only [fwd, bwd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i₀]
    · induction (f i₀) using TensorProduct.inductionOn with
      | tmul s m =>
        rw [LinearMap.baseChange_tmul, AlgHom.pi_apply, Algebra.TensorProduct.lift_tmul]
        change (s ⊗ₜ[R] (1 : M i₀)) * ((1 : S) ⊗ₜ[R] Pi.single i₀ m i₀) = s ⊗ₜ[R] m
        rw [Pi.single_eq_same, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy]
    · intro i _ hne
      induction (f i) using TensorProduct.inductionOn with
      | tmul s m =>
        rw [LinearMap.baseChange_tmul, AlgHom.pi_apply, Algebra.TensorProduct.lift_tmul]
        change (s ⊗ₜ[R] (1 : M i₀)) * ((1 : S) ⊗ₜ[R] Pi.single i m i₀) = 0
        rw [Pi.single_eq_of_ne (Ne.symm hne), TensorProduct.tmul_zero, mul_zero]
      | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy, add_zero]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  exact AlgEquiv.ofBijective fwd ⟨Function.LeftInverse.injective hleft,
    Function.RightInverse.surjective hright⟩

@[simp] lemma baseChangePiAlgEquiv_tmul (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    {I : Type*} [Fintype I] [DecidableEq I]
    (M : I → Type*) [∀ i, CommRing (M i)] [∀ i, Algebra R (M i)]
    (s : S) (g : ∀ i : I, M i) (i : I) :
    baseChangePiAlgEquiv R S M (s ⊗ₜ[R] g) i = s ⊗ₜ[R] g i := by
  change (AlgHom.pi fun j =>
      Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
        (Algebra.TensorProduct.includeRight.comp (Pi.evalAlgHom R M j))
        (fun _ _ => Commute.all _ _)) (s ⊗ₜ[R] g) i = s ⊗ₜ[R] g i
  rw [AlgHom.pi_apply, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.includeLeft_apply,
    AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply, Pi.evalAlgHom_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Polymorphic base-change isomorphism for a finite tensor product of `R`-algebras:
`S ⊗[R] (⨂[R] i : I, M i) ≃ₐ[S] (⨂[S] i : I, S ⊗[R] M i)`. -/
noncomputable def baseChangePiTensorAlgEquiv (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    {I : Type*} [Fintype I] [DecidableEq I]
    (M : I → Type*) [∀ i, CommRing (M i)] [∀ i, Algebra R (M i)] :
    (S ⊗[R] (⨂[R] i : I, M i)) ≃ₐ[S] (⨂[S] i : I, S ⊗[R] M i) := by
  let Pten := ⨂[S] i : I, S ⊗[R] M i
  let Pdom := S ⊗[R] (⨂[R] i : I, M i)
  let rightMap : (⨂[R] i : I, M i) →ₐ[R] Pten :=
    PiTensorProduct.liftAlgHom
      ((MultilinearMap.mkPiAlgebra R I Pten).compLinearMap
        (fun i => ((PiTensorProduct.singleAlgHom (R := S) i).restrictScalars R).comp
          (Algebra.TensorProduct.includeRight : M i →ₐ[R] S ⊗[R] M i) |>.toLinearMap))
      (by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          Pi.one_apply, AlgHom.coe_toLinearMap]
        exact Finset.prod_eq_one fun i _ => map_one _)
      (fun x y => by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          Pi.mul_apply, AlgHom.coe_toLinearMap]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => map_mul _ (x i) (y i))
  let fwd : Pdom →ₐ[S] Pten :=
    Algebra.TensorProduct.lift (Algebra.ofId S Pten) rightMap (fun _ _ => Commute.all _ _)
  let slotBwd : ∀ i : I, (S ⊗[R] M i) →ₐ[S] Pdom := fun i =>
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
      (Algebra.TensorProduct.includeRight.comp (PiTensorProduct.singleAlgHom (R := R) i))
      (fun _ _ => Commute.all _ _)
  let bwd : Pten →ₐ[S] Pdom :=
    PiTensorProduct.liftAlgHom
      ((MultilinearMap.mkPiAlgebra S I Pdom).compLinearMap (fun i => (slotBwd i).toLinearMap))
      (by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          Pi.one_apply, AlgHom.coe_toLinearMap]
        exact Finset.prod_eq_one fun i _ => (slotBwd i).map_one)
      (fun x y => by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
          Pi.mul_apply, AlgHom.coe_toLinearMap]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => (slotBwd i).map_mul (x i) (y i))
  have hfwd_tmul : ∀ (s : S) (x : ∀ i : I, M i),
      fwd (s ⊗ₜ[R] PiTensorProduct.tprod R x) =
        s • PiTensorProduct.tprod S (fun i => (1 : S) ⊗ₜ[R] x i) := fun s x => by
    change (algebraMap S Pten s) * rightMap (PiTensorProduct.tprod R x) = _
    rw [Algebra.smul_def]
    congr 1
    change (PiTensorProduct.lift _) (PiTensorProduct.tprod R x) = _
    rw [PiTensorProduct.lift.tprod]
    simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
      Algebra.TensorProduct.includeRight_apply, PiTensorProduct.singleAlgHom_apply]
    dsimp only [Pten]
    rw [← PiTensorProduct.tprod_prod]
    congr 1; funext i
    rw [Finset.prod_apply, Finset.prod_eq_single i]
    · simp
    · intro k _ hne; simp [MonoidHom.mulSingle_apply, hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hbwd_tprod : ∀ (s : I → S) (x : ∀ i : I, M i),
      bwd (PiTensorProduct.tprod S (fun i => s i ⊗ₜ[R] x i)) =
        (∏ i : I, s i) ⊗ₜ[R] PiTensorProduct.tprod R x := fun s x => by
    change (PiTensorProduct.lift _) (PiTensorProduct.tprod S (fun i => s i ⊗ₜ[R] x i)) = _
    rw [PiTensorProduct.lift.tprod]
    simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply]
    have hslot : ∀ i : I,
        slotBwd i (s i ⊗ₜ[R] x i) =
        s i ⊗ₜ[R] PiTensorProduct.singleAlgHom (R := R) i (x i) := fun i => by
      change (s i ⊗ₜ[R] 1) * ((1 : S) ⊗ₜ[R] PiTensorProduct.singleAlgHom (R := R) i (x i)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    simp_rw [hslot]
    have hprod_tmul : ∀ (U : Finset I) (a : I → S) (y : I → ⨂[R] i : I, M i),
        ∏ i ∈ U, (a i ⊗ₜ[R] y i : Pdom) = (∏ i ∈ U, a i) ⊗ₜ[R] (∏ i ∈ U, y i) := by
      intro U a y
      induction U using Finset.induction_on with
      | empty => rfl
      | insert i u hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, ih,
          Algebra.TensorProduct.tmul_mul_tmul]
    rw [hprod_tmul]
    congr 1
    simp only [PiTensorProduct.singleAlgHom_apply, ← PiTensorProduct.tprod_prod]
    congr 1; funext i
    rw [Finset.prod_apply, Finset.prod_eq_single i]
    · simp
    · intro k _ hne; simp [MonoidHom.mulSingle_apply, hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.toLinearMap_injective
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro y
    have hind : ∀ (U : Finset I) (y : ∀ i : I, S ⊗[R] M i),
        (∀ i ∉ U, ∃ (s : S) (m : M i), y i = s ⊗ₜ[R] m) →
        fwd (bwd (PiTensorProduct.tprod S y)) = PiTensorProduct.tprod S y := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        intro y hy
        choose s m hm using fun i => hy i (Finset.notMem_empty i)
        have hy_eq : y = fun i => s i ⊗ₜ[R] m i := funext hm
        rw [hy_eq, hbwd_tprod, hfwd_tmul]
        have hfac : (fun i => s i ⊗ₜ[R] m i) = fun i => s i • ((1 : S) ⊗ₜ[R] m i) :=
          funext fun i => by change s i ⊗ₜ[R] m i = (s i * 1) ⊗ₜ[R] m i; rw [mul_one]
        rw [hfac, MultilinearMap.map_smul_univ]; simp only [RingHom.id_apply]
      | insert i₀ u hi₀ ih =>
        intro y hy
        rw [← Function.update_eq_self i₀ y]
        induction (y i₀) using TensorProduct.inductionOn with
        | tmul c m =>
          refine ih (Function.update y i₀ (c ⊗ₜ[R] m)) fun i hi => ?_
          by_cases h : i = i₀
          · subst h; rw [Function.update_self]; exact ⟨c, m, rfl⟩
          · rw [Function.update_of_ne h]
            exact hy i (fun hm => (Finset.mem_insert.mp hm).elim h hi)
        | add a b ha hb => rw [MultilinearMap.map_update_add, map_add, map_add, ha, hb]
    exact hind Finset.univ y (fun i h => absurd (Finset.mem_univ i) h)
  · apply Algebra.TensorProduct.ext (by ext)
    apply AlgHom.toLinearMap_injective
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro x
    change bwd (fwd ((1 : S) ⊗ₜ[R] PiTensorProduct.tprod R x)) =
      (1 : S) ⊗ₜ[R] PiTensorProduct.tprod R x
    rw [hfwd_tmul, one_smul, hbwd_tprod, Finset.prod_const_one]

@[simp] lemma baseChangePiTensorAlgEquiv_tmul_tprod (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] {I : Type*} [Fintype I] [DecidableEq I]
    (M : I → Type*) [∀ i, CommRing (M i)] [∀ i, Algebra R (M i)]
    (s : S) (x : ∀ i : I, M i) :
    baseChangePiTensorAlgEquiv R S M (s ⊗ₜ[R] PiTensorProduct.tprod R x) =
      s • PiTensorProduct.tprod S (fun i => (1 : S) ⊗ₜ[R] x i) := by
  unfold baseChangePiTensorAlgEquiv
  simp only [AlgEquiv.ofAlgHom_apply]
  change (algebraMap S (⨂[S] i : I, S ⊗[R] M i) s) *
      (PiTensorProduct.lift _ (PiTensorProduct.tprod R x)) = _
  rw [Algebra.smul_def, PiTensorProduct.lift.tprod]
  congr 1
  simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
    Algebra.TensorProduct.includeRight_apply, PiTensorProduct.singleAlgHom_apply,
    ← PiTensorProduct.tprod_prod]
  congr 1; funext i
  rw [Finset.prod_apply, Finset.prod_eq_single i]
  · simp
  · intro k _ hne; simp [MonoidHom.mulSingle_apply, hne.symm]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

noncomputable def localizedModuleToTensorLin {R : Type*} [CommRing R] (S : Submonoid R)
    (M : Type*) [AddCommMonoid M] [Module R M] :
    LocalizedModule S M →ₗ[Localization S] (Localization S ⊗[R] M) :=
  let toFun : LocalizedModule S M → Localization S ⊗[R] M := fun x =>
    LocalizedModule.liftOn x (fun p => Localization.mk (1 : R) p.2 ⊗ₜ[R] p.1) (by
      rintro ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ ⟨u, hu⟩
      dsimp only
      have h1 : Localization.mk (1 : R) s₁ ⊗ₜ[R] m₁ =
          Localization.mk (u.1 * s₂.1) (u * s₁ * s₂) ⊗ₜ[R] m₁ := by
        congr 1
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [Submonoid.coe_mul, OneMemClass.coe_one, one_mul]
        ring
      have h2 : Localization.mk (1 : R) s₂ ⊗ₜ[R] m₂ =
          Localization.mk (u.1 * s₁.1) (u * s₁ * s₂) ⊗ₜ[R] m₂ := by
        congr 1
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [Submonoid.coe_mul, OneMemClass.coe_one, one_mul]
        ring
      rw [h1, h2]
      have hfac1 : Localization.mk (u.1 * s₂.1) (u * s₁ * s₂) =
          (u.1 * s₂.1) • Localization.mk (1 : R) (u * s₁ * s₂) := by
        rw [Localization.smul_mk, smul_eq_mul, mul_one]
      have hfac2 : Localization.mk (u.1 * s₁.1) (u * s₁ * s₂) =
          (u.1 * s₁.1) • Localization.mk (1 : R) (u * s₁ * s₂) := by
        rw [Localization.smul_mk, smul_eq_mul, mul_one]
      rw [hfac1, hfac2, TensorProduct.smul_tmul, TensorProduct.smul_tmul, mul_smul, mul_smul]
      exact congrArg (Localization.mk (1 : R) (u * s₁ * s₂) ⊗ₜ[R] ·) hu)
  { toFun := toFun
    map_add' := fun x y => by
      refine LocalizedModule.induction_on₂ (fun m₁ m₂ s₁ s₂ => ?_) x y
      dsimp only [toFun]
      rw [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk,
        LocalizedModule.liftOn_mk]
      dsimp only
      rw [TensorProduct.tmul_add]
      simp only [Submonoid.smul_def]
      rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
        Localization.smul_mk, Localization.smul_mk, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      congr 1
      · congr 1
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp⟩
      · congr 1
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp [mul_comm]⟩
    map_smul' := fun c x => by
      refine Localization.induction_on c fun ⟨a, s₁⟩ => ?_
      refine LocalizedModule.induction_on (fun m s₂ => ?_) x
      dsimp only [toFun, RingHom.id_apply]
      rw [LocalizedModule.mk_smul_mk, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk]
      dsimp only
      rw [← TensorProduct.smul_tmul, Localization.smul_mk, smul_eq_mul, mul_one]
      change Localization.mk a (s₁ * s₂) ⊗ₜ[R] m =
        (Localization.mk a s₁ * Localization.mk 1 s₂) ⊗ₜ[R] m
      rw [Localization.mk_mul, mul_one] }

/-- Canonical `Localization S`-linear equivalence between `LocalizedModule S M` and
`Localization S ⊗[R] M`, commuting with `LocalizedModule.map S f` and `f.baseChange (Localization S)`. -/
noncomputable def localizedModuleEquivTensor {R : Type*} [CommRing R] (S : Submonoid R)
    (M : Type*) [AddCommMonoid M] [Module R M] :
    LocalizedModule S M ≃ₗ[Localization S] (Localization S ⊗[R] M) :=
  let toLin := localizedModuleToTensorLin S M
  let invR : (Localization S ⊗[R] M) →ₗ[R] LocalizedModule S M :=
    TensorProduct.lift
      { toFun := fun c =>
          { toFun := fun m => c • LocalizedModule.mk m 1
            map_add' := fun m₁ m₂ => by
              rw [← smul_add]
              congr 1
              simpa only [Submonoid.smul_def, OneMemClass.coe_one, one_smul, mul_one] using
                (@LocalizedModule.mk_add_mk _ _ S M _ _ m₁ m₂ (1 : S) (1 : S)).symm
            map_smul' := fun r m => by
              change c • LocalizedModule.mk (r • m) 1 = r • (c • LocalizedModule.mk m 1)
              rw [smul_comm]
              congr 1
              conv_rhs =>
                rw [← algebraMap_smul (Localization S) r, ← Localization.mk_one_eq_algebraMap,
                  LocalizedModule.mk_smul_mk, mul_one] }
        map_add' := fun c₁ c₂ => LinearMap.ext fun m => add_smul c₁ c₂ _
        map_smul' := fun r c => LinearMap.ext fun m => by
          simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
            smul_assoc] }
  have hleft : ∀ x : LocalizedModule S M, invR (toLin x) = x := by
    refine LocalizedModule.induction_on fun m s => ?_
    change Localization.mk 1 s • LocalizedModule.mk m 1 = LocalizedModule.mk m s
    rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
  have hright : ∀ z : Localization S ⊗[R] M, toLin (invR z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c m =>
      refine Localization.induction_on c fun ⟨a, s⟩ => ?_
      change toLin (Localization.mk a s • LocalizedModule.mk m 1) = Localization.mk a s ⊗ₜ[R] m
      rw [LocalizedModule.mk_smul_mk, mul_one]
      change Localization.mk 1 s ⊗ₜ[R] (a • m) = Localization.mk a s ⊗ₜ[R] m
      rw [← TensorProduct.smul_tmul, Localization.smul_mk, smul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  LinearEquiv.ofBijective toLin
    ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩

@[simp] lemma localizedModuleEquivTensor_mk {R : Type*} [CommRing R] (S : Submonoid R)
    (M : Type*) [AddCommMonoid M] [Module R M] (m : M) (s : S) :
    localizedModuleEquivTensor S M (LocalizedModule.mk m s) =
      Localization.mk (1 : R) s ⊗ₜ[R] m := by
  have h1 : localizedModuleEquivTensor S M (LocalizedModule.mk m s) =
      localizedModuleToTensorLin S M (LocalizedModule.mk m s) := rfl
  rw [h1]
  unfold localizedModuleToTensorLin
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  exact LocalizedModule.liftOn_mk _ m s

lemma bijective_localizedModule_map_of_baseChange {R : Type*} [CommRing R] (S : Submonoid R)
    {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (hb : Function.Bijective (f.baseChange (Localization S))) :
    Function.Bijective (LocalizedModule.map S f) := by
  have hcomm : ∀ x : LocalizedModule S M,
      localizedModuleEquivTensor S N (LocalizedModule.map S f x) =
        f.baseChange (Localization S) (localizedModuleEquivTensor S M x) := by
    refine LocalizedModule.induction_on fun m s => ?_
    rw [LocalizedModule.map_mk, localizedModuleEquivTensor_mk, localizedModuleEquivTensor_mk,
      LinearMap.baseChange_tmul]
  have h1 : Function.Bijective ((localizedModuleEquivTensor S N) ∘ LocalizedModule.map S f) := by
    rw [show (localizedModuleEquivTensor S N) ∘ LocalizedModule.map S f =
      f.baseChange (Localization S) ∘ (localizedModuleEquivTensor S M) from funext hcomm]
    exact hb.comp (localizedModuleEquivTensor S M).bijective
  exact (Function.Bijective.of_comp_iff' (localizedModuleEquivTensor S N).bijective
    (LocalizedModule.map S f)).mp h1

/-! ## Section 2: Block Refinement Combinatorics, Label Coarsening, and `blockTautProj` -/

/-- Subblocks `E ∈ π.parts` contained in a block `B ⊆ Fin r`. -/
abbrev SubBlocks {r : ℕ} (π : SetPart r) (B : Finset (Fin r)) := {E : π.parts // E.1 ⊆ B}

/-- Unique parent block in `τ` containing a given block `E` of `π ≤ τ`. -/
noncomputable def parentBlock {r : ℕ} {π τ : SetPart r} (hle : π ≤ τ) (E : π.parts) : τ.parts :=
  let h := hle E.2
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

lemma subset_parentBlock {r : ℕ} {π τ : SetPart r} (hle : π ≤ τ) (E : π.parts) :
    E.1 ⊆ (parentBlock hle E).1 :=
  (Classical.choose_spec (hle E.2)).2

lemma parentBlock_eq_of_subset {r : ℕ} {π τ : SetPart r} (hle : π ≤ τ) {E : π.parts}
    {B : τ.parts} (hEB : E.1 ⊆ B.1) : parentBlock hle E = B := by
  obtain ⟨i, hi⟩ := π.nonempty_of_mem_parts E.2
  exact Subtype.ext (τ.eq_of_mem_parts (parentBlock hle E).2 B.2
    (subset_parentBlock hle E hi) (hEB hi))

/-- Bijection `(Σ B : τ.parts, SubBlocks π B.1) ≃ π.parts` for `π ≤ τ`. -/
noncomputable def subBlocksSigmaEquiv {r : ℕ} {π τ : SetPart r} (hle : π ≤ τ) :
    (Σ B : τ.parts, SubBlocks π B.1) ≃ π.parts where
  toFun p := p.2.1
  invFun E := ⟨parentBlock hle E, ⟨E, subset_parentBlock hle E⟩⟩
  left_inv p := by
    rcases p with ⟨B, ⟨E, hEB⟩⟩
    have hB : parentBlock hle E = B := parentBlock_eq_of_subset hle hEB
    exact Sigma.ext hB (by subst hB; rfl)
  right_inv _ := rfl

lemma biUnion_subBlocks {r : ℕ} {π τ : SetPart r} (hle : π ≤ τ) (B : τ.parts) :
    (Finset.univ : Finset (SubBlocks π B.1)).biUnion (fun E => E.1.1) = B.1 := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨E, hi⟩; exact E.2 hi
  · intro hiB
    obtain ⟨E, hE, hiE⟩ := π.exists_mem (Finset.mem_univ i)
    have hEB : E ⊆ B.1 := by
      have hp : parentBlock hle ⟨E, hE⟩ = B := by
        exact Subtype.ext (τ.eq_of_mem_parts (parentBlock hle ⟨E, hE⟩).2 B.2
          (subset_parentBlock hle ⟨E, hE⟩ hiE) hiB)
      rw [← hp]; exact subset_parentBlock hle ⟨E, hE⟩
    exact ⟨⟨⟨E, hE⟩, hEB⟩, hiE⟩

lemma pairwiseDisjoint_subBlocks {r : ℕ} (π : SetPart r) (B : Finset (Fin r)) :
    Set.PairwiseDisjoint ((Finset.univ : Finset (SubBlocks π B)) : Set (SubBlocks π B)) (fun E => E.1.1) := by
  intro E₁ _ E₂ _ hne
  have hne' : E₁.1.1 ≠ E₂.1.1 := fun h => hne (Subtype.ext (Subtype.ext h))
  exact π.supIndep.pairwiseDisjoint E₁.1.2 E₂.1.2 hne'

lemma gPoly_subBlocks {r : ℕ} {π τ : SetPart r} (hle : π ≤ τ)
    (lam : Fin r → IntPartition) (B : τ.parts) (j : ℕ) :
    gPoly lam B.1 j = ∏ E : SubBlocks π B.1, gPoly lam E.1.1 j := by
  unfold gPoly
  conv_lhs => rw [← biUnion_subBlocks hle B]
  exact Finset.prod_biUnion (pairwiseDisjoint_subBlocks π B.1)

lemma blockSum_subBlocks {r : ℕ} {π τ : SetPart r} (hle : π ≤ τ)
    (lam : Fin r → IntPartition) (B : τ.parts) :
    blockSum lam B.1 = ∑ E : SubBlocks π B.1, blockSum lam E.1.1 := by
  unfold blockSum
  conv_lhs => rw [← biUnion_subBlocks hle B]
  exact Finset.sum_biUnion (pairwiseDisjoint_subBlocks π B.1)

lemma sum_blockSize_subBlocks {r : ℕ} {π τ : SetPart r} (hle : π ≤ τ)
    (lam : Fin r → IntPartition) (B : τ.parts) :
    ∑ E : SubBlocks π B.1, blockSize lam E.1.1 = blockSize lam B.1 := by
  simp only [blockSize]
  rw [blockSum_subBlocks hle lam B]
  exact (map_sum IntPartition.sizeHom (fun E : SubBlocks π B.1 => blockSum lam E.1.1) Finset.univ).symm

lemma gPoly_dvd_of_subset {r : ℕ} (lam : Fin r → IntPartition) {E B : Finset (Fin r)}
    (hEB : E ⊆ B) (j : ℕ) :
    gPoly lam E j ∣ gPoly lam B j := by
  simp only [gPoly]
  exact Finset.prod_dvd_prod_of_subset E B _ hEB

/-- Canonical projection `BlockTautAlg lam B →ₐ[BaseRing r] BlockTautAlg lam E` for `E ⊆ B`. -/
noncomputable def blockTautProj {r : ℕ} (lam : Fin r → IntPartition) {E B : Finset (Fin r)}
    (hEB : E ⊆ B) : BlockTautAlg lam B →ₐ[BaseRing r] BlockTautAlg lam E :=
  tautLiftₐ (gPoly lam B) (tautMk (BaseRing r) (gPoly lam E)) (by
    intro f hf
    rw [tautMk_eq_zero_iff, mem_collisionIdeal_iff (fun _ _ h => gPoly_dvd_of_le lam E h)]
    rw [mem_collisionIdeal_iff (fun _ _ h => gPoly_dvd_of_le lam B h)] at hf
    intro j
    exact (gPoly_dvd_of_subset lam hEB j).trans (hf j))

@[simp] lemma blockTautProj_mk {r : ℕ} (lam : Fin r → IntPartition) {E B : Finset (Fin r)}
    (hEB : E ⊆ B) (f : PolyUV (BaseRing r)) :
    blockTautProj lam hEB (tautMk (BaseRing r) (gPoly lam B) f) =
      tautMk (BaseRing r) (gPoly lam E) f :=
  rfl

lemma blockTautProj_id {r : ℕ} (lam : Fin r → IntPartition) (B : Finset (Fin r))
    (x : BlockTautAlg lam B) :
    blockTautProj lam (Finset.Subset.refl B) x = x := by
  obtain ⟨f, rfl⟩ := tautMk_surjective (BaseRing r) (gPoly lam B) x
  simp [blockTautProj_mk]

lemma blockTautProj_comp {r : ℕ} (lam : Fin r → IntPartition) {E₁ E₂ B : Finset (Fin r)}
    (h₁₂ : E₁ ⊆ E₂) (h₂B : E₂ ⊆ B) (x : BlockTautAlg lam B) :
    blockTautProj lam h₁₂ (blockTautProj lam h₂B x) = blockTautProj lam (h₁₂.trans h₂B) x := by
  obtain ⟨f, rfl⟩ := tautMk_surjective (BaseRing r) (gPoly lam B) x
  simp [blockTautProj_mk]

/-- `blockTautProj` preserves bigrading degrees (in `(q, t)` with `deg_q(z_i) = 1`). -/
lemma blockTautProj_basis_repr_mem {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    {E B : Finset (Fin r)} (hEB : E ⊆ B)
    (c : CellsOf (blockSum lam B)) (c' : CellsOf (blockSum lam E)) :
    (blockTautAlgBasis hr lam E).repr (blockTautProj lam hEB (blockTautAlgBasis hr lam B c)) c' ∈
      if c'.1.1 = c.1.1 ∧ c'.1.2 ≤ c.1.2 then baseRingDeg hr (c.1.2 - c'.1.2) else ⊥ := by
  rw [blockTautAlgBasis, blockTautAlgBasis, tautAlgBasis_apply, tautMonom, blockTautProj_mk,
    tautAlgBasis_repr_mk, Polynomial.coeff_monomial_apply]
  by_cases ht : c.1.1 = c'.1.1
  · rw [ite_eq_left ht, ← ht]
    have hhom_g : IsPolyDegHomog hr (gPoly lam E c.1.1).natDegree (gPoly lam E c.1.1) := by
      rw [gPoly_natDegree hr lam E c.1.1]
      exact isPolyDegHomog_gPoly hr lam E c.1.1
    have hhom_mod := isPolyDegHomog_modByMonic (gPoly_monic lam E c.1.1) hhom_g
      (Polynomial.X ^ c.1.2 : Polynomial (BaseRing r)).natDegree c.1.2 _
      (le_refl _) (isPolyDegHomog_X_pow hr c.1.2)
    have hc' := hhom_mod c'.1.2
    by_cases hle : c'.1.2 ≤ c.1.2
    · rw [ite_eq_left ⟨rfl, hle⟩]; rw [ite_eq_left hle] at hc'; exact hc'
    · rw [ite_eq_right (fun h => hle h.2)]; rw [ite_eq_right hle] at hc'; exact hc'
  · rw [ite_eq_right ht, Polynomial.zero_modByMonic, Polynomial.coeff_zero]
    exact Submodule.zero_mem _

/-- Coarsen a label allocation `L : LabelAlloc π` along `π ≤ τ` to `LabelAlloc τ`. -/
def coarsenLabelAlloc {r : ℕ} {π τ : SetPart r} (hle : π ≤ τ)
    (lam : Fin r → IntPartition) {n : ℕ} (L : LabelAlloc π (blockSize lam) n) :
    LabelAlloc τ (blockSize lam) n :=
  ⟨fun B => (Finset.univ : Finset (SubBlocks π B.1)).biUnion (fun E => L.1 E.1), by
    refine ⟨?_, ?_, ?_⟩
    · intro B
      rw [Finset.card_biUnion]
      · rw [← sum_blockSize_subBlocks hle lam B]
        exact Finset.sum_congr rfl fun E _ => L.2.1 E.1
      · intro E₁ _ E₂ _ hne
        have hEne : E₁.1 ≠ E₂.1 := fun h => hne (Subtype.ext h)
        exact L.2.2.1 E₁.1 E₂.1 hEne
    · intro B₁ B₂ hne
      rw [Finset.disjoint_biUnion_left]
      intro E₁ _
      rw [Finset.disjoint_biUnion_right]
      intro E₂ _
      have hEne : E₁.1 ≠ E₂.1 := by
        intro hEq
        have h1 : parentBlock hle E₁.1 = B₁ := parentBlock_eq_of_subset hle E₁.2
        have h2 : parentBlock hle E₂.1 = B₂ := parentBlock_eq_of_subset hle E₂.2
        exact hne (h1.symm.trans ((congrArg (parentBlock hle) hEq).trans h2))
      exact L.2.2.1 E₁.1 E₂.1 hEne
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      have hx : x ∈ (Finset.univ : Finset π.parts).biUnion L.1 := by
        rw [L.2.2.2]; exact Finset.mem_univ x
      rcases Finset.mem_biUnion.mp hx with ⟨E, _, hxE⟩
      exact ⟨parentBlock hle E, ⟨E, subset_parentBlock hle E⟩, hxE⟩⟩

/-- Balanced allocation on `(coarsenLabelAlloc hle L).1 B` recording which subblock `E ⊆ B`
owns each label. -/
noncomputable def subAllocOf {r : ℕ} {π τ : SetPart r} (hle : π ≤ τ)
    (lam : Fin r → IntPartition) {n : ℕ} (L : LabelAlloc π (blockSize lam) n) (B : τ.parts) :
    BalancedAlloc ((coarsenLabelAlloc hle lam L).1 B)
      (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)) :=
  let toE : ((coarsenLabelAlloc hle lam L).1 B) → SubBlocks π B.1 := fun l =>
    Classical.choose (Finset.mem_biUnion.mp l.2)
  have hmem : ∀ l : (coarsenLabelAlloc hle lam L).1 B, l.1 ∈ L.1 (toE l).1 :=
    fun l => (Classical.choose_spec (Finset.mem_biUnion.mp l.2)).2
  have huniq : ∀ (l : (coarsenLabelAlloc hle lam L).1 B) (E : SubBlocks π B.1),
      l.1 ∈ L.1 E.1 → toE l = E := fun l E hlE => by
    by_contra hne
    have hEne : (toE l).1 ≠ E.1 := fun h => hne (Subtype.ext h)
    exact Finset.disjoint_left.mp (L.2.2.1 (toE l).1 E.1 hEne) (hmem l) hlE
  ⟨toE, fun E => by
    let eFib : {l : (coarsenLabelAlloc hle lam L).1 B // toE l = E} ≃ L.1 E.1 :=
      { toFun := fun ⟨l, hl⟩ => ⟨l.1, by rw [← hl]; exact hmem l⟩
        invFun := fun ⟨x, hx⟩ =>
          let l : (coarsenLabelAlloc hle lam L).1 B :=
            ⟨x, Finset.mem_biUnion.mpr ⟨E, Finset.mem_univ E, hx⟩⟩
          ⟨l, huniq l E hx⟩
        left_inv := fun ⟨⟨x, hx⟩, hl⟩ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun ⟨x, hx⟩ => Subtype.ext rfl }
    rw [Fintype.card_congr eFib, Fintype.card_coe, L.2.1 E.1, card_cellsOf]⟩

/-- Canonical bijection `{l : (coarsenLabelAlloc hle lam L).1 B // (subAllocOf hle lam L B).1 l = E} ≃ L.1 E.1`. -/
noncomputable def subAllocFiberEquiv {r : ℕ} {π τ : SetPart r} (hle : π ≤ τ)
    (lam : Fin r → IntPartition) {n : ℕ} (L : LabelAlloc π (blockSize lam) n)
    (B : τ.parts) (E : SubBlocks π B.1) :
    {l : (coarsenLabelAlloc hle lam L).1 B // (subAllocOf hle lam L B).1 l = E} ≃ L.1 E.1 where
  toFun p := ⟨p.1.1, by
    have hm : p.1.1 ∈ L.1 ((subAllocOf hle lam L B).1 p.1).1 :=
      (Classical.choose_spec (Finset.mem_biUnion.mp p.1.2)).2
    rw [p.2] at hm; exact hm⟩
  invFun y :=
    let l : (coarsenLabelAlloc hle lam L).1 B :=
      ⟨y.1, Finset.mem_biUnion.mpr ⟨E, Finset.mem_univ E, y.2⟩⟩
    ⟨l, by
      by_contra hne
      have hEne : ((subAllocOf hle lam L B).1 l).1 ≠ E.1 := fun h => hne (Subtype.ext h)
      exact Finset.disjoint_left.mp (L.2.2.1 _ E.1 hEne)
        (Classical.choose_spec (Finset.mem_biUnion.mp l.2)).2 y.2⟩
  left_inv p := Subtype.ext (Subtype.ext rfl)
  right_inv y := Subtype.ext rfl

/-- Given `Lτ : LabelAlloc τ` and per-block balanced allocations `c B`, assemble `LabelAlloc π`. -/
noncomputable def refineLabelAlloc {r : ℕ} {π τ : SetPart r} (hle : π ≤ τ)
    (lam : Fin r → IntPartition) {n : ℕ} (Lτ : LabelAlloc τ (blockSize lam) n)
    (c : ∀ B : τ.parts, BalancedAlloc (Lτ.1 B) (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1))) :
    LabelAlloc π (blockSize lam) n :=
  ⟨fun E =>
    ((Lτ.1 (parentBlock hle E)).attach.filter
      (fun l => (c (parentBlock hle E)).1 l = ⟨E, subset_parentBlock hle E⟩)).map
      ⟨Subtype.val, Subtype.val_injective⟩, by
    refine ⟨?_, ?_, ?_⟩
    · intro E
      rw [Finset.card_map]
      let B := parentBlock hle E
      let Esub : SubBlocks π B.1 := ⟨E, subset_parentBlock hle E⟩
      have hcard : ((Lτ.1 B).attach.filter (fun l => (c B).1 l = Esub)).card =
          Fintype.card {l : Lτ.1 B // (c B).1 l = Esub} := by
        rw [Fintype.card_subtype]
        congr 1
      rw [hcard, (c B).2 Esub, card_cellsOf]
    · intro E₁ E₂ hne
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨⟨x₁, hx1B⟩, hf₁, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨⟨x₂, hx2B⟩, hf₂, hxEq⟩
      dsimp only [Function.Embedding.coeFn_mk] at hxEq
      have hB : parentBlock hle E₁ = parentBlock hle E₂ := by
        by_contra hBne
        exact Finset.disjoint_left.mp (Lτ.2.2.1 _ _ hBne)
          hx1B (hxEq ▸ hx2B)
      have hsub1 := (Finset.mem_filter.mp hf₁).2
      have hsub2 := (Finset.mem_filter.mp hf₂).2
      have htr : ∀ (B₁ B₂ : τ.parts) (hBB : B₁ = B₂) (h1 : x₁ ∈ Lτ.1 B₁) (h2 : x₁ ∈ Lτ.1 B₂),
          ((c B₁).1 ⟨x₁, h1⟩).1 = ((c B₂).1 ⟨x₁, h2⟩).1 := by
        rintro B₁ _ rfl _ _; rfl
      have heqE := htr (parentBlock hle E₁) (parentBlock hle E₂) hB hx1B (hxEq ▸ hx2B)
      have hc1 : ((c (parentBlock hle E₁)).1 ⟨x₁, hx1B⟩).1 = E₁ := congrArg Subtype.val hsub1
      have hc2 : ((c (parentBlock hle E₂)).1 ⟨x₁, hxEq ▸ hx2B⟩).1 = E₂ := by
        have hEqSub : (⟨x₁, hxEq ▸ hx2B⟩ : Lτ.1 (parentBlock hle E₂)) = ⟨x₂, hx2B⟩ :=
          Subtype.ext hxEq.symm
        rw [hEqSub]; exact congrArg Subtype.val hsub2
      exact hne (hc1.symm.trans (heqE.trans hc2))
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      have hx : x ∈ (Finset.univ : Finset τ.parts).biUnion Lτ.1 := by
        rw [Lτ.2.2.2]; exact Finset.mem_univ x
      rcases Finset.mem_biUnion.mp hx with ⟨B, _, hxB⟩
      let Esub := (c B).1 ⟨x, hxB⟩
      have hPB : parentBlock hle Esub.1 = B := parentBlock_eq_of_subset hle Esub.2
      have hxPB : x ∈ Lτ.1 (parentBlock hle Esub.1) := by rw [hPB]; exact hxB
      refine ⟨Esub.1, Finset.mem_map.mpr ⟨⟨x, hxPB⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩⟩
      have htr : ∀ (B₁ B₂ : τ.parts) (hBB : B₁ = B₂) (h1 : x ∈ Lτ.1 B₁) (h2 : x ∈ Lτ.1 B₂),
          ((c B₁).1 ⟨x, h1⟩).1 = ((c B₂).1 ⟨x, h2⟩).1 := by
        rintro B₁ _ rfl _ _; rfl
      exact Subtype.ext (htr _ B hPB hxPB hxB)⟩

/-- Explicit bijection `LabelAlloc π ≃ Σ Lτ : LabelAlloc τ, ∀ B : τ.parts, BalancedAlloc (Lτ.1 B) ...`. -/
noncomputable def labelAllocRefineEquiv {r : ℕ} {π τ : SetPart r} (hle : π ≤ τ)
    (lam : Fin r → IntPartition) (n : ℕ) :
    LabelAlloc π (blockSize lam) n ≃
      Σ Lτ : LabelAlloc τ (blockSize lam) n,
        ∀ B : τ.parts, BalancedAlloc (Lτ.1 B)
          (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)) where
  toFun L := ⟨coarsenLabelAlloc hle lam L, subAllocOf hle lam L⟩
  invFun p := refineLabelAlloc hle lam p.1 p.2
  left_inv L := by
    apply Subtype.ext; funext E; ext x
    simp only [refineLabelAlloc, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨y, hyB⟩, hsub, rfl⟩
      have hmem : y ∈ L.1 ((subAllocOf hle lam L (parentBlock hle E)).1 ⟨y, hyB⟩).1 :=
        (Classical.choose_spec (Finset.mem_biUnion.mp hyB)).2
      have hE : ((subAllocOf hle lam L (parentBlock hle E)).1 ⟨y, hyB⟩).1 = E :=
        congrArg Subtype.val hsub
      rw [hE] at hmem; exact hmem
    · intro hxE
      have hxB : x ∈ (coarsenLabelAlloc hle lam L).1 (parentBlock hle E) :=
        Finset.mem_biUnion.mpr ⟨⟨E, subset_parentBlock hle E⟩, Finset.mem_univ _, hxE⟩
      refine ⟨⟨x, hxB⟩, ?_, rfl⟩
      by_contra hne
      have hEne : ((subAllocOf hle lam L (parentBlock hle E)).1 ⟨x, hxB⟩).1 ≠ E :=
        fun h => hne (Subtype.ext h)
      exact Finset.disjoint_left.mp (L.2.2.1 _ E hEne)
        (Classical.choose_spec (Finset.mem_biUnion.mp hxB)).2 hxE
  right_inv p := by
    rcases p with ⟨Lτ, c⟩
    have hL : coarsenLabelAlloc hle lam (refineLabelAlloc hle lam Lτ c) = Lτ := by
      apply Subtype.ext; funext B; ext x
      simp only [coarsenLabelAlloc, refineLabelAlloc, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_map, Finset.mem_filter, Finset.mem_attach, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨E, ⟨y, hy⟩, _, rfl⟩
        have hPB : parentBlock hle E.1 = B := parentBlock_eq_of_subset hle E.2
        rw [hPB] at hy; exact hy
      · intro hxB
        let Esub := (c B).1 ⟨x, hxB⟩
        have hPB : parentBlock hle Esub.1 = B := parentBlock_eq_of_subset hle Esub.2
        have hxPB : x ∈ Lτ.1 (parentBlock hle Esub.1) := by rw [hPB]; exact hxB
        refine ⟨Esub, ⟨x, hxPB⟩, ?_, rfl⟩
        have htr : ∀ (B₁ B₂ : τ.parts) (hBB : B₁ = B₂) (h1 : x ∈ Lτ.1 B₁) (h2 : x ∈ Lτ.1 B₂),
            ((c B₁).1 ⟨x, h1⟩).1 = ((c B₂).1 ⟨x, h2⟩).1 := by
          rintro B₁ _ rfl _ _; rfl
        exact Subtype.ext (htr _ B hPB hxPB hxB)
    refine Sigma.ext hL ?_
    have hheq : ∀ (L₁ L₂ : LabelAlloc τ (blockSize lam) n) (hEq : L₁ = L₂)
        (c₁ : ∀ B, BalancedAlloc (L₁.1 B) (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
        (c₂ : ∀ B, BalancedAlloc (L₂.1 B) (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
        (hval : ∀ (B : τ.parts) (x : Fin n) (h1 : x ∈ L₁.1 B) (h2 : x ∈ L₂.1 B),
          (c₁ B).1 ⟨x, h1⟩ = (c₂ B).1 ⟨x, h2⟩),
        HEq c₁ c₂ := by
      rintro L₁ _ rfl c₁ c₂ hval
      exact heq_of_eq (funext fun B => Subtype.ext (funext fun ⟨x, hx⟩ => hval B x hx hx))
    refine hheq _ _ hL _ _ fun B x h1 h2 => ?_
    have hmem := (Classical.choose_spec (Finset.mem_biUnion.mp h1)).2
    rcases Finset.mem_map.mp hmem with ⟨⟨y, hy⟩, hf, hyx⟩
    dsimp only [Function.Embedding.coeFn_mk] at hyx
    have hEsub := (Finset.mem_filter.mp hf).2
    have hPB : parentBlock hle ((subAllocOf hle lam (refineLabelAlloc hle lam Lτ c) B).1 ⟨x, h1⟩).1 = B :=
      parentBlock_eq_of_subset hle ((subAllocOf hle lam (refineLabelAlloc hle lam Lτ c) B).1 ⟨x, h1⟩).2
    apply Subtype.ext
    have h1' : ((c (parentBlock hle ((subAllocOf hle lam (refineLabelAlloc hle lam Lτ c) B).1 ⟨x, h1⟩).1)).1 ⟨y, hy⟩).1 =
        ((subAllocOf hle lam (refineLabelAlloc hle lam Lτ c) B).1 ⟨x, h1⟩).1 :=
      congrArg Subtype.val hEsub
    rw [← h1']
    have htr : ∀ (B₁ B₂ : τ.parts) (hBB : B₁ = B₂) (z₁ z₂ : Fin n) (hz : z₁ = z₂)
        (h₁ : z₁ ∈ Lτ.1 B₁) (h₂ : z₂ ∈ Lτ.1 B₂),
        ((c B₁).1 ⟨z₁, h₁⟩).1 = ((c B₂).1 ⟨z₂, h₂⟩).1 := by
      rintro B₁ _ rfl z₁ _ rfl _ _; rfl
    exact htr _ B hPB y x hyx hy h2

/-! ## Section 3: Master Base-Change Splitting Theorem (`blockProcesiBaseChangeSplitting`) -/

/-- Reindexing the basis `b` and equivalence `e` along `e' : ι ≃ ι'` leaves `altMap` and
`altRadical` strictly unchanged, yielding a canonical `S`-algebra isomorphism of `ProcesiQuot`s. -/
noncomputable def procesiQuotEquivOfBasisReindex {S B ι ι' L : Type*} [CommRing S]
    [CommRing B] [Algebra S B] [Fintype L] [DecidableEq L]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (b : Module.Basis ι S B) (e : L ≃ ι) (e' : ι ≃ ι') :
    ProcesiQuot S B L b e ≃ₐ[S] ProcesiQuot S B L (b.reindex e') (e.trans e') := by
  have halt : ∀ x : TensorPow S B L, altMap (b.reindex e') (e.trans e') x = altMap b e x := by
    intro x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod s f =>
      rw [map_smul, map_smul]; congr 1
      rw [altMap_tprod, altMap_tprod]
      congr 1; ext i j
      simp [Module.Basis.repr_reindex]
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hrad : altRadical (b.reindex e') (e.trans e') = altRadical b e := by
    ext x
    simp only [mem_altRadical_iff, halt]
  let fwd : ProcesiQuot S B L b e →ₐ[S] ProcesiQuot S B L (b.reindex e') (e.trans e') :=
    Ideal.Quotient.liftₐ (altRadical b e) (procesiMk (b.reindex e') (e.trans e')) (fun x hx => by
      rw [procesiMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, hrad]; exact hx)
  let bwd : ProcesiQuot S B L (b.reindex e') (e.trans e') →ₐ[S] ProcesiQuot S B L b e :=
    Ideal.Quotient.liftₐ (altRadical (b.reindex e') (e.trans e')) (procesiMk b e) (fun x hx => by
      rw [procesiMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, ← hrad]; exact hx)
  exact AlgEquiv.ofAlgHom fwd bwd
    (Ideal.Quotient.algHom_ext _ (by ext; rfl))
    (Ideal.Quotient.algHom_ext _ (by ext; rfl))

@[simp] lemma procesiQuotEquivOfBasisReindex_mk {S B ι ι' L : Type*} [CommRing S]
    [CommRing B] [Algebra S B] [Fintype L] [DecidableEq L]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (b : Module.Basis ι S B) (e : L ≃ ι) (e' : ι ≃ ι') (x : TensorPow S B L) :
    procesiQuotEquivOfBasisReindex b e e' (procesiMk b e x) =
      procesiMk (b.reindex e') (e.trans e') x :=
  rfl

/-- Compatibility of `altMap` and `baseChangeAlt` across `procesiQuotBaseChangeEquiv`. -/
lemma procesiQuotBaseChange_alt_eq {R S B ι L : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [CommRing B] [Algebra R B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R B) (e : L ≃ ι)
    (hp : HasPerfectPairing R (ProcesiQuot R B L b e) (procesiAlt b e))
    (u : TensorPow S (S ⊗[R] B) L) :
    altMap (b.baseChange S) e u =
      baseChangeAlt (S := S) (procesiAlt b e)
        (procesiQuotBaseChangeEquiv (S := S) b e hp (procesiMk (b.baseChange S) e u)) := by
  induction u using PiTensorProduct.induction_on with
  | smul_tprod s f =>
    rw [map_smul, map_smul, map_smul, map_smul]
    congr 1
    have hf_exp : f = fun l => ∑ k : ι,
        ((b.baseChange S).repr (f l) k) • ((1 : S) ⊗ₜ[R] b k) :=
      funext fun l => by
        conv_lhs => rw [← (b.baseChange S).sum_repr (f l)]
        refine Finset.sum_congr rfl fun k _ => by rw [Module.Basis.baseChange_apply]
    rw [hf_exp, MultilinearMap.map_sum_finset, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MultilinearMap.map_smul_univ, map_smul, map_smul, map_smul, map_smul]
    simp only [RingHom.id_apply]
    congr 1
    rw [procesiQuotBaseChangeEquiv_mk_tprod, Finset.prod_const_one, baseChangeAlt_tmul,
      one_mul, procesiAlt_mk, altMap_tprod, altMap_tprod, RingHom.map_det]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← Module.Basis.baseChange_apply, Module.Basis.repr_self, Module.Basis.repr_self]
    by_cases h : g i = e j <;> simp [h]
  | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]

/-- Polymorphic transport of `HasPerfectPairing` across `procesiQuotBaseChangeEquiv`. -/
noncomputable def procesiQuotBaseChange_hasPerfectPairing {R S B ι L : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [CommRing B] [Algebra R B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R B) (e : L ≃ ι)
    (hp : HasPerfectPairing R (ProcesiQuot R B L b e) (procesiAlt b e)) :
    HasPerfectPairing S (ProcesiQuot S (S ⊗[R] B) L (b.baseChange S) e)
      (procesiAlt (b.baseChange S) e) :=
  let eBC := procesiQuotBaseChangeEquiv (S := S) b e hp
  let hp_bc := hp.baseChange (S := S)
  let hentry : ∀ p q : hp_bc.index,
      procesiAlt (b.baseChange S) e (eBC.symm (hp_bc.basis p) * eBC.symm (hp_bc.basis q)) =
        baseChangeAlt (S := S) (procesiAlt b e) (hp_bc.basis p * hp_bc.basis q) := fun p q => by
    let z := hp_bc.basis p * hp_bc.basis q
    obtain ⟨u, hu⟩ := procesiMk_surjective (b.baseChange S) e (eBC.symm z)
    have hmul : eBC.symm (hp_bc.basis p) * eBC.symm (hp_bc.basis q) = eBC.symm z :=
      (map_mul eBC.symm (hp_bc.basis p) (hp_bc.basis q)).symm
    have hz : z = eBC (procesiMk (b.baseChange S) e u) :=
      (eBC.apply_symm_apply z).symm.trans (congrArg eBC hu.symm)
    exact (congrArg (procesiAlt (b.baseChange S) e) (hmul.trans hu.symm)).trans
      ((procesiAlt_mk (b.baseChange S) e u).trans
        ((procesiQuotBaseChange_alt_eq b e hp u).trans
          (congrArg (baseChangeAlt (S := S) (procesiAlt b e)) hz.symm)))
  let hgram :
      (Matrix.of fun p q : hp_bc.index =>
        procesiAlt (b.baseChange S) e
          ((hp_bc.basis.map eBC.symm.toLinearEquiv) p *
            (hp_bc.basis.map eBC.symm.toLinearEquiv) q)) =
      (Matrix.of fun p q : hp_bc.index =>
        baseChangeAlt (S := S) (procesiAlt b e) (hp_bc.basis p * hp_bc.basis q)) :=
    Matrix.ext fun p q => by
      dsimp only [Matrix.of_apply]
      rw [Module.Basis.map_apply, Module.Basis.map_apply]
      exact hentry p q
  { index := hp_bc.index
    fintypeIndex := hp_bc.fintypeIndex
    decEqIndex := hp_bc.decEqIndex
    basis := hp_bc.basis.map eBC.symm.toLinearEquiv
    invGram := hp_bc.invGram
    mul_invGram := by rw [hgram]; exact hp_bc.mul_invGram
    invGram_mul := by rw [hgram]; exact hp_bc.invGram_mul }

/-- Step 1 of `blockProcesiBaseChangeSplitting`: CRT splitting of `S ⊗ BlockTautAlg lam B.1`. -/
noncomputable def blockTautCRTEquiv {r : ℕ} (lam : Fin r → IntPartition)
    {π τ : SetPart r} (hle : π ≤ τ) (B : τ.parts)
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (hunit : ∀ (E₁ E₂ : SubBlocks π B.1), E₁ ≠ E₂ →
      ∀ i₁ ∈ E₁.1.1, ∀ i₂ ∈ E₂.1.1, IsUnit (algebraMap (BaseRing r) S (zVar i₁ - zVar i₂))) :
    (S ⊗[BaseRing r] BlockTautAlg lam B.1) ≃ₐ[S]
      (∀ E : SubBlocks π B.1, S ⊗[BaseRing r] BlockTautAlg lam E.1.1) :=
  let gS_E : SubBlocks π B.1 → ℕ → Polynomial S :=
    fun E j => (gPoly lam E.1.1 j).map (algebraMap (BaseRing r) S)
  have hg_prod : (fun j => (gPoly lam B.1 j).map (algebraMap (BaseRing r) S)) =
      fun j => ∏ E : SubBlocks π B.1, gS_E E j := by
    funext j; simp only [gS_E, gPoly_subBlocks hle lam B j, Polynomial.map_prod]
  have hcop : ∀ j : ℕ, Pairwise (fun E₁ E₂ : SubBlocks π B.1 => IsCoprime (gS_E E₁ j) (gS_E E₂ j)) :=
    fun j E₁ E₂ hne => isCoprime_gPoly_map lam (hunit E₁ E₂ hne) j
  have hdvd : ∀ (E : SubBlocks π B.1) j₁ j₂, j₁ ≤ j₂ → gS_E E j₂ ∣ gS_E E j₁ :=
    fun E j₁ j₂ h => Polynomial.map_dvd (algebraMap (BaseRing r) S) (gPoly_dvd_of_le lam E.1.1 h)
  ((tautAlgBaseChangeEquiv (BaseRing r) S (gPoly lam B.1)).trans (tautAlgEquivOfEq hg_prod)).trans
    ((tautAlgCRTEquiv gS_E hcop hdvd).trans
      (AlgEquiv.piCongrRight fun E => (tautAlgBaseChangeEquiv (BaseRing r) S (gPoly lam E.1.1)).symm))

lemma blockTautCRTEquiv_tmul {r : ℕ} (lam : Fin r → IntPartition)
    {π τ : SetPart r} (hle : π ≤ τ) (B : τ.parts)
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (hunit : ∀ (E₁ E₂ : SubBlocks π B.1), E₁ ≠ E₂ →
      ∀ i₁ ∈ E₁.1.1, ∀ i₂ ∈ E₂.1.1, IsUnit (algebraMap (BaseRing r) S (zVar i₁ - zVar i₂)))
    (y : BlockTautAlg lam B.1) (E : SubBlocks π B.1) :
    blockTautCRTEquiv lam hle B S hunit ((1 : S) ⊗ₜ[BaseRing r] y) E =
      (1 : S) ⊗ₜ[BaseRing r] blockTautProj lam E.2 y := by
  unfold blockTautCRTEquiv
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.piCongrRight_apply]
  obtain ⟨f, rfl⟩ := tautMk_surjective (BaseRing r) (gPoly lam B.1) y
  apply (tautAlgBaseChangeEquiv (BaseRing r) S (gPoly lam E.1.1)).injective
  rw [AlgEquiv.apply_symm_apply]
  have hbc_map : ∀ (C : Finset (Fin r)),
      tautAlgBaseChangeEquiv (BaseRing r) S (gPoly lam C)
        ((1 : S) ⊗ₜ[BaseRing r] tautMk (BaseRing r) (gPoly lam C) f) =
      tautMk S (fun j => (gPoly lam C j).map (algebraMap (BaseRing r) S))
        (f.map (Polynomial.mapRingHom (algebraMap (BaseRing r) S))) := fun C => by
    change (Algebra.ofId S _ 1) *
      tautMk S _ (f.map (Polynomial.mapRingHom (algebraMap (BaseRing r) S))) = _
    rw [map_one, one_mul]
  rw [blockTautProj_mk, hbc_map B.1, hbc_map E.1.1]
  have htr : ∀ (g₁ g₂ : ℕ → Polynomial S) (hg : g₁ = g₂) (F : PolyUV S),
      tautAlgEquivOfEq hg (tautMk S g₁ F) = tautMk S g₂ F := by
    rintro g₁ _ rfl _; rfl
  rw [htr]
  rfl

/-- Step 6 of `blockProcesiBaseChangeSplitting`: base-change back each `SubBlocks` factor. -/
noncomputable def blockProcesiBaseChangeBackEquiv {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (B : τ.parts)
    {L_B : Type} [Fintype L_B] [DecidableEq L_B]
    (ec : ∀ (c : BalancedAlloc L_B (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
      (E : SubBlocks π B.1), {l : L_B // c.1 l = E} ≃ CellsOf (blockSum lam E.1.1))
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S] :
    (∀ c : BalancedAlloc L_B (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)),
      ⨂[S] E : SubBlocks π B.1,
        ProcesiQuot S (S ⊗[BaseRing r] BlockTautAlg lam E.1.1) {l : L_B // c.1 l = E}
          ((blockTautAlgBasis hr lam E.1.1).baseChange S) (ec c E)) ≃ₐ[S]
    (∀ c : BalancedAlloc L_B (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)),
      ⨂[S] E : SubBlocks π B.1,
        S ⊗[BaseRing r] BlockProcesi hr lam E.1.1 {l : L_B // c.1 l = E} (ec c E)) :=
  AlgEquiv.piCongrRight fun c =>
    piTensorProductCongrAlgEquiv
      (A := fun E : SubBlocks π B.1 =>
        ProcesiQuot S (S ⊗[BaseRing r] BlockTautAlg lam E.1.1) {l : L_B // c.1 l = E}
          ((blockTautAlgBasis hr lam E.1.1).baseChange S) (ec c E))
      (B := fun E : SubBlocks π B.1 =>
        S ⊗[BaseRing r] BlockProcesi hr lam E.1.1 {l : L_B // c.1 l = E} (ec c E))
      (fun E =>
        procesiQuotBaseChangeEquiv (S := S) (blockTautAlgBasis hr lam E.1.1) (ec c E)
          (H.perfect_pairing hr lam E.1.1 (ec c E)))

/-- **Master Block Base-Change Splitting Theorem**:
Let `π ≤ τ`, `B : τ.parts`, and `S` be ANY `BaseRing r`-algebra in which every inter-subblock
coordinate difference `z_{i₁} - z_{i₂}` (`i₁ ∈ E₁`, `i₂ ∈ E₂`, `E₁ ≠ E₂ : SubBlocks π B.1`) maps
to a unit in `S`. Then for ANY label set `L_B` with `e_B : L_B ≃ CellsOf (blockSum lam B.1)` and
per-allocation bijections `ec c E : {l // c.1 l = E} ≃ CellsOf (blockSum lam E.1.1)`, there is a
canonical `S`-algebra isomorphism
`S ⊗[BaseRing r] BlockProcesi hr lam B.1 L_B e_B ≃ₐ[S]
  ∀ c : BalancedAlloc L_B ..., ⨂[S] E : SubBlocks π B.1, S ⊗[BaseRing r] BlockProcesi hr lam E.1.1 {l // c.1 l = E} (ec c E)`
sending `(1 : S) ⊗ₜ procesiMk (tprod x)` at component `c` to
`tprod S (fun E => 1 ⊗ₜ procesiMk (tprod (fun l => blockTautProj lam E.2 (x l.1))))`! -/
noncomputable def blockProcesiBaseChangeSplitting {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ) (B : τ.parts)
    {L_B : Type} [Fintype L_B] [DecidableEq L_B]
    (e_B : L_B ≃ CellsOf (blockSum lam B.1))
    (ec : ∀ (c : BalancedAlloc L_B (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
      (E : SubBlocks π B.1), {l : L_B // c.1 l = E} ≃ CellsOf (blockSum lam E.1.1))
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (hunit : ∀ (E₁ E₂ : SubBlocks π B.1), E₁ ≠ E₂ →
      ∀ i₁ ∈ E₁.1.1, ∀ i₂ ∈ E₂.1.1, IsUnit (algebraMap (BaseRing r) S (zVar i₁ - zVar i₂))) :
    (S ⊗[BaseRing r] BlockProcesi hr lam B.1 L_B e_B) ≃ₐ[S]
      (∀ c : BalancedAlloc L_B (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)),
        ⨂[S] E : SubBlocks π B.1,
          S ⊗[BaseRing r] BlockProcesi hr lam E.1.1 {l : L_B // c.1 l = E} (ec c E)) :=
  let eTautCRT := blockTautCRTEquiv lam hle B S hunit
  have hcard_cells : Fintype.card (CellsOf (blockSum lam B.1)) =
      Fintype.card (Σ E : SubBlocks π B.1, CellsOf (blockSum lam E.1.1)) := by
    rw [Fintype.card_sigma, card_cellsOf]
    simp_rw [card_cellsOf]
    exact (sum_blockSize_subBlocks hle lam B).symm
  let eCells : CellsOf (blockSum lam B.1) ≃ Σ E : SubBlocks π B.1, CellsOf (blockSum lam E.1.1) :=
    Fintype.equivOfCardEq hcard_cells
  let eSigma : L_B ≃ Σ E : SubBlocks π B.1, CellsOf (blockSum lam E.1.1) := e_B.trans eCells
  let bB_S := (blockTautAlgBasis hr lam B.1).baseChange S
  let bE_S : ∀ E : SubBlocks π B.1, Module.Basis (CellsOf (blockSum lam E.1.1)) S
      (S ⊗[BaseRing r] BlockTautAlg lam E.1.1) :=
    fun E => (blockTautAlgBasis hr lam E.1.1).baseChange S
  let e1 : (S ⊗[BaseRing r] BlockProcesi hr lam B.1 L_B e_B) ≃ₐ[S]
      ProcesiQuot S (S ⊗[BaseRing r] BlockTautAlg lam B.1) L_B bB_S e_B :=
    (procesiQuotBaseChangeEquiv (S := S) (blockTautAlgBasis hr lam B.1) e_B
      (H.perfect_pairing hr lam B.1 e_B)).symm
  let e1' := e1.trans (procesiQuotEquivOfBasisReindex bB_S e_B eCells)
  let e2' := procesiQuotEquivOfAlgEquiv eTautCRT (bB_S.reindex eCells) (Pi.basis bE_S) eSigma
  let hp_S : ∀ (c : BalancedAlloc L_B (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
      (E : SubBlocks π B.1),
      HasPerfectPairing S
        (ProcesiQuot S (S ⊗[BaseRing r] BlockTautAlg lam E.1.1) {l : L_B // c.1 l = E} (bE_S E) (ec c E))
        (procesiAlt (bE_S E) (ec c E)) := fun c E =>
    procesiQuotBaseChange_hasPerfectPairing (S := S) (blockTautAlgBasis hr lam E.1.1) (ec c E)
      (H.perfect_pairing hr lam E.1.1 (ec c E))
  let e3 := procesiQuot_disjoint_splitting
    (fun E : SubBlocks π B.1 => S ⊗[BaseRing r] BlockTautAlg lam E.1.1)
    (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1))
    bE_S eSigma ec hp_S
  let e4 := blockProcesiBaseChangeBackEquiv H hr lam B ec S
  ((e1'.trans e2').trans e3).trans e4

/-- Evaluation formula for `blockProcesiBaseChangeSplitting` on pure tensors `(1 : S) ⊗ₜ procesiMk (tprod x)`. -/
lemma blockProcesiBaseChangeSplitting_tmul_tprod {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) {π τ : SetPart r} (hle : π ≤ τ) (B : τ.parts)
    {L_B : Type} [Fintype L_B] [DecidableEq L_B]
    (e_B : L_B ≃ CellsOf (blockSum lam B.1))
    (ec : ∀ (c : BalancedAlloc L_B (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
      (E : SubBlocks π B.1), {l : L_B // c.1 l = E} ≃ CellsOf (blockSum lam E.1.1))
    (S : Type*) [CommRing S] [Algebra (BaseRing r) S]
    (hunit : ∀ (E₁ E₂ : SubBlocks π B.1), E₁ ≠ E₂ →
      ∀ i₁ ∈ E₁.1.1, ∀ i₂ ∈ E₂.1.1, IsUnit (algebraMap (BaseRing r) S (zVar i₁ - zVar i₂)))
    (x : L_B → BlockTautAlg lam B.1)
    (c : BalancedAlloc L_B (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1))) :
    blockProcesiBaseChangeSplitting H hr lam hle B e_B ec S hunit
        ((1 : S) ⊗ₜ[BaseRing r]
          procesiMk (blockTautAlgBasis hr lam B.1) e_B (PiTensorProduct.tprod (BaseRing r) x)) c =
      PiTensorProduct.tprod S (fun E : SubBlocks π B.1 =>
        (1 : S) ⊗ₜ[BaseRing r] procesiMk (blockTautAlgBasis hr lam E.1.1) (ec c E)
          (PiTensorProduct.tprod (BaseRing r) (fun l : {l : L_B // c.1 l = E} =>
            blockTautProj lam E.2 (x l.1)))) := by
  let eTautCRT := blockTautCRTEquiv lam hle B S hunit
  have hcard_cells : Fintype.card (CellsOf (blockSum lam B.1)) =
      Fintype.card (Σ E : SubBlocks π B.1, CellsOf (blockSum lam E.1.1)) := by
    rw [Fintype.card_sigma, card_cellsOf]
    simp_rw [card_cellsOf]
    exact (sum_blockSize_subBlocks hle lam B).symm
  let eCells : CellsOf (blockSum lam B.1) ≃ Σ E : SubBlocks π B.1, CellsOf (blockSum lam E.1.1) :=
    Fintype.equivOfCardEq hcard_cells
  let eSigma : L_B ≃ Σ E : SubBlocks π B.1, CellsOf (blockSum lam E.1.1) := e_B.trans eCells
  let bB_S := (blockTautAlgBasis hr lam B.1).baseChange S
  let bE_S : ∀ E : SubBlocks π B.1, Module.Basis (CellsOf (blockSum lam E.1.1)) S
      (S ⊗[BaseRing r] BlockTautAlg lam E.1.1) :=
    fun E => (blockTautAlgBasis hr lam E.1.1).baseChange S
  let e1 := (procesiQuotBaseChangeEquiv (S := S) (blockTautAlgBasis hr lam B.1) e_B
    (H.perfect_pairing hr lam B.1 e_B)).symm
  let eR := procesiQuotEquivOfBasisReindex bB_S e_B eCells
  let e2' := procesiQuotEquivOfAlgEquiv eTautCRT (bB_S.reindex eCells) (Pi.basis bE_S) eSigma
  let hp_S : ∀ (c : BalancedAlloc L_B (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
      (E : SubBlocks π B.1),
      HasPerfectPairing S
        (ProcesiQuot S (S ⊗[BaseRing r] BlockTautAlg lam E.1.1) {l : L_B // c.1 l = E} (bE_S E) (ec c E))
        (procesiAlt (bE_S E) (ec c E)) := fun c E =>
    procesiQuotBaseChange_hasPerfectPairing (S := S) (blockTautAlgBasis hr lam E.1.1) (ec c E)
      (H.perfect_pairing hr lam E.1.1 (ec c E))
  let e3 := procesiQuot_disjoint_splitting
    (fun E : SubBlocks π B.1 => S ⊗[BaseRing r] BlockTautAlg lam E.1.1)
    (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1))
    bE_S eSigma ec hp_S
  let e4c := piTensorProductCongrAlgEquiv
    (A := fun E : SubBlocks π B.1 =>
      ProcesiQuot S (S ⊗[BaseRing r] BlockTautAlg lam E.1.1) {l : L_B // c.1 l = E}
        ((blockTautAlgBasis hr lam E.1.1).baseChange S) (ec c E))
    (B := fun E : SubBlocks π B.1 =>
      S ⊗[BaseRing r] BlockProcesi hr lam E.1.1 {l : L_B // c.1 l = E} (ec c E))
    (fun E =>
      procesiQuotBaseChangeEquiv (S := S) (blockTautAlgBasis hr lam E.1.1) (ec c E)
        (H.perfect_pairing hr lam E.1.1 (ec c E)))
  have h1 := procesiQuotBaseChangeEquiv_symm_tmul_tprod (S := S)
    (blockTautAlgBasis hr lam B.1) e_B (H.perfect_pairing hr lam B.1 e_B) x
  have h2 : e2' (eR (e1 ((1 : S) ⊗ₜ[BaseRing r]
      procesiMk (blockTautAlgBasis hr lam B.1) e_B (PiTensorProduct.tprod (BaseRing r) x)))) =
    procesiMk (Pi.basis bE_S) eSigma
      (PiTensorProduct.tprod S (fun l => eTautCRT ((1 : S) ⊗ₜ[BaseRing r] x l))) :=
    (congrArg (fun z => e2' (eR z)) h1).trans
      (procesiQuotEquivOfAlgEquiv_mk_tprod eTautCRT (bB_S.reindex eCells) (Pi.basis bE_S) eSigma
        (fun l => (1 : S) ⊗ₜ[BaseRing r] x l))
  have h3 : e3 (e2' (eR (e1 ((1 : S) ⊗ₜ[BaseRing r]
      procesiMk (blockTautAlgBasis hr lam B.1) e_B (PiTensorProduct.tprod (BaseRing r) x))))) c =
    PiTensorProduct.tprod S (fun E : SubBlocks π B.1 =>
      procesiMk (bE_S E) (ec c E)
        (PiTensorProduct.tprod S (fun l : {l : L_B // c.1 l = E} =>
          eTautCRT ((1 : S) ⊗ₜ[BaseRing r] x l.1) E))) :=
    (congrArg (fun z => e3 z c) h2).trans
      (procesiQuot_disjoint_splitting_mk_tprod _ _ bE_S eSigma ec hp_S
        (fun l => eTautCRT ((1 : S) ⊗ₜ[BaseRing r] x l)) c)
  have h4 := (congrArg e4c h3).trans (piTensorProductCongrAlgEquiv_tprod _ _)
  refine h4.trans (congrArg (PiTensorProduct.tprod S) (funext fun E => ?_))
  have hfun : (fun l : {l : L_B // c.1 l = E} =>
      eTautCRT ((1 : S) ⊗ₜ[BaseRing r] x l.1) E) =
      fun l : {l : L_B // c.1 l = E} => (1 : S) ⊗ₜ[BaseRing r] blockTautProj lam E.2 (x l.1) :=
    funext fun l => blockTautCRTEquiv_tmul lam hle B S hunit (x l.1) E
  rw [hfun, procesiQuotBaseChangeEquiv_mk_tprod, Finset.prod_const_one]

/-! ## Section 4: Canonical Block and Partition Inclusions `partAlgIncl` -/

/-- Over a domain `R`, the canonical map `m ↦ 1 ⊗ₜ m : M → FractionRing R ⊗[R] M` is injective
for any free `R`-module `M`. -/
lemma tmul_one_injective_of_free {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Free R M] :
    Function.Injective (fun m : M => (1 : FractionRing R) ⊗ₜ[R] m) := by
  let K := FractionRing R
  let b := Module.Free.chooseBasis R M
  intro m₁ m₂ hm
  dsimp only at hm
  have hsub : (1 : K) ⊗ₜ[R] (m₁ - m₂) = 0 := by
    rw [TensorProduct.tmul_sub, hm, sub_self]
  apply sub_eq_zero.mp
  apply b.repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  have hbc := congrArg (fun z => (b.baseChange K).repr z i) hsub
  rw [map_zero, Finsupp.zero_apply] at hbc
  have hrepr : (b.baseChange K).repr ((1 : K) ⊗ₜ[R] (m₁ - m₂)) i =
      algebraMap R K (b.repr (m₁ - m₂) i) := by
    have hsum_m : ∑ j ∈ (b.repr (m₁ - m₂)).support, (b.repr (m₁ - m₂) j) • b j = m₁ - m₂ := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr (m₁ - m₂)
    conv_lhs => rw [← hsum_m, TensorProduct.tmul_sum, map_sum]
    rw [Finsupp.coe_finsetSum, Finset.sum_apply]
    by_cases hi : i ∈ (b.repr (m₁ - m₂)).support
    · rw [Finset.sum_eq_single i]
      · rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        have hsc : algebraMap R K (b.repr (m₁ - m₂) i) = algebraMap R K (b.repr (m₁ - m₂) i) • (1 : K) :=
          (mul_one _).symm
        conv_lhs => rw [hsc]
        rw [← TensorProduct.smul_tmul', map_smul, Finsupp.smul_apply, smul_eq_mul,
          ← Module.Basis.baseChange_apply, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
      · intro j _ hne
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        have hsc : algebraMap R K (b.repr (m₁ - m₂) j) = algebraMap R K (b.repr (m₁ - m₂) j) • (1 : K) :=
          (mul_one _).symm
        conv_lhs => rw [hsc]
        rw [← TensorProduct.smul_tmul', map_smul, Finsupp.smul_apply, smul_eq_mul,
          ← Module.Basis.baseChange_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm,
          mul_zero]
      · intro hnot; exact absurd hi hnot
    · rw [Finsupp.notMem_support_iff.mp hi, map_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      have hsc : algebraMap R K (b.repr (m₁ - m₂) j) = algebraMap R K (b.repr (m₁ - m₂) j) • (1 : K) :=
        (mul_one _).symm
      conv_lhs => rw [hsc]
      rw [← TensorProduct.smul_tmul', map_smul, Finsupp.smul_apply, smul_eq_mul,
        ← Module.Basis.baseChange_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm,
        mul_zero]
  rw [hrepr] at hbc
  exact IsFractionRing.injective R K (hbc.trans (map_zero _).symm)

/-- Tensor-level refinement homomorphism for a single block `B : τ.parts` and balanced allocation `c`. -/
noncomputable def blockTensorRefineComp {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    {π τ : SetPart r} (_hle : π ≤ τ) (B : τ.parts)
    {L_B : Type} [Fintype L_B] [DecidableEq L_B]
    (c : BalancedAlloc L_B (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
    (ec : ∀ E : SubBlocks π B.1, {l : L_B // c.1 l = E} ≃ CellsOf (blockSum lam E.1.1)) :
    TensorPow (BaseRing r) (BlockTautAlg lam B.1) L_B →ₐ[BaseRing r]
      ⨂[BaseRing r] E : SubBlocks π B.1,
        BlockProcesi hr lam E.1.1 {l : L_B // c.1 l = E} (ec E) :=
  let P := ⨂[BaseRing r] E : SubBlocks π B.1,
    BlockProcesi hr lam E.1.1 {l : L_B // c.1 l = E} (ec E)
  let slot : ∀ l : L_B, BlockTautAlg lam B.1 →ₐ[BaseRing r] P := fun l =>
    ((PiTensorProduct.singleAlgHom (c.1 l)).comp
      (procesiMk (blockTautAlgBasis hr lam (c.1 l).1.1) (ec (c.1 l)))).comp
      ((PiTensorProduct.singleAlgHom (⟨l, rfl⟩ : {l' : L_B // c.1 l' = c.1 l})).comp
        (blockTautProj lam (c.1 l).2))
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra (BaseRing r) L_B P).compLinearMap (fun l => (slot l).toLinearMap))
    (by
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
        Pi.one_apply, AlgHom.coe_toLinearMap]
      exact Finset.prod_eq_one fun l _ => (slot l).map_one)
    (fun x y => by
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
        Pi.mul_apply, AlgHom.coe_toLinearMap]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun l _ => (slot l).map_mul (x l) (y l))

lemma blockTensorRefineComp_tprod {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition)
    {π τ : SetPart r} (hle : π ≤ τ) (B : τ.parts)
    {L_B : Type} [Fintype L_B] [DecidableEq L_B]
    (c : BalancedAlloc L_B (fun E : SubBlocks π B.1 => CellsOf (blockSum lam E.1.1)))
    (ec : ∀ E : SubBlocks π B.1, {l : L_B // c.1 l = E} ≃ CellsOf (blockSum lam E.1.1))
    (x : L_B → BlockTautAlg lam B.1) :
    blockTensorRefineComp hr lam hle B c ec (PiTensorProduct.tprod (BaseRing r) x) =
      PiTensorProduct.tprod (BaseRing r) (fun E : SubBlocks π B.1 =>
        procesiMk (blockTautAlgBasis hr lam E.1.1) (ec E)
          (PiTensorProduct.tprod (BaseRing r) (fun l : {l : L_B // c.1 l = E} =>
            blockTautProj lam E.2 (x l.1)))) := by
  let eL : (Σ E : SubBlocks π B.1, {l : L_B // c.1 l = E}) ≃ L_B :=
    { toFun := fun ⟨_, l⟩ => l.1
      invFun := fun l => ⟨c.1 l, ⟨l, rfl⟩⟩
      left_inv := fun ⟨E, ⟨l, hl⟩⟩ => by subst hl; rfl
      right_inv := fun _ => rfl }
  change (PiTensorProduct.lift _) (PiTensorProduct.tprod (BaseRing r) x) = _
  rw [PiTensorProduct.lift.tprod]
  change ∏ l : L_B,
      PiTensorProduct.singleAlgHom (R := BaseRing r)
        (A := fun E' : SubBlocks π B.1 => BlockProcesi hr lam E'.1.1 {l' : L_B // c.1 l' = E'} (ec E'))
        (c.1 l)
        (procesiMk (blockTautAlgBasis hr lam (c.1 l).1.1) (ec (c.1 l))
          (PiTensorProduct.singleAlgHom (⟨l, rfl⟩ : {l' : L_B // c.1 l' = c.1 l})
            (blockTautProj lam (c.1 l).2 (x l)))) = _
  rw [← Fintype.prod_equiv eL _ _ (fun _ => rfl), Fintype.prod_sigma]
  dsimp only [eL, Equiv.coe_fn_mk]
  have hinner : ∀ E : SubBlocks π B.1,
      ∏ l : {l : L_B // c.1 l = E},
        PiTensorProduct.singleAlgHom (R := BaseRing r)
          (A := fun E' : SubBlocks π B.1 => BlockProcesi hr lam E'.1.1 {l' : L_B // c.1 l' = E'} (ec E'))
          (c.1 l.1)
          (procesiMk (blockTautAlgBasis hr lam (c.1 l.1).1.1) (ec (c.1 l.1))
            (PiTensorProduct.singleAlgHom (⟨l.1, rfl⟩ : {l' : L_B // c.1 l' = c.1 l.1})
              (blockTautProj lam (c.1 l.1).2 (x l.1)))) =
      PiTensorProduct.singleAlgHom (R := BaseRing r)
        (A := fun E' : SubBlocks π B.1 => BlockProcesi hr lam E'.1.1 {l' : L_B // c.1 l' = E'} (ec E')) E
        (procesiMk (blockTautAlgBasis hr lam E.1.1) (ec E)
          (PiTensorProduct.tprod (BaseRing r) (fun l : {l : L_B // c.1 l = E} =>
            blockTautProj lam E.2 (x l.1)))) := fun E => by
    have htr : ∀ l : {l : L_B // c.1 l = E},
        PiTensorProduct.singleAlgHom (R := BaseRing r)
          (A := fun E' : SubBlocks π B.1 => BlockProcesi hr lam E'.1.1 {l' : L_B // c.1 l' = E'} (ec E'))
          (c.1 l.1)
          (procesiMk (blockTautAlgBasis hr lam (c.1 l.1).1.1) (ec (c.1 l.1))
            (PiTensorProduct.singleAlgHom (⟨l.1, rfl⟩ : {l' : L_B // c.1 l' = c.1 l.1})
              (blockTautProj lam (c.1 l.1).2 (x l.1)))) =
        PiTensorProduct.singleAlgHom (R := BaseRing r)
          (A := fun E' : SubBlocks π B.1 => BlockProcesi hr lam E'.1.1 {l' : L_B // c.1 l' = E'} (ec E')) E
          (procesiMk (blockTautAlgBasis hr lam E.1.1) (ec E)
            (PiTensorProduct.singleAlgHom l (blockTautProj lam E.2 (x l.1)))) := by
      rintro ⟨l, rfl⟩; rfl
    simp_rw [htr, ← map_prod]
    congr 2
    simp only [PiTensorProduct.singleAlgHom_apply, ← PiTensorProduct.tprod_prod]
    congr 1; funext l
    rw [Finset.prod_apply, Finset.prod_eq_single l]
    · simp
    · intro k _ hne; simp [MonoidHom.mulSingle_apply, hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ l) hnot
  simp_rw [hinner]
  simp only [PiTensorProduct.singleAlgHom_apply, ← PiTensorProduct.tprod_prod]
  congr 1; funext E
  rw [Finset.prod_apply, Finset.prod_eq_single E]
  · simp
  · intro k _ hne; simp [MonoidHom.mulSingle_apply, hne.symm]
  · intro hnot; exact absurd (Finset.mem_univ E) hnot


end Dolega
