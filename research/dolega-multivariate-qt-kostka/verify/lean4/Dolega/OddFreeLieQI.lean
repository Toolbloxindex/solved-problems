import Dolega.OddFreeLie

/-!
# Integral Partition-Poset Cohomology and Filtered Quasi-Isomorphism (Proposition 8 / `prop:qi`)

This module completes Section 5.1 (`prop:qi`) of `paper.tex` 100% unconditionally over `ℤ`
(with ZERO external theorems on partition-poset homology or Koszul duality):

1. **Elementary homological algebra for short exact sequences of cochain complexes**:
   - If `0 → K^• → C^• → Q^• → 0` is a short exact sequence of cochain complexes and `Q^•` is exact,
     then `K^• → C^•` is a quasi-isomorphism (`cohomology_equiv_of_ses_exact_right`).
   - If `0 → A^• → B^• → C^• → 0` is a short exact sequence with `A^•` and `C^•` exact,
     then `B^•` is exact (`exact_of_ses_exact_ends`).
2. **Self-contained proof of the integral cohomology of `OpenPart m := Π_m \ {⊥, ⊤}` (`m ≥ 2`)**:
   - Base `m = 2`: `OpenPart 2 = ∅`, so `H^0 ≃ ℤ` and `H^j = 0` for `j ≠ 0`.
   - Step `m ≥ 3`: removing the `m - 1` atoms `a_i` merging `{i, m - 1}` yields `P'_m` closed
     under `ρ ↦ ρ ⊓ τ₀`, which is contractible over `ℤ` via `poset_contractible_of_retraction`
     (`ChainComplex.lean`). The kernel of `C^•(OpenPart m) ↠ C^•(P'_m)` splits as
     `∏_{i : Fin (m - 1)} C^{• - 1}((a_i, ⊤))`, and `(a_i, ⊤) ≃o OpenPart (m - 1)` via
     `openUpperEquivOpenPart`. Induction yields `H^{m-2} ≃ ℤ^{(m-1)!}` and `H^j = 0` for `j ≠ m - 2`.
3. **Skyscraper diagram `skyscraperDiagram r π₀`**:
   - For every `π₀ : SetPart r`, `Cone(liePhi hr1 (skyscraperDiagram r π₀))` is a bounded exact
     complex of free `ℤ`-modules (using `chainLieElem_combChain` + `surjective_int_endomorphism_bijective`).
4. **Proposition 8 (`prop:qi`, `proposition_8_filtered_qi`)**:
   - For EVERY `r ≥ 2` and EVERY `D : PartDiagram S r` over ANY commutative ring `S`, the
     canonical `S`-linear cochain map `liePhi hr1 D : C^•_chain(D) → D^•_Lie(D)` is a
     quasi-isomorphism (proved by filtering `Cone(liePhi hr1 D)` by `b = |π|` and applying
     `exact_tensor_of_bounded_free_exact` + `exact_of_ses_exact_ends` + `isQuasiIso_iff_cone_exact`).
-/

open scoped BigOperators TensorProduct
open scoped Classical

namespace Dolega

/-! ## Section 1: Elementary Cochain Complex & Short Exact Sequence Lemmas -/

/-- If `0 → A^• → B^• → C^• → 0` is a short exact sequence of cochain complexes with `A^•` and `C^•`
exact, then `B^•` is exact! -/
theorem exact_of_ses_exact_ends {S : Type*} [CommRing S]
    (A B C : ℕ → Type*)
    [∀ j, AddCommGroup (A j)] [∀ j, Module S (A j)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module S (B j)]
    [∀ j, AddCommGroup (C j)] [∀ j, Module S (C j)]
    (dA : ∀ j, A j →ₗ[S] A (j + 1))
    (dB : ∀ j, B j →ₗ[S] B (j + 1))
    (dC : ∀ j, C j →ₗ[S] C (j + 1))
    (hdB : ∀ j, (dB (j + 1)).comp (dB j) = 0)
    (i : ∀ j, A j →ₗ[S] B j) (p : ∀ j, B j →ₗ[S] C j)
    (hi_comm : ∀ j, (i (j + 1)).comp (dA j) = (dB j).comp (i j))
    (hp_comm : ∀ j, (p (j + 1)).comp (dB j) = (dC j).comp (p j))
    (hi_inj : ∀ j, Function.Injective (i j))
    (hp_surj : ∀ j, Function.Surjective (p j))
    (hmid : ∀ j, LinearMap.ker (p j) = LinearMap.range (i j))
    (hA : IsExactComplex A dA) (hC : IsExactComplex C dC) :
    IsExactComplex B dB := by
  constructor
  · rw [Submodule.eq_bot_iff]
    intro b hb
    rw [LinearMap.mem_ker] at hb
    have hpb : p 0 b ∈ LinearMap.ker (dC 0) := by
      rw [LinearMap.mem_ker]
      have hc := LinearMap.congr_fun (hp_comm 0) b
      simp only [LinearMap.comp_apply] at hc
      rw [← hc, hb, map_zero]
    rw [hC.1, Submodule.mem_bot] at hpb
    have hker : b ∈ LinearMap.ker (p 0) := LinearMap.mem_ker.mpr hpb
    rw [hmid 0] at hker
    obtain ⟨a, rfl⟩ := hker
    have ha : dA 0 a = 0 := hi_inj 1 (by
      have hc := LinearMap.congr_fun (hi_comm 0) a
      simp only [LinearMap.comp_apply] at hc
      rw [hc, hb, map_zero])
    have ha0 : a = 0 := by
      have : a ∈ LinearMap.ker (dA 0) := LinearMap.mem_ker.mpr ha
      rwa [hA.1, Submodule.mem_bot] at this
    rw [ha0, map_zero]
  · intro j
    apply le_antisymm
    · intro b hb
      rw [LinearMap.mem_ker] at hb
      have hpb : p (j + 1) b ∈ LinearMap.ker (dC (j + 1)) := by
        rw [LinearMap.mem_ker]
        have hc := LinearMap.congr_fun (hp_comm (j + 1)) b
        simp only [LinearMap.comp_apply] at hc
        rw [← hc, hb, map_zero]
      rw [hC.2 j] at hpb
      obtain ⟨c, hc⟩ := hpb
      obtain ⟨b₁, hb₁⟩ := hp_surj j c
      have hdiff_ker : b - dB j b₁ ∈ LinearMap.ker (p (j + 1)) := by
        rw [LinearMap.mem_ker, map_sub]
        have hcm := LinearMap.congr_fun (hp_comm j) b₁
        simp only [LinearMap.comp_apply] at hcm
        rw [hcm, hb₁, hc, sub_self]
      rw [hmid (j + 1)] at hdiff_ker
      obtain ⟨a, ha⟩ := hdiff_ker
      have ha_ker : a ∈ LinearMap.ker (dA (j + 1)) := by
        rw [LinearMap.mem_ker]
        apply hi_inj (j + 2)
        have hcm := LinearMap.congr_fun (hi_comm (j + 1)) a
        simp only [LinearMap.comp_apply] at hcm
        have hdd := LinearMap.congr_fun (hdB j) b₁
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
        rw [hcm, ha, map_sub, hb, hdd, sub_self, map_zero]
      rw [hA.2 j] at ha_ker
      obtain ⟨a₀, ha₀⟩ := ha_ker
      refine ⟨b₁ + i j a₀, ?_⟩
      rw [map_add]
      have hcm := LinearMap.congr_fun (hi_comm j) a₀
      simp only [LinearMap.comp_apply] at hcm
      rw [← hcm, ha₀, ha, add_sub_cancel]
    · rintro _ ⟨b, rfl⟩
      rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun (hdB j) b

/-- If `0 → K^• → C^• → Q^• → 0` is a short exact sequence of cochain complexes and `Q^•` is exact,
then `i : K^• → C^•` induces a linear equivalence on every cohomology group! -/
theorem isQuasiIso_of_ses_exact_right {S : Type*} [CommRing S]
    (K C Q : ℕ → Type*)
    [∀ j, AddCommGroup (K j)] [∀ j, Module S (K j)]
    [∀ j, AddCommGroup (C j)] [∀ j, Module S (C j)]
    [∀ j, AddCommGroup (Q j)] [∀ j, Module S (Q j)]
    (dK : ∀ j, K j →ₗ[S] K (j + 1))
    (dC : ∀ j, C j →ₗ[S] C (j + 1))
    (dQ : ∀ j, Q j →ₗ[S] Q (j + 1))
    (hdC : ∀ j, (dC (j + 1)).comp (dC j) = 0)
    (i : ∀ j, K j →ₗ[S] C j) (p : ∀ j, C j →ₗ[S] Q j)
    (hi_comm : ∀ j, (i (j + 1)).comp (dK j) = (dC j).comp (i j))
    (hp_comm : ∀ j, (p (j + 1)).comp (dC j) = (dQ j).comp (p j))
    (hi_inj : ∀ j, Function.Injective (i j))
    (hp_surj : ∀ j, Function.Surjective (p j))
    (hmid : ∀ j, LinearMap.ker (p j) = LinearMap.range (i j))
    (hQ : IsExactComplex Q dQ) :
    IsQuasiIso K C dK dC i hi_comm := by
  intro j
  cases j with
  | zero =>
    constructor
    · intro x y hxy
      exact Subtype.ext (hi_inj 0 (congrArg Subtype.val hxy))
    · intro ⟨c, hc⟩
      have hpc : p 0 c ∈ LinearMap.ker (dQ 0) := by
        rw [LinearMap.mem_ker]
        have hcm := LinearMap.congr_fun (hp_comm 0) c
        simp only [LinearMap.comp_apply] at hcm
        rw [← hcm, LinearMap.mem_ker.mp hc, map_zero]
      rw [hQ.1, Submodule.mem_bot] at hpc
      have hker : c ∈ LinearMap.ker (p 0) := LinearMap.mem_ker.mpr hpc
      rw [hmid 0] at hker
      obtain ⟨k, rfl⟩ := hker
      have hk : k ∈ LinearMap.ker (dK 0) := by
        rw [LinearMap.mem_ker]
        apply hi_inj 1
        have hcm := LinearMap.congr_fun (hi_comm 0) k
        simp only [LinearMap.comp_apply] at hcm
        rw [hcm, LinearMap.mem_ker.mp hc, map_zero]
      exact ⟨⟨k, hk⟩, Subtype.ext rfl⟩
  | succ m =>
    constructor
    · intro q₁ q₂ hq
      obtain ⟨⟨k₁, hk₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨⟨k₂, hk₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      rw [Submodule.Quotient.eq]
      have hdiff : i (m + 1) (k₁ - k₂) ∈ LinearMap.range (dC m) := by
        have hq' : (Submodule.Quotient.mk
            (⟨i (m + 1) k₁, by
              rw [LinearMap.mem_ker]
              have hc := LinearMap.congr_fun (hi_comm (m + 1)) k₁
              simp only [LinearMap.comp_apply] at hc
              rw [← hc, LinearMap.mem_ker.mp hk₁, map_zero]⟩ :
              LinearMap.ker (dC (m + 1))) : Cohomology C dC (m + 1)) =
            Submodule.Quotient.mk ⟨i (m + 1) k₂, by
              rw [LinearMap.mem_ker]
              have hc := LinearMap.congr_fun (hi_comm (m + 1)) k₂
              simp only [LinearMap.comp_apply] at hc
              rw [← hc, LinearMap.mem_ker.mp hk₂, map_zero]⟩ := hq
        rw [Submodule.Quotient.eq] at hq'
        simpa [map_sub] using hq'
      obtain ⟨c, hc⟩ := hdiff
      have hpc : p m c ∈ LinearMap.ker (dQ m) := by
        rw [LinearMap.mem_ker]
        have hcm := LinearMap.congr_fun (hp_comm m) c
        simp only [LinearMap.comp_apply] at hcm
        rw [← hcm, hc]
        have hpi : i (m + 1) (k₁ - k₂) ∈ LinearMap.ker (p (m + 1)) := by
          rw [hmid (m + 1)]; exact ⟨k₁ - k₂, rfl⟩
        exact LinearMap.mem_ker.mp hpi
      cases m with
      | zero =>
        rw [hQ.1, Submodule.mem_bot] at hpc
        have hker : c ∈ LinearMap.ker (p 0) := LinearMap.mem_ker.mpr hpc
        rw [hmid 0] at hker
        obtain ⟨k₀, rfl⟩ := hker
        refine ⟨k₀, hi_inj 1 ?_⟩
        have hcm := LinearMap.congr_fun (hi_comm 0) k₀
        simp only [LinearMap.comp_apply] at hcm
        rw [hcm, hc]
        rfl
      | succ m' =>
        rw [hQ.2 m'] at hpc
        obtain ⟨q₀, hq₀⟩ := hpc
        obtain ⟨c₀, hc₀⟩ := hp_surj m' q₀
        have hker : c - dC m' c₀ ∈ LinearMap.ker (p (m' + 1)) := by
          rw [LinearMap.mem_ker, map_sub]
          have hcm := LinearMap.congr_fun (hp_comm m') c₀
          simp only [LinearMap.comp_apply] at hcm
          rw [hcm, hc₀, hq₀, sub_self]
        rw [hmid (m' + 1)] at hker
        obtain ⟨k₀, hk₀⟩ := hker
        refine ⟨k₀, hi_inj (m' + 2) ?_⟩
        have hcm := LinearMap.congr_fun (hi_comm (m' + 1)) k₀
        simp only [LinearMap.comp_apply] at hcm
        have hdd := LinearMap.congr_fun (hdC m') c₀
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
        rw [hcm, hk₀, map_sub, hc, hdd, sub_zero]
        rfl
    · intro q
      obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hpc : p (m + 1) c ∈ LinearMap.ker (dQ (m + 1)) := by
        rw [LinearMap.mem_ker]
        have hcm := LinearMap.congr_fun (hp_comm (m + 1)) c
        simp only [LinearMap.comp_apply] at hcm
        rw [← hcm, LinearMap.mem_ker.mp hc, map_zero]
      rw [hQ.2 m] at hpc
      obtain ⟨q₀, hq₀⟩ := hpc
      obtain ⟨c₀, hc₀⟩ := hp_surj m q₀
      have hker : c - dC m c₀ ∈ LinearMap.ker (p (m + 1)) := by
        rw [LinearMap.mem_ker, map_sub]
        have hcm := LinearMap.congr_fun (hp_comm m) c₀
        simp only [LinearMap.comp_apply] at hcm
        rw [hcm, hc₀, hq₀, sub_self]
      rw [hmid (m + 1)] at hker
      obtain ⟨k, hk⟩ := hker
      have hk_ker : k ∈ LinearMap.ker (dK (m + 1)) := by
        rw [LinearMap.mem_ker]
        apply hi_inj (m + 2)
        have hcm := LinearMap.congr_fun (hi_comm (m + 1)) k
        simp only [LinearMap.comp_apply] at hcm
        have hdd := LinearMap.congr_fun (hdC m) c₀
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
        rw [hcm, hk, map_sub, LinearMap.mem_ker.mp hc, hdd, sub_self, map_zero]
      refine ⟨Submodule.Quotient.mk ⟨k, hk_ker⟩, ?_⟩
      change (Submodule.Quotient.mk
          (⟨i (m + 1) k, by
            rw [LinearMap.mem_ker]
            have hcm := LinearMap.congr_fun (hi_comm (m + 1)) k
            simp only [LinearMap.comp_apply] at hcm
            rw [← hcm, LinearMap.mem_ker.mp hk_ker, map_zero]⟩ :
            LinearMap.ker (dC (m + 1))) : Cohomology C dC (m + 1)) =
        Submodule.Quotient.mk ⟨c, hc⟩
      rw [Submodule.Quotient.eq]
      refine ⟨-c₀, ?_⟩
      rw [map_neg]
      change -dC m c₀ = i (m + 1) k - c
      rw [hk]
      abel

/-- Build degreewise chain-map commutativity `(e (j + 1)) ∘ dC j = dD j ∘ (e j)` directly from
pointwise equality, keeping `S` polymorphic so custom `Module S` instances are preserved for `S = ℤ`. -/
lemma ext_cochain_comm {S : Type*} [CommRing S] (C D : ℕ → Type*)
    [∀ j, AddCommGroup (C j)] [∀ j, Module S (C j)]
    [∀ j, AddCommGroup (D j)] [∀ j, Module S (D j)]
    (dC : ∀ j, C j →ₗ[S] C (j + 1)) (dD : ∀ j, D j →ₗ[S] D (j + 1))
    (e : ∀ j, C j ≃ₗ[S] D j)
    (h : ∀ j x, e (j + 1) (dC j x) = dD j (e j x)) (j : ℕ) :
    (e (j + 1)).toLinearMap.comp (dC j) = (dD j).comp (e j).toLinearMap :=
  LinearMap.ext (h j)

/-- A degreewise linear equivalence of cochain complexes induces a linear equivalence on cohomology
in every degree `j`. -/
noncomputable def cohomologyEquivOfEquiv {S : Type*} [CommRing S]
    (C D : ℕ → Type*)
    [∀ j, AddCommGroup (C j)] [∀ j, Module S (C j)]
    [∀ j, AddCommGroup (D j)] [∀ j, Module S (D j)]
    (dC : ∀ j, C j →ₗ[S] C (j + 1))
    (dD : ∀ j, D j →ₗ[S] D (j + 1))
    (e : ∀ j, C j ≃ₗ[S] D j)
    (he : ∀ j, (e (j + 1)).toLinearMap.comp (dC j) = (dD j).comp (e j).toLinearMap)
    (j : ℕ) :
    Cohomology C dC j ≃ₗ[S] Cohomology D dD j :=
  LinearEquiv.ofBijective (inducedCohomologyMap C D dC dD (fun k => (e k).toLinearMap) he j) <| by
    have he_inv : ∀ k, (e (k + 1)).symm.toLinearMap.comp (dD k) = (dC k).comp (e k).symm.toLinearMap := by
      intro k
      apply LinearMap.ext; intro y
      apply (e (k + 1)).injective
      change e (k + 1) ((e (k + 1)).symm (dD k y)) = e (k + 1) (dC k ((e k).symm y))
      rw [(e (k + 1)).apply_symm_apply]
      have h1 := LinearMap.congr_fun (he k) ((e k).symm y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h1
      exact h1.symm
    let inv := inducedCohomologyMap D C dD dC (fun k => (e k).symm.toLinearMap) he_inv j
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
    · intro x
      cases j with
      | zero => exact Subtype.ext ((e 0).symm_apply_apply x.1)
      | succ m =>
        refine Submodule.Quotient.induction_on _ x fun y => ?_
        exact congrArg Submodule.Quotient.mk (Subtype.ext ((e (m + 1)).symm_apply_apply y.1))
    · intro y
      cases j with
      | zero => exact Subtype.ext ((e 0).apply_symm_apply y.1)
      | succ m =>
        refine Submodule.Quotient.induction_on _ y fun x => ?_
        exact congrArg Submodule.Quotient.mk (Subtype.ext ((e (m + 1)).apply_symm_apply x.1))

/-- Exactness is preserved under degreewise linear equivalence of cochain complexes. -/
lemma isExactComplex_of_equiv {S : Type*} [CommRing S]
    (C D : ℕ → Type*)
    [∀ j, AddCommGroup (C j)] [∀ j, Module S (C j)]
    [∀ j, AddCommGroup (D j)] [∀ j, Module S (D j)]
    (dC : ∀ j, C j →ₗ[S] C (j + 1))
    (dD : ∀ j, D j →ₗ[S] D (j + 1))
    (e : ∀ j, C j ≃ₗ[S] D j)
    (he : ∀ j, (e (j + 1)).toLinearMap.comp (dC j) = (dD j).comp (e j).toLinearMap)
    (hC : IsExactComplex C dC) :
    IsExactComplex D dD := by
  constructor
  · rw [Submodule.eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker] at hy
    have h0 : (e 0).symm y ∈ LinearMap.ker (dC 0) := by
      rw [LinearMap.mem_ker]
      apply (e 1).injective
      have h1 := LinearMap.congr_fun (he 0) ((e 0).symm y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h1
      rw [h1, hy, map_zero]
    rw [hC.1, Submodule.mem_bot] at h0
    have := congrArg (e 0) h0
    simpa using this
  · intro j
    apply le_antisymm
    · intro y hy
      rw [LinearMap.mem_ker] at hy
      have hker : (e (j + 1)).symm y ∈ LinearMap.ker (dC (j + 1)) := by
        rw [LinearMap.mem_ker]
        apply (e (j + 2)).injective
        have h1 := LinearMap.congr_fun (he (j + 1)) ((e (j + 1)).symm y)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h1
        rw [h1, hy, map_zero]
      rw [hC.2 j] at hker
      obtain ⟨x, hx⟩ := hker
      refine ⟨e j x, ?_⟩
      have h1 := LinearMap.congr_fun (he j) x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
      rw [← h1, hx, LinearEquiv.apply_symm_apply]
    · rintro y ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      have h1 := LinearMap.congr_fun (he j) ((e j).symm z)
      have h2 := LinearMap.congr_fun (he (j + 1)) (dC j ((e j).symm z))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h1 h2
      rw [← h1, ← h2]
      have hd0 : dC (j + 1) (dC j ((e j).symm z)) = 0 := by
        have : dC j ((e j).symm z) ∈ LinearMap.ker (dC (j + 1)) := by
          rw [hC.2 j]; exact ⟨(e j).symm z, rfl⟩
        exact LinearMap.mem_ker.mp this
      rw [hd0, map_zero]

/-- Exactness of a finite direct product (`∀ i : I, E i j`) of exact complexes. -/
lemma isExactComplex_pi {S I : Type*} [CommRing S]
    (E : I → ℕ → Type*) [∀ i j, AddCommGroup (E i j)] [∀ i j, Module S (E i j)]
    (d : ∀ i j, E i j →ₗ[S] E i (j + 1))
    (hex : ∀ i, IsExactComplex (E i) (d i)) :
    IsExactComplex (fun j => ∀ i, E i j)
      (fun j =>
        { toFun := fun f i => d i j (f i)
          map_add' := fun f g => funext fun i => map_add (d i j) (f i) (g i)
          map_smul' := fun s f => funext fun i => map_smul (d i j) s (f i) }) := by
  constructor
  · rw [Submodule.eq_bot_iff]
    intro f hf
    rw [LinearMap.mem_ker] at hf
    funext i
    have hfi : f i ∈ LinearMap.ker (d i 0) := LinearMap.mem_ker.mpr (congrFun hf i)
    rwa [(hex i).1, Submodule.mem_bot] at hfi
  · intro j
    apply le_antisymm
    · intro f hf
      rw [LinearMap.mem_ker] at hf
      have hex_i : ∀ i, ∃ x : E i j, d i j x = f i := fun i => by
        have hfi : f i ∈ LinearMap.ker (d i (j + 1)) := LinearMap.mem_ker.mpr (congrFun hf i)
        rw [(hex i).2 j] at hfi
        exact hfi
      choose x hx using hex_i
      exact ⟨x, funext hx⟩
    · rintro _ ⟨f, rfl⟩
      rw [LinearMap.mem_ker]
      funext i
      have : d i j (f i) ∈ LinearMap.ker (d i (j + 1)) := by
        rw [(hex i).2 j]; exact ⟨f i, rfl⟩
      exact LinearMap.mem_ker.mp this

/-- Negated differential `j ↦ -(d j)`, kept polymorphic in `S` so custom `Module S` instances
are preserved when `S = ℤ`. -/
def negDiff {S : Type*} [CommRing S] (C : ℕ → Type*)
    [∀ j, AddCommGroup (C j)] [∀ j, Module S (C j)]
    (d : ∀ j, C j →ₗ[S] C (j + 1)) (j : ℕ) : C j →ₗ[S] C (j + 1) :=
  -(d j)

/-- Negating every differential of a cochain complex preserves cohomology in every degree `j`. -/
noncomputable def cohomologyEquivNeg {S : Type*} [CommRing S] (C : ℕ → Type*)
    [∀ j, AddCommGroup (C j)] [∀ j, Module S (C j)]
    (d : ∀ j, C j →ₗ[S] C (j + 1)) (j : ℕ) :
    Cohomology C (negDiff C d) j ≃ₗ[S] Cohomology C d j :=
  cohomologyEquivOfEquiv C C (negDiff C d) d
    (fun n => if Even n then LinearEquiv.refl S _ else LinearEquiv.neg S)
    (fun n => by
      apply LinearMap.ext; intro x
      by_cases hn : Even n
      · have hodd : ¬Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hn
        simp [negDiff, hn, hodd]
      · have hev : Even (n + 1) := by rwa [Nat.even_add_one]
        simp [negDiff, hn, hev]) j

/-- Pointwise differential on a finite direct product of cochain complexes, kept polymorphic
in `S` so `Pi.module` is preserved when `S = ℤ`. -/
def piDiff {S I : Type*} [CommRing S]
    (E : I → ℕ → Type*) [∀ i j, AddCommGroup (E i j)] [∀ i j, Module S (E i j)]
    (d : ∀ i j, E i j →ₗ[S] E i (j + 1)) (k : ℕ) :
    (∀ i, E i k) →ₗ[S] (∀ i, E i (k + 1)) where
  toFun f i := d i k (f i)
  map_add' f g := funext fun i => map_add (d i k) (f i) (g i)
  map_smul' s f := funext fun i => map_smul (d i k) s (f i)

/-- Cohomology of a finite direct product of cochain complexes equals the product of cohomologies. -/
noncomputable def cohomologyPiEquiv {S I : Type*} [CommRing S]
    (E : I → ℕ → Type*) [∀ i j, AddCommGroup (E i j)] [∀ i j, Module S (E i j)]
    (d : ∀ i j, E i j →ₗ[S] E i (j + 1)) (j : ℕ) :
    Cohomology (fun k => ∀ i, E i k)
      (fun k =>
        { toFun := fun f i => d i k (f i)
          map_add' := fun f g => funext fun i => map_add (d i k) (f i) (g i)
          map_smul' := fun s f => funext fun i => map_smul (d i k) s (f i) }) j ≃ₗ[S]
    (∀ i, Cohomology (E i) (d i) j) :=
  match j with
  | 0 =>
    { toFun := fun f i => ⟨f.1 i, LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp f.2) i)⟩
      invFun := fun g => ⟨fun i => (g i).1, LinearMap.mem_ker.mpr (funext fun i => LinearMap.mem_ker.mp (g i).2)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => funext fun _ => Subtype.ext rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | m + 1 =>
    let toF : LinearMap.ker
        ({ toFun := fun (f : ∀ i, E i (m + 1)) i => d i (m + 1) (f i)
           map_add' := fun f g => funext fun i => map_add (d i (m + 1)) (f i) (g i)
           map_smul' := fun s f => funext fun i => map_smul (d i (m + 1)) s (f i) } :
          (∀ i, E i (m + 1)) →ₗ[S] (∀ i, E i (m + 2))) →ₗ[S]
        (∀ i, Cohomology (E i) (d i) (m + 1)) :=
      { toFun := fun f i => Submodule.Quotient.mk
          ⟨f.1 i, LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp f.2) i)⟩
        map_add' := fun _ _ => funext fun _ => rfl
        map_smul' := fun _ _ => funext fun _ => rfl }
    have hker : (LinearMap.range _).comap (LinearMap.ker _).subtype ≤ LinearMap.ker toF := by
      rintro f ⟨g, hg⟩
      rw [LinearMap.mem_ker]
      funext i
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨g i, congrFun hg i⟩
    LinearEquiv.ofBijective (Submodule.liftQ _ toF hker) <| by
      constructor
      · intro q₁ q₂ hq
        obtain ⟨f₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
        obtain ⟨f₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
        rw [Submodule.Quotient.eq]
        have hex : ∀ i, ∃ g : E i m, d i m g = f₁.1 i - f₂.1 i := fun i => by
          have hi : (Submodule.Quotient.mk
              (⟨f₁.1 i, LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp f₁.2) i)⟩ :
                LinearMap.ker (d i (m + 1))) : Cohomology (E i) (d i) (m + 1)) =
              Submodule.Quotient.mk
                ⟨f₂.1 i, LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp f₂.2) i)⟩ :=
            congrFun hq i
          rw [Submodule.Quotient.eq] at hi
          exact hi
        choose g hg using hex
        exact ⟨g, funext hg⟩
      · intro q
        have hlift : ∀ i, ∃ x : LinearMap.ker (d i (m + 1)), Submodule.Quotient.mk x = q i :=
          fun i => Submodule.Quotient.mk_surjective _ (q i)
        choose x hx using hlift
        refine ⟨Submodule.Quotient.mk
          ⟨fun i => (x i).1, LinearMap.mem_ker.mpr (funext fun i => LinearMap.mem_ker.mp (x i).2)⟩,
          funext hx⟩

/-- Order isomorphism `P ≃o Q` induces a degreewise linear equivalence of constant `S`-cochain
complexes `(constPosetDiagram S P).cochainSpace ≃ₗ[S] (constPosetDiagram S Q).cochainSpace`. -/
noncomputable def constPosetCochainEquiv {S : Type*} [CommRing S] {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    ∀ j : ℕ, (constPosetDiagram S P).cochainSpace j ≃ₗ[S] (constPosetDiagram S Q).cochainSpace j
  | 0 => LinearEquiv.refl S S
  | k + 1 =>
    let eChain : StrictChainP P k ≃ StrictChainP Q k :=
      { toFun := fun c => ⟨fun i => e (c.1 i), fun _ _ h => e.strictMono (c.2 h)⟩
        invFun := fun c => ⟨fun i => e.symm (c.1 i), fun _ _ h => e.symm.strictMono (c.2 h)⟩
        left_inv := fun c => Subtype.ext (funext fun i => e.symm_apply_apply (c.1 i))
        right_inv := fun c => Subtype.ext (funext fun i => e.apply_symm_apply (c.1 i)) }
    { toFun := fun f c => f (eChain.symm c)
      invFun := fun g c => g (eChain c)
      left_inv := fun f => funext fun c => congrArg f (eChain.symm_apply_apply c)
      right_inv := fun g => funext fun c => congrArg g (eChain.apply_symm_apply c)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma constPosetCochainEquiv_comm {S : Type*} [CommRing S] {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) (j : ℕ) :
    (constPosetCochainEquiv (S := S) e (j + 1)).toLinearMap.comp ((constPosetDiagram S P).diff j) =
      ((constPosetDiagram S Q).diff j).comp (constPosetCochainEquiv (S := S) e j).toLinearMap := by
  cases j with
  | zero => apply LinearMap.ext; intro a; funext c; rfl
  | succ k => apply LinearMap.ext; intro f; funext c; rfl

/-- Restriction cochain map `(constPosetDiagram S P) → (constPosetDiagram S Q)` induced by a
strictly monotone map `f : Q → P`. -/
def constPosetRes {S : Type*} [CommRing S] {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : Q → P) (hf : StrictMono f) :
    ∀ j : ℕ, (constPosetDiagram S P).cochainSpace j →ₗ[S] (constPosetDiagram S Q).cochainSpace j
  | 0 => LinearMap.id
  | _ + 1 =>
    { toFun := fun g c => g ⟨fun l => f (c.1 l), fun _ _ h => hf (c.2 h)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma constPosetRes_comm {S : Type*} [CommRing S] {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : Q → P) (hf : StrictMono f) (j : ℕ) :
    (constPosetRes (S := S) f hf (j + 1)).comp ((constPosetDiagram S P).diff j) =
      ((constPosetDiagram S Q).diff j).comp (constPosetRes (S := S) f hf j) := by
  cases j <;> (apply LinearMap.ext; intro g; funext c; rfl)

/-- Restricted differential on `K j = LinearMap.ker (p j)` for a cochain map `p : C^• → Q^•`. -/
def kerDiff {S : Type*} [CommRing S] (C Q : ℕ → Type*)
    [∀ j, AddCommGroup (C j)] [∀ j, Module S (C j)]
    [∀ j, AddCommGroup (Q j)] [∀ j, Module S (Q j)]
    (dC : ∀ j, C j →ₗ[S] C (j + 1)) (dQ : ∀ j, Q j →ₗ[S] Q (j + 1))
    (p : ∀ j, C j →ₗ[S] Q j)
    (hp_comm : ∀ j, (p (j + 1)).comp (dC j) = (dQ j).comp (p j))
    (j : ℕ) : LinearMap.ker (p j) →ₗ[S] LinearMap.ker (p (j + 1)) where
  toFun x := ⟨dC j x.1, by
    rw [LinearMap.mem_ker]
    have h1 := LinearMap.congr_fun (hp_comm j) x.1
    simp only [LinearMap.comp_apply] at h1
    rw [h1, LinearMap.mem_ker.mp x.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add (dC j) x.1 y.1)
  map_smul' s x := Subtype.ext (map_smul (dC j) s x.1)

/-- For a surjective cochain map `p : C^• ↠ Q^•` onto an exact complex `Q^•`, the kernel complex
`ker p` has cohomology canonically `S`-linearly isomorphic to `Cohomology C dC`. -/
noncomputable def cohomologyEquivKerOfSurjExact {S : Type*} [CommRing S]
    (C Q : ℕ → Type*) [∀ j, AddCommGroup (C j)] [∀ j, Module S (C j)]
    [∀ j, AddCommGroup (Q j)] [∀ j, Module S (Q j)]
    (dC : ∀ j, C j →ₗ[S] C (j + 1)) (dQ : ∀ j, Q j →ₗ[S] Q (j + 1))
    (hdC : ∀ j, (dC (j + 1)).comp (dC j) = 0)
    (p : ∀ j, C j →ₗ[S] Q j)
    (hp_comm : ∀ j, (p (j + 1)).comp (dC j) = (dQ j).comp (p j))
    (hp_surj : ∀ j, Function.Surjective (p j))
    (hQ : IsExactComplex Q dQ) (j : ℕ) :
    Cohomology (fun j => LinearMap.ker (p j)) (kerDiff C Q dC dQ p hp_comm) j ≃ₗ[S]
      Cohomology C dC j :=
  LinearEquiv.ofBijective _ (isQuasiIso_of_ses_exact_right
    (fun j => LinearMap.ker (p j)) C Q (kerDiff C Q dC dQ p hp_comm) dC dQ hdC
    (fun j => (LinearMap.ker (p j)).subtype) p
    (fun _ => rfl) hp_comm (fun _ => Subtype.val_injective) hp_surj
    (fun j => by ext x; simp) hQ j)

/-- Kernel submodule `ker (constPosetRes f hf j)` kept polymorphic in `S` so `instModuleCochainSpace`
is preserved when `S = ℤ`. -/
def constPosetResKer {S : Type*} [CommRing S] {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : Q → P) (hf : StrictMono f) (j : ℕ) : Submodule S ((constPosetDiagram S P).cochainSpace j) :=
  LinearMap.ker (constPosetRes (S := S) f hf j)

lemma mem_constPosetResKer {S : Type*} [CommRing S] {P Q : Type} [PartialOrder P] [PartialOrder Q]
    {f : Q → P} {hf : StrictMono f} {j : ℕ} {x : (constPosetDiagram S P).cochainSpace j} :
    x ∈ constPosetResKer (S := S) f hf j ↔ constPosetRes (S := S) f hf j x = 0 :=
  Iff.rfl

/-- Restricted differential on `constPosetResKer f hf`. -/
def constPosetResKerDiff {S : Type*} [CommRing S] {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : Q → P) (hf : StrictMono f) (j : ℕ) :
    constPosetResKer (S := S) f hf j →ₗ[S] constPosetResKer (S := S) f hf (j + 1) :=
  kerDiff (constPosetDiagram S P).cochainSpace (constPosetDiagram S Q).cochainSpace
    (constPosetDiagram S P).diff (constPosetDiagram S Q).diff
    (constPosetRes (S := S) f hf) (constPosetRes_comm (S := S) f hf) j

/-- When `constPosetRes f hf` is surjective onto an exact `constPosetDiagram S Q`, the kernel
complex `constPosetResKer f hf` is quasi-isomorphic to `constPosetDiagram S P`. -/
noncomputable def cohomologyEquivResKer {S : Type*} [CommRing S] {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : Q → P) (hf : StrictMono f)
    (hsurj : ∀ j, Function.Surjective (constPosetRes (S := S) f hf j))
    (hQ : IsExactComplex (constPosetDiagram S Q).cochainSpace (constPosetDiagram S Q).diff)
    (j : ℕ) :
    Cohomology (fun j => constPosetResKer (S := S) f hf j) (constPosetResKerDiff (S := S) f hf) j ≃ₗ[S]
      Cohomology (constPosetDiagram S P).cochainSpace (constPosetDiagram S P).diff j :=
  cohomologyEquivKerOfSurjExact (constPosetDiagram S P).cochainSpace (constPosetDiagram S Q).cochainSpace
    (constPosetDiagram S P).diff (constPosetDiagram S Q).diff
    (constPosetDiagram S P).diff_comp_diff (constPosetRes (S := S) f hf)
    (constPosetRes_comm (S := S) f hf) hsurj hQ j

/-- Adapt `Module ℤ` instances on a `ℤ`-linear equivalence (since `Module ℤ` is a subsingleton). -/
def linearEquivIntOfEq {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {m₁ m₂ : Module ℤ M} {n₁ n₂ : Module ℤ N}
    (e : @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ M N _ _ m₁ n₁) :
    @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ M N _ _ m₂ n₂ :=
  (Subsingleton.elim m₁ m₂) ▸ (Subsingleton.elim n₁ n₂) ▸ e

/-- Cohomology of a product of negated-differential complexes is isomorphic to the product of
cohomologies of the original complexes, kept polymorphic in `S` so `S = ℤ` avoids any
`AddCommGroup.toIntModule` instance clash. -/
noncomputable def cohomologyPiNegEquiv {S I : Type*} [CommRing S]
    (E : I → ℕ → Type*) [∀ i j, AddCommGroup (E i j)] [∀ i j, Module S (E i j)]
    (d : ∀ i j, E i j →ₗ[S] E i (j + 1)) (j : ℕ) :
    Cohomology (fun k => ∀ i, E i k) (piDiff E (fun i => negDiff (E i) (d i))) j ≃ₗ[S]
      (∀ i, Cohomology (E i) (d i) j) :=
  (cohomologyPiEquiv E (fun i => negDiff (E i) (d i)) j).trans
    (LinearEquiv.piCongrRight fun i => cohomologyEquivNeg (E i) (d i) j)

lemma subsingleton_cohomologyPiNeg {S I : Type*} [CommRing S]
    (E : I → ℕ → Type*) [∀ i j, AddCommGroup (E i j)] [∀ i j, Module S (E i j)]
    (d : ∀ i j, E i j →ₗ[S] E i (j + 1)) (j : ℕ)
    (h : ∀ i, Subsingleton (Cohomology (E i) (d i) j)) :
    Subsingleton (Cohomology (fun k => ∀ i, E i k) (piDiff E (fun i => negDiff (E i) (d i))) j) :=
  @Function.Injective.subsingleton _ _ (cohomologyPiNegEquiv E d j)
    (cohomologyPiNegEquiv E d j).injective (@Pi.instSubsingleton _ _ h)

noncomputable def cohomologyPiNegEquivOfEquiv {S I : Type*} [CommRing S]
    (E : I → ℕ → Type*) [∀ i j, AddCommGroup (E i j)] [∀ i j, Module S (E i j)]
    (d : ∀ i j, E i j →ₗ[S] E i (j + 1)) (j : ℕ)
    (F : I → Type*) [∀ i, AddCommGroup (F i)] [∀ i, Module S (F i)]
    (e : ∀ i, Cohomology (E i) (d i) j ≃ₗ[S] F i) :
    Cohomology (fun k => ∀ i, E i k) (piDiff E (fun i => negDiff (E i) (d i))) j ≃ₗ[S]
      (∀ i, F i) :=
  (cohomologyPiNegEquiv E d j).trans (LinearEquiv.piCongrRight e)

/-! ## Section 2: Open Partition Poset `OpenPart m`, Upper Intervals, and Integral Cohomology -/

/-- The open partition poset `Π_m \ {⊥, ⊤}` (`P_m` in Section 5.1 of `paper.tex`). -/
abbrev OpenPart (m : ℕ) := {ρ : SetPart m // ρ ≠ ⊥ ∧ ρ ≠ ⊤}

/-- The open upper interval `(π, ⊤) = {ρ : SetPart r // π < ρ ∧ ρ < ⊤}`. -/
abbrev OpenUpper {r : ℕ} (π : SetPart r) := {ρ : SetPart r // π < ρ ∧ ρ < ⊤}

/-- Helper: `ρ = ⊥` in `SetPart m` iff `ρ.parts.card = m` (every block is a singleton). -/
lemma eq_bot_iff_parts_card_eq {m : ℕ} (ρ : SetPart m) :
    ρ = ⊥ ↔ ρ.parts.card = m := by
  constructor
  · rintro rfl
    rw [Finpartition.card_bot, Finset.card_fin]
  · intro hcard
    have hall1 : ∀ B ∈ ρ.parts, B.card = 1 := by
      have hpos : ∀ B ∈ ρ.parts, 1 ≤ B.card := fun B hB =>
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (ρ.ne_bot hB))
      have hsum : ∑ B ∈ ρ.parts, B.card = m := by
        have hbi : ρ.parts.biUnion id = Finset.univ := by
          ext a; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
          exact ρ.exists_mem (Finset.mem_univ a)
        change ∑ B ∈ ρ.parts, (id B).card = m
        rw [← Finset.card_biUnion (fun B₁ hB₁ B₂ hB₂ hne => ρ.supIndep.pairwiseDisjoint hB₁ hB₂ hne),
          hbi, Finset.card_fin]
      intro B hB
      by_contra hne1
      have hge2 : 2 ≤ B.card := by have := hpos B hB; omega
      have hsum_ge : ρ.parts.card + 1 ≤ ∑ C ∈ ρ.parts, C.card := by
        rw [← Finset.add_sum_erase _ _ hB]
        have hrest : (ρ.parts.erase B).card ≤ ∑ C ∈ ρ.parts.erase B, C.card := by
          calc (ρ.parts.erase B).card = ∑ _ ∈ ρ.parts.erase B, 1 := by simp
            _ ≤ ∑ C ∈ ρ.parts.erase B, C.card := Finset.sum_le_sum fun C hC => hpos C (Finset.mem_of_mem_erase hC)
        rw [Finset.card_erase_of_mem hB] at hrest
        have hcp : 1 ≤ ρ.parts.card := Finset.card_pos.mpr ⟨B, hB⟩
        omega
      omega
    apply Finpartition.ext; ext B
    rw [Finpartition.parts_bot]
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · intro hB
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hall1 B hB)
      exact ⟨a, ha.symm⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨C, hC, haC⟩ := ρ.exists_mem (Finset.mem_univ a)
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (hall1 C hC)
      rw [hb, Finset.mem_singleton] at haC
      subst haC; rwa [← hb]

/-- **Order isomorphism `OpenUpper π ≃o OpenPart π.parts.card`** for ANY `π : SetPart r`! -/
noncomputable def openUpperEquivOpenPart {r : ℕ} (π : SetPart r) :
    OpenUpper π ≃o OpenPart π.parts.card := by
  let e : π.parts ≃ Fin π.parts.card := Fintype.equivFinOfCardEq (Fintype.card_coe π.parts)
  -- Forward map: a coarsening `ρ` of `π` corresponds to grouping the blocks of `π` inside each block of `ρ`!
  let toSetPart : {ρ : SetPart r // π ≤ ρ} → SetPart π.parts.card := fun ⟨ρ, hle⟩ =>
    { parts := ρ.parts.image (fun C => Finset.univ.filter fun j : Fin π.parts.card => (e.symm j).1 ⊆ C)
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A₁ hA₁ A₂ hA₂ hne
        obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hA₁
        obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hA₂
        have hCne : C₁ ≠ C₂ := fun h => hne (by subst h; rfl)
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (π.ne_bot (e.symm j).2)
        exact Finset.disjoint_left.mp (ρ.supIndep.pairwiseDisjoint hC₁ hC₂ hCne) (h1 ha) (h2 ha)
      sup_parts := by
        ext j
        simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, id_eq, iff_true]
        obtain ⟨C, hC, hsub⟩ := hle (e.symm j).2
        exact ⟨Finset.univ.filter (fun j' => (e.symm j').1 ⊆ C), ⟨C, hC, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩⟩
      bot_notMem := by
        intro hmem
        obtain ⟨C, hC, hCeq⟩ := Finset.mem_image.mp hmem
        obtain ⟨a, haC⟩ := Finset.nonempty_iff_ne_empty.mpr (ρ.ne_bot hC)
        obtain ⟨B, hB, haB⟩ := π.exists_mem (Finset.mem_univ a)
        obtain ⟨C', hC', hBC'⟩ := hle hB
        have hCC' : C' = C := ρ.eq_of_mem_parts hC' hC (hBC' haB) haC
        have hj : e ⟨B, hB⟩ ∈ Finset.univ.filter (fun j : Fin π.parts.card => (e.symm j).1 ⊆ C) := by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          simpa [hCC'] using hBC'
        rw [hCeq] at hj
        exact Finset.notMem_empty _ hj }
  -- Inverse map: a partition `σ` of `Fin π.parts.card` lifts to a coarsening of `π` by unioning blocks!
  let fromSetPart : SetPart π.parts.card → SetPart r := fun σ =>
    { parts := σ.parts.image (fun D => D.biUnion (fun j => (e.symm j).1))
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A₁ hA₁ A₂ hA₂ hne
        obtain ⟨D₁, hD₁, rfl⟩ := Finset.mem_image.mp hA₁
        obtain ⟨D₂, hD₂, rfl⟩ := Finset.mem_image.mp hA₂
        have hDne : D₁ ≠ D₂ := fun h => hne (by subst h; rfl)
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        obtain ⟨j₁, hj₁, haj₁⟩ := Finset.mem_biUnion.mp ha₁
        obtain ⟨j₂, hj₂, haj₂⟩ := Finset.mem_biUnion.mp ha₂
        have hj : j₁ = j₂ := e.symm.injective (Subtype.ext
          (π.eq_of_mem_parts (e.symm j₁).2 (e.symm j₂).2 haj₁ haj₂))
        exact Finset.disjoint_left.mp (σ.supIndep.pairwiseDisjoint hD₁ hD₂ hDne) hj₁ (hj ▸ hj₂)
      sup_parts := by
        ext a
        simp only [Finset.mem_sup, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
        obtain ⟨B, hB, haB⟩ := π.exists_mem (Finset.mem_univ a)
        obtain ⟨D, hD, hjD⟩ := σ.exists_mem (Finset.mem_univ (e ⟨B, hB⟩))
        exact ⟨D.biUnion (fun j => (e.symm j).1), ⟨D, hD, rfl⟩,
          Finset.mem_biUnion.mpr ⟨e ⟨B, hB⟩, hjD, by simpa using haB⟩⟩
      bot_notMem := by
        intro hmem
        obtain ⟨D, hD, hDeq⟩ := Finset.mem_image.mp hmem
        obtain ⟨j, hjD⟩ := Finset.nonempty_iff_ne_empty.mpr (σ.ne_bot hD)
        obtain ⟨a, haj⟩ := Finset.nonempty_iff_ne_empty.mpr (π.ne_bot (e.symm j).2)
        have ha : a ∈ D.biUnion (fun j => (e.symm j).1) := Finset.mem_biUnion.mpr ⟨j, hjD, haj⟩
        rw [hDeq] at ha
        exact Finset.notMem_empty _ ha }
  have hpi_le : ∀ σ : SetPart π.parts.card, π ≤ fromSetPart σ := by
    intro σ B hB
    obtain ⟨D, hD, hjD⟩ := σ.exists_mem (Finset.mem_univ (e ⟨B, hB⟩))
    refine ⟨D.biUnion (fun j => (e.symm j).1), Finset.mem_image.mpr ⟨D, hD, rfl⟩, ?_⟩
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨e ⟨B, hB⟩, hjD, by simpa using ha⟩
  have hleft : ∀ ρ : {ρ : SetPart r // π ≤ ρ}, fromSetPart (toSetPart ρ) = ρ.1 := by
    rintro ⟨ρ, hle⟩
    apply Finpartition.ext; ext C
    simp only [fromSetPart, toSetPart, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨C', hC', rfl⟩, rfl⟩
      have heq : (Finset.univ.filter fun j : Fin π.parts.card => (e.symm j).1 ⊆ C').biUnion
          (fun j => (e.symm j).1) = C' := by
        ext a
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hsub, ha⟩; exact hsub ha
        · intro ha
          obtain ⟨B, hB, haB⟩ := π.exists_mem (Finset.mem_univ a)
          obtain ⟨C'', hC'', hBC''⟩ := hle hB
          have hCC : C'' = C' := ρ.eq_of_mem_parts hC'' hC' (hBC'' haB) ha
          exact ⟨e ⟨B, hB⟩, by simpa [hCC] using hBC'', by simpa using haB⟩
      rwa [heq]
    · intro hC
      refine ⟨Finset.univ.filter (fun j : Fin π.parts.card => (e.symm j).1 ⊆ C), ⟨C, hC, rfl⟩, ?_⟩
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hsub, ha⟩; exact hsub ha
      · intro ha
        obtain ⟨B, hB, haB⟩ := π.exists_mem (Finset.mem_univ a)
        obtain ⟨C'', hC'', hBC''⟩ := hle hB
        have hCC : C'' = C := ρ.eq_of_mem_parts hC'' hC (hBC'' haB) ha
        exact ⟨e ⟨B, hB⟩, by simpa [hCC] using hBC'', by simpa using haB⟩
  have hright : ∀ σ : SetPart π.parts.card, toSetPart ⟨fromSetPart σ, hpi_le σ⟩ = σ := by
    intro σ
    apply Finpartition.ext; ext D
    simp only [toSetPart, fromSetPart, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨D', hD', rfl⟩, rfl⟩
      have heq : (Finset.univ.filter fun j : Fin π.parts.card =>
          (e.symm j).1 ⊆ D'.biUnion (fun j' => (e.symm j').1)) = D' := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hsub
          obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (π.ne_bot (e.symm j).2)
          obtain ⟨j', hj', haj'⟩ := Finset.mem_biUnion.mp (hsub ha)
          have hjj : j = j' := e.symm.injective (Subtype.ext
            (π.eq_of_mem_parts (e.symm j).2 (e.symm j').2 ha haj'))
          rwa [hjj]
        · intro hj a ha; exact Finset.mem_biUnion.mpr ⟨j, hj, ha⟩
      rwa [heq]
    · intro hD
      refine ⟨D.biUnion (fun j => (e.symm j).1), ⟨D, hD, rfl⟩, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hsub
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (π.ne_bot (e.symm j).2)
        obtain ⟨j', hj', haj'⟩ := Finset.mem_biUnion.mp (hsub ha)
        have hjj : j = j' := e.symm.injective (Subtype.ext
          (π.eq_of_mem_parts (e.symm j).2 (e.symm j').2 ha haj'))
        rwa [hjj]
      · intro hj a ha; exact Finset.mem_biUnion.mpr ⟨j, hj, ha⟩
  have hmono_to : ∀ {ρ₁ ρ₂ : {ρ : SetPart r // π ≤ ρ}}, ρ₁.1 ≤ ρ₂.1 → toSetPart ρ₁ ≤ toSetPart ρ₂ := by
    rintro ⟨ρ₁, h₁⟩ ⟨ρ₂, h₂⟩ hle A hA
    obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨C₂, hC₂, hC₁₂⟩ := hle hC₁
    refine ⟨Finset.univ.filter (fun j => (e.symm j).1 ⊆ C₂), Finset.mem_image.mpr ⟨C₂, hC₂, rfl⟩, ?_⟩
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, hj.2.trans hC₁₂⟩
  have hmono_from : ∀ {σ₁ σ₂ : SetPart π.parts.card}, σ₁ ≤ σ₂ → fromSetPart σ₁ ≤ fromSetPart σ₂ := by
    intro σ₁ σ₂ hle A hA
    obtain ⟨D₁, hD₁, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨D₂, hD₂, hD₁₂⟩ := hle hD₁
    refine ⟨D₂.biUnion (fun j => (e.symm j).1), Finset.mem_image.mpr ⟨D₂, hD₂, rfl⟩, ?_⟩
    intro a ha
    obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_biUnion.mpr ⟨j, hD₁₂ hj, haj⟩
  -- Note `toSetPart` maps `π ↦ ⊥` and `⊤ ↦ ⊤`!
  have hbot_eq : toSetPart ⟨π, le_refl π⟩ = ⊥ := by
    apply le_antisymm _ bot_le
    rw [← hright ⊥]
    exact hmono_to (ρ₁ := ⟨π, le_refl π⟩) (ρ₂ := ⟨fromSetPart ⊥, hpi_le ⊥⟩) (hpi_le ⊥)
  have htop_eq : ∀ ρ : {ρ : SetPart r // π ≤ ρ}, toSetPart ρ = ⊤ ↔ ρ.1 = ⊤ := fun ρ => by
    constructor
    · intro h
      have := congrArg fromSetPart h
      rw [hleft ρ] at this
      rw [this]
      apply le_antisymm le_top
      change (⟨⊤, le_top⟩ : {ρ : SetPart r // π ≤ ρ}).1 ≤ fromSetPart ⊤
      rw [← hleft ⟨⊤, le_top⟩]
      exact hmono_from le_top
    · intro h
      apply le_antisymm le_top
      rw [← hright ⊤]
      exact hmono_to (ρ₁ := ⟨fromSetPart ⊤, hpi_le ⊤⟩) (ρ₂ := ρ) (by rw [h]; exact le_top)
  have hbot_iff : ∀ ρ : {ρ : SetPart r // π ≤ ρ}, toSetPart ρ = ⊥ ↔ ρ.1 = π := fun ρ => by
    constructor
    · intro h
      have h1 := congrArg fromSetPart (h.trans hbot_eq.symm)
      rw [hleft ρ, hleft ⟨π, le_refl π⟩] at h1
      exact h1
    · intro h; rcases ρ with ⟨ρ, hρ⟩; dsimp only at h; subst h; exact hbot_eq
  refine
    { toFun := fun ρ => ⟨toSetPart ⟨ρ.1, ρ.2.1.le⟩,
        fun h => ρ.2.1.ne' ((hbot_iff ⟨ρ.1, ρ.2.1.le⟩).mp h),
        fun h => ρ.2.2.ne ((htop_eq ⟨ρ.1, ρ.2.1.le⟩).mp h)⟩
      invFun := fun σ => ⟨fromSetPart σ.1,
        lt_of_le_of_ne (hpi_le σ.1) (fun h => σ.2.1 (by
          rw [← hright σ.1]
          exact (hbot_iff ⟨fromSetPart σ.1, hpi_le σ.1⟩).mpr h.symm)),
        lt_of_le_of_ne le_top (fun h => σ.2.2 (by
          rw [← hright σ.1]
          exact (htop_eq ⟨fromSetPart σ.1, hpi_le σ.1⟩).mpr h))⟩
      left_inv := fun ρ => Subtype.ext (hleft ⟨ρ.1, ρ.2.1.le⟩)
      right_inv := fun σ => Subtype.ext (hright σ.1)
      map_rel_iff' := by
        intro ρ₁ ρ₂
        constructor
        · intro h
          have h' : toSetPart ⟨ρ₁.1, ρ₁.2.1.le⟩ ≤ toSetPart ⟨ρ₂.1, ρ₂.2.1.le⟩ := h
          have := hmono_from h'
          rw [hleft ⟨ρ₁.1, ρ₁.2.1.le⟩, hleft ⟨ρ₂.1, ρ₂.2.1.le⟩] at this
          exact this
        · intro h; exact hmono_to (ρ₁ := ⟨ρ₁.1, ρ₁.2.1.le⟩) (ρ₂ := ⟨ρ₂.1, ρ₂.2.1.le⟩) h }

set_option maxHeartbeats 600000 in
/-- **Self-contained integral cohomology of `OpenPart m = Π_m \ {⊥, ⊤}` (`m ≥ 2`)**
(proved unconditionally over `ℤ` via atom removal + `poset_contractible_of_retraction`!):
- `H^j(OpenPart m; ℤ) = 0` for all `j ≠ m - 2`, and
- `H^{m - 2}(OpenPart m; ℤ) ≃ₗ[ℤ] (Fin (m - 1).factorial → ℤ)`. -/
theorem openPart_int_cohomology :
    ∀ (m : ℕ), 2 ≤ m →
      (∀ j : ℕ, j ≠ m - 2 →
        Subsingleton (@Cohomology ℤ _ (constPosetDiagram ℤ (OpenPart m)).cochainSpace _
          (instModuleCochainSpace _) (constPosetDiagram ℤ (OpenPart m)).diff j)) ∧
      Nonempty (@Cohomology ℤ _ (constPosetDiagram ℤ (OpenPart m)).cochainSpace _
          (instModuleCochainSpace _) (constPosetDiagram ℤ (OpenPart m)).diff (m - 2) ≃ₗ[ℤ]
        (Fin (m - 1).factorial → ℤ)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm2 : m = 2
    · -- Base case `m = 2`: `OpenPart 2` is empty!
      subst hm2
      have hemp : IsEmpty (OpenPart 2) := ⟨fun ⟨ρ, hbot, htop⟩ => by
        have hpos : 1 ≤ ρ.parts.card := by
          obtain ⟨B, hB, _⟩ := ρ.exists_mem (Finset.mem_univ (0 : Fin 2))
          exact Finset.card_pos.mpr ⟨B, hB⟩
        have hle : ρ.parts.card ≤ 2 := by
          have := Finpartition.card_parts_le_card ρ; simpa using this
        have h1 : ρ.parts.card ≠ 1 := fun h => htop ((eq_top_iff_parts_card_eq_one (by omega) ρ).mpr h)
        have h2 : ρ.parts.card ≠ 2 := fun h => hbot ((eq_bot_iff_parts_card_eq ρ).mpr h)
        omega⟩
      have hchain_emp : ∀ k : ℕ, IsEmpty (StrictChainP (OpenPart 2) k) :=
        fun k => ⟨fun c => hemp.false (c.1 0)⟩
      constructor
      · intro j hj
        cases j with
        | zero => exact absurd rfl hj
        | succ k =>
          have _ : IsEmpty (StrictChainP (OpenPart 2) k) := hchain_emp k
          have _ : Subsingleton ((constPosetDiagram ℤ (OpenPart 2)).cochainSpace (k + 1)) :=
            show Subsingleton (StrictChainP (OpenPart 2) k → ℤ) from inferInstance
          infer_instance
      · refine ⟨?_⟩
        have _ : IsEmpty (StrictChainP (OpenPart 2) 0) := hchain_emp 0
        have hker : LinearMap.ker ((constPosetDiagram ℤ (OpenPart 2)).diff 0) = ⊤ := by
          rw [Submodule.eq_top_iff']
          intro a; rw [LinearMap.mem_ker]; funext c; exact (hchain_emp 0).elim c
        exact
          { toFun := fun x _ => x.1
            invFun := fun f => ⟨f ⟨0, by decide⟩, by rw [hker]; trivial⟩
            left_inv := fun x => Subtype.ext rfl
            right_inv := fun f => funext fun i => by fin_cases i; rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
    · -- Inductive step `m ≥ 3`: write `m = (m - 1) + 1` with `2 ≤ m - 1`!
      have hm3 : 3 ≤ m := by omega
      have hlast_ne : ∀ i : Fin (m - 1), (⟨i.1, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ :=
        fun i h => by have := congrArg Fin.val h; dsimp at this; omega
      -- Define the coatom `τ₀ = {{0, …, m - 2}, {m - 1}} : OpenPart m`!
      let A₀ : Finset (Fin m) := Finset.univ.erase ⟨m - 1, by omega⟩
      let B₀ : Finset (Fin m) := {⟨m - 1, by omega⟩}
      have hA₀_ne : A₀ ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
        ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩⟩
      have hAB_disj : Disjoint A₀ B₀ := by simp [A₀, B₀]
      have hAB_ne : A₀ ≠ B₀ := fun h => Finset.disjoint_left.mp hAB_disj
        (Finset.nonempty_iff_ne_empty.mpr hA₀_ne).choose_spec
        (h ▸ (Finset.nonempty_iff_ne_empty.mpr hA₀_ne).choose_spec)
      let τ₀_sp : SetPart m :=
        { parts := {A₀, B₀}
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro X hX Y hY hXY
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
            rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
            · exact absurd rfl hXY
            · exact hAB_disj
            · exact hAB_disj.symm
            · exact absurd rfl hXY
          sup_parts := by
            ext x
            simp only [Finset.mem_sup, Finset.mem_insert, Finset.mem_singleton, id_eq,
              Finset.mem_univ, iff_true]
            by_cases hx : x = ⟨m - 1, by omega⟩
            · exact ⟨B₀, Or.inr rfl, by simp [B₀, hx]⟩
            · exact ⟨A₀, Or.inl rfl, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩⟩
          bot_notMem := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hA₀_ne.symm, (Finset.singleton_ne_empty _).symm⟩ }
      have hτ₀_card : τ₀_sp.parts.card = 2 := Finset.card_pair hAB_ne
      let τ₀ : OpenPart m := ⟨τ₀_sp,
        fun h => by rw [eq_bot_iff_parts_card_eq] at h; omega,
        fun h => by rw [eq_top_iff_parts_card_eq_one (by omega)] at h; omega⟩
      -- Define the `m - 1` atoms `a i : OpenPart m` merging `{i, m - 1}`!
      let atomSP : Fin (m - 1) → SetPart m := fun i =>
        let P_i : Finset (Fin m) := {⟨i.1, by omega⟩, ⟨m - 1, by omega⟩}
        let rest : Finset (Fin m) := (Finset.univ.erase ⟨i.1, by omega⟩).erase ⟨m - 1, by omega⟩
        { parts := insert P_i (rest.image (fun x => ({x} : Finset (Fin m))))
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro X hX Y hY hXY
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hX hY
            rcases hX with rfl | ⟨x, hx, rfl⟩ <;> rcases hY with rfl | ⟨y, hy, rfl⟩
            · exact absurd rfl hXY
            · simp only [rest, Finset.mem_erase] at hy
              change Disjoint P_i {y}
              rw [Finset.disjoint_singleton_right]
              simp [P_i, hy.1, hy.2.1]
            · simp only [rest, Finset.mem_erase] at hx
              change Disjoint {x} P_i
              rw [Finset.disjoint_singleton_left]
              simp [P_i, hx.1, hx.2.1]
            · change Disjoint {x} {y}
              rw [Finset.disjoint_singleton]
              exact fun h => hXY (by subst h; rfl)
          sup_parts := by
            ext x
            simp only [Finset.mem_sup, Finset.mem_insert, Finset.mem_image, id_eq,
              Finset.mem_univ, iff_true]
            by_cases hx1 : x = ⟨i.1, by omega⟩
            · exact ⟨P_i, Or.inl rfl, by simp [P_i, hx1]⟩
            · by_cases hx2 : x = ⟨m - 1, by omega⟩
              · exact ⟨P_i, Or.inl rfl, by simp [P_i, hx2]⟩
              · exact ⟨{x}, Or.inr ⟨x, Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ _⟩⟩, rfl⟩,
                  Finset.mem_singleton_self x⟩
          bot_notMem := by
            simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
            refine ⟨Ne.symm (Finset.insert_ne_empty _ _), fun x _ h => Finset.singleton_ne_empty x h⟩ }
      have hatom_card : ∀ i : Fin (m - 1), (atomSP i).parts.card = m - 1 := fun i => by
        let P_i : Finset (Fin m) := {⟨i.1, by omega⟩, ⟨m - 1, by omega⟩}
        let rest : Finset (Fin m) := (Finset.univ.erase ⟨i.1, by omega⟩).erase ⟨m - 1, by omega⟩
        have hPnot : P_i ∉ rest.image (fun x => ({x} : Finset (Fin m))) := by
          rw [Finset.mem_image]; rintro ⟨x, _, hx⟩
          have hc := congrArg Finset.card hx
          rw [Finset.card_singleton, Finset.card_pair (hlast_ne i)] at hc
          omega
        change (insert P_i (rest.image (fun x => ({x} : Finset (Fin m))))).card = m - 1
        rw [Finset.card_insert_of_notMem hPnot,
          Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h)]
        have hrest_card : rest.card = m - 2 := by
          dsimp only [rest]
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(hlast_ne i).symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
          omega
        omega
      let a : Fin (m - 1) → OpenPart m := fun i => ⟨atomSP i,
        fun h => by rw [eq_bot_iff_parts_card_eq, hatom_card i] at h; omega,
        fun h => by rw [eq_top_iff_parts_card_eq_one (by omega), hatom_card i] at h; omega⟩
      have ha_inj : Function.Injective a := fun i₁ i₂ h => by
        have hp : ({⟨i₁.1, by omega⟩, ⟨m - 1, by omega⟩} : Finset (Fin m)) ∈ (atomSP i₂).parts := by
          have := congrArg (fun x : OpenPart m => x.1.parts) h
          rw [← this]; exact Finset.mem_insert_self _ _
        simp only [atomSP, Finset.mem_insert, Finset.mem_image] at hp
        rcases hp with heq | ⟨x, _, hx⟩
        · have hm1 : (⟨i₁.1, by omega⟩ : Fin m) ∈ ({⟨i₂.1, by omega⟩, ⟨m - 1, by omega⟩} : Finset (Fin m)) := by
            rw [← heq]; exact Finset.mem_insert_self _ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
          rcases hm1 with h1 | h2
          · exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h1)
          · exact absurd h2 (hlast_ne i₁)
        · have hc := congrArg Finset.card hx
          rw [Finset.card_singleton, Finset.card_pair (hlast_ne i₁)] at hc
          omega
      have ha_minimal : ∀ (i : Fin (m - 1)) (ρ : OpenPart m), ¬(ρ < a i) := fun i ρ hlt => by
        have hgt := setPart_card_lt_of_lt hlt
        rw [hatom_card i] at hgt
        have hle : ρ.1.parts.card ≤ m := by
          have := Finpartition.card_parts_le_card ρ.1; simpa using this
        have heq : ρ.1.parts.card = m := by omega
        exact ρ.2.1 ((eq_bot_iff_parts_card_eq ρ.1).mpr heq)
      have ha_ne_τ₀ : ∀ i : Fin (m - 1), τ₀ ≠ a i := fun i h => by
        have hmem : ({⟨m - 1, by omega⟩} : Finset (Fin m)) ∈ (atomSP i).parts := by
          have := congrArg (fun x : OpenPart m => x.1.parts) h
          rw [← this]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hpair : ({⟨i.1, by omega⟩, ⟨m - 1, by omega⟩} : Finset (Fin m)) ∈ (atomSP i).parts :=
          Finset.mem_insert_self _ _
        have heq := (atomSP i).eq_of_mem_parts hmem hpair (Finset.mem_singleton_self _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hc := congrArg Finset.card heq
        rw [Finset.card_singleton, Finset.card_pair (hlast_ne i)] at hc
        omega
      -- Define `P' := {ρ : OpenPart m // ∀ i, ρ ≠ a i}` and prove `P'` is closed under `ρ ↦ ρ ⊓ τ₀`!
      let P' := {ρ : OpenPart m // ∀ i : Fin (m - 1), ρ ≠ a i}
      have hinf_mem : ∀ ρ : P', (ρ.1.1 ⊓ τ₀_sp ≠ ⊥) ∧ (ρ.1.1 ⊓ τ₀_sp ≠ ⊤) ∧
          (∀ i : Fin (m - 1), ρ.1.1 ⊓ τ₀_sp ≠ atomSP i) := fun ρ => by
        have hnot_top : ρ.1.1 ⊓ τ₀_sp ≠ ⊤ := fun h => by
          have hle : ⊤ ≤ τ₀_sp := by rw [← h]; exact inf_le_right
          exact τ₀.2.2 (top_le_iff.mp hle)
        have hnot_a : ∀ i : Fin (m - 1), ρ.1.1 ⊓ τ₀_sp ≠ atomSP i := fun i h => by
          -- `B₀ = {m - 1}` is a block of `τ₀_sp`, so the block of `ρ ⊓ τ₀` containing `m - 1` is `{m - 1}`,
          -- whereas in `atomSP i` it is `{i, m - 1}`!
          have hle_τ : atomSP i ≤ τ₀_sp := h ▸ inf_le_right
          obtain ⟨C, hC, hsub⟩ := hle_τ (Finset.mem_insert_self _ _)
          simp only [τ₀_sp, Finset.mem_insert, Finset.mem_singleton] at hC
          rcases hC with rfl | rfl
          · have : (⟨m - 1, by omega⟩ : Fin m) ∈ A₀ := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            exact (Finset.mem_erase.mp this).1 rfl
          · have : (⟨i.1, by omega⟩ : Fin m) ∈ B₀ := hsub (Finset.mem_insert_self _ _)
            exact hlast_ne i (Finset.mem_singleton.mp this)
        have hnot_bot : ρ.1.1 ⊓ τ₀_sp ≠ ⊥ := by
          intro hbot
          -- If `ρ ⊓ τ₀ = ⊥`, every block `C ∈ ρ.parts` satisfies `(C ∩ A₀).card ≤ 1`!
          have hcap1 : ∀ C ∈ ρ.1.1.parts, (C ∩ A₀).card ≤ 1 := by
            intro C hC
            by_cases hne : (C ∩ A₀).Nonempty
            · have hmem : C ∩ A₀ ∈ (ρ.1.1 ⊓ τ₀_sp).parts := by
                rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image]
                exact ⟨Finset.nonempty_iff_ne_empty.mp hne, ⟨C, A₀⟩,
                  Finset.mem_product.mpr ⟨hC, Finset.mem_insert_self _ _⟩, rfl⟩
              rw [hbot, Finpartition.parts_bot] at hmem
              obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hmem
              rw [← hx, Function.Embedding.coeFn_mk, Finset.card_singleton]
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
          -- Since `ρ ≠ ⊥`, some block `C₀ ∈ ρ.parts` has `2 ≤ C₀.card`!
          have hexC₀ : ∃ C₀ ∈ ρ.1.1.parts, 2 ≤ C₀.card := by
            by_contra hall; push Not at hall
            apply ρ.1.2.1
            rw [eq_bot_iff_parts_card_eq]
            have hall1 : ∀ C ∈ ρ.1.1.parts, C.card = 1 := fun C hC => by
              have h1 : 1 ≤ C.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (ρ.1.1.ne_bot hC))
              have h2 := hall C hC; omega
            have hsum : ∑ C ∈ ρ.1.1.parts, C.card = m := by
              have hbi : ρ.1.1.parts.biUnion id = Finset.univ := by
                ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
                exact ρ.1.1.exists_mem (Finset.mem_univ x)
              change ∑ C ∈ ρ.1.1.parts, (id C).card = m
              rw [← Finset.card_biUnion (fun B₁ hB₁ B₂ hB₂ hne => ρ.1.1.supIndep.pairwiseDisjoint hB₁ hB₂ hne),
                hbi, Finset.card_fin]
            rw [Finset.sum_congr rfl hall1, Finset.sum_const, smul_eq_mul, mul_one] at hsum
            exact hsum
          obtain ⟨C₀, hC₀, hC₀_ge2⟩ := hexC₀
          -- Since `C₀ ⊆ A₀ ∪ {m - 1}` and `(C₀ ∩ A₀).card ≤ 1`, we must have `m - 1 ∈ C₀` and `C₀ = {i, m - 1}`!
          have hsub_union : C₀ ⊆ (C₀ ∩ A₀) ∪ B₀ := fun x hx => by
            by_cases hxm : x = ⟨m - 1, by omega⟩
            · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hxm)
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, Finset.mem_erase.mpr ⟨hxm, Finset.mem_univ _⟩⟩)
          have hcard_le2 : C₀.card ≤ (C₀ ∩ A₀).card + 1 := by
            calc C₀.card ≤ ((C₀ ∩ A₀) ∪ B₀).card := Finset.card_le_card hsub_union
              _ ≤ (C₀ ∩ A₀).card + B₀.card := Finset.card_union_le _ _
              _ = (C₀ ∩ A₀).card + 1 := by simp [B₀]
          have hcap_eq1 : (C₀ ∩ A₀).card = 1 := by have := hcap1 C₀ hC₀; omega
          obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hcap_eq1
          have hx₀_in : x₀ ∈ C₀ ∩ A₀ := hx₀ ▸ Finset.mem_singleton_self x₀
          have hx₀_lt : x₀.1 < m - 1 := by
            have hne := (Finset.mem_erase.mp (Finset.mem_inter.mp hx₀_in).2).1
            have hne_val : x₀.1 ≠ m - 1 := fun h => hne (Fin.ext h)
            have := x₀.2; omega
          let i₀ : Fin (m - 1) := ⟨x₀.1, hx₀_lt⟩
          have hm_in_C₀ : (⟨m - 1, by omega⟩ : Fin m) ∈ C₀ := by
            by_contra hnotm
            have hsubA : C₀ ⊆ C₀ ∩ A₀ := fun x hx =>
              Finset.mem_inter.mpr ⟨hx, Finset.mem_erase.mpr ⟨fun h => hnotm (h ▸ hx), Finset.mem_univ _⟩⟩
            have := Finset.card_le_card hsubA; omega
          have hC₀_eq : C₀ = {⟨i₀.1, by omega⟩, ⟨m - 1, by omega⟩} := by
            apply Finset.Subset.antisymm
            · intro x hx
              have h1 := hsub_union hx
              rw [hx₀, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at h1
              rcases h1 with rfl | rfl
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact (Finset.mem_inter.mp hx₀_in).1
              · exact hm_in_C₀
          -- Every other block `C ∈ ρ.parts` is disjoint from `C₀` (hence `⊆ A₀`), so `C.card ≤ 1`, hence `ρ = a i₀`!
          have hρ_eq : ρ.1 = a i₀ := by
            apply Subtype.ext; apply Finpartition.ext; ext C
            simp only [a, atomSP, Finset.mem_insert, Finset.mem_image]
            constructor
            · intro hC
              by_cases hCC₀ : C = C₀
              · exact Or.inl (hCC₀.trans hC₀_eq)
              · have hdisj := ρ.1.1.supIndep.pairwiseDisjoint hC hC₀ hCC₀
                have hsubA : C ⊆ A₀ := fun x hx =>
                  Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hm_in_C₀), Finset.mem_univ _⟩
                have hC_eq_cap : C ∩ A₀ = C := Finset.inter_eq_left.mpr hsubA
                have hC1 : C.card = 1 := by
                  have h1 : 1 ≤ C.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (ρ.1.1.ne_bot hC))
                  have h2 := hcap1 C hC; rw [hC_eq_cap] at h2; omega
                obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hC1
                refine Or.inr ⟨y, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩⟩, hy.symm⟩
                · exact Finset.disjoint_left.mp hdisj (hy ▸ Finset.mem_singleton_self y) (h ▸ hm_in_C₀)
                · exact Finset.disjoint_left.mp hdisj (hy ▸ Finset.mem_singleton_self y)
                    (h ▸ (Finset.mem_inter.mp hx₀_in).1)
            · rintro (rfl | ⟨y, hy, rfl⟩)
              · exact hC₀_eq ▸ hC₀
              · obtain ⟨C', hC', hyC'⟩ := ρ.1.1.exists_mem (Finset.mem_univ y)
                have hC'ne : C' ≠ C₀ := by
                  intro heq; rw [heq, hC₀_eq, Finset.mem_insert, Finset.mem_singleton] at hyC'
                  simp only [Finset.mem_erase] at hy
                  rcases hyC' with h1 | h2
                  · exact hy.2.1 h1
                  · exact hy.1 h2
                have hdisj := ρ.1.1.supIndep.pairwiseDisjoint hC' hC₀ hC'ne
                have hsubA : C' ⊆ A₀ := fun x hx =>
                  Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hm_in_C₀), Finset.mem_univ _⟩
                have hC'1 : C'.card = 1 := by
                  have h1 : 1 ≤ C'.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (ρ.1.1.ne_bot hC'))
                  have h2 := hcap1 C' hC'; rw [Finset.inter_eq_left.mpr hsubA] at h2; omega
                obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hC'1
                rw [hz, Finset.mem_singleton] at hyC'
                subst hyC'; rwa [← hz]
          exact ρ.2 i₀ hρ_eq
        exact ⟨hnot_bot, hnot_top, hnot_a⟩
      -- Contractibility of `constPosetDiagram ℤ P'` via `poset_contractible_of_retraction`!
      let τ₀' : P' := ⟨τ₀, ha_ne_τ₀⟩
      let retract : P' → P' := fun ρ =>
        ⟨⟨ρ.1.1 ⊓ τ₀_sp, (hinf_mem ρ).1, (hinf_mem ρ).2.1⟩, fun i h => (hinf_mem ρ).2.2 i (congrArg Subtype.val h)⟩
      have hP'_exact : @IsExactComplex ℤ _ (constPosetDiagram ℤ P').cochainSpace _
          (instModuleCochainSpace _) (constPosetDiagram ℤ P').diff := by
        obtain ⟨H, hH0, hHS⟩ := poset_contractible_of_retraction (constPosetDiagram ℤ P') τ₀' retract
          (fun _ _ h => inf_le_inf_right τ₀_sp h)
          (fun _ => show _ ⊓ τ₀_sp ≤ _ from inf_le_left)
          (fun _ => show _ ⊓ τ₀_sp ≤ τ₀_sp from inf_le_right)
          (fun _ h => Subtype.ext (Subtype.ext (inf_eq_left.mpr h)))
          (fun _ => Function.bijective_id) Function.bijective_id
        constructor
        · rw [Submodule.eq_bot_iff]
          intro x hx
          have h1 := LinearMap.congr_fun hH0 x
          simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.mem_ker.mp hx, map_zero] at h1
          exact h1.symm
        · intro j
          apply le_antisymm
          · intro x hx
            have h1 := LinearMap.congr_fun (hHS j) x
            simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
              LinearMap.mem_ker.mp hx, map_zero, add_zero] at h1
            exact ⟨H j x, h1⟩
          · intro x hx
            obtain ⟨y, rfl⟩ := hx
            rw [LinearMap.mem_ker]
            have h := DFunLike.congr_fun ((constPosetDiagram ℤ P').diff_comp_diff j) y
            simpa using h
      -- Define surjective restriction cochain map `res : C^•(OpenPart m) ↠ C^•(P')`!
      let liftChain : ∀ k : ℕ, StrictChainP P' k → StrictChainP (OpenPart m) k := fun k c =>
        ⟨fun l => (c.1 l).1, fun _ _ h => c.2 h⟩
      have hlift_inj : ∀ k, Function.Injective (liftChain k) := fun k c₁ c₂ h =>
        Subtype.ext (funext fun l => Subtype.ext (congrArg (fun c : StrictChainP (OpenPart m) k => c.1 l) h))
      let res := constPosetRes (S := ℤ) (Subtype.val : P' → OpenPart m) (fun _ _ h => h)
      have hres_comm := constPosetRes_comm (S := ℤ) (Subtype.val : P' → OpenPart m) (fun _ _ h => h)
      have hres_surj : ∀ j, Function.Surjective (res j) := by
        intro j
        cases j with
        | zero => exact Function.surjective_id
        | succ k =>
          intro g
          let g' : StrictChainP P' k → ℤ := g
          refine ⟨fun c => if h : ∃ c' : StrictChainP P' k, liftChain k c' = c then g' (Classical.choose h) else 0,
            funext fun c => ?_⟩
          change (if h : ∃ c' : StrictChainP P' k, liftChain k c' = liftChain k c then g' (Classical.choose h) else 0) = g' c
          rw [dif_pos ⟨c, rfl⟩]
          exact congrArg g' (hlift_inj k (Classical.choose_spec (⟨c, rfl⟩ : ∃ c', liftChain k c' = liftChain k c)))
      -- Identify `K j := ker (res j)`!
      let K : ℕ → Type := fun j => constPosetResKer (S := ℤ) (Subtype.val : P' → OpenPart m) (fun _ _ h => h) j
      let dK := constPosetResKerDiff (S := ℤ) (Subtype.val : P' → OpenPart m) (fun _ _ h => h)
      -- Therefore `Cohomology (OpenPart m) j ≃ₗ[ℤ] Cohomology K dK j` for ALL `j`!
      have hK_equiv := cohomologyEquivResKer (S := ℤ) (Subtype.val : P' → OpenPart m)
        (fun _ _ h => h) hres_surj hP'_exact
      -- Note `K 0 = 0` (`Subsingleton`), and for `j = k + 1`, `K (k + 1) ≃ₗ[ℤ] ∀ i : Fin (m - 1), C^k(OpenUpper (a i).1)`!
      have hK0_sub : Subsingleton (K 0) := by
        refine subsingleton_iff.mpr fun x y => Subtype.ext ?_
        have hx : x.1 = 0 := LinearMap.mem_ker.mp x.2
        have hy : y.1 = 0 := LinearMap.mem_ker.mp y.2
        rw [hx, hy]
      -- A chain `c : StrictChainP (OpenPart m) k` does NOT lift to `P'` iff `∃ i, c.1 0 = a i`!
      have hchain_split : ∀ (k : ℕ) (c : StrictChainP (OpenPart m) k),
          (∃ c' : StrictChainP P' k, liftChain k c' = c) ↔ ∀ i : Fin (m - 1), c.1 0 ≠ a i := by
        intro k c
        constructor
        · rintro ⟨c', rfl⟩ i; exact (c'.1 0).2 i
        · intro hnot0
          have hall : ∀ (l : Fin (k + 1)) (i : Fin (m - 1)), c.1 l ≠ a i := by
            intro l i heq
            by_cases hl : l = 0
            · exact hnot0 i (hl ▸ heq)
            · have hlt : c.1 0 < c.1 l := c.2 (Fin.pos_of_ne_zero hl)
              rw [heq] at hlt
              exact ha_minimal i (c.1 0) hlt
          exact ⟨⟨fun l => ⟨c.1 l, hall l⟩, fun _ _ h => c.2 h⟩, rfl⟩
      -- Define shifted product complex `U k := ∀ i : Fin (m - 1), (constPosetDiagram ℤ (OpenUpper (a i).1)).cochainSpace k`
      -- with negated differential `dUi`!
      let U : ℕ → Type := fun k => ∀ i : Fin (m - 1), (constPosetDiagram ℤ (OpenUpper (a i).1)).cochainSpace k
      let mU : ∀ k, Module ℤ (U k) := fun k =>
        @Pi.module _ _ ℤ _ (fun i => (instAddCommGroupCochainSpace _ k).toAddCommMonoid)
          (fun i => instModuleCochainSpace _ k)
      let mK : ∀ j, Module ℤ (K j) := fun j =>
        (constPosetResKer (S := ℤ) (Subtype.val : P' → OpenPart m) (fun _ _ h => h) j).module
      let agU : ∀ k, AddCommGroup (U k) := fun k =>
        Pi.addCommGroup (f := fun i : Fin (m - 1) => (constPosetDiagram ℤ (OpenUpper (a i).1)).cochainSpace k)
      let agK : ∀ j, AddCommGroup (K j) := fun j =>
        (constPosetResKer (S := ℤ) (Subtype.val : P' → OpenPart m) (fun _ _ h => h) j).addCommGroup
      let dUi := fun (i : Fin (m - 1)) =>
        @negDiff ℤ _ (constPosetDiagram ℤ (OpenUpper (a i).1)).cochainSpace _
          (instModuleCochainSpace _) (constPosetDiagram ℤ (OpenUpper (a i).1)).diff
      let dU := @piDiff ℤ (Fin (m - 1)) _
        (fun i => (constPosetDiagram ℤ (OpenUpper (a i).1)).cochainSpace)
        _ (fun i => instModuleCochainSpace _) dUi
      -- Prepending atom `a i` to a strict chain in `OpenUpper (a i).1`.
      let prep : ∀ (n : ℕ) (i : Fin (m - 1)),
          StrictChainP (OpenUpper (a i).1) n → StrictChainP (OpenPart m) (n + 1) :=
        fun n i d =>
          ⟨Fin.cons (a i) (fun l => ⟨(d.1 l).1,
            fun hbot => not_lt_bot (by rw [← hbot]; exact (d.1 l).2.1),
            (d.1 l).2.2.ne⟩), by
            intro p q
            refine Fin.cases ?_ (fun p' => ?_) p <;> refine Fin.cases ?_ (fun q' => ?_) q <;> intro hpq
            · exact absurd hpq (lt_irrefl _)
            · simp only [Fin.cons_zero, Fin.cons_succ]; exact (d.1 q').2.1
            · exact absurd hpq (Fin.not_lt_zero _)
            · simp only [Fin.cons_succ]; exact d.2 (Fin.succ_lt_succ_iff.mp hpq)⟩
      -- Explicit isomorphism `eK k : K (k + 1) ≃ₗ[ℤ] U k`!
      let eK : ∀ k : ℕ, @LinearEquiv ℤ ℤ Int.instCommRing.toCommSemiring.toSemiring
          Int.instCommRing.toCommSemiring.toSemiring (RingHom.id ℤ) (RingHom.id ℤ) _ _
          (K (k + 1)) (U k) _ _ (mK (k + 1)) (mU k)
        | 0 =>
          { toFun := fun x i =>
              x.1 ⟨fun _ => a i, fun p q h => absurd h (by fin_cases p; fin_cases q; simp)⟩
            invFun := fun g =>
              ⟨fun c => if h : ∃ i : Fin (m - 1), c.1 0 = a i then g (Classical.choose h) else 0, by
                show constPosetRes (S := ℤ) (Subtype.val : P' → OpenPart m) (fun _ _ h => h) 1 _ = 0
                funext c'
                let g' : Fin (m - 1) → ℤ := g
                change (if h : ∃ i : Fin (m - 1), (c'.1 0).1 = a i then g' (Classical.choose h) else 0) = 0
                rw [dif_neg]; rintro ⟨i, hi⟩; exact (c'.1 0).2 i hi⟩
            left_inv := fun x => Subtype.ext (funext fun c => by
              let f : StrictChainP (OpenPart m) 0 → ℤ := x.1
              change (if h : ∃ i : Fin (m - 1), c.1 0 = a i then
                  f ⟨fun _ => a (Classical.choose h), _⟩ else 0) = f c
              by_cases h : ∃ i : Fin (m - 1), c.1 0 = a i
              · rw [dif_pos h]
                have hc : (⟨fun _ => a (Classical.choose h),
                    fun p q h' => absurd h' (by fin_cases p; fin_cases q; simp)⟩ :
                    StrictChainP (OpenPart m) 0) = c := by
                  apply Subtype.ext; funext l; fin_cases l; exact (Classical.choose_spec h).symm
                rw [hc]
              · rw [dif_neg h]
                push Not at h
                obtain ⟨c', rfl⟩ := (hchain_split 0 c).mpr h
                exact (congrFun (mem_constPosetResKer.mp x.2) c').symm)
            right_inv := fun g => funext fun i => by
              let g' : Fin (m - 1) → ℤ := g
              change (if h : ∃ j : Fin (m - 1), a i = a j then g' (Classical.choose h) else 0) = g' i
              rw [dif_pos ⟨i, rfl⟩]
              exact congrArg g' (ha_inj (Classical.choose_spec (⟨i, rfl⟩ : ∃ j, a i = a j)).symm)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        | k' + 1 =>
          { toFun := fun x i d => x.1 (prep k' i d)
            invFun := fun g =>
              ⟨fun c => if h : ∃ i : Fin (m - 1), c.1 0 = a i then
                  let i := Classical.choose h
                  let hi : c.1 0 = a i := Classical.choose_spec h
                  g i ⟨fun l => ⟨(c.1 l.succ).1, hi ▸ c.2 (Fin.succ_pos l), lt_top_iff_ne_top.mpr (c.1 l.succ).2.2⟩,
                    fun p q hpq => c.2 (Fin.succ_lt_succ_iff.mpr hpq)⟩
                else 0, by
                show constPosetRes (S := ℤ) (Subtype.val : P' → OpenPart m) (fun _ _ h => h) (k' + 2) _ = 0
                funext c'
                let g' : ∀ j : Fin (m - 1), StrictChainP (OpenUpper (a j).1) k' → ℤ := g
                change (if h : ∃ i : Fin (m - 1), (c'.1 0).1 = a i then
                  g' (Classical.choose h)
                    ⟨fun l => ⟨(c'.1 l.succ).1.1, Classical.choose_spec h ▸ c'.2 (Fin.succ_pos l),
                      lt_top_iff_ne_top.mpr (c'.1 l.succ).1.2.2⟩,
                    fun p q hpq => c'.2 (Fin.succ_lt_succ_iff.mpr hpq)⟩ else 0) = 0
                rw [dif_neg]; rintro ⟨i, hi⟩; exact (c'.1 0).2 i hi⟩
            left_inv := fun x => Subtype.ext (funext fun c => by
              let f : StrictChainP (OpenPart m) (k' + 1) → ℤ := x.1
              change (if h : ∃ i : Fin (m - 1), c.1 0 = a i then
                  f (prep k' (Classical.choose h) _) else 0) = f c
              by_cases h : ∃ i : Fin (m - 1), c.1 0 = a i
              · rw [dif_pos h]
                have hc : prep k' (Classical.choose h)
                    ⟨fun l => ⟨(c.1 l.succ).1, Classical.choose_spec h ▸ c.2 (Fin.succ_pos l),
                      lt_top_iff_ne_top.mpr (c.1 l.succ).2.2⟩,
                    fun p q hpq => c.2 (Fin.succ_lt_succ_iff.mpr hpq)⟩ = c := by
                  apply Subtype.ext; funext l
                  refine Fin.cases ?_ (fun l' => ?_) l
                  · exact (Classical.choose_spec h).symm
                  · rfl
                rw [hc]
              · rw [dif_neg h]
                push Not at h
                obtain ⟨c', rfl⟩ := (hchain_split (k' + 1) c).mpr h
                exact (congrFun (mem_constPosetResKer.mp x.2) c').symm)
            right_inv := fun g => funext fun i => funext fun d => by
              let g' : ∀ j : Fin (m - 1), StrictChainP (OpenUpper (a j).1) k' → ℤ := g
              let c₀ := prep k' i d
              change (if h : ∃ j : Fin (m - 1), c₀.1 0 = a j then
                  g' (Classical.choose h)
                    ⟨fun l => ⟨(c₀.1 l.succ).1, Classical.choose_spec h ▸ c₀.2 (Fin.succ_pos l),
                      lt_top_iff_ne_top.mpr (c₀.1 l.succ).2.2⟩,
                    fun p q hpq => c₀.2 (Fin.succ_lt_succ_iff.mpr hpq)⟩
                else 0) = g' i d
              have hex : ∃ j : Fin (m - 1), c₀.1 0 = a j := ⟨i, rfl⟩
              rw [dif_pos hex]
              have hij : Classical.choose hex = i := ha_inj (Classical.choose_spec hex).symm
              have htr : ∀ (j : Fin (m - 1)) (hj : j = i)
                  (h0 : c₀.1 0 = a j),
                  g' j ⟨fun l => ⟨(c₀.1 l.succ).1, h0 ▸ c₀.2 (Fin.succ_pos l),
                    lt_top_iff_ne_top.mpr (c₀.1 l.succ).2.2⟩,
                    fun p q hpq => c₀.2 (Fin.succ_lt_succ_iff.mpr hpq)⟩ = g' i d := by
                rintro _ rfl _; rfl
              exact htr (Classical.choose hex) hij (Classical.choose_spec hex)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      -- Verify `eK` intertwines `dK (k + 1)` with `dU k`!
      have heK_comm : ∀ k : ℕ, (eK (k + 1)).toLinearMap.comp (dK (k + 1)) =
          (dU k).comp (eK k).toLinearMap := by
        intro k
        apply LinearMap.ext; intro x; funext i; funext d
        cases k with
        | zero =>
          -- `dK 1` on `prep 0 i d` (`[a i, d 0]`): `face 0` is `[d 0]` (in `P'`, so `x = 0`!), `face 1` is `[a i]` with sign `-1`!
          let f : StrictChainP (OpenPart m) 0 → ℤ := x.1
          change ∑ l : Fin 2, ((-1 : ℤ) ^ l.1) • f (strictFace (prep 0 i d) l) =
            -(f ⟨fun _ => a i, fun p q h => absurd h (by fin_cases p; fin_cases q; simp)⟩)
          rw [Fin.sum_univ_two]
          have h0 : f (strictFace (prep 0 i d) 0) = 0 := by
            have hnot : ∀ j : Fin (m - 1), (strictFace (prep 0 i d) 0).1 0 ≠ a j := fun j hj => by
              have hlt : a i < (strictFace (prep 0 i d) 0).1 0 := (d.1 0).2.1
              rw [hj] at hlt
              exact ha_minimal j (a i) hlt
            obtain ⟨c', hc'⟩ := (hchain_split 0 _).mpr hnot
            rw [← hc']
            exact congrFun (mem_constPosetResKer.mp x.2) c'
          rw [h0, smul_zero, zero_add]
          have h1 : strictFace (prep 0 i d) 1 =
              ⟨fun _ => a i, fun p q h => absurd h (by fin_cases p; fin_cases q; simp)⟩ := by
            apply Subtype.ext; funext l; fin_cases l; rfl
          rw [h1]; simp
        | succ k' =>
          -- `dK (k' + 2)` on `prep (k' + 1) i d`: `face 0` starts at `d 0 > a i` (hence in `P'`, so `x = 0`!),
          -- and `face (l.succ)` has sign `(-1)^{l+1} = -(-1)^l` and equals `prep k' i (strictFace d l)`!
          let f : StrictChainP (OpenPart m) (k' + 1) → ℤ := x.1
          change ∑ l : Fin (k' + 3), ((-1 : ℤ) ^ l.1) • f (strictFace (prep (k' + 1) i d) l) =
            -(∑ l : Fin (k' + 2), ((-1 : ℤ) ^ l.1) • f (prep k' i (strictFace d l)))
          rw [Fin.sum_univ_succ, ← Finset.sum_neg_distrib]
          have h0 : f (strictFace (prep (k' + 1) i d) 0) = 0 := by
            have hnot : ∀ j : Fin (m - 1), (strictFace (prep (k' + 1) i d) 0).1 0 ≠ a j := fun j hj => by
              have hlt : a i < (strictFace (prep (k' + 1) i d) 0).1 0 := (d.1 0).2.1
              rw [hj] at hlt
              exact ha_minimal j (a i) hlt
            obtain ⟨c', hc'⟩ := (hchain_split (k' + 1) _).mpr hnot
            rw [← hc']
            exact congrFun (mem_constPosetResKer.mp x.2) c'
          rw [h0, smul_zero, zero_add]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul]
          congr 2
          apply congrArg f
          apply Subtype.ext; funext p
          refine Fin.cases ?_ (fun p' => ?_) p
          · simp [prep, strictFace]
          · have hidx : l.succ.succAbove p'.succ = (l.succAbove p').succ := by
              by_cases h : p'.castSucc < l
              · have h1 : p'.succ.castSucc < l.succ := Nat.succ_lt_succ h
                rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h]
                rfl
              · have hle : l ≤ p'.castSucc := not_lt.mp h
                have h1 : l.succ ≤ p'.succ.castSucc := Nat.succ_le_succ hle
                rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ hle]
            apply Subtype.ext
            change ((prep (k' + 1) i d).1 (l.succ.succAbove p'.succ)).1 = (d.1 (l.succAbove p')).1
            rw [hidx]; rfl
      -- Compare `Cohomology K dK (k + 1)` with `Cohomology U dU k`!
      have hK_shift : ∀ k : ℕ, @Cohomology ℤ _ K agK mK dK (k + 1) ≃ₗ[ℤ] @Cohomology ℤ _ U agU mU dU k := fun k => by
        cases k with
        | zero =>
          -- `Cohomology K dK 1 = ker (dK 1) ⧸ im (dK 0)`; since `K 0 = 0`, `im (dK 0) = ⊥`!
          have hbot : (LinearMap.range (dK 0)).comap (LinearMap.ker (dK 1)).subtype = ⊥ := by
            rw [Submodule.eq_bot_iff]; rintro x ⟨y, hy⟩
            have hy0 : y = 0 := Subsingleton.elim y 0
            rw [hy0, map_zero] at hy; exact Subtype.ext hy.symm
          have heq0 : ∀ x : K 1, x ∈ LinearMap.ker (dK 1) ↔ eK 0 x ∈ LinearMap.ker (dU 0) := fun x => by
            rw [LinearMap.mem_ker, LinearMap.mem_ker]
            have h1 := LinearMap.congr_fun (heK_comm 0) x
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
            rw [← h1]
            exact (map_eq_zero_iff (eK 1) (eK 1).injective).symm
          let eKer : @LinearEquiv ℤ ℤ Int.instCommRing.toCommSemiring.toSemiring
              Int.instCommRing.toCommSemiring.toSemiring (RingHom.id ℤ) (RingHom.id ℤ) _ _
              (LinearMap.ker (dK 1)) (LinearMap.ker (dU 0)) _ _
              (LinearMap.ker (dK 1)).module (LinearMap.ker (dU 0)).module :=
            { toFun := fun x => ⟨eK 0 x.1, (heq0 x.1).mp x.2⟩
              invFun := fun y => ⟨(eK 0).symm y.1, (heq0 _).mpr (by simp [y.2])⟩
              left_inv := fun x => Subtype.ext ((eK 0).symm_apply_apply x.1)
              right_inv := fun y => Subtype.ext ((eK 0).apply_symm_apply y.1)
              map_add' := fun x y => Subtype.ext (map_add (eK 0) x.1 y.1)
              map_smul' := fun s x => Subtype.ext (map_smul (eK 0) s x.1) }
          exact (Submodule.quotEquivOfEqBot _ hbot).trans eKer
        | succ k' =>
          -- Degree `k' + 2`: `eK (k' + 1)` sends `ker (dK (k' + 2))` onto `ker (dU (k' + 1))`
          -- and `range (dK (k' + 1))` onto `range (dU k')`!
          exact @cohomologyEquivOfEquiv ℤ _ (fun n => K (n + 1)) U (fun n => agK (n + 1)) (fun n => mK (n + 1))
            agU mU (fun n => dK (n + 1)) dU eK heK_comm (k' + 1)
      -- Combine with `openUpperEquivOpenPart (a i).1 : OpenUpper (a i).1 ≃o OpenPart (m - 1)` and IH!
      have hIH_i : ∀ (i : Fin (m - 1)),
          (∀ k ≠ (m - 1) - 2,
            Subsingleton (@Cohomology ℤ _ (constPosetDiagram ℤ (OpenUpper (a i).1)).cochainSpace _
              (instModuleCochainSpace _) (constPosetDiagram ℤ (OpenUpper (a i).1)).diff k)) ∧
          Nonempty (@Cohomology ℤ _ (constPosetDiagram ℤ (OpenUpper (a i).1)).cochainSpace _
              (instModuleCochainSpace _) (constPosetDiagram ℤ (OpenUpper (a i).1)).diff ((m - 1) - 2) ≃ₗ[ℤ]
            (Fin ((m - 1) - 1).factorial → ℤ)) := fun i => by
        obtain ⟨hvan, ⟨eIH⟩⟩ := ih (m - 1) (by omega) (by omega)
        have hcard_eq : (a i).1.parts.card = m - 1 := hatom_card i
        let eCast : OpenPart (a i).1.parts.card ≃o OpenPart (m - 1) :=
          hcard_eq ▸ OrderIso.refl (OpenPart (a i).1.parts.card)
        let eOrd : OpenUpper (a i).1 ≃o OpenPart (m - 1) :=
          (openUpperEquivOpenPart (a i).1).trans eCast
        have hco := fun k =>
          @cohomologyEquivOfEquiv ℤ _
            (constPosetDiagram ℤ (OpenUpper (a i).1)).cochainSpace
            (constPosetDiagram ℤ (OpenPart (m - 1))).cochainSpace
            _ (instModuleCochainSpace _) _ (instModuleCochainSpace _)
            (constPosetDiagram ℤ (OpenUpper (a i).1)).diff
            (constPosetDiagram ℤ (OpenPart (m - 1))).diff
            (constPosetCochainEquiv (S := ℤ) eOrd)
            (constPosetCochainEquiv_comm (S := ℤ) eOrd) k
        let eComp := (hco ((m - 1) - 2)).trans
          (@linearEquivIntOfEq _ _ _ _ _ (@instModuleCohomology ℤ _ _ _ (instModuleCochainSpace _) _ _)
            _ (AddCommGroup.toIntModule _) eIH)
        exact ⟨fun k hk => @Equiv.subsingleton _ _ (hco k).toEquiv (hvan k hk),
          ⟨linearEquivIntOfEq eComp⟩⟩
      -- Final assembly for `OpenPart m`:
      constructor
      · intro j hj
        cases j with
        | zero =>
          have hK0_co : Subsingleton (@Cohomology ℤ _ K agK mK dK 0) :=
            subsingleton_iff.mpr fun a b => Subtype.ext (@Subsingleton.elim _ hK0_sub a.1 b.1)
          exact @Function.Injective.subsingleton _ _ (hK_equiv 0).symm (hK_equiv 0).symm.injective hK0_co
        | succ k =>
          have hk_ne : k ≠ (m - 1) - 2 := by omega
          have hU_sub : Subsingleton (@Cohomology ℤ _ U agU mU dU k) :=
            @subsingleton_cohomologyPiNeg ℤ (Fin (m - 1)) _
              (fun i => (constPosetDiagram ℤ (OpenUpper (a i).1)).cochainSpace)
              _ (fun i => instModuleCochainSpace _)
              (fun i => (constPosetDiagram ℤ (OpenUpper (a i).1)).diff) k
              (fun i => (hIH_i i).1 k hk_ne)
          let eBack := (hK_equiv (k + 1)).symm.trans (hK_shift k)
          exact @Function.Injective.subsingleton _ _ eBack eBack.injective hU_sub
      · have hdeg : m - 2 = ((m - 1) - 2) + 1 := by omega
        rw [hdeg]
        let eI : ∀ i : Fin (m - 1),
            @Cohomology ℤ _ (constPosetDiagram ℤ (OpenUpper (a i).1)).cochainSpace _
              (instModuleCochainSpace _) (constPosetDiagram ℤ (OpenUpper (a i).1)).diff ((m - 1) - 2) ≃ₗ[ℤ]
            (Fin ((m - 1) - 1).factorial → ℤ) :=
          fun i => Classical.choice (hIH_i i).2
        let e1 := (hK_equiv (((m - 1) - 2) + 1)).symm.trans (hK_shift ((m - 1) - 2))
        let e23 := @cohomologyPiNegEquivOfEquiv ℤ (Fin (m - 1)) _
          (fun i => (constPosetDiagram ℤ (OpenUpper (a i).1)).cochainSpace)
          _ (fun i => instModuleCochainSpace _)
          (fun i => (constPosetDiagram ℤ (OpenUpper (a i).1)).diff) ((m - 1) - 2)
          (fun _ => Fin ((m - 1) - 1).factorial → ℤ)
          (fun _ => Pi.addCommGroup) (fun _ => Pi.module _ _ _)
          (fun i => @linearEquivIntOfEq _ _ _ _ _ (@instModuleCohomology ℤ _ _ _ (instModuleCochainSpace _) _ _)
            _ (Pi.module _ _ _) (eI i))
        have hfac : (m - 1) * ((m - 1) - 1).factorial = (m - 1).factorial := by
          have hm1 : m - 1 = ((m - 1) - 1) + 1 := by omega
          conv_rhs => rw [hm1, Nat.factorial_succ]
          rw [← hm1]
        let eProd : (Fin (m - 1) → Fin ((m - 1) - 1).factorial → ℤ) ≃ₗ[ℤ]
            (Fin (m - 1).factorial → ℤ) :=
          (LinearEquiv.curry ℤ ℤ (Fin (m - 1)) (Fin ((m - 1) - 1).factorial)).symm.trans
            (LinearEquiv.funCongrLeft ℤ ℤ ((finProdFinEquiv.trans (finCongr hfac)).symm))
        exact ⟨linearEquivIntOfEq ((e1.trans
            (@linearEquivIntOfEq _ _ _ _ _ (AddCommGroup.toIntModule _) _ (Pi.module _ _ _) e23)).trans
            (@linearEquivIntOfEq _ _ _ _ _ (Pi.module _ _ _) _ (AddCommGroup.toIntModule _) eProd))⟩

/-! ## Section 3: Skyscraper Diagrams `skyscraperDiagram r π₀` and Exactness of Their Cones -/

set_option warn.classDefReducibility false in
/-- Canonical `AddCommGroup` on the skyscraper stalk `if π = π₀ then ℤ else PUnit`. -/
def skyObjAG {r : ℕ} (π₀ π : SetPart r) : AddCommGroup (if π = π₀ then ℤ else PUnit) :=
  if h : π = π₀ then (if_pos h).symm ▸ (Int.instAddCommGroup : AddCommGroup ℤ)
  else (if_neg h).symm ▸ (PUnit.addCommGroup : AddCommGroup PUnit)

/-- Skyscraper diagram supported at a single partition `π₀ : SetPart r` with value `ℤ` at `π₀`
and `PUnit` (`0`) everywhere else! -/
def skyscraperDiagram (r : ℕ) (π₀ : SetPart r) : PartDiagram ℤ r where
  obj π := if π = π₀ then ℤ else PUnit
  objAG π := skyObjAG π₀ π
  objMod π := @AddCommGroup.toIntModule _ (skyObjAG π₀ π)
  map {τ π} _ :=
    if h1 : π = π₀ then
      if h2 : τ = π₀ then
        by
          subst h1 h2
          exact @LinearMap.id ℤ (if τ = τ then ℤ else PUnit) _
            (skyObjAG τ τ).toAddCommMonoid (@AddCommGroup.toIntModule _ (skyObjAG τ τ))
      else 0
    else 0
  map_id π := by
    by_cases h : π = π₀
    · subst h; simp only [dif_pos trivial]
    · simp only [dif_neg h]
      exact DFunLike.ext _ _ fun x => by
        have _ : Subsingleton (if π = π₀ then ℤ else PUnit) := by rw [if_neg h]; infer_instance
        exact Subsingleton.elim _ _
  map_comp {ρ π τ} h1 h2 := by
    by_cases hρ : ρ = π₀
    · by_cases hτ : τ = π₀
      · have hπ : π = π₀ := le_antisymm (hτ ▸ h2) (hρ ▸ h1)
        subst hρ hπ hτ; simp only [dif_pos trivial, LinearMap.id_comp]
      · by_cases hπ : π = π₀
        · subst hρ hπ; simp [hτ]
        · subst hρ; simp [hπ, hτ]
    · simp [hρ]

@[simp] lemma skyscraperDiagram_obj {r : ℕ} (π₀ π : SetPart r) :
    (skyscraperDiagram r π₀).obj π = if π = π₀ then ℤ else PUnit := rfl

@[simp] lemma skyscraperDiagram_toPosetDiagram_obj {r : ℕ} (π₀ : SetPart r) (τ : ProperSetPart r) :
    (skyscraperDiagram r π₀).toPosetDiagram.obj τ = if τ.1 = π₀ then ℤ else PUnit := rfl

lemma skyscraperDiagram_map_eq_zero {r : ℕ} (π₀ : SetPart r) {τ π : SetPart r}
    (hle : π ≤ τ) (hne : π ≠ π₀ ∨ τ ≠ π₀) :
    (skyscraperDiagram r π₀).map hle = 0 := by
  dsimp only [skyscraperDiagram]
  rcases hne with h1 | h2
  · simp [h1]; rfl
  · by_cases h1 : π = π₀ <;> simp [h1, h2] <;> rfl

@[simp] lemma skyscraperDiagram_map_self {r : ℕ} (π₀ : SetPart r) (hle : π₀ ≤ π₀) :
    (skyscraperDiagram r π₀).map hle = LinearMap.id := by
  dsimp only [skyscraperDiagram]; simp only [dif_pos trivial]; rfl

lemma skyObj_cast_add {r : ℕ} {π₀ π : SetPart r} (h : π = π₀)
    (e : (skyscraperDiagram r π₀).obj π = ℤ) (a b : (skyscraperDiagram r π₀).obj π) :
    cast e (a + b) = cast e a + cast e b := by
  subst h
  have haux : ∀ (T : Type) (e : T = ℤ) (a b : T),
      cast e (@HAdd.hAdd T T T (@instHAdd T (e.symm ▸ (Int.instAddCommGroup : AddCommGroup ℤ)).toAdd) a b) =
      cast e a + cast e b := by rintro _ rfl _ _; rfl
  dsimp only [skyscraperDiagram] at e a b ⊢
  change cast e (@HAdd.hAdd _ _ _ (@instHAdd _ (skyObjAG π π).toAdd) a b) = _
  unfold skyObjAG; rw [dif_pos rfl]
  exact haux _ e a b

lemma skyObj_cast_smul {r : ℕ} {π₀ π : SetPart r} (h : π = π₀)
    (e : (skyscraperDiagram r π₀).obj π = ℤ) (s : ℤ) (a : (skyscraperDiagram r π₀).obj π) :
    cast e (s • a) = s * cast e a := by
  subst h
  have haux : ∀ (T : Type) (e : T = ℤ) (s : ℤ) (a : T),
      cast e (@HSMul.hSMul ℤ T T (@instHSMul ℤ T
        (@AddCommGroup.toIntModule T (e.symm ▸ (Int.instAddCommGroup : AddCommGroup ℤ))).toSMul) s a) =
      s * cast e a := by rintro _ rfl _ _; rfl
  dsimp only [skyscraperDiagram] at e a ⊢
  change cast e (@HSMul.hSMul ℤ _ _ (@instHSMul ℤ _ (@AddCommGroup.toIntModule _ (skyObjAG π π)).toSMul) s a) = _
  unfold skyObjAG; rw [dif_pos rfl]
  exact haux _ e s a

/-- Canonical `ℤ`-linear equivalence `(skyscraperDiagram r π₀).obj π ≃ₗ[ℤ] ℤ` when `π = π₀`. -/
def skyObjEquivInt {r : ℕ} {π₀ π : SetPart r} (h : π = π₀) :
    (skyscraperDiagram r π₀).obj π ≃ₗ[ℤ] ℤ where
  toFun := cast (by simp [h])
  invFun := cast (by simp [h])
  left_inv x := by rw [cast_cast, cast_eq]
  right_inv n := by rw [cast_cast, cast_eq]
  map_add' a b := skyObj_cast_add h _ a b
  map_smul' s a := skyObj_cast_smul h _ s a

/-- Helper: passing a `ℤ`-cochain differential through `toAddMonoidHom.toIntLinearMap` preserves
exactness (`ker` and `range` are identical as underlying sets). -/
lemma isExactComplex_toIntLinearMap (E : ℕ → Type*) [∀ j, AddCommGroup (E j)]
    [m : ∀ j, Module ℤ (E j)]
    (d : ∀ j, @LinearMap ℤ ℤ Int.instCommRing.toCommSemiring.toSemiring
      Int.instCommRing.toCommSemiring.toSemiring (RingHom.id ℤ) (E j) (E (j + 1)) _ _ (m j) (m (j + 1)))
    (hex : @IsExactComplex ℤ _ E _ m d) :
    @IsExactComplex ℤ _ E _ (fun j => AddCommGroup.toIntModule (E j))
      (fun j => (d j).toAddMonoidHom.toIntLinearMap) := by
  constructor
  · refine SetLike.ext fun x => ?_
    change (d 0) x = 0 ↔ x = 0
    have h0 := SetLike.ext_iff.mp hex.1 x
    simpa [LinearMap.mem_ker, Submodule.mem_bot] using h0
  · intro j
    refine SetLike.ext fun x => ?_
    exact SetLike.ext_iff.mp (hex.2 j) x

/-- Helper: `Module.Free ℤ M` is independent of the choice of `Module ℤ M` instance (by
`Subsingleton (Module ℤ M)`). -/
lemma module_free_int_of_eq {M : Type*} [AddCommGroup M] {m₁ m₂ : Module ℤ M}
    (h : @Module.Free ℤ M _ _ m₁) : @Module.Free ℤ M _ _ m₂ := by
  have heq : m₁ = m₂ := Subsingleton.elim m₁ m₂
  exact heq ▸ h

/-- For ANY `PartDiagram ℤ r`, `liePhi hr1 D 0` is bijective (`a ↦ a ⊗ₜ topLieGen`). -/
private lemma liePhi_zero_bijective {r : ℕ} (hr1 : 1 ≤ r) (D : PartDiagram ℤ r) :
    Function.Bijective (liePhi hr1 D 0) := by
  let πtop : PartOfCard r 1 := ⟨⊤, parts_card_top hr1⟩
  let b := oddLieBasis hr1 (⊤ : SetPart r)
  have hcard1 : Fintype.card (CombOrder hr1 (⊤ : SetPart r)) = 1 := by
    rw [card_combOrder hr1 ⊤, parts_card_top hr1]; simp
  obtain ⟨ord₀, hord₀⟩ := Fintype.card_eq_one_iff.mp hcard1
  have hgen : b ord₀ = topLieGen hr1 := by
    apply Subtype.ext
    rw [topLieGen_val,
      show (b ord₀).1 = partComb hr1 ⊤ ord₀ from congrArg Subtype.val (Module.Basis.span_apply _ ord₀)]
    unfold partComb
    have hnil : (List.ofFn fun i : Fin ((⊤ : SetPart r).parts.card - 1) =>
        blockToNonempty (ord₀ i).1) = [] :=
      List.eq_nil_of_length_eq_zero (by simp [parts_card_top hr1])
    rw [hnil, leftComb_nil]
    congr 1; apply Subtype.ext
    exact Finset.mem_singleton.mp (Finpartition.parts_top_subset _ (anchorBlock hr1 ⊤).2)
  have htop_basis : ∀ v : oddLieSpace hr1 (⊤ : SetPart r), ∃ k : ℤ, v = k • topLieGen hr1 := by
    intro v
    refine ⟨b.repr v ord₀, ?_⟩
    conv_lhs => rw [← b.sum_repr v]
    rw [Finset.sum_eq_single ord₀ (fun _ _ hne => absurd (hord₀ _) hne) (fun h => absurd (Finset.mem_univ _) h), hgen]
  constructor
  · intro a₁ a₂ h
    have hπ := congrFun h πtop
    simp only [liePhi, LinearMap.coe_mk, AddHom.coe_mk, cast_eq] at hπ
    have hval := congrArg (TensorProduct.rid ℤ (D.obj ⊤) ∘ TensorProduct.map LinearMap.id (b.coord ord₀)) hπ
    change b.repr (topLieGen hr1) ord₀ • a₁ = b.repr (topLieGen hr1) ord₀ • a₂ at hval
    rw [← hgen, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul, one_smul] at hval
    exact hval
  · intro y
    have hy_top : ∀ (z : D.obj ⊤ ⊗[ℤ] oddLieSpace hr1 ⊤),
        ∃ a : D.obj ⊤, a ⊗ₜ[ℤ] topLieGen hr1 = z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, TensorProduct.zero_tmul _ _⟩
      | tmul a v =>
        obtain ⟨k, rfl⟩ := htop_basis v
        exact ⟨k • a, TensorProduct.smul_tmul k a (topLieGen hr1)⟩
      | add u₁ u₂ h₁ h₂ =>
        obtain ⟨a₁, ha₁⟩ := h₁; obtain ⟨a₂, ha₂⟩ := h₂
        exact ⟨a₁ + a₂, by rw [TensorProduct.add_tmul, ha₁, ha₂]⟩
    obtain ⟨a, ha⟩ := hy_top (y πtop)
    refine ⟨a, funext fun π => ?_⟩
    rcases π with ⟨π, hπ⟩
    have htop := eq_top_of_parts_card_eq_one hr1 hπ
    subst htop
    simp only [liePhi, LinearMap.coe_mk, AddHom.coe_mk, cast_eq]
    exact ha

set_option maxHeartbeats 800000 in
/-- For EVERY `π₀ : SetPart r`, the mapping cone of `liePhi hr1 (skyscraperDiagram r π₀)` is
exact, bounded, and consists of finitely generated free `ℤ`-modules! -/
theorem skyscraper_cone_exact {r : ℕ} (hr1 : 1 ≤ r) (π₀ : SetPart r) :
    let D := skyscraperDiagram r π₀
    let mL : ∀ j, Module ℤ (lieSpace hr1 D j) :=
      fun _ => @Pi.module _ _ ℤ _ (fun _ => TensorProduct.addCommMonoid) (fun _ => TensorProduct.leftModule)
    @IsExactComplex ℤ _
      (ConeSpace D.toPosetDiagram.cochainSpace (lieSpace hr1 D)) _
      (@instModuleConeSpace ℤ _ _ _ _ (instModuleCochainSpace _) _ mL)
      (@coneDiff ℤ _ D.toPosetDiagram.cochainSpace (lieSpace hr1 D) _
        (instModuleCochainSpace _) _ mL
        D.toPosetDiagram.diff (lieDiff hr1 D) (liePhi hr1 D)) ∧
    (∀ j : ℕ, Module.Free ℤ (ConeSpace D.toPosetDiagram.cochainSpace (lieSpace hr1 D) j)) ∧
    (∀ j : ℕ, r + 1 < j → Subsingleton (ConeSpace D.toPosetDiagram.cochainSpace (lieSpace hr1 D) j)) := by
  let D := skyscraperDiagram r π₀
  let mL : ∀ j, Module ℤ (lieSpace hr1 D j) :=
    fun _ => @Pi.module _ _ ℤ _ (fun _ => TensorProduct.addCommMonoid) (fun _ => TensorProduct.leftModule)
  have hfree_obj : ∀ π : SetPart r, Module.Free ℤ (D.obj π) := fun π => by
    by_cases h : π = π₀
    · exact Module.Free.of_equiv (skyObjEquivInt h).symm
    · have _ : Subsingleton (D.obj π) := by
        change Subsingleton (if π = π₀ then ℤ else PUnit)
        rw [if_neg h]; infer_instance
      exact Module.Free.of_subsingleton ℤ (D.obj π)
  have hfree_C : ∀ j : ℕ, Module.Free ℤ (D.toPosetDiagram.cochainSpace j) := fun j => by
    cases j with
    | zero => exact module_free_int_of_eq (hfree_obj ⊤)
    | succ k =>
      have _ : ∀ c : StrictChainP (ProperSetPart r) k, Module.Free ℤ (D.obj (c.1 0).1) :=
        fun c => hfree_obj (c.1 0).1
      exact module_free_int_of_eq (m₁ := @Pi.module _ _ ℤ _ _ _)
        (inferInstanceAs (Module.Free ℤ (∀ c : StrictChainP (ProperSetPart r) k, D.obj (c.1 0).1)))
  have hfree_L : ∀ j : ℕ, Module.Free ℤ (lieSpace hr1 D j) := fun j => by
    have h1 : ∀ π : PartOfCard r (j + 1),
        @Module.Free ℤ (D.obj π.1 ⊗[ℤ] oddLieSpace hr1 π.1) _ _ TensorProduct.leftModule := fun π => by
      have _ := hfree_obj π.1
      have _ : Module.Free ℤ (oddLieSpace hr1 π.1) := Module.Free.of_basis (oddLieBasis hr1 π.1)
      exact Module.Free.tensor
    have _ : ∀ π : PartOfCard r (j + 1), Module.Free ℤ (D.obj π.1 ⊗[ℤ] oddLieSpace hr1 π.1) :=
      fun π => module_free_int_of_eq (h1 π)
    exact module_free_int_of_eq (m₁ := @Pi.module _ _ ℤ _ _ _) inferInstance
  have hfree_cone : ∀ j : ℕ, Module.Free ℤ (ConeSpace D.toPosetDiagram.cochainSpace (lieSpace hr1 D) j)
    | 0 => module_free_int_of_eq (hfree_C 0)
    | k + 1 => module_free_int_of_eq (m₁ := Prod.instModule)
        (@Module.Free.prod ℤ _ _ _ _ _ _ _ (hfree_C (k + 1)) (hfree_L k))
  have hvan_C : ∀ j, r ≤ j → Subsingleton (D.toPosetDiagram.cochainSpace j) := fun j hj =>
    partDiagram_cochainSpace_subsingleton D hj hr1
  have hvan_L : ∀ j, r ≤ j → Subsingleton (lieSpace hr1 D j) := fun j hj => by
    have hemp : IsEmpty (PartOfCard r (j + 1)) := ⟨fun ⟨π, hπ⟩ => by
      have hle : π.parts.card ≤ r := by
        have := Finpartition.card_parts_le_card π; simpa using this
      omega⟩
    infer_instance
  have hvan_cone : ∀ j, r + 1 < j →
      Subsingleton (ConeSpace D.toPosetDiagram.cochainSpace (lieSpace hr1 D) j) := fun j hj => by
    cases j with
    | zero => omega
    | succ k =>
      have _ := hvan_C (k + 1) (by omega)
      have _ := hvan_L k (by omega)
      infer_instance
  refine ⟨?_, hfree_cone, hvan_cone⟩
  -- Prove `IsExactComplex` of `Cone(liePhi hr1 D)` via `isQuasiIso_iff_cone_exact`!
  refine (@isQuasiIso_iff_cone_exact ℤ _ D.toPosetDiagram.cochainSpace (lieSpace hr1 D) _
    (instModuleCochainSpace _) _ mL D.toPosetDiagram.diff (lieDiff hr1 D)
    D.toPosetDiagram.diff_comp_diff (lieDiff_comp_lieDiff hr1 D)
    (liePhi hr1 D) (liePhi_comm_diff hr1 D)).mp ?_
  -- Note `lieDiff hr1 D j = 0` for EVERY `j` (since `D.map hle = 0` whenever `π < τ`)!
  have hlieDiff_zero : ∀ j, lieDiff hr1 D j = 0 := fun j => by
    apply LinearMap.ext; intro x; funext π
    change ∑ τ : {τ : PartOfCard r (j + 1) // IsCover π.1 τ.1}, _ = 0
    refine Finset.sum_eq_zero fun τ _ => ?_
    have hne : π.1 ≠ τ.1.1 := τ.2.1.ne
    have hmap0 : D.map τ.2.1.le = 0 :=
      skyscraperDiagram_map_eq_zero π₀ τ.2.1.le (by
        by_cases h1 : π.1 = π₀
        · exact Or.inr fun h => hne (h1.trans h.symm)
        · exact Or.inl h1)
    rw [hmap0]
    change tensorMapS (0 : D.obj τ.1.1 →ₗ[ℤ] D.obj π.1) (dCover hr1 τ.2) (x τ.1) = 0
    induction (x τ.1) using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => rw [tensorMapS_tmul, LinearMap.zero_apply, TensorProduct.zero_tmul]
    | add u v hu hv => rw [map_add, hu, hv, add_zero]
  -- Split into `π₀ = ⊤` (`|π₀| = 1`) vs `π₀ < ⊤` (`|π₀| ≥ 2`)!
  by_cases htop : π₀ = ⊤
  · subst htop
    intro j
    cases j with
    | zero =>
      -- `C 0 = ℤ`, `C 1 = 0`, `L 0 = ℤ ⊗ oddLieSpace ⊤`, `liePhi 0 : a ↦ a ⊗ₜ topLieGen` is bijective!
      have hC1 : Subsingleton (D.toPosetDiagram.cochainSpace 1) := by
        have _ : ∀ c : StrictChainP (ProperSetPart r) 0, Subsingleton (D.obj (c.1 0).1) := fun c => by
          change Subsingleton (if (c.1 0).1 = ⊤ then ℤ else PUnit)
          rw [if_neg (c.1 0).2]; infer_instance
        exact show Subsingleton (∀ c : StrictChainP (ProperSetPart r) 0, D.obj (c.1 0).1) from inferInstance
      have hkerC : LinearMap.ker (D.toPosetDiagram.diff 0) = ⊤ := by
        rw [Submodule.eq_top_iff']; intro a; rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
      have hkerL : LinearMap.ker (lieDiff hr1 D 0) = ⊤ := by rw [hlieDiff_zero 0]; exact LinearMap.ker_zero
      -- `liePhi hr1 D 0` is bijective!
      have hbij0 : Function.Bijective (liePhi hr1 D 0) := liePhi_zero_bijective hr1 D
      constructor
      · intro x y hxy; exact Subtype.ext (hbij0.1 (congrArg Subtype.val hxy))
      · intro ⟨y, _⟩
        obtain ⟨a, ha⟩ := hbij0.2 y
        exact ⟨⟨a, by rw [hkerC]; trivial⟩, Subtype.ext ha⟩
    | succ k =>
      -- Both `C (k + 1)` and `L (k + 1)` are `Subsingleton` when `π₀ = ⊤`!
      have hC : Subsingleton (D.toPosetDiagram.cochainSpace (k + 1)) := by
        have _ : ∀ c : StrictChainP (ProperSetPart r) k, Subsingleton (D.obj (c.1 0).1) := fun c => by
          change Subsingleton (if (c.1 0).1 = ⊤ then ℤ else PUnit)
          rw [if_neg (c.1 0).2]; infer_instance
        exact show Subsingleton (∀ c : StrictChainP (ProperSetPart r) k, D.obj (c.1 0).1) from inferInstance
      have hL : Subsingleton (lieSpace hr1 D (k + 1)) := by
        have _ : ∀ π : PartOfCard r (k + 2), Subsingleton (D.obj π.1) := fun π => by
          change Subsingleton (if π.1 = ⊤ then ℤ else PUnit)
          have hne : π.1 ≠ ⊤ := fun h => by
            have h2 := π.2
            rw [h, parts_card_top hr1] at h2
            omega
          rw [if_neg hne]; infer_instance
        have _ : ∀ π : PartOfCard r (k + 2), Subsingleton (D.obj π.1 ⊗[ℤ] oddLieSpace hr1 π.1) := fun π => by
          refine subsingleton_iff.mpr fun x y => ?_
          have h0 : ∀ z : D.obj π.1 ⊗[ℤ] oddLieSpace hr1 π.1, z = 0 := fun z => by
            induction z using TensorProduct.induction_on with
            | zero => rfl
            | tmul a v => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
            | add u v hu hv => rw [hu, hv, add_zero]
          rw [h0 x, h0 y]
        infer_instance
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  · -- Main case `π₀ ≠ ⊤`: `m := π₀.parts.card ≥ 2`!
    set m := π₀.parts.card
    have hm2 : 2 ≤ m := by
      have hpos : 1 ≤ m := by
        obtain ⟨B, hB, _⟩ := π₀.exists_mem (Finset.mem_univ (⟨0, hr1⟩ : Fin r))
        exact Finset.card_pos.mpr ⟨B, hB⟩
      have hne1 : m ≠ 1 := fun h => htop ((eq_top_iff_parts_card_eq_one hr1 π₀).mpr h)
      omega
    have hπ₀_lt : π₀ < ⊤ := lt_top_iff_ne_top.mpr htop
    -- First identify `D.toPosetDiagram.cochainSpace 0 = PUnit` (`Subsingleton`) and
    -- `D.toPosetDiagram.cochainSpace (k + 1) ≃ₗ[ℤ] (constPosetDiagram ℤ (OpenUpper π₀)).cochainSpace k`!
    have hC0_sub : Subsingleton (D.toPosetDiagram.cochainSpace 0) := by
      change Subsingleton (if (⊤ : SetPart r) = π₀ then ℤ else PUnit)
      rw [if_neg (Ne.symm htop)]; infer_instance
    let c₀ : StrictChainP (ProperSetPart r) 0 :=
      ⟨fun _ => ⟨π₀, htop⟩, fun p q h => absurd h (by fin_cases p; fin_cases q; simp)⟩
    let prep : ∀ n : ℕ, StrictChainP (OpenUpper π₀) n → StrictChainP (ProperSetPart r) (n + 1) :=
      fun n d =>
        ⟨Fin.cons ⟨π₀, htop⟩ (fun l => ⟨(d.1 l).1, (d.1 l).2.2.ne⟩), by
          intro p q
          refine Fin.cases ?_ (fun p' => ?_) p <;> refine Fin.cases ?_ (fun q' => ?_) q <;> intro hpq
          · exact absurd hpq (lt_irrefl _)
          · simp only [Fin.cons_zero, Fin.cons_succ]; exact (d.1 q').2.1
          · exact absurd hpq (Fin.not_lt_zero _)
          · simp only [Fin.cons_succ]; exact d.2 (Fin.succ_lt_succ_iff.mp hpq)⟩
    let dNeg := @negDiff ℤ _ (constPosetDiagram ℤ (OpenUpper π₀)).cochainSpace _
      (instModuleCochainSpace _) (constPosetDiagram ℤ (OpenUpper π₀)).diff
    let eSky : ∀ k : ℕ, @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _
        (D.toPosetDiagram.cochainSpace (k + 1)) ((constPosetDiagram ℤ (OpenUpper π₀)).cochainSpace k)
        _ _ (instModuleCochainSpace _ (k + 1)) (instModuleCochainSpace _ k)
      | 0 =>
        { toFun := fun f => skyObjEquivInt (π₀ := π₀) rfl (f c₀)
          invFun := fun a c =>
            if h : (c.1 0).1 = π₀ then (skyObjEquivInt h).symm a
            else cast (show PUnit = D.toPosetDiagram.obj (c.1 0) by
              change PUnit = if (c.1 0).1 = π₀ then ℤ else PUnit; rw [if_neg h]) PUnit.unit
          left_inv := fun f => funext fun c => by
            let f' : ∀ c' : StrictChainP (ProperSetPart r) 0, D.obj (c'.1 0).1 := f
            change (if h : (c.1 0).1 = π₀ then (skyObjEquivInt h).symm (skyObjEquivInt (π₀ := π₀) rfl (f' c₀))
              else cast _ PUnit.unit) = f' c
            by_cases h : (c.1 0).1 = π₀
            · rw [dif_pos h]
              have hc : c = c₀ := Subtype.ext (funext fun l => by fin_cases l; exact Subtype.ext h)
              subst hc; exact (skyObjEquivInt (π₀ := π₀) rfl).symm_apply_apply (f' c₀)
            · rw [dif_neg h]
              have _ : Subsingleton (D.obj (c.1 0).1) := by
                change Subsingleton (if (c.1 0).1 = π₀ then ℤ else PUnit); rw [if_neg h]; infer_instance
              exact Subsingleton.elim _ _
          right_inv := fun a => by
            let a' : ℤ := a
            change skyObjEquivInt (π₀ := π₀) rfl
              (if h : (c₀.1 0).1 = π₀ then (skyObjEquivInt h).symm a' else cast _ PUnit.unit) = a'
            rw [dif_pos rfl]
            exact (skyObjEquivInt (π₀ := π₀) rfl).apply_symm_apply a'
          map_add' := fun f g => map_add (skyObjEquivInt (π₀ := π₀) rfl) (f c₀) (g c₀)
          map_smul' := fun s f => map_smul (skyObjEquivInt (π₀ := π₀) rfl) s (f c₀) }
      | k' + 1 =>
        { toFun := fun f d => skyObjEquivInt (π₀ := π₀) rfl (f (prep k' d))
          invFun := fun g c =>
            if h : (c.1 0).1 = π₀ then
              (skyObjEquivInt h).symm
                (g ⟨fun l => ⟨(c.1 l.succ).1, h ▸ c.2 (Fin.succ_pos l), lt_top_iff_ne_top.mpr (c.1 l.succ).2⟩,
                  fun p q hpq => c.2 (Fin.succ_lt_succ_iff.mpr hpq)⟩)
            else cast (show PUnit = D.toPosetDiagram.obj (c.1 0) by
              change PUnit = if (c.1 0).1 = π₀ then ℤ else PUnit; rw [if_neg h]) PUnit.unit
          left_inv := fun f => funext fun c => by
            let f' : ∀ c' : StrictChainP (ProperSetPart r) (k' + 1), D.obj (c'.1 0).1 := f
            change (if h : (c.1 0).1 = π₀ then
                (skyObjEquivInt h).symm (skyObjEquivInt (π₀ := π₀) rfl (f' (prep k' _)))
              else cast _ PUnit.unit) = f' c
            by_cases h : (c.1 0).1 = π₀
            · rw [dif_pos h]
              have hc : prep k' ⟨fun l => ⟨(c.1 l.succ).1, h ▸ c.2 (Fin.succ_pos l), lt_top_iff_ne_top.mpr (c.1 l.succ).2⟩,
                  fun p q hpq => c.2 (Fin.succ_lt_succ_iff.mpr hpq)⟩ = c := by
                apply Subtype.ext; funext l
                refine Fin.cases ?_ (fun l' => ?_) l
                · exact Subtype.ext h.symm
                · rfl
              have htr : ∀ (c₁ : StrictChainP (ProperSetPart r) (k' + 1)) (hc₁ : c₁ = c)
                  (h₁ : (c₁.1 0).1 = π₀),
                  (skyObjEquivInt h).symm (skyObjEquivInt h₁ (f' c₁)) = f' c := by
                rintro _ rfl _; exact (skyObjEquivInt h).symm_apply_apply (f' _)
              exact htr _ hc rfl
            · rw [dif_neg h]
              have _ : Subsingleton (D.obj (c.1 0).1) := by
                change Subsingleton (if (c.1 0).1 = π₀ then ℤ else PUnit); rw [if_neg h]; infer_instance
              exact Subsingleton.elim _ _
          right_inv := fun g => funext fun d => by
            let g' : StrictChainP (OpenUpper π₀) k' → ℤ := g
            have hstep : ∀ (c : StrictChainP (ProperSetPart r) (k' + 1)) (hc : (c.1 0).1 = π₀)
                (hd : (⟨fun l => ⟨(c.1 l.succ).1, hc ▸ c.2 (Fin.succ_pos l),
                    lt_top_iff_ne_top.mpr (c.1 l.succ).2⟩,
                  fun _ _ hpq => c.2 (Fin.succ_lt_succ_iff.mpr hpq)⟩ : StrictChainP (OpenUpper π₀) k') = d),
                skyObjEquivInt hc (if h' : (c.1 0).1 = π₀ then (skyObjEquivInt h').symm
                  (g' ⟨fun l => ⟨(c.1 l.succ).1, h' ▸ c.2 (Fin.succ_pos l),
                    lt_top_iff_ne_top.mpr (c.1 l.succ).2⟩,
                    fun _ _ hpq => c.2 (Fin.succ_lt_succ_iff.mpr hpq)⟩)
                  else cast (show PUnit = D.obj (c.1 0).1 by
                    change PUnit = if (c.1 0).1 = π₀ then ℤ else PUnit; rw [if_neg h']) PUnit.unit) = g' d := by
              intro c hc hd
              rw [dif_pos hc, hd]
              exact (skyObjEquivInt hc).apply_symm_apply (g' d)
            exact hstep (prep k' d) rfl (Subtype.ext (funext fun _ => rfl))
          map_add' := fun f g => funext fun d => map_add (skyObjEquivInt (π₀ := π₀) rfl) (f (prep k' d)) (g (prep k' d))
          map_smul' := fun s f => funext fun d => map_smul (skyObjEquivInt (π₀ := π₀) rfl) s (f (prep k' d)) }
    -- Verify `eSky` intertwines `D.diff (k + 1)` with `dNeg k`!
    have heSky_comm :=
      @ext_cochain_comm ℤ _ (fun n => D.toPosetDiagram.cochainSpace (n + 1))
        (constPosetDiagram ℤ (OpenUpper π₀)).cochainSpace
        _ (fun n => instModuleCochainSpace _ (n + 1)) _ (instModuleCochainSpace _)
        (fun n => D.toPosetDiagram.diff (n + 1)) dNeg eSky (fun k f => by
      funext d
      cases k with
      | zero =>
        let f' : ∀ c : StrictChainP (ProperSetPart r) 0, D.obj (c.1 0).1 := f
        let c₁ := prep 0 d
        let e0 := skyObjEquivInt (π₀ := π₀) (show (c₁.1 0).1 = π₀ from rfl)
        change e0 (∑ l : Fin 2, ((-1 : ℤ) ^ l.1) • D.map (strictChain_zero_le_face c₁ l) (f' (strictFace c₁ l))) =
          -(skyObjEquivInt (π₀ := π₀) rfl (f' c₀))
        rw [map_sum, Fin.sum_univ_two]
        have hmap0 : D.map (strictChain_zero_le_face c₁ 0) = 0 :=
          skyscraperDiagram_map_eq_zero π₀ _ (Or.inr (d.1 0).2.1.ne')
        rw [hmap0, LinearMap.zero_apply, smul_zero, map_zero, zero_add]
        have hface1 : strictFace c₁ 1 = c₀ := by
          apply Subtype.ext; funext l; fin_cases l; rfl
        have htr : ∀ (c : StrictChainP (ProperSetPart r) 0) (hc : c = c₀)
            (hle : (c₁.1 0).1 ≤ (c.1 0).1),
            e0 (D.map hle (f' c)) = skyObjEquivInt (π₀ := π₀) rfl (f' c₀) := by
          rintro _ rfl hle
          have hself : D.map hle = LinearMap.id := skyscraperDiagram_map_self π₀ hle
          rw [hself]; rfl
        rw [map_zsmul, htr _ hface1 _, Fin.val_one, pow_one, neg_one_zsmul]
      | succ k' =>
        let f' : ∀ c : StrictChainP (ProperSetPart r) (k' + 1), D.obj (c.1 0).1 := f
        let c₁ := prep (k' + 1) d
        let e0 := skyObjEquivInt (π₀ := π₀) (show (c₁.1 0).1 = π₀ from rfl)
        change e0 (∑ l : Fin (k' + 3), ((-1 : ℤ) ^ l.1) • D.map (strictChain_zero_le_face c₁ l) (f' (strictFace c₁ l))) =
          -(∑ l : Fin (k' + 2), ((-1 : ℤ) ^ l.1) • skyObjEquivInt (π₀ := π₀) rfl (f' (prep k' (strictFace d l))))
        rw [map_sum, Fin.sum_univ_succ]
        have hmap0 : D.map (strictChain_zero_le_face c₁ 0) = 0 :=
          skyscraperDiagram_map_eq_zero π₀ _ (Or.inr (d.1 0).2.1.ne')
        rw [hmap0, LinearMap.zero_apply, smul_zero, map_zero, zero_add, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hface : strictFace c₁ l.succ = prep k' (strictFace d l) := by
          apply Subtype.ext; funext p
          refine Fin.cases ?_ (fun p' => ?_) p
          · simp [c₁, prep, strictFace]
          · have hidx : l.succ.succAbove p'.succ = (l.succAbove p').succ := by
              by_cases h : p'.castSucc < l
              · have h1 : p'.succ.castSucc < l.succ := Nat.succ_lt_succ h
                rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h]
                rfl
              · have hle : l ≤ p'.castSucc := not_lt.mp h
                have h1 : l.succ ≤ p'.succ.castSucc := Nat.succ_le_succ hle
                rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ hle]
            apply Subtype.ext
            change ((prep (k' + 1) d).1 (l.succ.succAbove p'.succ)).1 = (d.1 (l.succAbove p')).1
            rw [hidx]; rfl
        have htr : ∀ (c : StrictChainP (ProperSetPart r) (k' + 1)) (hc : c = prep k' (strictFace d l))
            (hle : (c₁.1 0).1 ≤ (c.1 0).1),
            e0 (D.map hle (f' c)) = skyObjEquivInt (π₀ := π₀) rfl (f' (prep k' (strictFace d l))) := by
          rintro _ rfl hle
          have hself : D.map hle = LinearMap.id := skyscraperDiagram_map_self π₀ hle
          rw [hself]; rfl
        rw [map_zsmul, htr _ hface _, Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul])
    -- Compute `Cohomology D.cochainSpace D.diff j` from `openPart_int_cohomology m hm2` + `openUpperEquivOpenPart π₀`!
    obtain ⟨hopen_van, ⟨eOpen⟩⟩ := openPart_int_cohomology m hm2
    have hupper_co := fun k =>
      (@cohomologyEquivNeg ℤ _ (constPosetDiagram ℤ (OpenUpper π₀)).cochainSpace _
        (instModuleCochainSpace _) (constPosetDiagram ℤ (OpenUpper π₀)).diff k).trans
      (@cohomologyEquivOfEquiv ℤ _
        (constPosetDiagram ℤ (OpenUpper π₀)).cochainSpace
        (constPosetDiagram ℤ (OpenPart m)).cochainSpace
        _ (instModuleCochainSpace _) _ (instModuleCochainSpace _)
        (constPosetDiagram ℤ (OpenUpper π₀)).diff
        (constPosetDiagram ℤ (OpenPart m)).diff
        (constPosetCochainEquiv (S := ℤ) (openUpperEquivOpenPart π₀))
        (constPosetCochainEquiv_comm (S := ℤ) (openUpperEquivOpenPart π₀)) k)
    -- Also `Cohomology (D.cochainSpace) (D.diff) (k + 1) ≃ₗ[ℤ] Cohomology (OpenUpper π₀) dNeg k`!
    have hD_shift : ∀ k : ℕ,
        @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _
          (@Cohomology ℤ _ D.toPosetDiagram.cochainSpace _ (instModuleCochainSpace _) D.toPosetDiagram.diff (k + 1))
          (@Cohomology ℤ _ (constPosetDiagram ℤ (OpenUpper π₀)).cochainSpace _ (instModuleCochainSpace _) dNeg k)
          _ _
          (@instModuleCohomology ℤ _ D.toPosetDiagram.cochainSpace _ (instModuleCochainSpace _)
            D.toPosetDiagram.diff (k + 1))
          (@instModuleCohomology ℤ _ (constPosetDiagram ℤ (OpenUpper π₀)).cochainSpace _
            (instModuleCochainSpace _) dNeg k) := fun k => by
      cases k with
      | zero =>
        have hbot : (LinearMap.range (D.toPosetDiagram.diff 0)).comap
            (LinearMap.ker (D.toPosetDiagram.diff 1)).subtype = ⊥ := by
          rw [Submodule.eq_bot_iff]; rintro x ⟨y, hy⟩
          have hy0 : y = 0 := Subsingleton.elim y 0
          rw [hy0, map_zero] at hy; exact Subtype.ext hy.symm
        have heq0 : ∀ x : D.toPosetDiagram.cochainSpace 1,
            x ∈ LinearMap.ker (D.toPosetDiagram.diff 1) ↔
            eSky 0 x ∈ LinearMap.ker (dNeg 0) := fun x => by
          rw [LinearMap.mem_ker, LinearMap.mem_ker]
          have h1 := LinearMap.congr_fun (heSky_comm 0) x
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
          rw [← h1]
          exact (map_eq_zero_iff (eSky 1) (eSky 1).injective).symm
        let eKer : @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _
            (LinearMap.ker (D.toPosetDiagram.diff 1)) (LinearMap.ker (dNeg 0)) _ _
            (LinearMap.ker (D.toPosetDiagram.diff 1)).module (LinearMap.ker (dNeg 0)).module :=
          { toFun := fun x => ⟨eSky 0 x.1, (heq0 x.1).mp x.2⟩
            invFun := fun y => ⟨(eSky 0).symm y.1, (heq0 _).mpr (by simp [y.2])⟩
            left_inv := fun x => Subtype.ext ((eSky 0).symm_apply_apply x.1)
            right_inv := fun y => Subtype.ext ((eSky 0).apply_symm_apply y.1)
            map_add' := fun x y => Subtype.ext (map_add (eSky 0) x.1 y.1)
            map_smul' := fun s x => Subtype.ext (map_smul (eSky 0) s x.1) }
        exact (Submodule.quotEquivOfEqBot _ hbot).trans eKer
      | succ k' =>
        exact @cohomologyEquivOfEquiv ℤ _ (fun n => D.toPosetDiagram.cochainSpace (n + 1))
          (constPosetDiagram ℤ (OpenUpper π₀)).cochainSpace _ (fun n => instModuleCochainSpace _ (n + 1))
          _ (instModuleCochainSpace _)
          (fun n => D.toPosetDiagram.diff (n + 1)) dNeg
          eSky heSky_comm (k' + 1)
    -- Now check `inducedCohomologyMap` in EVERY degree `j : ℕ`!
    intro j
    by_cases hj : j = m - 1
    · -- Top degree `j = m - 1 = (m - 2) + 1`: BOTH sides are free `ℤ`-modules of rank `(m - 1)!`,
      -- and `inducedCohomologyMap` is SURJECTIVE by `chainLieElem_combChain`, hence BIJECTIVE!
      subst hj
      have hdeg : m - 1 = (m - 2) + 1 := by omega
      rw [hdeg]
      -- Build `eDom : Cohomology D ((m - 2) + 1) ≃ₗ[ℤ] (Fin (m - 1).factorial → ℤ)`:
      let eDom := ((hD_shift (m - 2)).trans (hupper_co (m - 2))).trans
        (@linearEquivIntOfEq _ _ _ _ _ (@instModuleCohomology ℤ _ _ _ (instModuleCochainSpace _) _ _)
          _ (AddCommGroup.toIntModule _) eOpen)
      -- Build `eCod : Cohomology (lieSpace hr1 D) (lieDiff hr1 D) ((m - 2) + 1) ≃ₗ[ℤ] (Fin (m - 1).factorial → ℤ)`!
      let π₀card : PartOfCard r (((m - 2) + 1) + 1) := ⟨π₀, by omega⟩
      let eTensor : (D.obj π₀ ⊗[ℤ] oddLieSpace hr1 π₀) ≃ₗ[ℤ] oddLieSpace hr1 π₀ :=
        (TensorProduct.congr (skyObjEquivInt (π₀ := π₀) rfl) (LinearEquiv.refl ℤ _)).trans
          (TensorProduct.lid ℤ _)
      let hL_equiv : @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _
          (lieSpace hr1 D ((m - 2) + 1)) (oddLieSpace hr1 π₀) _ _ (mL ((m - 2) + 1)) _ :=
        { toFun := fun f => eTensor (f π₀card)
          invFun := fun v π =>
            if h : π = π₀card then h ▸ eTensor.symm v
            else 0
          left_inv := fun f => funext fun π => by
            dsimp only
            by_cases h : π = π₀card
            · subst h; simp
            · rw [dif_neg h]
              have hne : π.1 ≠ π₀ := fun heq => h (Subtype.ext heq)
              have hsub : Subsingleton (D.obj π.1) := by
                change Subsingleton (if π.1 = π₀ then ℤ else PUnit); rw [if_neg hne]; infer_instance
              have h0 : ∀ {M : Type} [AddCommGroup M] [Subsingleton M] (z : M ⊗[ℤ] oddLieSpace hr1 π.1),
                  z = 0 := fun z => by
                induction z using TensorProduct.induction_on with
                | zero => rfl
                | tmul a v => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
                | add u v hu hv => rw [hu, hv, add_zero]
              exact (@h0 (D.obj π.1) _ hsub (f π)).symm
          right_inv := fun v => by simp
          map_add' := fun f g => map_add eTensor (f π₀card) (g π₀card)
          map_smul' := fun s f => map_smul eTensor s (f π₀card) }
      -- Since `lieDiff = 0`, `Cohomology (lieSpace hr1 D) (lieDiff hr1 D) ((m - 2) + 1) ≃ₗ[ℤ] oddLieSpace hr1 π₀`!
      have hkerL : LinearMap.ker (lieDiff hr1 D ((m - 2) + 1)) = ⊤ := by
        rw [hlieDiff_zero]; exact LinearMap.ker_zero
      have hbotL : (LinearMap.range (lieDiff hr1 D (m - 2))).comap
          (LinearMap.ker (lieDiff hr1 D ((m - 2) + 1))).subtype = ⊥ := by
        rw [hlieDiff_zero (m - 2), LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype]
      let eCohL := ((Submodule.quotEquivOfEqBot _ hbotL).trans
        (LinearEquiv.ofTop (LinearMap.ker (lieDiff hr1 D ((m - 2) + 1))) hkerL)).trans hL_equiv
      let eLieFin : oddLieSpace hr1 π₀ ≃ₗ[ℤ] (Fin (m - 1).factorial → ℤ) :=
        ((oddLieBasis hr1 π₀).equivFun).trans
          (LinearEquiv.funCongrLeft ℤ ℤ
            ((Fintype.equivFinOfCardEq (card_combOrder hr1 π₀)).symm))
      let eCod := eCohL.trans
        (@linearEquivIntOfEq _ _ _ _ _ _ _ (AddCommGroup.toIntModule _) eLieFin)
      let phiCo := @inducedCohomologyMap ℤ _ D.toPosetDiagram.cochainSpace (lieSpace hr1 D)
        _ (instModuleCochainSpace _) _ mL D.toPosetDiagram.diff (lieDiff hr1 D)
        (liePhi hr1 D) (liePhi_comm_diff hr1 D) ((m - 2) + 1)
      -- Prove `phiCo` is SURJECTIVE onto `Cohomology (lieSpace) ((m - 2) + 1)` via `chainLieElem_combChain`!
      have hsurj_co : Function.Surjective phiCo := by
        suffices hsurj_odd : Function.Surjective (eCohL.toLinearMap.comp phiCo) by
          intro y
          obtain ⟨x, hx⟩ := hsurj_odd (eCohL y)
          exact ⟨x, eCohL.injective hx⟩
        rw [← LinearMap.range_eq_top, eq_top_iff]
        intro v _
        rw [← (oddLieBasis hr1 π₀).sum_repr v]
        refine Submodule.sum_mem _ fun ord _ => Submodule.smul_mem _ _ ?_
        -- Construct the cocycle `x_ord := Pi.single (combChain hr1 π₀ hm2 ord) 1` in `D.cochainSpace ((m - 2) + 1)`!
        let c_ord : StrictChainP (ProperSetPart r) (m - 2) := combChain hr1 π₀ hm2 ord
        have hc0 : (c_ord.1 0).1 = π₀ := combStage_zero hr1 π₀ ord
        let x_ord : D.toPosetDiagram.cochainSpace ((m - 2) + 1) :=
          Pi.single c_ord ((skyObjEquivInt hc0).symm (1 : ℤ))
        have hx_ker : x_ord ∈ LinearMap.ker (D.toPosetDiagram.diff ((m - 2) + 1)) := by
          rw [LinearMap.mem_ker]; funext c
          -- No strict chain of length `m - 1` can start at `π₀` (which has only `m` blocks)!
          by_cases h0 : (c.1 0).1 = π₀
          · exfalso
            have hstep := strictChain_card_step hr1 c (Fin.last ((m - 2) + 1))
            rw [h0] at hstep
            have htop_c : (c.1 (Fin.last ((m - 2) + 1))).1 = ⊤ :=
              eq_top_of_parts_card_eq_one hr1 (by
                have hpos : 1 ≤ (c.1 (Fin.last ((m - 2) + 1))).1.parts.card := by
                  obtain ⟨B, hB, _⟩ := (c.1 (Fin.last ((m - 2) + 1))).1.exists_mem (Finset.mem_univ ⟨0, hr1⟩)
                  exact Finset.card_pos.mpr ⟨B, hB⟩
                simp only [Fin.val_last] at hstep; omega)
            exact (c.1 (Fin.last ((m - 2) + 1))).2 htop_c
          · have hsub : Subsingleton (D.obj (c.1 0).1) := by
              change Subsingleton (if (c.1 0).1 = π₀ then ℤ else PUnit); rw [if_neg h0]; infer_instance
            exact @Subsingleton.elim (D.obj (c.1 0).1) hsub _ _
        refine ⟨Submodule.Quotient.mk ⟨x_ord, hx_ker⟩, ?_⟩
        -- Evaluate `liePhi hr1 D ((m - 2) + 1) x_ord` at `π₀card`: only `c = c_ord` contributes, giving `1 ⊗ₜ partComb hr1 π₀ ord`!
        have hphi : liePhi hr1 D ((m - 2) + 1) x_ord π₀card =
            ((skyObjEquivInt (π₀ := π₀) rfl).symm (1 : ℤ)) ⊗ₜ[ℤ]
              ⟨partComb hr1 π₀ ord, Submodule.subset_span ⟨ord, rfl⟩⟩ := by
          change ∑ c : {c : StrictChainP (ProperSetPart r) (m - 2) // (c.1 0).1 = π₀},
              (cast (congrArg D.obj c.2) (x_ord c.1)) ⊗ₜ[ℤ]
                (cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) c.2)
                  (chainLieElem hr1 c.1 (by rw [c.2]; omega))) = _
          rw [Finset.sum_eq_single ⟨c_ord, hc0⟩]
          · congr 1
            · rw [show x_ord c_ord = (skyObjEquivInt hc0).symm 1 from Pi.single_eq_same c_ord _]
              have htr1 : ∀ (τ : SetPart r) (h : τ = π₀),
                  cast (congrArg D.obj h) ((skyObjEquivInt h).symm 1) = (skyObjEquivInt (π₀ := π₀) rfl).symm 1 := by
                rintro _ rfl; rfl
              exact htr1 _ hc0
            · apply Subtype.ext
              have hval : (cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) hc0)
                  (chainLieElem hr1 c_ord (by rw [hc0]; omega))).1 = (chainLieElem hr1 c_ord (by rw [hc0]; omega)).1 := by
                have htr : ∀ (τ : SetPart r) (h : τ = π₀) (u : oddLieSpace hr1 τ),
                    (cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) h) u).1 = u.1 := by rintro _ rfl _; rfl
                exact htr _ hc0 _
              rw [hval]
              exact chainLieElem_combChain hr1 π₀ hm2 ord
          · intro c _ hne
            have hne1 : c.1 ≠ c_ord := fun h => hne (Subtype.ext h)
            have hx0 : x_ord c.1 = 0 := Pi.single_eq_of_ne hne1 _
            rw [hx0]
            have hcast0 : ∀ (τ : SetPart r) (h : τ = π₀),
                cast (congrArg D.obj h) (0 : D.obj τ) = 0 := by rintro _ rfl; rfl
            change cast (congrArg D.obj c.2) (0 : D.obj (c.1.1 0).1) ⊗ₜ[ℤ] _ = 0
            rw [hcast0 _ c.2, TensorProduct.zero_tmul]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        -- Apply `eCohL`:
        change eTensor (liePhi hr1 D ((m - 2) + 1) x_ord π₀card) = oddLieBasis hr1 π₀ ord
        rw [hphi]
        change (TensorProduct.lid ℤ (oddLieSpace hr1 π₀))
          ((TensorProduct.congr (skyObjEquivInt (π₀ := π₀) rfl) (LinearEquiv.refl ℤ _))
            (((skyObjEquivInt (π₀ := π₀) rfl).symm (1 : ℤ)) ⊗ₜ[ℤ]
              ⟨partComb hr1 π₀ ord, Submodule.subset_span ⟨ord, rfl⟩⟩)) = oddLieBasis hr1 π₀ ord
        rw [TensorProduct.congr_tmul, LinearEquiv.apply_symm_apply, LinearEquiv.refl_apply,
          TensorProduct.lid_tmul, one_zsmul]
        unfold oddLieBasis
        exact (Module.Basis.span_apply _ ord).symm
      -- Apply `surjective_int_endomorphism_bijective` to `eCod ∘ phiCo ∘ eDom.symm`!
      let endo : (Fin (m - 1).factorial → ℤ) →ₗ[ℤ] (Fin (m - 1).factorial → ℤ) :=
        (eCod.toLinearMap.comp phiCo).comp eDom.symm.toLinearMap
      have hendo_bij : Function.Bijective endo :=
        surjective_int_endomorphism_bijective endo
          (eCod.surjective.comp (hsurj_co.comp eDom.symm.surjective))
      have hfac : (phiCo : _ → _) = eCod.symm ∘ endo ∘ eDom := funext fun x => by
        change phiCo x = eCod.symm (eCod (phiCo (eDom.symm (eDom x))))
        rw [eDom.symm_apply_apply]
        exact (eCod.symm_apply_apply (phiCo x)).symm
      change Function.Bijective phiCo
      rw [hfac]
      exact eCod.symm.bijective.comp (hendo_bij.comp eDom.bijective)
    · -- All other degrees `j ≠ m - 1`: BOTH cohomologies are `Subsingleton`, hence trivially bijective!
      have hDomSub : Subsingleton (@Cohomology ℤ _ D.toPosetDiagram.cochainSpace _
          (instModuleCochainSpace _) D.toPosetDiagram.diff j) := by
        cases j with
        | zero => exact subsingleton_iff.mpr fun x y => Subtype.ext (@Subsingleton.elim _ hC0_sub x.1 y.1)
        | succ k =>
          have hk_ne : k ≠ m - 2 := by omega
          exact @Equiv.subsingleton _ _ ((hD_shift k).trans (hupper_co k)).toEquiv (hopen_van k hk_ne)
      have hCodSub : Subsingleton (@Cohomology ℤ _ (lieSpace hr1 D) _ mL (lieDiff hr1 D) j) := by
        have hLsub : Subsingleton (lieSpace hr1 D j) := by
          have _ : ∀ π : PartOfCard r (j + 1), Subsingleton (D.obj π.1 ⊗[ℤ] oddLieSpace hr1 π.1) := fun π => by
            have hsub : Subsingleton (D.obj π.1) := by
              change Subsingleton (if π.1 = π₀ then ℤ else PUnit)
              have hne : π.1 ≠ π₀ := fun h => hj (by have := h ▸ π.2; omega)
              rw [if_neg hne]; infer_instance
            refine subsingleton_iff.mpr fun x y => ?_
            have h0 : ∀ {M : Type} [AddCommGroup M] [Subsingleton M] (z : M ⊗[ℤ] oddLieSpace hr1 π.1),
                z = 0 := fun z => by
              induction z using TensorProduct.induction_on with
              | zero => rfl
              | tmul a v => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
              | add u v hu hv => rw [hu, hv, add_zero]
            rw [@h0 (D.obj π.1) _ hsub x, @h0 (D.obj π.1) _ hsub y]
          exact show Subsingleton (∀ π : PartOfCard r (j + 1), D.obj π.1 ⊗[ℤ] oddLieSpace hr1 π.1) from
            inferInstance
        cases j with
        | zero => exact subsingleton_iff.mpr fun x y => Subtype.ext (@Subsingleton.elim _ hLsub x.1 y.1)
        | succ k =>
          exact subsingleton_iff.mpr fun a b => Quotient.inductionOn₂' a b fun x y =>
            congrArg Submodule.Quotient.mk (Subtype.ext (@Subsingleton.elim _ hLsub x.1 y.1))
      exact ⟨fun _ _ _ => @Subsingleton.elim _ hDomSub _ _, fun y => ⟨0, @Subsingleton.elim _ hCodSub _ _⟩⟩

/-! ## Section 4: Finite Filtration and Proposition 8 (`prop:qi`) for ALL `r ≥ 2` and ALL `D` -/

set_option maxHeartbeats 2400000 in
/-- **Proposition 8 (`prop:qi` of `paper.tex`, Filtered quasi-isomorphism to the minimal odd
free Lie cobar complex)**:
For EVERY `r ≥ 2`, EVERY commutative ring `S`, and EVERY contravariant diagram `D : PartDiagram S r`,
the canonical `S`-linear cochain map
`Φ : C^•_chain(D) → D^•_Lie(D)`
induces an `S`-module isomorphism on EVERY cohomology group `H^j`! -/
theorem proposition_8_filtered_qi {S : Type*} [CommRing S] {r : ℕ} (hr2 : 2 ≤ r)
    (D : PartDiagram S r) :
    IsQuasiIso D.toPosetDiagram.cochainSpace (lieSpace (by omega : 1 ≤ r) D)
      D.toPosetDiagram.diff (lieDiff (by omega : 1 ≤ r) D)
      (liePhi (by omega : 1 ≤ r) D) (liePhi_comm_diff (by omega : 1 ≤ r) D) := by
  have hr1 : 1 ≤ r := by omega
  rw [isQuasiIso_iff_cone_exact _ _ _ _
    D.toPosetDiagram.diff_comp_diff (lieDiff_comp_lieDiff hr1 D) (liePhi hr1 D) (liePhi_comm_diff hr1 D)]
  -- Define the decreasing filtration `F b j` (`1 ≤ b ≤ r + 1`) on `Cone(liePhi hr1 D)` consisting
  -- of elements supported on chains `c` with `b ≤ (c.1 0).1.parts.card` and partitions `π` with `b ≤ π.parts.card`!
  let Cone := ConeSpace D.toPosetDiagram.cochainSpace (lieSpace hr1 D)
  let dCone := coneDiff D.toPosetDiagram.cochainSpace (lieSpace hr1 D)
    D.toPosetDiagram.diff (lieDiff hr1 D) (liePhi hr1 D)
  let Fsub : ℕ → ∀ j : ℕ, Submodule S (Cone j) := fun b j =>
    match j with
    | 0 => if b ≤ 1 then ⊤ else ⊥
    | k + 1 =>
      { carrier := {p | (∀ c : StrictChainP (ProperSetPart r) k, (c.1 0).1.parts.card < b → p.1 c = 0) ∧
          (∀ π : PartOfCard r (k + 1), π.1.parts.card < b → p.2 π = 0)}
        zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        add_mem' := fun {p q} hp hq =>
          ⟨fun c hc => by change p.1 c + q.1 c = 0; rw [hp.1 c hc, hq.1 c hc, add_zero],
           fun π hπ => by change p.2 π + q.2 π = 0; rw [hp.2 π hπ, hq.2 π hπ, add_zero]⟩
        smul_mem' := fun s {p} hp =>
          ⟨fun c hc => by change s • p.1 c = 0; rw [hp.1 c hc, smul_zero],
           fun π hπ => by change s • p.2 π = 0; rw [hp.2 π hπ, smul_zero]⟩ }
  -- Verify `dCone j` preserves `Fsub b`: since `D.diff` and `lieDiff` only decrease or preserve `parts.card`!
  -- Wait: `D.diff` maps `c' ↦ c` with `c.1 0 ≤ c'.1 0`, so `c.1 0.parts.card ≥ c'.1 0.parts.card`!
  -- Wait: CHECK DIRECTION! If `c.1 0.parts.card < b`, then `c'.1 0.parts.card ≤ c.1 0.parts.card < b`!!
  -- YES!! `c.1 0 ≤ c'.1 0` means `c.1 0` is FINER, so `c'.1 0.parts.card ≤ c.1 0.parts.card < b`,
  -- so `p.1 c' = 0`!!
  -- AND in `lieDiff`: `π ⋖ τ` means `τ.parts.card = π.parts.card - 1 < π.parts.card < b`, so `p.2 τ = 0`!!
  -- AND in `liePhi`: `(c.1 0).1 = π.1`, so `c.1 0.parts.card = π.parts.card < b`, so `p.1 c = 0`!!
  have hF_closed : ∀ (b j : ℕ) (x : Cone j), x ∈ Fsub b j → dCone j x ∈ Fsub b (j + 1) := by
    intro b j x hx
    cases j with
    | zero =>
      by_cases hb : b ≤ 1
      · refine ⟨fun c hc => ?_, fun π hπ => ?_⟩
        · have hpos : 1 ≤ (c.1 0).1.parts.card := by
            obtain ⟨B, hB, _⟩ := (c.1 0).1.exists_mem (Finset.mem_univ ⟨0, hr1⟩)
            exact Finset.card_pos.mpr ⟨B, hB⟩
          omega
        · have := π.2; omega
      · dsimp only [Fsub] at hx; rw [if_neg hb, Submodule.mem_bot] at hx
        rw [hx, map_zero]; exact Submodule.zero_mem _
    | succ k =>
      refine ⟨fun c hc => ?_, fun π hπ => ?_⟩
      · -- `-(D.diff (k + 1) x.1) c = 0` because every face `strictFace c i` has `(strictFace c i).1 0 ≥ c.1 0`,
        -- hence `((strictFace c i).1 0).1.parts.card ≤ (c.1 0).1.parts.card < b`!
        change -(∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) •
            D.map (strictChain_zero_le_face c i) (x.1 (strictFace c i))) = 0
        rw [neg_eq_zero]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hle : ((strictFace c i).1 0).1.parts.card ≤ (c.1 0).1.parts.card := by
          have h := strictChain_zero_le_face c i
          by_cases heq : (c.1 0).1 = ((strictFace c i).1 0).1
          · rw [heq]
          · exact le_of_lt (setPart_card_lt_of_lt (lt_of_le_of_ne h heq))
        have h0 : x.1 (strictFace c i) = (0 : D.obj ((strictFace c i).1 0).1) :=
          hx.1 (strictFace c i) (lt_of_le_of_lt hle hc)
        rw [h0, map_zero, smul_zero]
      · -- `(liePhi (k + 1) x.1 + lieDiff k x.2) π = 0`:
        change (∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π.1},
            (cast (congrArg D.obj c.2) (x.1 c.1)) ⊗ₜ[ℤ] _) +
          (∑ τ : {τ : PartOfCard r (k + 1) // IsCover π.1 τ.1},
            tensorMapS (D.map τ.2.1.le) (dCover hr1 τ.2) (x.2 τ.1)) = 0
        have h1 : ∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π.1},
            (cast (congrArg D.obj c.2) (x.1 c.1)) ⊗ₜ[ℤ]
              (cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) c.2)
                (chainLieElem hr1 c.1 (by rw [c.2, π.2]))) = 0 := by
          refine Finset.sum_eq_zero fun c _ => ?_
          have h0 : x.1 c.1 = (0 : D.obj (c.1.1 0).1) := hx.1 c.1 (c.2.symm ▸ hπ)
          rw [h0]
          have hcast0 : ∀ (τ : SetPart r) (h : τ = π.1), cast (congrArg D.obj h) (0 : D.obj τ) = 0 := by
            rintro _ rfl; rfl
          rw [hcast0 _ c.2, TensorProduct.zero_tmul]
        have h2 : ∑ τ : {τ : PartOfCard r (k + 1) // IsCover π.1 τ.1},
            tensorMapS (D.map τ.2.1.le) (dCover hr1 τ.2) (x.2 τ.1) = 0 := by
          refine Finset.sum_eq_zero fun τ _ => ?_
          have hlt : τ.1.1.parts.card < b := by have := τ.2.2; omega
          rw [hx.2 τ.1 hlt, map_zero]
        rw [h1, h2, add_zero]
  -- Define restricted differential `dF b j : Fsub b j →ₗ[S] Fsub b (j + 1)`!
  let dF : ∀ b j : ℕ, Fsub b j →ₗ[S] Fsub b (j + 1) := fun b j =>
    { toFun := fun x => ⟨dCone j x.1, hF_closed b j x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (dCone j) x.1 y.1)
      map_smul' := fun s x => Subtype.ext (map_smul (dCone j) s x.1) }
  have hdF_sq : ∀ b j, (dF b (j + 1)).comp (dF b j) = 0 := fun b j => by
    apply LinearMap.ext; intro x; apply Subtype.ext
    exact LinearMap.congr_fun
      (coneDiff_comp_coneDiff _ _ _ _ D.toPosetDiagram.diff_comp_diff (lieDiff_comp_lieDiff hr1 D)
        (liePhi hr1 D) (liePhi_comm_diff hr1 D) j) x.1
  -- Show `Fsub (r + 1)` is identically `0` (hence trivially exact)!
  have hF_top_exact : IsExactComplex (fun j => Fsub (r + 1) j) (dF (r + 1)) := by
    have hsub : ∀ j, Subsingleton (Fsub (r + 1) j) := fun j => by
      cases j with
      | zero =>
        change Subsingleton ↥(if r + 1 ≤ 1 then (⊤ : Submodule S (Cone 0)) else ⊥)
        rw [if_neg (by omega)]; infer_instance
      | succ k =>
        refine subsingleton_iff.mpr fun x y => Subtype.ext ?_
        have h0 : ∀ z : Fsub (r + 1) (k + 1), z.1 = 0 := fun z => by
          refine Prod.ext (funext fun c => ?_) (funext fun π => ?_)
          · have hle : (c.1 0).1.parts.card ≤ r := by
              have := Finpartition.card_parts_le_card (c.1 0).1; simpa using this
            exact z.2.1 c (by omega)
          · have hle : π.1.parts.card ≤ r := by
              have := Finpartition.card_parts_le_card π.1; simpa using this
            exact z.2.2 π (by omega)
        rw [h0 x, h0 y]
    exact ⟨by rw [Submodule.eq_bot_iff]; intro x _; exact Subsingleton.elim x 0,
      fun j => by ext x; simp [Subsingleton.elim x 0]⟩
  -- For EVERY `b` with `1 ≤ b ≤ r`, prove `IsExactComplex (Fsub b)` from `IsExactComplex (Fsub (b + 1))`
  -- by identifying the graded quotient `Fsub b / Fsub (b + 1)` with
  -- `∀ π₀ : PartOfCard r b, D.obj π₀.1 ⊗[ℤ] Cone(liePhi hr1 (skyscraperDiagram r π₀.1))`!
  have hstep : ∀ b : ℕ, 1 ≤ b → b ≤ r →
      IsExactComplex (fun j => Fsub (b + 1) j) (dF (b + 1)) →
      IsExactComplex (fun j => Fsub b j) (dF b) := by
    intro b hb1 hbr hnext
    -- Build the target graded-piece complex `G j := ∀ π₀ : PartOfCard r b, D.obj π₀.1 ⊗[ℤ] ConeSky π₀ j`!
    let ConeSky : PartOfCard r b → ℕ → Type := fun π₀ j =>
      ConeSpace (skyscraperDiagram r π₀.1).toPosetDiagram.cochainSpace
        (lieSpace hr1 (skyscraperDiagram r π₀.1)) j
    let dSkyRaw := fun (π₀ : PartOfCard r b) =>
      @coneDiff ℤ _ (skyscraperDiagram r π₀.1).toPosetDiagram.cochainSpace
        (lieSpace hr1 (skyscraperDiagram r π₀.1)) _
        (instModuleCochainSpace _) _
        (fun _ => @Pi.module _ _ ℤ _ (fun _ => TensorProduct.addCommMonoid) (fun _ => TensorProduct.leftModule))
        (skyscraperDiagram r π₀.1).toPosetDiagram.diff
        (lieDiff hr1 (skyscraperDiagram r π₀.1))
        (liePhi hr1 (skyscraperDiagram r π₀.1))
    let dSky : ∀ (π₀ : PartOfCard r b) (j : ℕ), ConeSky π₀ j →ₗ[ℤ] ConeSky π₀ (j + 1) :=
      fun π₀ j => (dSkyRaw π₀ j).toAddMonoidHom.toIntLinearMap
    let G : ℕ → Type _ := fun j => ∀ π₀ : PartOfCard r b, D.obj π₀.1 ⊗[ℤ] ConeSky π₀ j
    let dG : ∀ j, G j →ₗ[S] G (j + 1) := fun j =>
      { toFun := fun f π₀ => tensorMapS (LinearMap.id : D.obj π₀.1 →ₗ[S] D.obj π₀.1) (dSky π₀ j) (f π₀)
        map_add' := fun f g => funext fun π₀ => map_add _ (f π₀) (g π₀)
        map_smul' := fun s f => funext fun π₀ => map_smul _ s (f π₀) }
    -- `G` is exact by `skyscraper_cone_exact` + `exact_tensor_of_bounded_free_exact` + `isExactComplex_pi`!
    have hG_exact : IsExactComplex G dG :=
      isExactComplex_pi (fun π₀ j => D.obj π₀.1 ⊗[ℤ] ConeSky π₀ j)
        (fun π₀ j => tensorMapS (LinearMap.id : D.obj π₀.1 →ₗ[S] D.obj π₀.1) (dSky π₀ j))
        (fun π₀ => by
          obtain ⟨hex, hfree, hvan⟩ := skyscraper_cone_exact hr1 π₀.1
          let mL : ∀ j, Module ℤ (lieSpace hr1 (skyscraperDiagram r π₀.1) j) :=
            fun _ => @Pi.module _ _ ℤ _ (fun _ => TensorProduct.addCommMonoid) (fun _ => TensorProduct.leftModule)
          have hexInt : @IsExactComplex ℤ _ (ConeSky π₀) _ (fun j => AddCommGroup.toIntModule (ConeSky π₀ j))
              (dSky π₀) :=
            @isExactComplex_toIntLinearMap
              (ConeSpace (skyscraperDiagram r π₀.1).toPosetDiagram.cochainSpace
                (lieSpace hr1 (skyscraperDiagram r π₀.1)))
              _ (@instModuleConeSpace ℤ _ _ _ _ (instModuleCochainSpace _) _ mL)
              (dSkyRaw π₀) hex
          exact exact_tensor_of_bounded_free_exact (D.obj π₀.1) (ConeSky π₀) hfree (dSky π₀)
            hexInt (r + 1) hvan)
    -- Helper: canonical inclusion `oddLieSpace hr1 π₀.1 →ₗ[ℤ] lieSpace hr1 (skyscraperDiagram r π₀.1) k`!
    let skyLieIncl : ∀ (π₀ : PartOfCard r b) (k : ℕ),
        oddLieSpace hr1 π₀.1 →ₗ[ℤ] lieSpace hr1 (skyscraperDiagram r π₀.1) k := fun π₀ k =>
      AddMonoidHom.toIntLinearMap
        { toFun := fun v π =>
            if h : π.1 = π₀.1 then
              (cast (by simp [h]) (1 : ℤ)) ⊗ₜ[ℤ]
                (cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) h.symm) v)
            else 0
          map_zero' := funext fun π => by
            split_ifs with h
            · have htr : ∀ (τ : SetPart r) (h' : π₀.1 = τ),
                  cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) h') (0 : oddLieSpace hr1 π₀.1) = 0 := by
                rintro _ rfl; rfl
              rw [htr _ h.symm, TensorProduct.tmul_zero]; rfl
            · rfl
          map_add' := fun v w => funext fun π => by
            simp only [Pi.add_apply]
            split_ifs with h
            · have htr : ∀ (τ : SetPart r) (h' : π₀.1 = τ),
                  cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) h') (v + w) =
                    cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) h') v +
                    cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) h') w := by
                rintro _ rfl; rfl
              rw [htr _ h.symm, TensorProduct.tmul_add]
            · rw [add_zero] }
    -- Helper: canonical `S`-linear projection `proj j : Fsub b j →ₗ[S] G j` keeping ONLY the
    -- `parts.card = b` coordinates (`(c.1 0).1 = π₀.1` and `π.1 = π₀.1`)!
    let proj : ∀ j, Fsub b j →ₗ[S] G j
      | 0 =>
        { toFun := fun x π₀ =>
            if hb1' : b = 1 then
              have htop : π₀.1 = ⊤ := eq_top_of_parts_card_eq_one hr1 (hb1' ▸ π₀.2)
              (cast (congrArg D.obj htop.symm) x.1) ⊗ₜ[ℤ]
                (cast (show ℤ = (skyscraperDiagram r π₀.1).obj ⊤ by simp [htop]) (1 : ℤ))
            else 0
          map_add' := fun x y => funext fun π₀ => by
            split_ifs with hb1'
            · have htop : π₀.1 = ⊤ := eq_top_of_parts_card_eq_one hr1 (hb1' ▸ π₀.2)
              have hcast : ∀ (τ : SetPart r) (h : ⊤ = τ) (u v : D.obj ⊤),
                  cast (congrArg D.obj h) (u + v) = cast (congrArg D.obj h) u + cast (congrArg D.obj h) v := by
                rintro _ rfl _ _; rfl
              let u : D.obj ⊤ := x.1
              let v : D.obj ⊤ := y.1
              change (cast (congrArg D.obj htop.symm) (u + v)) ⊗ₜ[ℤ] _ =
                (cast (congrArg D.obj htop.symm) u) ⊗ₜ[ℤ] _ + (cast (congrArg D.obj htop.symm) v) ⊗ₜ[ℤ] _
              rw [hcast _ htop.symm u v, TensorProduct.add_tmul]
            · change (0 : D.obj π₀.1 ⊗[ℤ] ConeSky π₀ 0) = 0 + 0; rw [add_zero]
          map_smul' := fun s x => funext fun π₀ => by
            split_ifs with hb1'
            · have htop : π₀.1 = ⊤ := eq_top_of_parts_card_eq_one hr1 (hb1' ▸ π₀.2)
              have hcast : ∀ (τ : SetPart r) (h : ⊤ = τ) (u : D.obj ⊤),
                  cast (congrArg D.obj h) (s • u) = s • cast (congrArg D.obj h) u := by
                rintro _ rfl _; rfl
              let u : D.obj ⊤ := x.1
              change (cast (congrArg D.obj htop.symm) (s • u)) ⊗ₜ[ℤ] _ =
                s • ((cast (congrArg D.obj htop.symm) u) ⊗ₜ[ℤ] _)
              rw [hcast _ htop.symm u]; rfl
            · change (0 : D.obj π₀.1 ⊗[ℤ] ConeSky π₀ 0) = s • 0; rw [smul_zero] }
      | k + 1 =>
        { toFun := fun x π₀ =>
            (∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
              (cast (congrArg D.obj c.2) (x.1.1 c.1)) ⊗ₜ[ℤ]
                ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1))) +
            if hk : k + 1 = b then
              (TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1)
                  (LinearMap.inr ℤ ((skyscraperDiagram r π₀.1).toPosetDiagram.cochainSpace (k + 1))
                    (lieSpace hr1 (skyscraperDiagram r π₀.1) k)))
                ((TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) (skyLieIncl π₀ k))
                  (x.1.2 ⟨π₀.1, π₀.2.trans hk.symm⟩))
            else 0
          map_add' := fun x y => funext fun π₀ => by
            have h1 : ∀ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
                (cast (congrArg D.obj c.2) ((x.1.1 + y.1.1) c.1)) ⊗ₜ[ℤ]
                  ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1)) =
                (cast (congrArg D.obj c.2) (x.1.1 c.1)) ⊗ₜ[ℤ] _ +
                (cast (congrArg D.obj c.2) (y.1.1 c.1)) ⊗ₜ[ℤ] _ := fun c => by
              have htr : ∀ (τ : SetPart r) (h : τ = π₀.1) (u v : D.obj τ),
                  cast (congrArg D.obj h) (u + v) = cast (congrArg D.obj h) u + cast (congrArg D.obj h) v := by
                rintro _ rfl _ _; rfl
              let u : D.obj (c.1.1 0).1 := x.1.1 c.1
              let v : D.obj (c.1.1 0).1 := y.1.1 c.1
              change (cast (congrArg D.obj c.2) (u + v)) ⊗ₜ[ℤ] _ =
                (cast (congrArg D.obj c.2) u) ⊗ₜ[ℤ] _ + (cast (congrArg D.obj c.2) v) ⊗ₜ[ℤ] _
              rw [htr _ c.2 u v, TensorProduct.add_tmul]
            change (∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
                (cast (congrArg D.obj c.2) ((x.1.1 + y.1.1) c.1)) ⊗ₜ[ℤ]
                  ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1))) + _ = _
            simp_rw [h1, Finset.sum_add_distrib]
            split_ifs with hk
            · rw [show (x + y).1.2 ⟨π₀.1, π₀.2.trans hk.symm⟩ =
                  x.1.2 ⟨π₀.1, π₀.2.trans hk.symm⟩ + y.1.2 ⟨π₀.1, π₀.2.trans hk.symm⟩ from rfl,
                map_add, map_add]
              exact add_add_add_comm _ _ _ _
            · simp only [add_zero]; rfl
          map_smul' := fun s x => funext fun π₀ => by
            have h1 : ∀ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
                (cast (congrArg D.obj c.2) ((s • x.1.1) c.1)) ⊗ₜ[ℤ]
                  ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1)) =
                s • ((cast (congrArg D.obj c.2) (x.1.1 c.1)) ⊗ₜ[ℤ]
                  ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1))) := fun c => by
              have htr : ∀ (τ : SetPart r) (h : τ = π₀.1) (u : D.obj τ),
                  cast (congrArg D.obj h) (s • u) = s • cast (congrArg D.obj h) u := by
                rintro _ rfl _; rfl
              let u : D.obj (c.1.1 0).1 := x.1.1 c.1
              change (cast (congrArg D.obj c.2) (s • u)) ⊗ₜ[ℤ] _ =
                s • ((cast (congrArg D.obj c.2) u) ⊗ₜ[ℤ] _)
              rw [htr _ c.2 u]; rfl
            change (∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
                (cast (congrArg D.obj c.2) ((s • x.1.1) c.1)) ⊗ₜ[ℤ]
                  ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1))) + _ =
              s • ((∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
                (cast (congrArg D.obj c.2) (x.1.1 c.1)) ⊗ₜ[ℤ]
                  ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1))) + _)
            simp_rw [h1, ← Finset.smul_sum]
            split_ifs with hk
            · rw [smul_add]; congr 1
              have htm2 : ∀ {N₁ N₂ N₃ : Type} [AddCommGroup N₁] [Module ℤ N₁]
                  [AddCommGroup N₂] [Module ℤ N₂] [AddCommGroup N₃] [Module ℤ N₃]
                  (f : N₁ →ₗ[ℤ] N₂) (g : N₂ →ₗ[ℤ] N₃) (u : D.obj π₀.1 ⊗[ℤ] N₁),
                  TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) g
                    (TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) f (s • u)) =
                  s • TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) g
                    (TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) f u) := by
                intro N₁ N₂ N₃ _ _ _ _ _ _ f g u
                induction u using TensorProduct.induction_on with
                | zero => rw [smul_zero, map_zero, map_zero, smul_zero]
                | tmul a v => simp only [TensorProduct.smul_tmul', TensorProduct.map_tmul, LinearMap.id_apply]
                | add u v hu hv => rw [smul_add, map_add, map_add, map_add, map_add, smul_add, hu, hv]
              have hsm : (s • x).1.2 ⟨π₀.1, π₀.2.trans hk.symm⟩ = s • x.1.2 ⟨π₀.1, π₀.2.trans hk.symm⟩ := rfl
              rw [hsm]
              exact htm2 (skyLieIncl π₀ k)
                (LinearMap.inr ℤ ((skyscraperDiagram r π₀.1).toPosetDiagram.cochainSpace (k + 1))
                  (lieSpace hr1 (skyscraperDiagram r π₀.1) k))
                (x.1.2 ⟨π₀.1, π₀.2.trans hk.symm⟩)
            · rw [add_zero, add_zero] }
    -- Natural inclusion `incl j : Fsub (b + 1) j →ₗ[S] Fsub b j`:
    have hF_le : ∀ j, Fsub (b + 1) j ≤ Fsub b j := fun j => by
      cases j with
      | zero =>
        change (if b + 1 ≤ 1 then (⊤ : Submodule S (Cone 0)) else ⊥) ≤ if b ≤ 1 then ⊤ else ⊥
        split_ifs <;> first | exact le_rfl | exact bot_le | omega
      | succ k =>
        intro x hx
        exact ⟨fun c hc => hx.1 c (by omega), fun π hπ => hx.2 π (by omega)⟩
    let incl : ∀ j, Fsub (b + 1) j →ₗ[S] Fsub b j := fun j => Submodule.inclusion (hF_le j)
    -- Apply `exact_of_ses_exact_ends` to `0 → Fsub (b + 1) → Fsub b → G → 0`!
    refine exact_of_ses_exact_ends (fun j => Fsub (b + 1) j) (fun j => Fsub b j) G
      (dF (b + 1)) (dF b) dG (hdF_sq b) incl proj
      (fun j => LinearMap.ext fun x => Subtype.ext rfl)
      ?_ (fun j => Submodule.inclusion_injective (hF_le j)) ?_ ?_ hnext hG_exact
    · -- Commutativity `proj (j + 1) ∘ dF b j = dG j ∘ proj j`:
      intro j
      apply LinearMap.ext; intro x; funext π₀
      cases j with
      | zero =>
        by_cases hb1' : b = 1
        · have htop : π₀.1 = ⊤ := eq_top_of_parts_card_eq_one hr1 (hb1' ▸ π₀.2)
          -- On `b = 1` (`π₀ = ⊤`): `C 1` has no chains starting at `⊤` (`c.1 0 < ⊤`), so both sides
          -- evaluate strictly to the `liePhi 0` component `x ⊗ₜ (0, 1 ⊗ₜ topLieGen)`!
          dsimp only [proj, dG, dF, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
          rw [dif_pos hb1', dif_pos hb1'.symm]
          have _ : IsEmpty {c : StrictChainP (ProperSetPart r) 0 // (c.1 0).1 = π₀.1} :=
            ⟨fun c => (c.1.1 0).2 (c.2.trans htop)⟩
          rw [Fintype.sum_empty, zero_add (M := D.obj π₀.1 ⊗[ℤ] ConeSky π₀ 1),
            tensorMapS_tmul, LinearMap.id_apply]
          -- Compare both sides as `(cast x.1) ⊗ₜ (0, liePhi_sky 0 (1))`!
          have htr' : ∀ (τ : SetPart r) (h : τ = ⊤) (h1 : τ.parts.card = 1),
              (TensorProduct.map (LinearMap.id : D.obj τ →ₗ[ℤ] D.obj τ) (LinearMap.inr ℤ _ _))
                ((TensorProduct.map (LinearMap.id : D.obj τ →ₗ[ℤ] D.obj τ) (skyLieIncl ⟨τ, hb1'.symm ▸ h1⟩ 0))
                  (liePhi hr1 D 0 x.1 ⟨τ, h1⟩)) =
              (cast (congrArg D.obj h.symm) x.1) ⊗ₜ[ℤ]
                dSky ⟨τ, hb1'.symm ▸ h1⟩ 0
                  (cast (show ℤ = (skyscraperDiagram r τ).obj ⊤ by simp [h]) (1 : ℤ)) := by
            rintro _ rfl _
            simp only [liePhi, skyLieIncl, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.inr_apply,
              dSky, dSkyRaw, coneDiff, LinearMap.coe_mk, AddHom.coe_mk,
              AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, cast_eq]
            congr 1
            refine Prod.ext (funext fun c => ?_) (funext fun π => ?_)
            · have hne : (c.1 0).1 ≠ ⊤ := (c.1 0).2
              have hsub : Subsingleton ((skyscraperDiagram r ⊤).obj (c.1 0).1) := by
                change Subsingleton (if (c.1 0).1 = ⊤ then ℤ else PUnit); rw [if_neg hne]; infer_instance
              exact @Subsingleton.elim ((skyscraperDiagram r ⊤).obj (c.1 0).1) hsub _ _
            · rcases π with ⟨π, hπ⟩
              have hπt : π = ⊤ := eq_top_of_parts_card_eq_one hr1 hπ
              subst hπt
              let h1 : ℤ = (skyscraperDiagram r ⊤).obj ⊤ := by
                change ℤ = if (⊤ : SetPart r) = ⊤ then ℤ else PUnit; rw [if_pos rfl]
              have hL : (if h : (⊤ : SetPart r) = ⊤ then
                  cast h1 (1 : ℤ) ⊗ₜ[ℤ] cast rfl (topLieGen hr1)
                else 0) = cast h1 (1 : ℤ) ⊗ₜ[ℤ] topLieGen hr1 := by
                rw [dif_pos rfl]; rfl
              refine hL.trans ?_
              change cast h1 (1 : ℤ) ⊗ₜ[ℤ] topLieGen hr1 =
                cast (rfl : (skyscraperDiagram r ⊤).obj ⊤ = _) (cast h1 (1 : ℤ)) ⊗ₜ[ℤ]
                cast (rfl : (oddLieSpace hr1 (⊤ : SetPart r) : Type) = _) (topLieGen hr1)
              congr 1
          exact htr' π₀.1 htop (hb1' ▸ π₀.2)
        · -- `b ≥ 2`: `Fsub b 0 = ⊥`, so `x.1 = 0`, hence both sides are `0`!
          have hx0 : x = 0 := by
            apply Subtype.ext
            have hx : x.1 ∈ (if b ≤ 1 then (⊤ : Submodule S (Cone 0)) else ⊥) := x.2
            rw [if_neg (by omega), Submodule.mem_bot] at hx
            exact hx
          rw [hx0, map_zero, map_zero]
      | succ k =>
        -- Degree `k + 1 → k + 2`: expand BOTH `proj (k + 2) (dF b (k + 1) x) π₀` and `dG (k + 1) (proj (k + 1) x) π₀`!
        -- Notice `x ∈ Fsub b (k + 1)` vanishes on ALL chains `c'` with `(c'.1 0).1.parts.card < b`
        -- AND on ALL partitions `τ` with `τ.parts.card < b`!
        -- Therefore:
        -- 1. In `-(D.diff (k + 1) x.1.1) c` for `(c.1 0).1 = π₀.1`: the `i = 0` face has `(strictFace c 0).1 0 > π₀`,
        --    so its `parts.card < b`, hence `x.1.1 (strictFace c 0) = 0`! Only `i = m.succ` survives, with `D.map = id`,
        --    matching EXACTLY `-(skyscraperDiagram r π₀.1).diff (k + 1)`!!
        -- 2. In `lieDiff k x.1.2 π` for `π = π₀`: every `τ ⋖ π₀` has `τ.parts.card = b - 1 < b`,
        --    so `x.1.2 τ = 0`! Hence the `lieDiff` term is `0` on BOTH sides!
        -- 3. In `liePhi (k + 1) x.1.1 π₀`: matches `liePhi_sky (k + 1)` on the nose!!
        dsimp only [proj, dG, dF, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_add, map_sum]
        -- First show the `lieDiff` part of `dG (k + 1) (proj (k + 1) x) π₀` is `0`!
        have hd_inr0 : ∀ hk : k + 1 = b,
            tensorMapS (LinearMap.id : D.obj π₀.1 →ₗ[S] D.obj π₀.1) (dSky π₀ (k + 1))
              ((TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) (LinearMap.inr ℤ _ _))
                ((TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) (skyLieIncl π₀ k))
                  (x.1.2 ⟨π₀.1, π₀.2.trans hk.symm⟩))) = 0 := by
          intro hk
          induction (x.1.2 ⟨π₀.1, π₀.2.trans hk.symm⟩) using TensorProduct.induction_on with
          | zero => simp
          | tmul a v =>
            simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.inr_apply, tensorMapS_tmul]
            have hzero_sky : dSky π₀ (k + 1) (0, skyLieIncl π₀ k v) = 0 := by
              refine Prod.ext (funext fun c => ?_) (funext fun π => ?_)
              · change (-(skyscraperDiagram r π₀.1).toPosetDiagram.diff (k + 1) 0) c = 0
                rw [map_zero, neg_zero]; rfl
              · change (liePhi hr1 (skyscraperDiagram r π₀.1) (k + 1) 0 +
                    lieDiff hr1 (skyscraperDiagram r π₀.1) k (skyLieIncl π₀ k v)) π = 0
                rw [map_zero, zero_add]
                change ∑ τ : {τ : PartOfCard r (k + 1) // IsCover π.1 τ.1}, _ = 0
                refine Finset.sum_eq_zero fun τ _ => ?_
                have hne : π.1 ≠ τ.1.1 := τ.2.1.ne
                have hmap0 : (skyscraperDiagram r π₀.1).map τ.2.1.le = 0 :=
                  skyscraperDiagram_map_eq_zero π₀.1 τ.2.1.le (by
                    by_cases h1 : π.1 = π₀.1
                    · exact Or.inr fun h => hne (h1.trans h.symm)
                    · exact Or.inl h1)
                rw [hmap0]
                change tensorMapS (0 : _ →ₗ[ℤ] _) _ _ = 0
                induction (skyLieIncl π₀ k v τ.1)
                  using TensorProduct.induction_on with
                | zero => exact map_zero _
                | tmul u w => rw [tensorMapS_tmul, LinearMap.zero_apply, TensorProduct.zero_tmul]
                | add u₁ u₂ hu₁ hu₂ => rw [map_add, hu₁, hu₂, add_zero]
            rw [hzero_sky, TensorProduct.tmul_zero]
          | add u v hu hv => rw [map_add, map_add, map_add, hu, hv, add_zero]
        have hd_inr0_ite : tensorMapS (LinearMap.id : D.obj π₀.1 →ₗ[S] D.obj π₀.1) (dSky π₀ (k + 1))
            (if hk : k + 1 = b then
              (TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) (LinearMap.inr ℤ _ _))
                ((TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) (skyLieIncl π₀ k))
                  (x.1.2 ⟨π₀.1, π₀.2.trans hk.symm⟩))
            else 0) = 0 := by
          split_ifs with hk
          · exact hd_inr0 hk
          · exact map_zero _
        rw [hd_inr0_ite, add_zero]
        -- Now expand each term `c'` on the RHS: `dSky (k + 1) (Pi.single c' 1, 0) = (-diff_sky (Pi.single c' 1), liePhi_sky (Pi.single c' 1))`!
        let x1 : ∀ c : StrictChainP (ProperSetPart r) k, D.obj (c.1 0).1 := x.1.1
        have hrhs_split :
            ∑ c' : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
              tensorMapS (LinearMap.id : D.obj π₀.1 →ₗ[S] D.obj π₀.1) (dSky π₀ (k + 1))
                ((cast (congrArg D.obj c'.2) (x1 c'.1)) ⊗ₜ[ℤ]
                  ((Pi.single c'.1 (cast (by simp [c'.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1))) =
            (∑ c : {c : StrictChainP (ProperSetPart r) (k + 1) // (c.1 0).1 = π₀.1},
              (cast (congrArg D.obj c.2) ((-D.toPosetDiagram.diff (k + 1) x.1.1) c.1)) ⊗ₜ[ℤ]
                ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 2))) +
            (if hk : k + 2 = b then
              (TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) (LinearMap.inr ℤ _ _))
                ((TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) (skyLieIncl π₀ (k + 1)))
                  ((liePhi hr1 D (k + 1) x.1.1 + lieDiff hr1 D k x.1.2) ⟨π₀.1, π₀.2.trans hk.symm⟩))
            else 0) := by
          -- Split `dSky (k + 1) (u, 0) = (-(diff_sky u), 0) + (0, liePhi_sky u)`!
          have hpair : ∀ c' : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
              tensorMapS (LinearMap.id : D.obj π₀.1 →ₗ[S] D.obj π₀.1) (dSky π₀ (k + 1))
                ((cast (congrArg D.obj c'.2) (x1 c'.1)) ⊗ₜ[ℤ]
                  ((Pi.single c'.1 (cast (by simp [c'.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1))) =
              (cast (congrArg D.obj c'.2) (x1 c'.1)) ⊗ₜ[ℤ]
                ((-(skyscraperDiagram r π₀.1).toPosetDiagram.diff (k + 1)
                  (Pi.single c'.1 (cast (by simp [c'.2]) (1 : ℤ))), 0) : ConeSky π₀ (k + 2)) +
              (cast (congrArg D.obj c'.2) (x1 c'.1)) ⊗ₜ[ℤ]
                ((0, liePhi hr1 (skyscraperDiagram r π₀.1) (k + 1)
                  (Pi.single c'.1 (cast (by simp [c'.2]) (1 : ℤ)))) : ConeSky π₀ (k + 2)) := fun c' => by
            rw [tensorMapS_tmul, LinearMap.id_apply, ← TensorProduct.tmul_add]
            congr 1; refine Prod.ext ?_ ?_
            · change _ = _ + 0; rw [add_zero]; rfl
            · change _ + lieDiff hr1 (skyscraperDiagram r π₀.1) k 0 = 0 + _
              rw [map_zero, add_zero, zero_add]; rfl
          simp_rw [hpair, Finset.sum_add_distrib]
          congr 1
          · -- First half: compare `-(diff_sky (Pi.single c' 1))` expanded over `c` with `-(D.diff x.1.1) c`!
            have hexp_diff : ∀ c' : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
                ((-(skyscraperDiagram r π₀.1).toPosetDiagram.diff (k + 1)
                  (Pi.single c'.1 (cast (by simp [c'.2]) (1 : ℤ))), (0 : lieSpace hr1 (skyscraperDiagram r π₀.1) (k + 1))) :
                  ConeSky π₀ (k + 2)) =
                ∑ c : {c : StrictChainP (ProperSetPart r) (k + 1) // (c.1 0).1 = π₀.1},
                  (∑ i : Fin (k + 2), if strictFace c.1 i = c'.1 then -((-1 : ℤ) ^ i.1) else 0) •
                    ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 2)) := by
              intro c'
              refine Prod.ext (funext fun c => ?_) (funext fun π => ?_)
              · have hsum_fst : (∑ c₁ : {c : StrictChainP (ProperSetPart r) (k + 1) // (c.1 0).1 = π₀.1},
                    (∑ i : Fin (k + 2), if strictFace c₁.1 i = c'.1 then -((-1 : ℤ) ^ i.1) else 0) •
                      ((Pi.single c₁.1 (cast (by simp [c₁.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 2))).1 c =
                  ∑ c₁ : {c : StrictChainP (ProperSetPart r) (k + 1) // (c.1 0).1 = π₀.1},
                    (∑ i : Fin (k + 2), if strictFace c₁.1 i = c'.1 then -((-1 : ℤ) ^ i.1) else 0) •
                      ((Pi.single c₁.1 (cast (show ℤ = (skyscraperDiagram r π₀.1).obj (c₁.1.1 0).1 by simp [c₁.2]) (1 : ℤ)) :
                        ∀ d : StrictChainP (ProperSetPart r) (k + 1), (skyscraperDiagram r π₀.1).obj (d.1 0).1) c) := by
                  rw [Prod.fst_sum]
                  change (∑ c₁ : {c : StrictChainP (ProperSetPart r) (k + 1) // (c.1 0).1 = π₀.1},
                    (∑ i : Fin (k + 2), if strictFace c₁.1 i = c'.1 then -((-1 : ℤ) ^ i.1) else 0) •
                      (Pi.single c₁.1 (cast (by simp [c₁.2]) (1 : ℤ)) :
                        ∀ d : StrictChainP (ProperSetPart r) (k + 1), (skyscraperDiagram r π₀.1).obj (d.1 0).1)) c = _
                  rw [Finset.sum_apply]
                  rfl
                rw [hsum_fst]
                change -(∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) •
                    (skyscraperDiagram r π₀.1).map (strictChain_zero_le_face c i)
                      ((Pi.single c'.1 (cast (by simp [c'.2]) (1 : ℤ)) :
                        ∀ d : StrictChainP (ProperSetPart r) k, (skyscraperDiagram r π₀.1).obj (d.1 0).1)
                        (strictFace c i))) = _
                by_cases hc0 : (c.1 0).1 = π₀.1
                · conv_rhs =>
                    rw [Finset.sum_eq_single ⟨c, hc0⟩
                      (fun c₁ _ hne => by rw [Pi.single_eq_of_ne (fun h => hne (Subtype.ext h.symm)), smul_zero])
                      (fun hnot => absurd (Finset.mem_univ _) hnot)]
                  rw [Pi.single_eq_same]
                  have hL : -(∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) •
                      (skyscraperDiagram r π₀.1).map (strictChain_zero_le_face c i)
                        ((Pi.single c'.1 (cast (by simp [c'.2]) (1 : ℤ)) :
                          ∀ d : StrictChainP (ProperSetPart r) k, (skyscraperDiagram r π₀.1).obj (d.1 0).1)
                          (strictFace c i))) =
                    ∑ i : Fin (k + 2), -(((-1 : ℤ) ^ i.1) •
                      (skyscraperDiagram r π₀.1).map (strictChain_zero_le_face c i)
                        ((Pi.single c'.1 (cast (by simp [c'.2]) (1 : ℤ)) :
                          ∀ d : StrictChainP (ProperSetPart r) k, (skyscraperDiagram r π₀.1).obj (d.1 0).1)
                          (strictFace c i))) := by
                    rw [Finset.sum_neg_distrib]
                  have hR : (∑ i : Fin (k + 2), if strictFace c i = c'.1 then -((-1 : ℤ) ^ i.1) else 0) •
                      cast (show ℤ = (skyscraperDiagram r π₀.1).obj (c.1 0).1 by simp [hc0]) (1 : ℤ) =
                    ∑ i : Fin (k + 2), (if strictFace c i = c'.1 then -((-1 : ℤ) ^ i.1) else 0) •
                      cast (show ℤ = (skyscraperDiagram r π₀.1).obj (c.1 0).1 by simp [hc0]) (1 : ℤ) :=
                    Finset.sum_smul
                  refine hL.trans (Eq.trans ?_ hR.symm)
                  refine Finset.sum_congr rfl fun i _ => ?_
                  by_cases hfi : strictFace c i = c'.1
                  · rw [if_pos hfi]
                    have hterm : (skyscraperDiagram r π₀.1).map (strictChain_zero_le_face c i)
                        ((Pi.single c'.1 (cast (by simp [c'.2]) (1 : ℤ)) :
                          ∀ d : StrictChainP (ProperSetPart r) k, (skyscraperDiagram r π₀.1).obj (d.1 0).1)
                          (strictFace c i)) = cast (by simp [hc0]) (1 : ℤ) := by
                      have htr : ∀ (c₂ : StrictChainP (ProperSetPart r) k) (h₂ : c₂ = c'.1)
                          (hle : (c.1 0).1 ≤ (c₂.1 0).1),
                          (skyscraperDiagram r π₀.1).map hle
                            ((Pi.single c'.1 (cast (by simp [c'.2]) (1 : ℤ)) :
                              ∀ d : StrictChainP (ProperSetPart r) k, (skyscraperDiagram r π₀.1).obj (d.1 0).1) c₂) =
                          cast (by simp [hc0]) (1 : ℤ) := by
                        rintro _ rfl hle
                        rw [Pi.single_eq_same]
                        have htr2 : ∀ (τ₁ τ₂ : SetPart r) (h₁ : τ₁ = π₀.1) (h₂ : τ₂ = π₀.1) (hle' : τ₁ ≤ τ₂),
                            (skyscraperDiagram r π₀.1).map hle' (cast (by simp [h₂]) (1 : ℤ)) =
                              cast (by simp [h₁]) (1 : ℤ) := by
                          rintro _ _ rfl rfl hle'
                          rw [skyscraperDiagram_map_self, LinearMap.id_apply]
                        exact htr2 _ _ hc0 c'.2 hle
                      exact htr _ hfi _
                    rw [hterm, neg_zsmul]
                  · rw [if_neg hfi, Pi.single_eq_of_ne hfi, map_zero, smul_zero, neg_zero, zero_zsmul]
                · have hsub : Subsingleton ((skyscraperDiagram r π₀.1).obj (c.1 0).1) := by
                    change Subsingleton (if (c.1 0).1 = π₀.1 then ℤ else PUnit); rw [if_neg hc0]; infer_instance
                  exact @Subsingleton.elim ((skyscraperDiagram r π₀.1).obj (c.1 0).1) hsub _ _
              · rw [Prod.snd_sum]
                change (0 : lieSpace hr1 (skyscraperDiagram r π₀.1) (k + 1)) π =
                  (∑ c₁ : {c : StrictChainP (ProperSetPart r) (k + 1) // (c.1 0).1 = π₀.1},
                    (∑ i : Fin (k + 2), if strictFace c₁.1 i = c'.1 then -((-1 : ℤ) ^ i.1) else 0) •
                      (0 : lieSpace hr1 (skyscraperDiagram r π₀.1) (k + 1))) π
                rw [Finset.sum_apply]
                exact (Finset.sum_eq_zero fun _ _ => by rw [Pi.smul_apply]; exact smul_zero _).symm
            have hstep1 : ∑ c' : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
                (cast (congrArg D.obj c'.2) (x1 c'.1)) ⊗ₜ[ℤ]
                  ((-(skyscraperDiagram r π₀.1).toPosetDiagram.diff (k + 1)
                    (Pi.single c'.1 (cast (by simp [c'.2]) (1 : ℤ))), 0) : ConeSky π₀ (k + 2)) =
                ∑ c' : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
                  ∑ c : {c : StrictChainP (ProperSetPart r) (k + 1) // (c.1 0).1 = π₀.1},
                    ((∑ i : Fin (k + 2), if strictFace c.1 i = c'.1 then -((-1 : ℤ) ^ i.1) else 0) •
                      cast (congrArg D.obj c'.2) (x1 c'.1)) ⊗ₜ[ℤ]
                      ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 2)) :=
              Finset.sum_congr rfl fun c' _ => by
                rw [hexp_diff c', TensorProduct.tmul_sum]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
            rw [hstep1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← TensorProduct.sum_tmul]
            congr 1
            -- Match `∑ c', (∑ i, if strictFace c.1 i = c'.1 then -(-1)^i else 0) • x1 c'` with `-(D.diff x) c`!
            have hcast_neg : cast (congrArg D.obj c.2) ((-D.toPosetDiagram.diff (k + 1) x.1.1) c.1) =
                ∑ i : Fin (k + 2), (-((-1 : ℤ) ^ i.1)) •
                  cast (congrArg D.obj c.2) (D.map (strictChain_zero_le_face c.1 i) (x1 (strictFace c.1 i))) := by
              have htr : ∀ (τ : SetPart r) (h : τ = π₀.1) (f : Fin (k + 2) → D.obj τ),
                  cast (congrArg D.obj h) (-(∑ i : Fin (k + 2), f i)) =
                  ∑ i : Fin (k + 2), -(cast (congrArg D.obj h) (f i)) := by
                rintro _ rfl f; rw [Finset.sum_neg_distrib]; rfl
              change cast (congrArg D.obj c.2) (-(∑ i : Fin (k + 2),
                  ((-1 : ℤ) ^ i.1) • D.map (strictChain_zero_le_face c.1 i) (x1 (strictFace c.1 i)))) = _
              rw [htr _ c.2]
              refine Finset.sum_congr rfl fun i _ => ?_
              have htr2 : ∀ (τ : SetPart r) (h : τ = π₀.1) (n : ℤ) (u : D.obj τ),
                  -(cast (congrArg D.obj h) (n • u)) = (-n) • cast (congrArg D.obj h) u := by
                rintro _ rfl n u; simp only [cast_eq, neg_zsmul]
              exact htr2 _ c.2 _ _
            rw [hcast_neg]
            simp_rw [Finset.sum_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hfi0 : ((strictFace c.1 i).1 0).1 = π₀.1
            · rw [Finset.sum_eq_single ⟨strictFace c.1 i, hfi0⟩]
              · rw [if_pos rfl]
                congr 1
                have heq0 : ((strictFace c.1 i).1 0).1 = (c.1.1 0).1 := hfi0.trans c.2.symm
                have hmap_id : D.map (strictChain_zero_le_face c.1 i) (x1 (strictFace c.1 i)) =
                    cast (congrArg D.obj heq0) (x1 (strictFace c.1 i)) := by
                  have htr_id : ∀ (τ₁ τ₂ : SetPart r) (h : τ₁ = τ₂) (hle : τ₂ ≤ τ₁) (u : D.obj τ₁),
                      D.map hle u = cast (congrArg D.obj h) u := by
                    rintro _ _ rfl _ u; rw [D.map_id]; rfl
                  exact htr_id _ _ heq0 (strictChain_zero_le_face c.1 i) (x1 (strictFace c.1 i))
                rw [hmap_id]
                have hcc : ∀ (τ₁ τ₂ : SetPart r) (h₁ : τ₁ = τ₂) (h₂ : τ₂ = π₀.1) (u : D.obj τ₁),
                    cast (congrArg D.obj h₂) (cast (congrArg D.obj h₁) u) =
                    cast (congrArg D.obj (h₁.trans h₂)) u := by rintro _ _ rfl rfl _; rfl
                exact (hcc _ _ heq0 c.2 _).symm
              · intro c' _ hne
                rw [if_neg (fun h => hne (Subtype.ext h.symm)), zero_zsmul]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · -- `((strictFace c.1 i).1 0).1 ≠ π₀.1`: since `π₀ = c.1 0 ≤ (strictFace c.1 i).1 0`, strict inequality!
              have hlt : ((strictFace c.1 i).1 0).1.parts.card < b := by
                have hle : (c.1.1 0).1 ≤ ((strictFace c.1 i).1 0).1 := strictChain_zero_le_face c.1 i
                rw [c.2] at hle
                have := setPart_card_lt_of_lt (lt_of_le_of_ne hle (Ne.symm hfi0))
                omega
              have h0 : x1 (strictFace c.1 i) = (0 : D.obj ((strictFace c.1 i).1 0).1) :=
                x.2.1 (strictFace c.1 i) hlt
              rw [h0, map_zero]
              have hcast0 : ∀ (τ : SetPart r) (h : τ = π₀.1),
                  cast (congrArg D.obj h) (0 : D.obj τ) = 0 := by rintro _ rfl; rfl
              rw [hcast0 _ c.2, smul_zero]
              refine Finset.sum_eq_zero fun c' _ => ?_
              rw [if_neg (fun h => hfi0 ((congrArg (fun d : StrictChainP (ProperSetPart r) k => (d.1 0).1) h).trans c'.2)),
                zero_zsmul]
          · -- Second half: compare `liePhi_sky` with `liePhi + lieDiff` (where `lieDiff = 0` on `Fsub b`)!
            by_cases hk : k + 2 = b
            · rw [dif_pos hk]
              -- First show `lieDiff hr1 D k x.1.2 ⟨π₀.1, _⟩ = 0` since `τ ⋖ π₀` has `|τ| = b - 1 < b`!
              have hld0 : lieDiff hr1 D k x.1.2 ⟨π₀.1, π₀.2.trans hk.symm⟩ = 0 := by
                change ∑ τ : {τ : PartOfCard r (k + 1) // IsCover π₀.1 τ.1}, _ = 0
                refine Finset.sum_eq_zero fun τ _ => ?_
                have hlt : τ.1.1.parts.card < b := by have := τ.2.2; omega
                rw [x.2.2 τ.1 hlt, map_zero]
              change _ = (TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) (LinearMap.inr ℤ _ _))
                ((TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) (skyLieIncl π₀ (k + 1)))
                  (liePhi hr1 D (k + 1) x.1.1 ⟨π₀.1, π₀.2.trans hk.symm⟩ +
                   lieDiff hr1 D k x.1.2 ⟨π₀.1, π₀.2.trans hk.symm⟩))
              rw [hld0, add_zero]
              change _ = (TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) (LinearMap.inr ℤ _ _))
                ((TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) (skyLieIncl π₀ (k + 1)))
                  (∑ c' : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
                    (cast (congrArg D.obj c'.2) (x1 c'.1)) ⊗ₜ[ℤ]
                      (cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) c'.2)
                        (chainLieElem hr1 c'.1 (by rw [c'.2, π₀.2]; omega)))))
              rw [map_sum, map_sum]
              refine Finset.sum_congr rfl fun c' _ => ?_
              simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.inr_apply]
              congr 1
              refine Prod.ext rfl (funext fun π => ?_)
              · by_cases hπ : π.1 = π₀.1
                · simp only [liePhi, skyLieIncl, LinearMap.coe_mk, AddHom.coe_mk,
                    AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dif_pos hπ]
                  rw [Finset.sum_eq_single ⟨c'.1, c'.2.trans hπ.symm⟩]
                  · congr 1
                    · rw [Pi.single_eq_same]
                      have htr_c : ∀ (τ₁ τ₂ : SetPart r) (h₁ : τ₁ = π₀.1) (h₂ : τ₂ = π₀.1),
                          cast (congrArg (skyscraperDiagram r π₀.1).obj (h₁.trans h₂.symm))
                            (cast (by simp [h₁]) (1 : ℤ)) = cast (by simp [h₂]) (1 : ℤ) := by
                        rintro _ _ rfl rfl; rfl
                      exact htr_c _ _ c'.2 hπ
                    · have htr : ∀ (τ₁ τ₂ : SetPart r) (h₁ : τ₁ = π₀.1) (h₂ : τ₂ = π₀.1)
                          (u : oddLieSpace hr1 τ₁),
                          cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) (h₁.trans h₂.symm)) u =
                          cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) h₂.symm)
                            (cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) h₁) u) := by
                        rintro _ _ rfl rfl _; rfl
                      exact htr _ _ c'.2 hπ _
                  · intro c₁ _ hne
                    have hne1 : c₁.1 ≠ c'.1 := fun h => hne (Subtype.ext h)
                    have hs0 : (Pi.single c'.1 (cast (by simp [c'.2]) (1 : ℤ)) :
                        ∀ d : StrictChainP (ProperSetPart r) k, (skyscraperDiagram r π₀.1).obj (d.1 0).1) c₁.1 = 0 :=
                      Pi.single_eq_of_ne hne1 _
                    change (cast (congrArg (skyscraperDiagram r π₀.1).obj c₁.2)
                      ((Pi.single c'.1 (cast (by simp [c'.2]) (1 : ℤ)) :
                        ∀ d : StrictChainP (ProperSetPart r) k, (skyscraperDiagram r π₀.1).obj (d.1 0).1) c₁.1)) ⊗ₜ[ℤ] _ = 0
                    rw [hs0]
                    have hcast0 : ∀ (τ : SetPart r) (h : τ = π.1),
                        cast (congrArg (skyscraperDiagram r π₀.1).obj h) (0 : (skyscraperDiagram r π₀.1).obj τ) = 0 := by
                      rintro _ rfl; rfl
                    rw [hcast0 _ c₁.2, TensorProduct.zero_tmul]
                  · intro hnot; exact absurd (Finset.mem_univ _) hnot
                · simp only [skyLieIncl, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
                    dif_neg hπ]
                  have hsub : Subsingleton ((skyscraperDiagram r π₀.1).obj π.1) := by
                    change Subsingleton (if π.1 = π₀.1 then ℤ else PUnit); rw [if_neg hπ]; infer_instance
                  have h0 : ∀ {M : Type} [AddCommGroup M] [Subsingleton M] (z : M ⊗[ℤ] oddLieSpace hr1 π.1),
                      z = 0 := fun z => by
                    induction z using TensorProduct.induction_on with
                    | zero => rfl
                    | tmul a v => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
                    | add u v hu hv => rw [hu, hv, add_zero]
                  exact @h0 ((skyscraperDiagram r π₀.1).obj π.1) _ hsub _
            · rw [dif_neg hk]
              refine Finset.sum_eq_zero fun c' _ => ?_
              have hzero_phi : liePhi hr1 (skyscraperDiagram r π₀.1) (k + 1)
                  (Pi.single c'.1 (cast (by simp [c'.2]) (1 : ℤ))) = 0 := by
                funext π
                have hne : π.1 ≠ π₀.1 := fun h => hk (by have := h ▸ π.2; omega)
                have hsub : Subsingleton ((skyscraperDiagram r π₀.1).obj π.1) := by
                  change Subsingleton (if π.1 = π₀.1 then ℤ else PUnit); rw [if_neg hne]; infer_instance
                have h0 : ∀ {M : Type} [AddCommGroup M] [Subsingleton M] (z : M ⊗[ℤ] oddLieSpace hr1 π.1),
                    z = 0 := fun z => by
                  induction z using TensorProduct.induction_on with
                  | zero => rfl
                  | tmul a v => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
                  | add u v hu hv => rw [hu, hv, add_zero]
                exact @h0 ((skyscraperDiagram r π₀.1).obj π.1) _ hsub _
              rw [hzero_phi]
              exact TensorProduct.tmul_zero _ _
        exact hrhs_split.symm
    · -- Surjectivity of `proj j : Fsub b j ↠ G j`!
      intro j g
      cases j with
      | zero =>
        by_cases hb1' : b = 1
        · let πtop : PartOfCard r b := ⟨⊤, (parts_card_top hr1).trans hb1'.symm⟩
          have huniq : ∀ π₀ : PartOfCard r b, π₀ = πtop := fun π₀ =>
            Subtype.ext (eq_top_of_parts_card_eq_one hr1 (hb1' ▸ π₀.2))
          let e1 := skyObjEquivInt (r := r) (π₀ := (⊤ : SetPart r)) rfl
          have hex : ∀ z : D.obj ⊤ ⊗[ℤ] (skyscraperDiagram r ⊤).obj ⊤,
              ∃ a : D.obj ⊤, a ⊗ₜ[ℤ] e1.symm 1 = z := fun z => by
            induction z using TensorProduct.induction_on with
            | zero => exact ⟨0, TensorProduct.zero_tmul _ _⟩
            | tmul a u =>
              refine ⟨(e1 u) • a, ?_⟩
              rw [TensorProduct.smul_tmul]
              congr 1
              rw [← map_zsmul, smul_eq_mul, mul_one, e1.symm_apply_apply]
            | add u₁ u₂ h₁ h₂ =>
              obtain ⟨a₁, ha₁⟩ := h₁; obtain ⟨a₂, ha₂⟩ := h₂
              exact ⟨a₁ + a₂, by rw [TensorProduct.add_tmul, ha₁, ha₂]⟩
          obtain ⟨a, ha⟩ := hex (g πtop)
          refine ⟨⟨a, by dsimp only [Fsub]; rw [if_pos (by omega)]; trivial⟩, funext fun π₀ => ?_⟩
          rw [huniq π₀]
          dsimp only [proj, LinearMap.coe_mk, AddHom.coe_mk]
          rw [dif_pos hb1']
          change cast rfl a ⊗ₜ[ℤ] e1.symm 1 = g πtop
          rw [cast_eq]
          exact ha
        · refine ⟨0, funext fun π₀ => ?_⟩
          have hsub : Subsingleton (ConeSky π₀ 0) := by
            change Subsingleton (if (⊤ : SetPart r) = π₀.1 then ℤ else PUnit)
            have hne : (⊤ : SetPart r) ≠ π₀.1 := fun h => hb1' (by rw [← π₀.2, ← h, parts_card_top hr1])
            rw [if_neg hne]; infer_instance
          have h0 : ∀ {N : Type} [AddCommGroup N] [Subsingleton N] (z : D.obj π₀.1 ⊗[ℤ] N),
              z = 0 := fun z => by
            induction z using TensorProduct.induction_on with
            | zero => rfl
            | tmul a v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
            | add u v hu hv => rw [hu, hv, add_zero]
          change (if hb1'' : b = 1 then _ else 0) = g π₀
          rw [dif_neg hb1']
          exact (@h0 (ConeSky π₀ 0) _ hsub (g π₀)).symm
      | succ k =>
        -- Build explicit `x ∈ Fsub b (k + 1)` hitting `g π₀` for EVERY `π₀ : PartOfCard r b`!
        -- First extract coordinatewise `x₁ c` (when `(c.1 0).1.parts.card = b`) and `x₂ π` (when `π.1.parts.card = b`)!
        let extractC : ∀ (π₀ : PartOfCard r b) (c : StrictChainP (ProperSetPart r) k), (c.1 0).1 = π₀.1 →
            (D.obj π₀.1 ⊗[ℤ] ConeSky π₀ (k + 1)) →ₗ[ℤ] D.obj π₀.1 := fun π₀ c hc =>
          (TensorProduct.rid ℤ (D.obj π₀.1)).toLinearMap.comp
            (TensorProduct.map LinearMap.id
              { toFun := fun p => skyObjEquivInt hc (p.1 c)
                map_add' := fun p q => map_add (skyObjEquivInt hc) (p.1 c) (q.1 c)
                map_smul' := fun s p => map_smul (skyObjEquivInt hc) s (p.1 c) })
        let extractL : ∀ (π₀ : PartOfCard r b) (hk : k + 1 = b),
            (D.obj π₀.1 ⊗[ℤ] ConeSky π₀ (k + 1)) →ₗ[ℤ] (D.obj π₀.1 ⊗[ℤ] oddLieSpace hr1 π₀.1) := fun π₀ hk =>
          TensorProduct.map LinearMap.id
            ({ toFun := fun (p : ConeSky π₀ (k + 1)) =>
                (TensorProduct.lid ℤ (oddLieSpace hr1 π₀.1))
                  (TensorProduct.map
                    (skyObjEquivInt (π₀ := π₀.1) rfl).toLinearMap
                    LinearMap.id
                    (p.2 ⟨π₀.1, π₀.2.trans hk.symm⟩))
               map_zero' := by
                 change (TensorProduct.lid ℤ (oddLieSpace hr1 π₀.1))
                   (TensorProduct.map (skyObjEquivInt (π₀ := π₀.1) rfl).toLinearMap LinearMap.id 0) = 0
                 rw [map_zero, map_zero]
               map_add' := fun p q => by
                 change (TensorProduct.lid ℤ (oddLieSpace hr1 π₀.1))
                   (TensorProduct.map (skyObjEquivInt (π₀ := π₀.1) rfl).toLinearMap LinearMap.id
                     (p.2 ⟨π₀.1, π₀.2.trans hk.symm⟩ + q.2 ⟨π₀.1, π₀.2.trans hk.symm⟩)) = _
                 rw [map_add, map_add] } : AddMonoidHom (ConeSky π₀ (k + 1)) (oddLieSpace hr1 π₀.1)).toIntLinearMap
        let x₁ : D.toPosetDiagram.cochainSpace (k + 1) := fun c =>
          if h : (c.1 0).1.parts.card = b then
            extractC ⟨(c.1 0).1, h⟩ c rfl (g ⟨(c.1 0).1, h⟩)
          else 0
        let x₂ : lieSpace hr1 D k := fun π =>
          if h : π.1.parts.card = b then
            extractL ⟨π.1, h⟩ (π.2.symm.trans h) (g ⟨π.1, h⟩)
          else 0
        have hx_mem : (x₁, x₂) ∈ Fsub b (k + 1) :=
          ⟨fun c hc => dif_neg (ne_of_lt hc), fun π hπ => dif_neg (ne_of_lt hπ)⟩
        refine ⟨⟨(x₁, x₂), hx_mem⟩, funext fun π₀ => ?_⟩
        -- Show `proj (k + 1) ⟨(x₁, x₂), hx_mem⟩ π₀ = g π₀` by `TensorProduct.induction_on` on `g π₀`!
        have hreconst : ∀ z : D.obj π₀.1 ⊗[ℤ] ConeSky π₀ (k + 1),
            (∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
              (extractC π₀ c.1 c.2 z) ⊗ₜ[ℤ]
                ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1))) +
            (if hk : k + 1 = b then
              (TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) (LinearMap.inr ℤ _ _))
                ((TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) (skyLieIncl π₀ k))
                  (extractL π₀ hk z))
            else 0) = z := by
          intro z
          induction z using TensorProduct.induction_on with
          | zero =>
            simp only [map_zero, TensorProduct.zero_tmul, Finset.sum_const_zero, zero_add]
            split_ifs <;> rfl
          | tmul a p =>
            have hp_split : p =
                (∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
                  (skyObjEquivInt c.2 (p.1 c.1)) •
                    ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1))) +
                (if hk : k + 1 = b then
                  (0, skyLieIncl π₀ k ((TensorProduct.lid ℤ (oddLieSpace hr1 π₀.1))
                    (TensorProduct.map (skyObjEquivInt (π₀ := π₀.1) rfl).toLinearMap LinearMap.id
                      (p.2 ⟨π₀.1, π₀.2.trans hk.symm⟩))))
                else 0) := by
              refine Prod.ext ?_ (funext fun π => ?_)
              · have h2nd0 : (if hk : k + 1 = b then
                    ((0, skyLieIncl π₀ k ((TensorProduct.lid ℤ (oddLieSpace hr1 π₀.1))
                      (TensorProduct.map (skyObjEquivInt (π₀ := π₀.1) rfl).toLinearMap LinearMap.id
                        (p.2 ⟨π₀.1, π₀.2.trans hk.symm⟩)))) : ConeSky π₀ (k + 1)) else 0).1 = 0 := by
                  split_ifs <;> rfl
                rw [Prod.fst_add, h2nd0, add_zero, Prod.fst_sum]
                funext c
                change p.1 c = (∑ c₁ : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
                    (skyObjEquivInt c₁.2 (p.1 c₁.1)) •
                      (Pi.single c₁.1 ((skyObjEquivInt c₁.2).symm 1) :
                        ∀ d : StrictChainP (ProperSetPart r) k, (skyscraperDiagram r π₀.1).obj (d.1 0).1)) c
                rw [Finset.sum_apply]
                by_cases hc : (c.1 0).1 = π₀.1
                · rw [Finset.sum_eq_single ⟨c, hc⟩]
                  · let pc : (skyscraperDiagram r π₀.1).obj (c.1 0).1 := p.1 c
                    change pc = (skyObjEquivInt hc pc) •
                      ((Pi.single c ((skyObjEquivInt hc).symm 1) :
                        ∀ d : StrictChainP (ProperSetPart r) k, (skyscraperDiagram r π₀.1).obj (d.1 0).1) c)
                    rw [Pi.single_eq_same, ← map_zsmul, smul_eq_mul, mul_one, (skyObjEquivInt hc).symm_apply_apply]
                  · intro c' _ hne
                    change (skyObjEquivInt c'.2 (p.1 c'.1)) •
                      ((Pi.single c'.1 ((skyObjEquivInt c'.2).symm 1) :
                        ∀ d : StrictChainP (ProperSetPart r) k, (skyscraperDiagram r π₀.1).obj (d.1 0).1) c) = 0
                    rw [Pi.single_eq_of_ne (fun h => hne (Subtype.ext h.symm)), smul_zero]
                  · intro hnot; exact absurd (Finset.mem_univ _) hnot
                · have hsub : Subsingleton ((skyscraperDiagram r π₀.1).obj (c.1 0).1) := by
                    change Subsingleton (if (c.1 0).1 = π₀.1 then ℤ else PUnit); rw [if_neg hc]; infer_instance
                  exact @Subsingleton.elim ((skyscraperDiagram r π₀.1).obj (c.1 0).1) hsub _ _
              · rw [Prod.snd_add, Prod.snd_sum]
                have h1st0 : (∑ c₁ : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
                    ((skyObjEquivInt c₁.2 (p.1 c₁.1)) •
                      ((Pi.single c₁.1 (cast (by simp [c₁.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1))).2) = 0 :=
                  Finset.sum_eq_zero fun c₁ _ => by rw [Prod.smul_snd, smul_zero]
                rw [h1st0, zero_add]
                by_cases hπ : π.1 = π₀.1
                · have hk : k + 1 = b := π.2.symm.trans (hπ.symm ▸ π₀.2)
                  rw [dif_pos hk]
                  have hπ_eq : π = ⟨π₀.1, π₀.2.trans hk.symm⟩ := Subtype.ext hπ
                  subst hπ_eq
                  change p.2 ⟨π₀.1, π₀.2.trans hk.symm⟩ =
                    if hπ' : π₀.1 = π₀.1 then
                      (skyObjEquivInt (π₀ := π₀.1) rfl).symm 1 ⊗ₜ[ℤ]
                        cast rfl ((TensorProduct.lid ℤ (oddLieSpace hr1 π₀.1))
                          (TensorProduct.map (skyObjEquivInt (π₀ := π₀.1) rfl).toLinearMap LinearMap.id
                            (p.2 ⟨π₀.1, π₀.2.trans hk.symm⟩)))
                    else 0
                  rw [dif_pos rfl, cast_eq]
                  have hid : ∀ w : (skyscraperDiagram r π₀.1).obj π₀.1 ⊗[ℤ] oddLieSpace hr1 π₀.1,
                      w = (skyObjEquivInt (π₀ := π₀.1) rfl).symm 1 ⊗ₜ[ℤ]
                        ((TensorProduct.lid ℤ (oddLieSpace hr1 π₀.1))
                          (TensorProduct.map (skyObjEquivInt (π₀ := π₀.1) rfl).toLinearMap LinearMap.id w)) := fun w => by
                    induction w using TensorProduct.induction_on with
                    | zero => rw [map_zero, map_zero, TensorProduct.tmul_zero]
                    | tmul u v =>
                      rw [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
                        TensorProduct.lid_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
                        ← map_zsmul, smul_eq_mul, mul_one, (skyObjEquivInt (π₀ := π₀.1) rfl).symm_apply_apply]
                    | add w₁ w₂ h₁ h₂ =>
                      rw [map_add, map_add, TensorProduct.tmul_add, ← h₁, ← h₂]
                  exact hid (p.2 ⟨π₀.1, π₀.2.trans hk.symm⟩)
                · have hsub : Subsingleton ((skyscraperDiagram r π₀.1).obj π.1) := by
                    change Subsingleton (if π.1 = π₀.1 then ℤ else PUnit); rw [if_neg hπ]; infer_instance
                  have h0 : ∀ {M : Type} [AddCommGroup M] [Subsingleton M] (w : M ⊗[ℤ] oddLieSpace hr1 π.1),
                      w = 0 := fun w => by
                    induction w using TensorProduct.induction_on with
                    | zero => rfl
                    | tmul u v => rw [Subsingleton.elim u 0, TensorProduct.zero_tmul]
                    | add w₁ w₂ h₁ h₂ => rw [h₁, h₂, add_zero]
                  rw [@h0 ((skyscraperDiagram r π₀.1).obj π.1) _ hsub (p.2 π)]
                  split_ifs with hk
                  · change 0 = skyLieIncl π₀ k _ π
                    simp only [skyLieIncl, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_mk,
                      ZeroHom.coe_mk, dif_neg hπ]
                  · rfl
            conv_rhs => rw [hp_split, TensorProduct.tmul_add, TensorProduct.tmul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun c _ => ?_
              rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
              congr 1
            · split_ifs with hk
              · have hex : extractL π₀ hk (a ⊗ₜ[ℤ] p) =
                    a ⊗ₜ[ℤ] ((TensorProduct.lid ℤ (oddLieSpace hr1 π₀.1))
                      (TensorProduct.map (skyObjEquivInt (π₀ := π₀.1) rfl).toLinearMap LinearMap.id
                        (p.2 ⟨π₀.1, π₀.2.trans hk.symm⟩))) :=
                  TensorProduct.map_tmul _ _ a p
                rw [hex, TensorProduct.map_tmul, TensorProduct.map_tmul,
                  LinearMap.id_apply, LinearMap.id_apply, LinearMap.inr_apply]
              · exact (TensorProduct.tmul_zero _ _).symm
          | add z₁ z₂ h₁ h₂ =>
            have hsum : ∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
                extractC π₀ c.1 c.2 (z₁ + z₂) ⊗ₜ[ℤ]
                  ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1)) =
                (∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
                  extractC π₀ c.1 c.2 z₁ ⊗ₜ[ℤ]
                    ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1))) +
                (∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
                  extractC π₀ c.1 c.2 z₂ ⊗ₜ[ℤ]
                    ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1))) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun c _ => by rw [map_add, TensorProduct.add_tmul]
            rw [hsum]
            split_ifs with hk
            · rw [dif_pos hk] at h₁ h₂
              rw [map_add, map_add, map_add]
              calc _ = ((∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
                          extractC π₀ c.1 c.2 z₁ ⊗ₜ[ℤ]
                            ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1))) + _) +
                       ((∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
                          extractC π₀ c.1 c.2 z₂ ⊗ₜ[ℤ]
                            ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1))) + _) :=
                     add_add_add_comm _ _ _ _
                _ = z₁ + z₂ := by rw [h₁, h₂]
            · rw [dif_neg hk, add_zero] at h₁ h₂
              rw [add_zero, h₁, h₂]
        -- Match `proj (k + 1) ⟨(x₁, x₂), hx_mem⟩ π₀` with `hreconst (g π₀)`!
        have hEq_proj : proj (k + 1) ⟨(x₁, x₂), hx_mem⟩ π₀ =
            (∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
              (extractC π₀ c.1 c.2 (g π₀)) ⊗ₜ[ℤ]
                ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1))) +
            (if hk : k + 1 = b then
              (TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) (LinearMap.inr ℤ _ _))
                ((TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) (skyLieIncl π₀ k))
                  (extractL π₀ hk (g π₀)))
            else 0) := by
          dsimp only [proj, LinearMap.coe_mk, AddHom.coe_mk]
          congr 1
          · refine Finset.sum_congr rfl fun c _ => ?_
            congr 1
            have hc_card : (c.1.1 0).1.parts.card = b := c.2.symm ▸ π₀.2
            have hx1c : x₁ c.1 = extractC ⟨(c.1.1 0).1, hc_card⟩ c.1 rfl (g ⟨(c.1.1 0).1, hc_card⟩) := by
              change (if h : (c.1.1 0).1.parts.card = b then
                  extractC ⟨(c.1.1 0).1, h⟩ c.1 rfl (g ⟨(c.1.1 0).1, h⟩) else (0 : D.obj (c.1.1 0).1)) = _
              exact dif_pos hc_card
            rw [hx1c]
            have hq : (⟨(c.1.1 0).1, hc_card⟩ : PartOfCard r b) = π₀ := Subtype.ext c.2
            have htr : ∀ (q : PartOfCard r b) (h : q = π₀) (hc : (c.1.1 0).1 = q.1),
                cast (congrArg D.obj (congrArg Subtype.val h)) (extractC q c.1 hc (g q)) =
                extractC π₀ c.1 (hc.trans (congrArg Subtype.val h)) (g π₀) := by
              rintro _ rfl _; rfl
            exact htr ⟨(c.1.1 0).1, hc_card⟩ hq rfl
          · split_ifs with hk
            · congr 2
              dsimp only [x₂]
              rw [dif_pos π₀.2]
            · rfl
        rw [hEq_proj, hreconst (g π₀)]
    · -- Exactness at the middle `ker (proj j) = range (incl j)`!
      intro j
      apply le_antisymm
      · intro x hx
        rw [LinearMap.mem_ker] at hx
        have hmem : x.1 ∈ Fsub (b + 1) j := by
          cases j with
          | zero =>
            by_cases hb1' : b = 1
            · -- Since `proj 0 x πtop = 0`, `x.1 ⊗ₜ 1 = 0`, hence `x.1 = 0`!
              let πtop : PartOfCard r b := ⟨⊤, (parts_card_top hr1).trans hb1'.symm⟩
              have h0 : proj 0 x πtop = 0 := congrFun hx πtop
              dsimp only [proj, LinearMap.coe_mk, AddHom.coe_mk] at h0
              rw [dif_pos hb1'] at h0
              have hx0 : x.1 = 0 := by
                let x0 : D.obj ⊤ := x.1
                have h1 : skyObjEquivInt (π₀ := ⊤) rfl
                    (cast (show ℤ = (skyscraperDiagram r ⊤).obj ⊤ by simp) (1 : ℤ)) = 1 := by
                  change cast _ (cast _ (1 : ℤ)) = 1; rw [cast_cast, cast_eq]
                have hx_eq : (TensorProduct.rid ℤ (D.obj ⊤))
                    ((TensorProduct.map (LinearMap.id : D.obj ⊤ →ₗ[ℤ] D.obj ⊤)
                      (skyObjEquivInt (π₀ := ⊤) rfl).toLinearMap)
                      (x0 ⊗ₜ[ℤ] cast (show ℤ = (skyscraperDiagram r ⊤).obj ⊤ by simp) (1 : ℤ))) = x0 := by
                  rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
                    h1, TensorProduct.rid_tmul, one_zsmul]
                have h0' : x0 ⊗ₜ[ℤ] cast (show ℤ = (skyscraperDiagram r ⊤).obj ⊤ by simp) (1 : ℤ) = 0 :=
                  (congrArg (· ⊗ₜ[ℤ] _) (cast_eq rfl x0)).symm.trans h0
                change x0 = 0
                rw [← hx_eq, h0', map_zero, map_zero]
              change x.1 ∈ (if b + 1 ≤ 1 then (⊤ : Submodule S (Cone 0)) else ⊥)
              rw [if_neg (by omega), Submodule.mem_bot]; exact hx0
            · have hx' : x.1 ∈ (if b ≤ 1 then (⊤ : Submodule S (Cone 0)) else ⊥) := x.2
              rw [if_neg (by omega)] at hx'
              change x.1 ∈ (if b + 1 ≤ 1 then (⊤ : Submodule S (Cone 0)) else ⊥)
              rw [if_neg (by omega)]; exact hx'
          | succ k =>
            refine ⟨fun c hc => ?_, fun π hπ => ?_⟩
            · by_cases heq : (c.1 0).1.parts.card = b
              · let π₀ : PartOfCard r b := ⟨(c.1 0).1, heq⟩
                have h0 : proj (k + 1) x π₀ = 0 := congrFun hx π₀
                -- Apply `extractC π₀ c rfl` to `proj (k + 1) x π₀ = 0`!
                let exC : (D.obj π₀.1 ⊗[ℤ] ConeSky π₀ (k + 1)) →ₗ[ℤ] D.obj π₀.1 :=
                  (TensorProduct.rid ℤ (D.obj π₀.1)).toLinearMap.comp
                    (TensorProduct.map LinearMap.id
                      { toFun := fun p => skyObjEquivInt rfl (p.1 c)
                        map_add' := fun p q => map_add (skyObjEquivInt rfl) (p.1 c) (q.1 c)
                        map_smul' := fun s p => map_smul (skyObjEquivInt rfl) s (p.1 c) })
                have hex0 := congrArg exC h0
                rw [map_zero] at hex0
                have hexC_tmul : ∀ (a : D.obj π₀.1) (p : ConeSky π₀ (k + 1)),
                    exC (a ⊗ₜ[ℤ] p) = skyObjEquivInt rfl (p.1 c) • a := fun a p => by
                  change (TensorProduct.rid ℤ (D.obj π₀.1))
                    ((TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1)
                      ({ toFun := fun q => skyObjEquivInt rfl (q.1 c)
                         map_add' := fun p q => map_add (skyObjEquivInt rfl) (p.1 c) (q.1 c)
                         map_smul' := fun s p => map_smul (skyObjEquivInt rfl) s (p.1 c) } :
                        ConeSky π₀ (k + 1) →ₗ[ℤ] ℤ)) (a ⊗ₜ[ℤ] p)) = _
                  rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul]
                  rfl
                have heval : exC (proj (k + 1) x π₀) = x.1.1 c := by
                  dsimp only [proj, LinearMap.coe_mk, AddHom.coe_mk]
                  rw [map_add, map_sum]
                  have h2nd : exC (if hk : k + 1 = b then
                      (TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1)
                          (LinearMap.inr ℤ ((skyscraperDiagram r π₀.1).toPosetDiagram.cochainSpace (k + 1))
                            (lieSpace hr1 (skyscraperDiagram r π₀.1) k)))
                        ((TensorProduct.map (LinearMap.id : D.obj π₀.1 →ₗ[ℤ] D.obj π₀.1) (skyLieIncl π₀ k))
                          (x.1.2 ⟨π₀.1, π₀.2.trans hk.symm⟩))
                      else 0) = 0 := by
                    split_ifs with hk
                    · induction (x.1.2 ⟨π₀.1, π₀.2.trans hk.symm⟩) using TensorProduct.induction_on with
                      | zero => rw [map_zero, map_zero, map_zero]
                      | tmul a v =>
                        rw [TensorProduct.map_tmul, TensorProduct.map_tmul,
                          LinearMap.id_apply, LinearMap.id_apply, LinearMap.inr_apply, hexC_tmul]
                        change skyObjEquivInt rfl 0 • a = 0
                        rw [map_zero, zero_zsmul]
                      | add u v hu hv => rw [map_add, map_add, map_add, hu, hv, add_zero]
                    · exact map_zero _
                  rw [h2nd, add_zero, Finset.sum_eq_single ⟨c, rfl⟩]
                  · rw [hexC_tmul]
                    change skyObjEquivInt rfl ((Pi.single c
                        (cast (show ℤ = (skyscraperDiagram r π₀.1).obj π₀.1 by simp) (1 : ℤ)) :
                        ∀ d : StrictChainP (ProperSetPart r) k, (skyscraperDiagram r π₀.1).obj (d.1 0).1) c) •
                      x.1.1 c = x.1.1 c
                    rw [Pi.single_eq_same]
                    have h1 : skyObjEquivInt (π₀ := π₀.1) rfl
                        (cast (show ℤ = (skyscraperDiagram r π₀.1).obj π₀.1 by simp) (1 : ℤ)) = 1 := by
                      change cast _ (cast _ (1 : ℤ)) = 1; rw [cast_cast, cast_eq]
                    rw [h1, one_zsmul]
                  · intro c' _ hne
                    have hne1 : c'.1 ≠ c := fun h => hne (Subtype.ext h)
                    rw [hexC_tmul]
                    change skyObjEquivInt rfl ((Pi.single c'.1 (cast (by simp [c'.2]) (1 : ℤ)) :
                        ∀ d : StrictChainP (ProperSetPart r) k, (skyscraperDiagram r π₀.1).obj (d.1 0).1) c) • _ = 0
                    rw [Pi.single_eq_of_ne hne1.symm, map_zero, zero_zsmul]
                  · intro hnot; exact absurd (Finset.mem_univ _) hnot
                exact heval.symm.trans hex0
              · exact x.2.1 c (by omega)
            · by_cases heq : π.1.parts.card = b
              · let π₀ : PartOfCard r b := ⟨π.1, heq⟩
                have hk : k + 1 = b := π.2.symm.trans heq
                have h0 : proj (k + 1) x π₀ = 0 := congrFun hx π₀
                let exL : (D.obj π₀.1 ⊗[ℤ] ConeSky π₀ (k + 1)) →ₗ[ℤ] (D.obj π₀.1 ⊗[ℤ] oddLieSpace hr1 π₀.1) :=
                  TensorProduct.map LinearMap.id
                    ({ toFun := fun (p : ConeSky π₀ (k + 1)) =>
                        (TensorProduct.lid ℤ (oddLieSpace hr1 π₀.1))
                          (TensorProduct.map
                            (skyObjEquivInt (π₀ := π₀.1) rfl).toLinearMap
                            LinearMap.id (p.2 ⟨π₀.1, π₀.2.trans hk.symm⟩))
                       map_zero' := by
                         change (TensorProduct.lid ℤ (oddLieSpace hr1 π₀.1))
                           (TensorProduct.map (skyObjEquivInt (π₀ := π₀.1) rfl).toLinearMap LinearMap.id 0) = 0
                         rw [map_zero, map_zero]
                       map_add' := fun p q => by
                         change (TensorProduct.lid ℤ (oddLieSpace hr1 π₀.1))
                           (TensorProduct.map (skyObjEquivInt (π₀ := π₀.1) rfl).toLinearMap LinearMap.id
                             (p.2 ⟨π₀.1, π₀.2.trans hk.symm⟩ + q.2 ⟨π₀.1, π₀.2.trans hk.symm⟩)) = _
                         rw [map_add, map_add] } : AddMonoidHom (ConeSky π₀ (k + 1)) (oddLieSpace hr1 π₀.1)).toIntLinearMap
                have hex0 := congrArg exL h0
                rw [map_zero] at hex0
                have heval : exL (proj (k + 1) x π₀) = x.1.2 π := by
                  dsimp only [proj, LinearMap.coe_mk, AddHom.coe_mk]
                  rw [map_add, map_sum, dif_pos hk]
                  have h1st : ∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
                      exL ((cast (congrArg D.obj c.2) (x.1.1 c.1)) ⊗ₜ[ℤ]
                        ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1))) = 0 :=
                    Finset.sum_eq_zero fun c _ => by
                      have hm : exL ((cast (congrArg D.obj c.2) (x.1.1 c.1)) ⊗ₜ[ℤ]
                          ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1))) =
                        (cast (congrArg D.obj c.2) (x.1.1 c.1)) ⊗ₜ[ℤ]
                          ((TensorProduct.lid ℤ (oddLieSpace hr1 π₀.1))
                            (TensorProduct.map (skyObjEquivInt (π₀ := π₀.1) rfl).toLinearMap LinearMap.id 0)) :=
                        TensorProduct.map_tmul _ _ _ _
                      rw [hm, map_zero, map_zero, TensorProduct.tmul_zero]
                  rw [h1st, zero_add]
                  induction (x.1.2 π) using TensorProduct.induction_on with
                  | zero => rw [map_zero, map_zero, map_zero]
                  | tmul a v =>
                    rw [TensorProduct.map_tmul, TensorProduct.map_tmul,
                      LinearMap.id_apply, LinearMap.id_apply, LinearMap.inr_apply]
                    have hm : exL (a ⊗ₜ[ℤ] (0, skyLieIncl π₀ k v)) =
                        a ⊗ₜ[ℤ] ((TensorProduct.lid ℤ (oddLieSpace hr1 π₀.1))
                          (TensorProduct.map (skyObjEquivInt (π₀ := π₀.1) rfl).toLinearMap LinearMap.id
                            (skyLieIncl π₀ k v ⟨π₀.1, π₀.2.trans hk.symm⟩))) :=
                      TensorProduct.map_tmul _ _ _ _
                    rw [hm]
                    congr 1
                    have hsky : skyLieIncl π₀ k v ⟨π₀.1, π₀.2.trans hk.symm⟩ =
                        cast (by simp) (1 : ℤ) ⊗ₜ[ℤ] v := by
                      change (if h : π₀.1 = π₀.1 then cast (by simp) (1 : ℤ) ⊗ₜ[ℤ] cast rfl v else 0) = _
                      rw [dif_pos rfl, cast_eq]
                    rw [hsky, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, LinearMap.id_apply]
                    have h1 : skyObjEquivInt (π₀ := π₀.1) rfl (cast (by simp) (1 : ℤ)) = 1 := by
                      change cast _ (cast _ (1 : ℤ)) = 1; rw [cast_cast, cast_eq]
                    rw [h1, TensorProduct.lid_tmul, one_zsmul]
                  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
                exact heval.symm.trans hex0
              · exact x.2.2 π (by omega)
        exact ⟨⟨x.1, hmem⟩, Subtype.ext rfl⟩
      · rintro x ⟨y, rfl⟩
        rw [LinearMap.mem_ker]
        funext π₀
        change proj j ⟨y.1, hF_le j y.2⟩ π₀ = 0
        cases j with
        | zero =>
          have hy0 : (y.1 : D.obj ⊤) = 0 := by
            have hy : y.1 ∈ (if b + 1 ≤ 1 then (⊤ : Submodule S (Cone 0)) else ⊥) := y.2
            rw [if_neg (by omega), Submodule.mem_bot] at hy; exact hy
          dsimp only [proj, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with hb1'
          · rw [hy0]
            have htop : (⊤ : SetPart r) = π₀.1 := (eq_top_of_parts_card_eq_one hr1 (hb1' ▸ π₀.2)).symm
            have hcast0 : ∀ (τ : SetPart r) (h : ⊤ = τ), cast (congrArg D.obj h) (0 : D.obj ⊤) = 0 := by
              rintro _ rfl; rfl
            change cast (congrArg D.obj htop) (0 : D.obj ⊤) ⊗ₜ[ℤ] _ = 0
            rw [hcast0 _ htop, TensorProduct.zero_tmul]
          · rfl
        | succ k =>
          dsimp only [proj, LinearMap.coe_mk, AddHom.coe_mk]
          have h1 : ∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π₀.1},
              (cast (congrArg D.obj c.2) (y.1.1 c.1)) ⊗ₜ[ℤ]
                ((Pi.single c.1 (cast (by simp [c.2]) (1 : ℤ)), 0) : ConeSky π₀ (k + 1)) = 0 := by
            refine Finset.sum_eq_zero fun c _ => ?_
            have h0 : y.1.1 c.1 = (0 : D.obj (c.1.1 0).1) := y.2.1 c.1 (by rw [c.2, π₀.2]; omega)
            rw [h0]
            have hcast0 : ∀ (τ : SetPart r) (h : τ = π₀.1), cast (congrArg D.obj h) (0 : D.obj τ) = 0 := by
              rintro _ rfl; rfl
            rw [hcast0 _ c.2, TensorProduct.zero_tmul]
          rw [h1, zero_add]
          split_ifs with hk
          · rw [y.2.2 ⟨π₀.1, π₀.2.trans hk.symm⟩ (by dsimp; rw [π₀.2]; omega), map_zero, map_zero]
          · rfl
  -- Downward induction on `b = r + 1, r, …, 1`!
  have hind : ∀ t : ℕ, t ≤ r → IsExactComplex (fun j => Fsub (r + 1 - t) j) (dF (r + 1 - t)) := by
    intro t
    induction t with
    | zero => intro _; simpa using hF_top_exact
    | succ t ih =>
      intro ht
      have heq : r + 1 - t = (r + 1 - (t + 1)) + 1 := by omega
      have hprev := ih (by omega)
      rw [heq] at hprev
      exact hstep (r + 1 - (t + 1)) (by omega) (by omega) hprev
  have hF1 : IsExactComplex (fun j => Fsub 1 j) (dF 1) := by
    have h1 : r + 1 - r = 1 := by omega
    have := hind r (le_refl r)
    rwa [h1] at this
  -- Finally `Fsub 1 j = ⊤` for EVERY `j`, so `Fsub 1 ≃ Cone`!
  have hF1_top : ∀ j, Fsub 1 j = ⊤ := fun j => by
    cases j with
    | zero => dsimp only [Fsub]; rw [if_pos (le_refl 1)]
    | succ k =>
      rw [Submodule.eq_top_iff']
      intro p
      refine ⟨fun c hc => ?_, fun π hπ => ?_⟩
      · have hpos : 1 ≤ (c.1 0).1.parts.card := by
          obtain ⟨B, hB, _⟩ := (c.1 0).1.exists_mem (Finset.mem_univ ⟨0, hr1⟩)
          exact Finset.card_pos.mpr ⟨B, hB⟩
        omega
      · have := π.2; omega
  exact isExactComplex_of_equiv (fun j => Fsub 1 j) Cone (dF 1) dCone
    (fun j => LinearEquiv.ofTop (Fsub 1 j) (hF1_top j))
    (fun j => LinearMap.ext fun x => rfl) hF1

/-- **Proposition 8 rank corollary**: for every `π : SetPart r` (`r ≥ 1`), the `π`-summand of
`D^•_Lie(D)` is canonically isomorphic to `(Fin (|π| - 1)! → D.obj π)` (`paper.tex`, Section 5.1). -/
noncomputable def oddLieSummandEquiv {S : Type*} [CommRing S] {r : ℕ} (hr1 : 1 ≤ r)
    (D : PartDiagram S r) (π : SetPart r) :
    (D.obj π ⊗[ℤ] oddLieSpace hr1 π) ≃ₗ[S] (Fin (π.parts.card - 1).factorial → D.obj π) :=
  let b := (oddLieBasis hr1 π).reindex (Fintype.equivFinOfCardEq (card_combOrder hr1 π))
  { toFun := fun z i =>
      (TensorProduct.rid ℤ (D.obj π)) (TensorProduct.map LinearMap.id (b.coord i) z)
    invFun := fun f => ∑ i : Fin (π.parts.card - 1).factorial, f i ⊗ₜ[ℤ] b i
    left_inv := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a v =>
        conv_rhs => rw [← b.sum_repr v, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [TensorProduct.map_tmul, TensorProduct.rid_tmul, TensorProduct.smul_tmul]
      | add x y hx hy =>
        simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]
    right_inv := fun f => funext fun i => by
      dsimp only
      rw [map_sum, map_sum, Finset.sum_eq_single i]
      · simp [TensorProduct.map_tmul, TensorProduct.rid_tmul]
      · intro j _ hne
        simp [TensorProduct.map_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hne.symm]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    map_add' := fun x y => funext fun i => by simp [map_add]
    map_smul' := fun s x => funext fun i => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a v =>
        change (TensorProduct.rid ℤ (D.obj π)) (TensorProduct.map LinearMap.id (b.coord i) ((s • a) ⊗ₜ[ℤ] v)) =
          s • (TensorProduct.rid ℤ (D.obj π)) (TensorProduct.map LinearMap.id (b.coord i) (a ⊗ₜ[ℤ] v))
        rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul,
          TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul, smul_comm]
      | add u v hu hv =>
        change (TensorProduct.rid ℤ (D.obj π))
            (TensorProduct.map LinearMap.id (b.coord i) (s • (u + v))) =
          s • (TensorProduct.rid ℤ (D.obj π))
            (TensorProduct.map LinearMap.id (b.coord i) (u + v))
        rw [smul_add, map_add, map_add, map_add, map_add, smul_add, hu, hv]
        rfl }

end Dolega
