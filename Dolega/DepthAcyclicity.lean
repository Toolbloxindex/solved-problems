module

public import Mathlib.RingTheory.Depth.Rees
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Support
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-!
# Depth Acyclicity Lemma over `ℂ[y_1, ..., y_d]` (Lemma 7 / `lem:depth`)

This module proves Lemma 7 (`lem:depth`) of `paper.tex` unconditionally from Mathlib's Rees
theorem (`Mathlib.RingTheory.Depth.Rees`) and covariant `Ext` long exact sequences:

Let `R = MvPolynomial (Fin d) ℂ` (`d ≥ 1`) with homogeneous maximal ideal
`𝔪 = (y_1, ..., y_d)`. For any chain complex
`0 → F_d → F_{d-1} → ⋯ → F_0 → 0`
of finitely generated free `R`-modules whose homology modules `H_j(F_•)` (`0 ≤ j ≤ d`) vanish at
every prime ideal `p ≠ 𝔪`, we have:
1. `H_j(F_•) = 0` (`Subsingleton`) for all `1 ≤ j ≤ d`, and
2. `Module.Finite ℂ (H_0(F_•))` (finite-dimensional over `ℂ`).
-/

open scoped BigOperators Pointwise TensorProduct
open scoped Classical
open CategoryTheory Abelian

namespace Dolega

/-! ## Section 1: Polynomial Ring `R = ℂ[y_1, ..., y_d]` and Maximal Ideal `𝔪` -/

/-- The polynomial ring `ℂ[y_1, ..., y_d]`. -/
abbrev PolyBase (d : ℕ) := MvPolynomial (Fin d) ℂ

/-- The homogeneous maximal ideal `𝔪 = (y_1, ..., y_d) ⊂ ℂ[y_1, ..., y_d]`. -/
noncomputable def maxIdeal (d : ℕ) : Ideal (PolyBase d) :=
  Ideal.span (Set.range (MvPolynomial.X : Fin d → PolyBase d))

/-- The residue field module `ℂ = R / 𝔪` in `ModuleCat (PolyBase d)`. -/
noncomputable abbrev residueMod (d : ℕ) : ModuleCat.{0} (PolyBase d) :=
  ModuleCat.of (PolyBase d) (PolyBase d ⧸ maxIdeal d)

lemma eval_zero_mem_maxIdeal {d : ℕ} {f : PolyBase d} (hf : f ∈ maxIdeal d) :
    MvPolynomial.eval 0 f = 0 := by
  have hle : maxIdeal d ≤ RingHom.ker (MvPolynomial.eval (R := ℂ) (σ := Fin d) 0) := by
    rw [maxIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp
  exact hle hf

lemma maxIdeal_eq_ker_eval_zero (d : ℕ) :
    maxIdeal d = RingHom.ker (MvPolynomial.eval (R := ℂ) (σ := Fin d) 0) := by
  apply le_antisymm
  · rw [maxIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have hsub : ∀ p : PolyBase d, p - MvPolynomial.C (MvPolynomial.eval 0 p) ∈ maxIdeal d := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb =>
        have : a + b - MvPolynomial.C (MvPolynomial.eval 0 (a + b)) =
            (a - MvPolynomial.C (MvPolynomial.eval 0 a)) +
            (b - MvPolynomial.C (MvPolynomial.eval 0 b)) := by
          simp [map_add]; ring
        rw [this]
        exact Ideal.add_mem _ ha hb
      | mul_X a i _ =>
        have hval : MvPolynomial.eval 0 (a * MvPolynomial.X i) = 0 := by simp
        rw [hval, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ a (Ideal.subset_span ⟨i, rfl⟩)
    have hf' := hsub f
    rw [hf, map_zero, sub_zero] at hf'
    exact hf'

instance maxIdeal_isMaximal (d : ℕ) : (maxIdeal d).IsMaximal := by
  rw [maxIdeal_eq_ker_eval_zero d]
  have hsurj : Function.Surjective (MvPolynomial.eval (R := ℂ) (σ := Fin d) 0) :=
    fun c => ⟨MvPolynomial.C c, by simp⟩
  have heq : (PolyBase d ⧸ RingHom.ker (MvPolynomial.eval (R := ℂ) (σ := Fin d) 0)) ≃+* ℂ :=
    RingHom.quotientKerEquivOfSurjective hsurj
  exact Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mpr
    (heq.toMulEquiv.isField (Field.toIsField ℂ))

lemma one_not_mem_maxIdeal (d : ℕ) : (1 : PolyBase d) ∉ maxIdeal d := by
  intro h
  have := eval_zero_mem_maxIdeal h
  simp at this

lemma maxIdeal_eq_ofList (d : ℕ) :
    maxIdeal d = Ideal.ofList ((List.finRange d).map MvPolynomial.X) := by
  unfold maxIdeal Ideal.ofList
  congr 1
  ext x
  simp

/-! ## Section 2: Regular Sequence `(y_1, ..., y_d)` and Property (a) (`Ext^i(ℂ, F) = 0`) -/

/-- `(X 0, ..., X (d-1))` is a weakly regular sequence on `PolyBase d = ℂ[y_1, ..., y_d]`. -/
lemma isWeaklyRegular_polyBase (d : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (PolyBase d)
      ((List.finRange d).map (MvPolynomial.X : Fin d → PolyBase d)) := by
  induction d with
  | zero =>
    simp only [List.finRange_zero, List.map_nil]
    exact RingTheory.Sequence.IsWeaklyRegular.nil (PolyBase 0) (PolyBase 0)
  | succ d ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map]
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
    constructor
    · -- `X 0` is a nonzerodivisor on the integral domain `PolyBase (d + 1)`.
      intro a b hab
      change MvPolynomial.X 0 * a = MvPolynomial.X 0 * b at hab
      exact mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) hab
    · -- `QuotSMulTop (X 0) (PolyBase (d + 1))` is equivalent to `PolyBase d`.
      let π : PolyBase (d + 1) →+* PolyBase d :=
        MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases 0 MvPolynomial.X)
      let ι : PolyBase d →+* PolyBase (d + 1) :=
        (MvPolynomial.rename Fin.succ).toRingHom
      have hπι : ∀ f : PolyBase d, π (ι f) = f := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C c => simp [π, ι]
        | add a b ha hb => simp [map_add, ha, hb]
        | mul_X a i ha =>
          simp only [map_mul, ha]
          simp [π, ι]
      have hπ_surj : Function.Surjective π := fun f => ⟨ι f, hπι f⟩
      have hsub : ∀ f : PolyBase (d + 1),
          f - ι (π f) ∈ Ideal.span {MvPolynomial.X (0 : Fin (d + 1))} := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C c => simp [π, ι]
        | add a b ha hb =>
          have : a + b - ι (π (a + b)) = (a - ι (π a)) + (b - ι (π b)) := by
            simp [map_add]; ring
          rw [this]
          exact Ideal.add_mem _ ha hb
        | mul_X a i ha =>
          refine Fin.cases ?_ (fun j => ?_) i
          · have h0 : π (a * MvPolynomial.X 0) = 0 := by simp [π]
            rw [h0, map_zero, sub_zero]
            exact Ideal.mul_mem_left _ a (Ideal.subset_span rfl)
          · have hstep : a * MvPolynomial.X j.succ - ι (π (a * MvPolynomial.X j.succ)) =
                (a - ι (π a)) * MvPolynomial.X j.succ := by
              simp [π, ι, map_mul]; ring
            rw [hstep]
            exact Ideal.mul_mem_right _ _ ha
      have hker : RingHom.ker π = Ideal.span {MvPolynomial.X (0 : Fin (d + 1))} := by
        apply le_antisymm
        · intro f hf
          rw [RingHom.mem_ker] at hf
          have hf' := hsub f
          rw [hf, map_zero, sub_zero] at hf'
          exact hf'
        · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
          simp [π]
      have hsub_eq : ((MvPolynomial.X (0 : Fin (d + 1)) : PolyBase (d + 1)) •
          (⊤ : Submodule (PolyBase (d + 1)) (PolyBase (d + 1)))) =
          Ideal.span {(MvPolynomial.X (0 : Fin (d + 1)) : PolyBase (d + 1))} := by
        ext f
        simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
          smul_eq_mul, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right]
        exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩
      let eQuot : QuotSMulTop (MvPolynomial.X (0 : Fin (d + 1))) (PolyBase (d + 1)) ≃+
          PolyBase d :=
        { toFun := fun x => Quotient.liftOn' x π (fun a b hab => by
            have ha' : -a + b ∈ ((MvPolynomial.X (0 : Fin (d + 1))) •
                (⊤ : Submodule (PolyBase (d + 1)) (PolyBase (d + 1)))) :=
              QuotientAddGroup.leftRel_apply.mp hab
            rw [hsub_eq, ← hker, RingHom.mem_ker, map_add, map_neg] at ha'
            exact (eq_of_sub_eq_zero (by rw [sub_eq_neg_add]; exact ha')).symm)
          invFun := fun f => Submodule.Quotient.mk (ι f)
          left_inv := fun x => Quotient.inductionOn' x fun f => by
            change Submodule.Quotient.mk (ι (π f)) = Submodule.Quotient.mk f
            rw [Submodule.Quotient.eq, hsub_eq]
            have := Submodule.neg_mem _ (hsub f)
            simpa using this
          right_inv := fun f => hπι f
          map_add' := fun x y => Quotient.inductionOn₂' x y fun a b => by
            change π (a + b) = π a + π b
            exact map_add π a b }
      have hmap_smul : ∀ (r : PolyBase (d + 1))
          (x : QuotSMulTop (MvPolynomial.X (0 : Fin (d + 1))) (PolyBase (d + 1))),
          eQuot (r • x) = π r • eQuot x := by
        intro r x
        refine Quotient.inductionOn' x fun a => ?_
        change π (r * a) = π r * π a
        exact map_mul π r a
      have hmap_list : ((List.finRange d).map (MvPolynomial.X ∘ Fin.succ)).map π =
          (List.finRange d).map MvPolynomial.X := by
        rw [List.map_map]
        refine List.map_congr_left fun i _ => ?_
        simp [π]
      have hF2 : List.Forall₂
          (fun (r : PolyBase (d + 1)) (s : PolyBase d) => ∀ x, eQuot (r • x) = s • eQuot x)
          ((List.finRange d).map (MvPolynomial.X ∘ Fin.succ))
          ((List.finRange d).map MvPolynomial.X) := by
        rw [← hmap_list, List.forall₂_map_right_iff]
        exact List.forall₂_same.mpr fun r _ x => hmap_smul r x
      exact (eQuot.isWeaklyRegular_congr hF2).mpr ih

/-- Helper: `Ext N M i` is subsingleton whenever `M` is subsingleton. -/
lemma subsingleton_ext_of_subsingleton {R : Type} [CommRing R]
    (N : ModuleCat.{0} R) {M : Type} [AddCommGroup M] [Module R M] [Subsingleton M] (i : ℕ) :
    Subsingleton (Ext N (ModuleCat.of R M) i) := by
  refine subsingleton_of_forall_eq 0 fun α => ?_
  have hid : 𝟙 (ModuleCat.of R M) = 0 := by
    ext x; exact Subsingleton.elim _ _
  rw [← Ext.comp_mk₀_id α, hid, Ext.mk₀_zero, Ext.comp_zero]

/-- Helper: `Ext N _ i` vanishing transfers across `R`-linear equivalences. -/
lemma subsingleton_ext_of_linearEquiv {R : Type} [CommRing R]
    (N : ModuleCat.{0} R) {M M' : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') (i : ℕ)
    (h : Subsingleton (Ext N (ModuleCat.of R M) i)) :
    Subsingleton (Ext N (ModuleCat.of R M') i) := by
  refine subsingleton_of_forall_eq 0 fun α => ?_
  have h0 : α.comp (Ext.mk₀ e.symm.toModuleIso.hom) (add_zero i) = 0 := Subsingleton.elim _ _
  have hcomp : e.symm.toModuleIso.hom ≫ e.toModuleIso.hom = 𝟙 (ModuleCat.of R M') := by
    ext x; exact e.apply_symm_apply x
  calc
    α = α.comp (Ext.mk₀ (𝟙 (ModuleCat.of R M'))) (add_zero i) := (Ext.comp_mk₀_id α).symm
    _ = α.comp (Ext.mk₀ (e.symm.toModuleIso.hom ≫ e.toModuleIso.hom)) (add_zero i) := by
          rw [hcomp]
    _ = (α.comp (Ext.mk₀ e.symm.toModuleIso.hom) (add_zero i)).comp
          (Ext.mk₀ e.toModuleIso.hom) (add_zero i) := by
          rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero]
    _ = 0 := by rw [h0, Ext.zero_comp]

/-- Property (a) of Lemma 7: for any finitely generated free `PolyBase d`-module `F` and any
`0 ≤ i < d`, `Ext^i_R(R/𝔪, F) = 0`. -/
theorem subsingleton_ext_of_free {d : ℕ} {F : Type} [AddCommGroup F] [Module (PolyBase d) F]
    [Module.Free (PolyBase d) F] [Module.Finite (PolyBase d) F]
    (i : ℕ) (hi : i < d) :
    Subsingleton (Ext (residueMod d) (ModuleCat.of (PolyBase d) F) i) := by
  by_cases hsub : Subsingleton F
  · exact subsingleton_ext_of_subsingleton (residueMod d) i
  · have hnt : Nontrivial F := not_subsingleton_iff_nontrivial.mp hsub
    -- Show `𝔪 • ⊤ < ⊤` for a nontrivial free module `F`.
    have hsmul_lt : maxIdeal d • (⊤ : Submodule (PolyBase d) F) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      let b := Module.Free.chooseBasis (PolyBase d) F
      have hne_idx : Nonempty (Module.Free.ChooseBasisIndex (PolyBase d) F) := by
        by_contra hempty
        rw [not_nonempty_iff] at hempty
        apply hsub
        refine ⟨fun x y => ?_⟩
        apply b.repr.injective
        ext j; exact hempty.elim j
      obtain ⟨j₀⟩ := hne_idx
      have hmem : b j₀ ∈ maxIdeal d • (⊤ : Submodule (PolyBase d) F) := htop.symm ▸ trivial
      have h1 : b.coord j₀ (b j₀) ∈ maxIdeal d := by
        have hmap : b.coord j₀ (b j₀) ∈ Submodule.map (b.coord j₀)
            (maxIdeal d • (⊤ : Submodule (PolyBase d) F)) :=
          Submodule.mem_map_of_mem hmem
        rw [Submodule.map_smul''] at hmap
        have hle : maxIdeal d • Submodule.map (b.coord j₀) (⊤ : Submodule (PolyBase d) F) ≤
            maxIdeal d := by
          rw [Submodule.smul_le]
          intro r hr x _
          exact Ideal.mul_mem_right x _ hr
        exact hle hmap
      simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h1
      exact one_not_mem_maxIdeal d h1
    -- Transfer weak regularity from `PolyBase d` to `F ≃ F ⊗_R R`, then upgrade to `IsRegular`.
    have hwreg_R : RingTheory.Sequence.IsWeaklyRegular (PolyBase d)
        ((List.finRange d).map (MvPolynomial.X : Fin d → PolyBase d)) := isWeaklyRegular_polyBase d
    have hwreg_tens : RingTheory.Sequence.IsWeaklyRegular (F ⊗[PolyBase d] PolyBase d)
        ((List.finRange d).map (MvPolynomial.X : Fin d → PolyBase d)) := hwreg_R.isWeaklyRegular_lTensor
    have hwreg_F : RingTheory.Sequence.IsWeaklyRegular F
        ((List.finRange d).map (MvPolynomial.X : Fin d → PolyBase d)) :=
      ((TensorProduct.rid (PolyBase d) F).isWeaklyRegular_congr _).mp hwreg_tens
    have hreg_F : RingTheory.Sequence.IsRegular F
        ((List.finRange d).map (MvPolynomial.X : Fin d → PolyBase d)) := by
      rw [RingTheory.Sequence.isRegular_iff]
      refine ⟨hwreg_F, ?_⟩
      rw [← maxIdeal_eq_ofList d]
      exact hsmul_lt.ne.symm
    have hsupp : Module.support (PolyBase d) (residueMod d) ⊆
        PrimeSpectrum.zeroLocus (maxIdeal d) := by
      rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
    have hmem : ∀ r ∈ ((List.finRange d).map (MvPolynomial.X : Fin d → PolyBase d)), r ∈ maxIdeal d := by
      intro r hr
      rw [List.mem_map] at hr
      obtain ⟨k, _, rfl⟩ := hr
      exact Ideal.subset_span ⟨k, rfl⟩
    have hlen : ((List.finRange d).map (MvPolynomial.X : Fin d → PolyBase d)).length = d := by simp
    exact ModuleCat.subsingleton_ext_of_exists_isRegular (maxIdeal d) (residueMod d) hsupp
      (ModuleCat.of (PolyBase d) F) hsmul_lt ((List.finRange d).map (MvPolynomial.X : Fin d → PolyBase d))
      hmem hreg_F i (by rw [hlen]; exact hi)

/-! ## Section 3: Property (b) (Support in `{𝔪}` Implies `dim_ℂ < ∞` and `Hom(ℂ, H) ≠ 0`) -/

/-- The quotient `PolyBase d ⧸ (maxIdeal d)^s` is finite-dimensional over `ℂ`. -/
lemma finite_complex_quot_maxIdeal_pow (d s : ℕ) :
    Module.Finite ℂ (PolyBase d ⧸ (maxIdeal d) ^ s) := by
  let mkA : PolyBase d →ₐ[ℂ] PolyBase d ⧸ (maxIdeal d) ^ s :=
    Ideal.Quotient.mkₐ ℂ ((maxIdeal d) ^ s)
  let S : Finset (PolyBase d ⧸ (maxIdeal d) ^ s) :=
    Finset.univ.image (fun f : Fin d → Fin s =>
      mkA (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (f i).1)) 1))
  refine Module.Finite.of_fg_top ⟨S, ?_⟩
  rw [eq_top_iff]
  intro q _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  change mkA p ∈ Submodule.span ℂ (S : Set _)
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e _ => ?_
  have hmon : MvPolynomial.monomial e (p.coeff e) =
      (p.coeff e) • MvPolynomial.monomial e (1 : ℂ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul]
  refine Submodule.smul_mem _ _ ?_
  by_cases hlt : ∀ i : Fin d, e i < s
  · apply Submodule.subset_span
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨fun i => ⟨e i, hlt i⟩, Finset.mem_univ _, ?_⟩
    congr 2
    ext i
    simp
  · push Not at hlt
    obtain ⟨i₀, hi₀⟩ := hlt
    have hmem : MvPolynomial.monomial e (1 : ℂ) ∈ (maxIdeal d) ^ s := by
      have hpow : (MvPolynomial.X i₀ : PolyBase d) ^ s ∈ (maxIdeal d) ^ s :=
        Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i₀)) s
      have hexp : e = e - Finsupp.single i₀ s + Finsupp.single i₀ s := by
        ext j
        rw [Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases hj : j = i₀
        · subst hj; simp; omega
        · rw [Finsupp.single_eq_of_ne hj]; omega
      have hdiv : MvPolynomial.monomial e (1 : ℂ) =
          MvPolynomial.monomial (e - Finsupp.single i₀ s) 1 * (MvPolynomial.X i₀) ^ s := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, ← hexp]
      rw [hdiv]
      exact Ideal.mul_mem_left _ _ hpow
    have hzero : mkA (MvPolynomial.monomial e (1 : ℂ)) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    rw [hzero]
    exact Submodule.zero_mem _

/-- Property (b), part 1: if a finitely generated `PolyBase d`-module `H` vanishes at every prime
ideal `p ≠ 𝔪`, then `𝔪^s ≤ Ann(H)` for some `s : ℕ`. -/
lemma exists_maxIdeal_pow_le_annihilator {d : ℕ} {H : Type} [AddCommGroup H]
    [Module (PolyBase d) H] [Module.Finite (PolyBase d) H]
    (hpunc : ∀ (p : Ideal (PolyBase d)) [p.IsPrime], p ≠ maxIdeal d →
      Subsingleton (LocalizedModule p.primeCompl H)) :
    ∃ s : ℕ, (maxIdeal d) ^ s ≤ Module.annihilator (PolyBase d) H := by
  have hle_rad : maxIdeal d ≤ (Module.annihilator (PolyBase d) H).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro p ⟨hann, hp⟩
    by_cases hpeq : p = maxIdeal d
    · exact hpeq.ge
    · exfalso
      have hmem : (⟨p, hp⟩ : PrimeSpectrum (PolyBase d)) ∈ Module.support (PolyBase d) H := by
        rw [Module.support_eq_zeroLocus]
        exact hann
      rw [Module.mem_support_iff] at hmem
      exact (not_subsingleton_iff_nontrivial.mpr hmem) (hpunc p hpeq)
  have hfg : (maxIdeal d).FG := by
    rw [maxIdeal]
    exact ⟨Finset.univ.image MvPolynomial.X, by simp⟩
  exact Ideal.exists_pow_le_of_le_radical_of_fg hle_rad hfg

/-- Property (b), part 2: if a finitely generated `PolyBase d`-module `H` vanishes at every prime
ideal `p ≠ 𝔪`, then `H` is finite-dimensional over `ℂ`. -/
theorem finite_complex_of_punctured_zero {d : ℕ} {H : Type} [AddCommGroup H]
    [Module ℂ H] [Module (PolyBase d) H] [IsScalarTower ℂ (PolyBase d) H]
    [Module.Finite (PolyBase d) H]
    (hpunc : ∀ (p : Ideal (PolyBase d)) [p.IsPrime], p ≠ maxIdeal d →
      Subsingleton (LocalizedModule p.primeCompl H)) :
    Module.Finite ℂ H := by
  obtain ⟨s, hs⟩ := exists_maxIdeal_pow_le_annihilator hpunc
  have hfinQ : Module.Finite ℂ (PolyBase d ⧸ (maxIdeal d) ^ s) :=
    finite_complex_quot_maxIdeal_pow d s
  -- Pick a finite `PolyBase d`-generating set `G` of `H`, and map `(G → PolyBase d ⧸ 𝔪^s) →ₗ[ℂ] H`.
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := PolyBase d) (M := H)
  let liftG : G → (PolyBase d ⧸ (maxIdeal d) ^ s) →ₗ[PolyBase d] H := fun g =>
    Submodule.liftQ ((maxIdeal d) ^ s) (LinearMap.toSpanSingleton (PolyBase d) H g.1) (by
      intro r hr
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact Module.mem_annihilator.mp (hs hr) g.1)
  let Φ : (G → (PolyBase d ⧸ (maxIdeal d) ^ s)) →ₗ[ℂ] H :=
    { toFun := fun f => ∑ g : G, liftG g (f g)
      map_add' := fun f₁ f₂ => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        exact (liftG g).restrictScalars ℂ |>.map_smul c (f g) }
  have hsurj : Function.Surjective Φ := by
    intro x
    have hx : x ∈ Submodule.span (PolyBase d) (G : Set H) := hG.symm ▸ trivial
    rw [Submodule.mem_span_finset] at hx
    obtain ⟨c, hc_supp, rfl⟩ := hx
    refine ⟨fun g => Submodule.Quotient.mk (p := (maxIdeal d) ^ s) (c g.1), ?_⟩
    change ∑ g : G, (c g.1) • g.1 = ∑ g ∈ G, c g • g
    exact Finset.sum_coe_sort G (fun g => c g • g)
  exact Module.Finite.of_surjective Φ hsurj

/-- Property (b), part 3: if a finitely generated `PolyBase d`-module `H` vanishes at every prime
ideal `p ≠ 𝔪` and `Ext^0(R/𝔪, H) = 0`, then `H = 0` (`Subsingleton H`). -/
theorem subsingleton_of_punctured_zero_of_ext0 {d : ℕ} {H : Type} [AddCommGroup H]
    [Module (PolyBase d) H] [Module.Finite (PolyBase d) H]
    (hpunc : ∀ (p : Ideal (PolyBase d)) [p.IsPrime], p ≠ maxIdeal d →
      Subsingleton (LocalizedModule p.primeCompl H))
    (hext0 : Subsingleton (Ext (residueMod d) (ModuleCat.of (PolyBase d) H) 0)) :
    Subsingleton H := by
  by_contra hnot
  have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.mp hnot
  obtain ⟨s, hs⟩ := exists_maxIdeal_pow_le_annihilator hpunc
  have hex : ∃ t : ℕ, (maxIdeal d) ^ t • (⊤ : Submodule (PolyBase d) H) = ⊥ := by
    refine ⟨s, eq_bot_iff.mpr ?_⟩
    rw [Submodule.smul_le]
    intro r hr x _
    rw [Submodule.mem_bot]
    exact Module.mem_annihilator.mp (hs hr) x
  let t : ℕ := Nat.find hex
  have ht : (maxIdeal d) ^ t • (⊤ : Submodule (PolyBase d) H) = ⊥ := Nat.find_spec hex
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, pow_zero, Ideal.one_eq_top, Submodule.top_smul] at ht
    obtain ⟨x, y, hxy⟩ := hnt
    have hx : x ∈ (⊥ : Submodule (PolyBase d) H) := ht ▸ trivial
    have hy : y ∈ (⊥ : Submodule (PolyBase d) H) := ht ▸ trivial
    rw [Submodule.mem_bot] at hx hy
    exact hxy (hx.trans hy.symm)
  have hprev : (maxIdeal d) ^ (t - 1) • (⊤ : Submodule (PolyBase d) H) ≠ ⊥ :=
    Nat.find_min hex (by omega)
  obtain ⟨v, hv_mem, hv_ne⟩ : ∃ v ∈ (maxIdeal d) ^ (t - 1) • (⊤ : Submodule (PolyBase d) H), v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hprev
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact hall x hx
  have hv_ann : ∀ r ∈ maxIdeal d, r • v = 0 := by
    intro r hr
    have hmem : r • v ∈ (maxIdeal d) ^ t • (⊤ : Submodule (PolyBase d) H) := by
      refine Submodule.smul_induction_on hv_mem ?_ ?_
      · intro a ha y _
        rw [smul_smul]
        have hmul : r * a ∈ (maxIdeal d) ^ t := by
          rw [show t = (t - 1) + 1 by omega, pow_succ']
          exact Ideal.mul_mem_mul hr ha
        exact Submodule.smul_mem_smul hmul trivial
      · intro x y hx hy
        rw [smul_add]
        exact Submodule.add_mem _ hx hy
    rw [ht, Submodule.mem_bot] at hmem
    exact hmem
  -- Construct a nonzero `R`-linear map `R/𝔪 →ₗ[R] H` sending `1 ↦ v`.
  let f : (PolyBase d ⧸ maxIdeal d) →ₗ[PolyBase d] H :=
    Submodule.liftQ (maxIdeal d) (LinearMap.toSpanSingleton (PolyBase d) H v) (by
      intro r hr
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hv_ann r hr)
  have hf_ne : f ≠ 0 := by
    intro hf0
    have h1 := LinearMap.congr_fun hf0 (Submodule.Quotient.mk (p := maxIdeal d) (1 : PolyBase d))
    simp only [f, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul,
      LinearMap.zero_apply] at h1
    exact hv_ne h1
  have hsub_hom : Subsingleton ((PolyBase d ⧸ maxIdeal d) →ₗ[PolyBase d] H) :=
    ((Ext.addEquiv₀ (X := residueMod d) (Y := ModuleCat.of (PolyBase d) H)).trans
      ModuleCat.homAddEquiv).symm.subsingleton
  exact hf_ne (Subsingleton.elim f 0)

/-! ## Section 4: Cycles, Boundaries, Homology, and Lemma 7 (`lem:depth`) -/

/-- Cycle submodules `Z_j` of a chain complex `0 → F_d → ⋯ → F_0 → 0`:
`Z_0 = ⊤`, and `Z_{k+1} = ker (dMap k)`. -/
def cycleSub {d : ℕ} {R : Type*} [CommRing R] (F : Fin (d + 1) → Type*)
    [∀ j, AddCommGroup (F j)] [∀ j, Module R (F j)]
    (dMap : ∀ j : Fin d, F j.succ →ₗ[R] F j.castSucc) :
    ∀ j : Fin (d + 1), Submodule R (F j)
  | ⟨0, _⟩ => ⊤
  | ⟨j + 1, hj⟩ => LinearMap.ker (dMap ⟨j, Nat.lt_of_succ_lt_succ hj⟩)

/-- Boundary submodules `B_j` of a chain complex `0 → F_d → ⋯ → F_0 → 0`:
`B_j = range (dMap j)` for `j < d`, and `B_d = ⊥`. -/
def boundSub {d : ℕ} {R : Type*} [CommRing R] (F : Fin (d + 1) → Type*)
    [∀ j, AddCommGroup (F j)] [∀ j, Module R (F j)]
    (dMap : ∀ j : Fin d, F j.succ →ₗ[R] F j.castSucc) :
    ∀ j : Fin (d + 1), Submodule R (F j)
  | ⟨j, _⟩ => if h : j < d then LinearMap.range (dMap ⟨j, h⟩) else ⊥

lemma boundSub_le_cycleSub {d : ℕ} {R : Type*} [CommRing R] (F : Fin (d + 1) → Type*)
    [∀ j, AddCommGroup (F j)] [∀ j, Module R (F j)]
    (dMap : ∀ j : Fin d, F j.succ →ₗ[R] F j.castSucc)
    (hcomp : ∀ (j : ℕ) (hj : j + 1 < d), (dMap ⟨j, by omega⟩).comp (dMap ⟨j + 1, hj⟩) = 0)
    (j : Fin (d + 1)) :
    boundSub F dMap j ≤ cycleSub F dMap j := by
  rcases j with ⟨j, hj⟩
  cases j with
  | zero => exact le_top
  | succ k =>
    simp only [boundSub, cycleSub]
    split_ifs with hlt
    · rintro x ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun (hcomp k hlt) y
    · exact bot_le

/-- The `j`-th homology `R`-module `H_j(F_•) = Z_j / B_j`. -/
abbrev HomologyMod {d : ℕ} {R : Type*} [CommRing R] (F : Fin (d + 1) → Type*)
    [∀ j, AddCommGroup (F j)] [∀ j, Module R (F j)]
    (dMap : ∀ j : Fin d, F j.succ →ₗ[R] F j.castSucc) (j : Fin (d + 1)) : Type _ :=
  (cycleSub F dMap j) ⧸ (boundSub F dMap j).comap (cycleSub F dMap j).subtype

/-- Exactness helper for `Ext`: if `0 → A → B → C → 0` is short exact and `Ext^i(N, B) = 0` and
`Ext^{i+1}(N, A) = 0`, then `Ext^i(N, C) = 0`. -/
lemma subsingleton_ext_X₃_of_shortExact {R : Type} [CommRing R]
    (N : ModuleCat.{0} R) {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact)
    (i : ℕ)
    (hB : Subsingleton (Ext N S.X₂ i))
    (hA : Subsingleton (Ext N S.X₁ (i + 1))) :
    Subsingleton (Ext N S.X₃ i) := by
  have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr hB
  have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr hA
  exact AddCommGrpCat.subsingleton_of_isZero <|
    ShortComplex.Exact.isZero_of_both_zeros
      ((Ext.covariant_sequence_exact₃' N hS) i (i + 1) rfl)
      (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)

/-- **Lemma 7 (`lem:depth`) of `paper.tex`**:
Let `R = ℂ[y_1, ..., y_d]` (`d ≥ 1`) and let `0 → F_d → F_{d-1} → ⋯ → F_0 → 0` be a chain
complex of finitely generated free `R`-modules whose homology modules vanish at every prime ideal
`p ≠ 𝔪`. Then:
1. `Subsingleton (HomologyMod F dMap j)` for every `j : Fin (d + 1)` with `1 ≤ j.1`, and
2. `Module.Finite ℂ (HomologyMod F dMap 0)`. -/
theorem depth_acyclicity {d : ℕ} (hd : 1 ≤ d)
    (F : Fin (d + 1) → Type)
    [∀ j, AddCommGroup (F j)] [∀ j, Module ℂ (F j)] [∀ j, Module (PolyBase d) (F j)]
    [∀ j, IsScalarTower ℂ (PolyBase d) (F j)]
    [∀ j, Module.Free (PolyBase d) (F j)] [∀ j, Module.Finite (PolyBase d) (F j)]
    (dMap : ∀ j : Fin d, F j.succ →ₗ[PolyBase d] F j.castSucc)
    (hcomp : ∀ (j : ℕ) (hj : j + 1 < d), (dMap ⟨j, by omega⟩).comp (dMap ⟨j + 1, hj⟩) = 0)
    (hpunc : ∀ (j : Fin (d + 1)) (p : Ideal (PolyBase d)) [p.IsPrime], p ≠ maxIdeal d →
      Subsingleton (LocalizedModule p.primeCompl (HomologyMod F dMap j))) :
    (∀ j : Fin (d + 1), 1 ≤ j.1 → Subsingleton (HomologyMod F dMap j)) ∧
      Module.Finite ℂ (HomologyMod F dMap 0) := by
  -- Every submodule and quotient of `F j` is finitely generated since `PolyBase d` is Noetherian.
  have hfin_Z : ∀ j, Module.Finite (PolyBase d) (cycleSub F dMap j) := fun j =>
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (cycleSub F dMap j))
  have hfin_H : ∀ j, Module.Finite (PolyBase d) (HomologyMod F dMap j) := fun j =>
    have := hfin_Z j
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  -- Part 2 (`H_0` is finite-dimensional over `ℂ`) is immediate from Property (b)!
  have hfin_H0 : Module.Finite ℂ (HomologyMod F dMap 0) := by
    have := hfin_H 0
    exact finite_complex_of_punctured_zero (hpunc 0)
  -- Downward induction on `j = d, d - 1, ..., 1`, parameterized by `m = d - j` (`0 ≤ m ≤ d`).
  have hind : ∀ m : ℕ, (hm : m ≤ d) →
      (∀ i < (d - m) + 1,
        Subsingleton (Ext (residueMod d) (ModuleCat.of (PolyBase d) (boundSub F dMap ⟨d - m, by omega⟩)) i)) ∧
      (∀ (k : Fin (d + 1)), d - m < k.1 → Subsingleton (HomologyMod F dMap k)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun i _ => ?_, fun k hk => by omega⟩
      have hsub : Subsingleton (boundSub F dMap ⟨d - 0, by omega⟩) := by
        have hbot : boundSub F dMap ⟨d - 0, by omega⟩ = ⊥ := by
          simp [boundSub]
        rw [hbot]
        infer_instance
      exact subsingleton_ext_of_subsingleton (residueMod d) i
    | succ m ih =>
      intro hm
      obtain ⟨hB_prev, hH_prev⟩ := ih (by omega)
      let jIdx : Fin (d + 1) := ⟨d - m, by omega⟩
      let jm1 : Fin d := ⟨d - (m + 1), by omega⟩
      have hj_eq : jm1.succ = jIdx := Fin.ext (by simp [jm1, jIdx]; omega)
      have hZ_ext0 : Subsingleton (Ext (residueMod d) (ModuleCat.of (PolyBase d) (cycleSub F dMap jIdx)) 0) := by
        have hF_ext0 : Subsingleton (Ext (residueMod d) (ModuleCat.of (PolyBase d) (F jIdx)) 0) :=
          subsingleton_ext_of_free 0 (by omega)
        have hF_hom : Subsingleton ((PolyBase d ⧸ maxIdeal d) →ₗ[PolyBase d] F jIdx) :=
          ((Ext.addEquiv₀ (X := residueMod d) (Y := ModuleCat.of (PolyBase d) (F jIdx))).trans
            ModuleCat.homAddEquiv).symm.subsingleton
        have hZ_hom : Subsingleton ((PolyBase d ⧸ maxIdeal d) →ₗ[PolyBase d] cycleSub F dMap jIdx) := by
          refine subsingleton_of_forall_eq 0 fun f => ?_
          have hcomp0 : (cycleSub F dMap jIdx).subtype.comp f = 0 := Subsingleton.elim _ _
          apply LinearMap.ext; intro x
          exact Subtype.ext (LinearMap.congr_fun hcomp0 x)
        exact (Ext.addEquiv₀.trans ModuleCat.homAddEquiv).subsingleton
      have hB_comap_equiv :
          (boundSub F dMap jIdx).comap (cycleSub F dMap jIdx).subtype ≃ₗ[PolyBase d] boundSub F dMap jIdx :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, boundSub_le_cycleSub F dMap hcomp jIdx y.2⟩, y.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let qMap : cycleSub F dMap jIdx →ₗ[PolyBase d] HomologyMod F dMap jIdx :=
        Submodule.mkQ ((boundSub F dMap jIdx).comap (cycleSub F dMap jIdx).subtype)
      have hSE1 : qMap.shortComplexKer.ShortExact :=
        LinearMap.shortExact_shortComplexKer (Submodule.mkQ_surjective _)
      have hker_qMap_equiv :
          LinearMap.ker qMap ≃ₗ[PolyBase d] boundSub F dMap jIdx :=
        (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ _)).trans hB_comap_equiv
      have hker_ext1 :
          Subsingleton (Ext (residueMod d) qMap.shortComplexKer.X₁ 1) :=
        subsingleton_ext_of_linearEquiv (residueMod d) hker_qMap_equiv.symm 1
          (hB_prev 1 (by omega))
      have hH_ext0 :
          Subsingleton (Ext (residueMod d) (ModuleCat.of (PolyBase d) (HomologyMod F dMap jIdx)) 0) :=
        subsingleton_ext_X₃_of_shortExact (residueMod d) hSE1 0 hZ_ext0 hker_ext1
      have hH_sub : Subsingleton (HomologyMod F dMap jIdx) := by
        have := hfin_H jIdx
        exact subsingleton_of_punctured_zero_of_ext0 (hpunc jIdx) hH_ext0
      have hBZ_eq : boundSub F dMap jIdx = cycleSub F dMap jIdx := by
        apply le_antisymm (boundSub_le_cycleSub F dMap hcomp jIdx)
        intro x hx
        have hq0 : Submodule.Quotient.mk (p := (boundSub F dMap jIdx).comap (cycleSub F dMap jIdx).subtype)
            ⟨x, hx⟩ = 0 := Subsingleton.elim _ _
        exact (Submodule.Quotient.mk_eq_zero ((boundSub F dMap jIdx).comap (cycleSub F dMap jIdx).subtype)).mp hq0
      have hZ_ext : ∀ i < (d - m) + 1,
          Subsingleton (Ext (residueMod d) (ModuleCat.of (PolyBase d) (cycleSub F dMap jIdx)) i) :=
        fun i hi =>
          subsingleton_ext_of_linearEquiv (residueMod d) (LinearEquiv.ofEq _ _ hBZ_eq) i
            (hB_prev i hi)
      refine ⟨fun i hi => ?_, fun k hk => ?_⟩
      · let rMap : F jm1.succ →ₗ[PolyBase d] LinearMap.range (dMap jm1) :=
          LinearMap.rangeRestrict (dMap jm1)
        have hSE2 : rMap.shortComplexKer.ShortExact :=
          LinearMap.shortExact_shortComplexKer (LinearMap.surjective_rangeRestrict _)
        have hker_rMap_eq : LinearMap.ker rMap = cycleSub F dMap jm1.succ := by
          rw [LinearMap.ker_rangeRestrict]
          rfl
        have hZ_ext_jm1 :
            Subsingleton (Ext (residueMod d) rMap.shortComplexKer.X₁ (i + 1)) := by
          have hZ_jm1 : Subsingleton (Ext (residueMod d)
              (ModuleCat.of (PolyBase d) (cycleSub F dMap jm1.succ)) (i + 1)) := by
            have htr : ∀ a b : Fin (d + 1), a = b →
                Subsingleton (Ext (residueMod d) (ModuleCat.of (PolyBase d) (cycleSub F dMap b)) (i + 1)) →
                Subsingleton (Ext (residueMod d) (ModuleCat.of (PolyBase d) (cycleSub F dMap a)) (i + 1)) := by
              rintro a _ rfl h; exact h
            exact htr jm1.succ jIdx hj_eq (hZ_ext (i + 1) (by omega))
          exact subsingleton_ext_of_linearEquiv (residueMod d)
            (LinearEquiv.ofEq _ _ hker_rMap_eq).symm (i + 1) hZ_jm1
        have hF_ext_jm1 :
            Subsingleton (Ext (residueMod d) rMap.shortComplexKer.X₂ i) :=
          subsingleton_ext_of_free i (by omega)
        have hran_ext :
            Subsingleton (Ext (residueMod d) (ModuleCat.of (PolyBase d) (LinearMap.range (dMap jm1))) i) :=
          subsingleton_ext_X₃_of_shortExact (residueMod d) hSE2 i hF_ext_jm1 hZ_ext_jm1
        have hB_eq : LinearMap.range (dMap jm1) = boundSub F dMap ⟨d - (m + 1), by omega⟩ := by
          have hlt : d - (m + 1) < d := by omega
          simp [boundSub, hlt, jm1]
        exact subsingleton_ext_of_linearEquiv (residueMod d)
          (LinearEquiv.ofEq _ _ hB_eq) i hran_ext
      · by_cases hkeq : k.1 = d - m
        · have hk' : k = jIdx := Fin.ext hkeq
          rw [hk']
          exact hH_sub
        · exact hH_prev k (by omega)
  refine ⟨fun j hj => ?_, hfin_H0⟩
  exact (hind d (le_refl d)).2 j (by omega)

end Dolega
