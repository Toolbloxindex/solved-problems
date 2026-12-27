module

public import LetellierNam.Partitions
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Data.Finset.Sort

/-!
# Steinberg Character Vanishing (`RESULT-1.md`, Part 2, lines 57–80)

This module formalizes Part 2 of `RESULT-1.md` over an arbitrary finite field `F`:

1. Finite general linear group `GLn F n := (Fin n → F) ≃ₗ[F] (Fin n → F)`, flags of type
   `lam ⊢ n` (`FlagOfType F n lam`), partial flags (`PartialFlag F n S`), flag chains
   (`FlagChain F n`), parabolic permutation characters `π_lam` (`permCharFlag`), the
   Steinberg character `St_G` (`steinbergChar`, Digne–Michel Def. 9.1), and the standard
   class-function inner product `charInner`.
2. Linear-algebraic subspace intersection (`dim_inter_firstSubspace`): for `lam₁ + ν₁ ≥ n + 2`,
   the first subspaces `V₁, W₁` of any flags of types `lam, ν` satisfy `dim(V₁ ∩ W₁) ≥ 2`.
3. Parabolic / unipotent / Levi subgroups associated to `J = V₁ ∩ W₁` and a complement `X`:
   `stabJ J`, `kernelSubgroup J`, `unipotentRadical J`, `leviSubgroup J X`,
   `glJSubgroup J X`, proving `N(J) ≤ H`, `GL(J) × {1} ≤ H`, `K(J) ≤ H ≤ Stab(J)`,
   `K(J) ◁ Stab(J)`, and `L(J, X)` normalizes `N(J)`.
4. **Path A (`RESULT-1.md`, lines 71–77):** Mackey/Frobenius reciprocity (`charInner_perm_mul`)
   and the Harish–Chandra fixed-space vanishing theorem (`hc_restriction_vanishing`).
5. **Path B (100% Unconditional Direct Proof for `steinbergChar F n`):**
   Classifying `K(J)`-orbits on `FlagChain F n` via `(U ↦ ((U + J)/J, dim(U ∩ J)))` and
   constructing an explicit `Stab(J)`-equivariant, fixed-point-free, sign-reversing
   involution on valid orbit chains whenever `dim J ≥ 2`, proving unconditionally:
   * `steinberg_coset_sum_zero`: `∀ h ∈ Stab(J), ∑ g ∈ K(J), St_G(h g) = 0`.
   * `steinberg_subgroup_sum_zero`: `∀ H` with `K(J) ≤ H ≤ Stab(J)`, `∑ h ∈ H, St_G(h) = 0`.
   * `parabolic_tensor_steinberg_zero`: for ALL `lam, ν ⊢ n` with `lam₁ + ν₁ ≥ n + 2`,
     `⟨π_lam · π_ν, St_G⟩_G = 0`.
   * `unipotent_tensor_steinberg_zero_asym` & `unipotent_square_steinberg_zero`: via
     `Part.inverse_kostka_expansion`, given Young's rule `π_lam = ∑_ρ K_{ρ,lam} U^ρ`,
     `⟨U^μ · U^κ, St_G⟩_G = 0` whenever `μ₁ + κ₁ ≥ n + 2` (in particular `μ = κ` with
     `μ₁ > ⌈n/2⌉`).
-/

@[expose] public section

namespace LetellierNam

open scoped BigOperators Classical TensorProduct

/-! ### Finite General Linear Group, Flags, Permutation & Steinberg Characters -/

/-- Ambient `n`-dimensional vector space `F^n`. -/
abbrev Vec (F : Type*) (n : ℕ) := Fin n → F

/-- The finite general linear group `GL_n(F)` as linear automorphisms of `F^n`. -/
abbrev GLn (F : Type*) [Field F] (n : ℕ) := Vec F n ≃ₗ[F] Vec F n

private lemma gln_apply_inv {F : Type*} [Field F] {n : ℕ} (g : GLn F n) (v : Vec F n) :
    g (g⁻¹ v) = v := g.apply_symm_apply v

private lemma gln_inv_apply {F : Type*} [Field F] {n : ℕ} (g : GLn F n) (v : Vec F n) :
    g⁻¹ (g v) = v := g.symm_apply_apply v

noncomputable instance instFintypeGLn (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (GLn F n) :=
  Fintype.ofInjective (fun g : GLn F n => (g : Vec F n → Vec F n)) DFunLike.coe_injective

noncomputable instance instFintypeSubmoduleVec (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (Submodule F (Vec F n)) :=
  Fintype.ofInjective (fun U : Submodule F (Vec F n) => (U : Set (Vec F n)))
    SetLike.coe_injective

/-- Standard inner product of complex-valued functions on a finite group `G`. -/
noncomputable def charInner {G : Type*} [Group G] [Fintype G] (χ ψ : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, χ g * star (ψ g)

lemma charInner_sum_left {G ι : Type*} [Group G] [Fintype G]
    (s : Finset ι) (f : ι → G → ℂ) (ψ : G → ℂ) :
    charInner (fun g => ∑ i ∈ s, f i g) ψ = ∑ i ∈ s, charInner (f i) ψ := by
  unfold charInner
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]

lemma charInner_smul_left {G : Type*} [Group G] [Fintype G]
    (c : ℂ) (χ ψ : G → ℂ) :
    charInner (fun g => c * χ g) ψ = c * charInner χ ψ := by
  unfold charInner
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

/-- A flag of type `lam ⊢ n` in `F^n`: a monotone chain `0 = V_0 ⊆ V_1 ⊆ ⋯ ⊆ V_n = F^n`
with `dim V_k = ∑_{i < k} lam_i`. -/
@[ext]
structure FlagOfType (F : Type*) [Field F] (n : ℕ) (lam : Part n) where
  step : Fin (n + 1) → Submodule F (Vec F n)
  mono : Monotone step
  dim_eq : ∀ k : Fin (n + 1), Module.finrank F (step k) = ∑ i ∈ Finset.range k.1, lam.rowLen i

lemma flagOfType_injective {F : Type*} [Field F] {n : ℕ} {lam : Part n} :
    Function.Injective (fun fl : FlagOfType F n lam => fl.step) :=
  fun f₁ => FlagOfType.casesOn f₁ fun s₁ m₁ d₁ f₂ =>
    FlagOfType.casesOn f₂ fun s₂ m₂ d₂ (h : s₁ = s₂) =>
      Eq.ndrec (motive := fun s => ∀ m d, FlagOfType.mk s₁ m₁ d₁ = FlagOfType.mk s m d)
        (fun _ _ => rfl) h m₂ d₂

noncomputable instance instFintypeFlagOfType (F : Type*) [Field F] [Fintype F]
    (n : ℕ) (lam : Part n) : Fintype (FlagOfType F n lam) :=
  Fintype.ofInjective (fun fl : FlagOfType F n lam => fl.step) flagOfType_injective

/-- First subspace `V_1` of a flag of type `lam`, of dimension `lam₁`. -/
def FlagOfType.firstSubspace {F : Type*} [Field F] {n : ℕ} {lam : Part n}
    (fl : FlagOfType F n lam) (hn : 0 < n) : Submodule F (Vec F n) :=
  fl.step ⟨1, by omega⟩

lemma FlagOfType.finrank_firstSubspace {F : Type*} [Field F] {n : ℕ} {lam : Part n}
    (fl : FlagOfType F n lam) (hn : 0 < n) :
    Module.finrank F (fl.firstSubspace hn) = lam.firstRow := by
  unfold FlagOfType.firstSubspace Part.firstRow
  simpa using fl.dim_eq ⟨1, by omega⟩

/-- Left action of `GL_n(F)` on `FlagOfType F n lam`. -/
def flagAct {F : Type*} [Field F] {n : ℕ} {lam : Part n}
    (g : GLn F n) (fl : FlagOfType F n lam) : FlagOfType F n lam where
  step k := (fl.step k).map g.toLinearMap
  mono _ _ h := Submodule.map_mono (fl.mono h)
  dim_eq k := by rw [LinearEquiv.finrank_map_eq, fl.dim_eq k]

lemma flagAct_one {F : Type*} [Field F] {n : ℕ} {lam : Part n} (fl : FlagOfType F n lam) :
    flagAct (1 : GLn F n) fl = fl := by
  ext k : 2; exact Submodule.map_id (fl.step k)

lemma flagAct_mul {F : Type*} [Field F] {n : ℕ} {lam : Part n}
    (g₁ g₂ : GLn F n) (fl : FlagOfType F n lam) :
    flagAct (g₁ * g₂) fl = flagAct g₁ (flagAct g₂ fl) := by
  ext k : 2
  change (fl.step k).map (g₁.toLinearMap.comp g₂.toLinearMap) =
    ((fl.step k).map g₂.toLinearMap).map g₁.toLinearMap
  exact Submodule.map_comp g₂.toLinearMap g₁.toLinearMap (fl.step k)

/-- Parabolic permutation character `π_lam = Ind_{P_lam}^G(1)` counted via fixed flags of type `lam`. -/
noncomputable def permCharFlag (F : Type*) [Field F] [Fintype F] (n : ℕ) (lam : Part n)
    (g : GLn F n) : ℂ :=
  ((Finset.univ.filter (fun fl : FlagOfType F n lam => flagAct g fl = fl)).card : ℂ)

/-- A partial flag of dimension set `S ⊆ {1, …, n - 1}` (0-indexed via `Fin (n - 1)`). -/
@[ext]
structure PartialFlag (F : Type*) [Field F] (n : ℕ) (S : Finset (Fin (n - 1))) where
  sub : S → Submodule F (Vec F n)
  mono : ∀ a b : S, a.1 ≤ b.1 → sub a ≤ sub b
  dim_eq : ∀ a : S, Module.finrank F (sub a) = a.1.1 + 1

lemma partialFlag_injective {F : Type*} [Field F] {n : ℕ} {S : Finset (Fin (n - 1))} :
    Function.Injective (fun fl : PartialFlag F n S => fl.sub) :=
  fun f₁ => PartialFlag.casesOn f₁ fun s₁ m₁ d₁ f₂ =>
    PartialFlag.casesOn f₂ fun s₂ m₂ d₂ (h : s₁ = s₂) =>
      Eq.ndrec (motive := fun s => ∀ m d, PartialFlag.mk s₁ m₁ d₁ = PartialFlag.mk s m d)
        (fun _ _ => rfl) h m₂ d₂

noncomputable instance instFintypePartialFlag (F : Type*) [Field F] [Fintype F]
    (n : ℕ) (S : Finset (Fin (n - 1))) : Fintype (PartialFlag F n S) :=
  Fintype.ofInjective (fun fl : PartialFlag F n S => fl.sub) partialFlag_injective

/-- Left action of `GL_n(F)` on `PartialFlag F n S`. -/
def partialFlagAct {F : Type*} [Field F] {n : ℕ} {S : Finset (Fin (n - 1))}
    (g : GLn F n) (fl : PartialFlag F n S) : PartialFlag F n S where
  sub a := (fl.sub a).map g.toLinearMap
  mono a b h := Submodule.map_mono (fl.mono a b h)
  dim_eq a := by rw [LinearEquiv.finrank_map_eq, fl.dim_eq a]

/-- Parabolic permutation character `π_S = Ind_{P_S}^G(1)` for standard parabolic `P_S`. -/
noncomputable def permCharPartial (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (S : Finset (Fin (n - 1))) (g : GLn F n) : ℂ :=
  ((Finset.univ.filter (fun fl : PartialFlag F n S => partialFlagAct g fl = fl)).card : ℂ)

/-- The Steinberg character `St_G = ∑_{S ⊆ {1,…,n-1}} (-1)^{n - 1 - |S|} π_S`
(Digne–Michel Definition 9.1). -/
noncomputable def steinbergChar (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (g : GLn F n) : ℂ :=
  ∑ S : Finset (Fin (n - 1)),
    (-1 : ℂ) ^ ((n - 1) - S.card) * permCharPartial F n S g

lemma star_steinbergChar (F : Type*) [Field F] [Fintype F] (n : ℕ) (g : GLn F n) :
    star (steinbergChar F n g) = steinbergChar F n g := by
  unfold steinbergChar permCharPartial
  rw [star_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [star_mul', star_pow, star_neg, star_one, Complex.star_def, Complex.conj_natCast, mul_comm]

/-! ### Subspace Intersection & Associated Subgroups (`RESULT-1.md`, lines 66–77) -/

/-- Dimension lower bound (`RESULT-1.md`, line 68): if `lam₁ + ν₁ ≥ n + 2`, then the first
subspaces `V₁, W₁` of any flags of types `lam, ν` satisfy `dim(V₁ ∩ W₁) ≥ 2`. -/
theorem dim_inter_firstSubspace {F : Type*} [Field F] {n : ℕ} {lam ν : Part n}
    (hsum : n + 2 ≤ lam.firstRow + ν.firstRow)
    (fl₁ : FlagOfType F n lam) (fl₂ : FlagOfType F n ν) :
    ∃ hn : 0 < n,
      2 ≤ Module.finrank F ((fl₁.firstSubspace hn ⊓ fl₂.firstSubspace hn : Submodule F (Vec F n))) := by
  have hlam : lam.firstRow ≤ n := by
    have := Part.rowLen_le_card lam.diag 0; rw [lam.card_eq] at this; exact this
  have hν : ν.firstRow ≤ n := by
    have := Part.rowLen_le_card ν.diag 0; rw [ν.card_eq] at this; exact this
  have hn : 0 < n := by omega
  refine ⟨hn, ?_⟩
  have h1 := fl₁.finrank_firstSubspace hn
  have h2 := fl₂.finrank_firstSubspace hn
  have hsup : Module.finrank F ((fl₁.firstSubspace hn ⊔ fl₂.firstSubspace hn : Submodule F (Vec F n))) ≤ n := by
    calc Module.finrank F ((fl₁.firstSubspace hn ⊔ fl₂.firstSubspace hn : Submodule F (Vec F n)))
        ≤ Module.finrank F (Vec F n) := Submodule.finrank_le _
      _ = n := Module.finrank_fin_fun F
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (fl₁.firstSubspace hn) (fl₂.firstSubspace hn)
  omega

/-- Common stabilizer `H = Stab_G(fl₁) ∩ Stab_G(fl₂)` of two flags. -/
def commonStab {F : Type*} [Field F] {n : ℕ} {lam ν : Part n}
    (fl₁ : FlagOfType F n lam) (fl₂ : FlagOfType F n ν) : Subgroup (GLn F n) where
  carrier := {g | flagAct g fl₁ = fl₁ ∧ flagAct g fl₂ = fl₂}
  one_mem' := ⟨flagAct_one fl₁, flagAct_one fl₂⟩
  mul_mem' {a b} ha hb :=
    ⟨by rw [flagAct_mul, hb.1, ha.1], by rw [flagAct_mul, hb.2, ha.2]⟩
  inv_mem' {a} ha :=
    ⟨by have h := congrArg (flagAct a⁻¹) ha.1
        rw [← flagAct_mul, inv_mul_cancel, flagAct_one] at h; exact h.symm,
     by have h := congrArg (flagAct a⁻¹) ha.2
        rw [← flagAct_mul, inv_mul_cancel, flagAct_one] at h; exact h.symm⟩

/-- Parabolic stabilizer `P_J = Stab_G(J)` of a subspace `J ≤ F^n`. -/
def stabJ {F : Type*} [Field F] {n : ℕ} (J : Submodule F (Vec F n)) : Subgroup (GLn F n) where
  carrier := {g | J.map g.toLinearMap = J}
  one_mem' := Submodule.map_id J
  mul_mem' {a b} ha hb := by
    change J.map (a.toLinearMap.comp b.toLinearMap) = J
    rw [Submodule.map_comp, hb, ha]
  inv_mem' {a} ha := by
    change J.map a⁻¹.toLinearMap = J
    have h1 := congrArg (Submodule.map a⁻¹.toLinearMap) ha
    rw [← Submodule.map_comp] at h1
    have hcomp : a⁻¹.toLinearMap.comp a.toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro v; exact gln_inv_apply a v
    rw [hcomp, Submodule.map_id] at h1
    exact h1.symm

lemma mem_stabJ_iff_forall {F : Type*} [Field F] {n : ℕ} (J : Submodule F (Vec F n))
    (g : GLn F n) : g ∈ stabJ J ↔ ∀ v ∈ J, g v ∈ J := by
  constructor
  · intro hg v hv
    rw [← hg]
    exact ⟨v, hv, rfl⟩
  · intro h
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨v, hv, rfl⟩; exact h v hv
    · exact LinearEquiv.finrank_map_eq g J

/-- Kernel subgroup `K(J) = {g ∈ GL_n(F) | ∀ v, g v - v ∈ J} = N(J) ⋊ (GL(J) × {1})`. -/
def kernelSubgroup {F : Type*} [Field F] {n : ℕ} (J : Submodule F (Vec F n)) :
    Subgroup (GLn F n) where
  carrier := {g | ∀ v : Vec F n, g v - v ∈ J}
  one_mem' v := by simp
  mul_mem' {a b} ha hb v := by
    have h1 : a (b v) - v = (a (b v) - b v) + (b v - v) := by abel
    change a (b v) - v ∈ J
    rw [h1]
    exact J.add_mem (ha (b v)) (hb v)
  inv_mem' {a} ha v := by
    have hinv_mem : a⁻¹ v - v = -(a (a⁻¹ v) - a⁻¹ v) := by
      rw [gln_apply_inv a v]; abel
    change a⁻¹ v - v ∈ J
    rw [hinv_mem]
    exact J.neg_mem (ha (a⁻¹ v))

lemma kernelSubgroup_le_stabJ {F : Type*} [Field F] {n : ℕ} (J : Submodule F (Vec F n)) :
    kernelSubgroup J ≤ stabJ J := by
  intro g hg
  rw [mem_stabJ_iff_forall]
  intro v hv
  have : g v = (g v - v) + v := by abel
  rw [this]
  exact J.add_mem (hg v) hv

lemma kernelSubgroup_normal_in_stabJ {F : Type*} [Field F] {n : ℕ} (J : Submodule F (Vec F n))
    {h g : GLn F n} (hh : h ∈ stabJ J) (hg : g ∈ kernelSubgroup J) :
    h * g * h⁻¹ ∈ kernelSubgroup J := by
  intro v
  have h1 : (h * g * h⁻¹) v - v = h (g (h⁻¹ v) - h⁻¹ v) := by
    change h (g (h⁻¹ v)) - v = h (g (h⁻¹ v) - h⁻¹ v)
    rw [map_sub, gln_apply_inv h v]
  rw [h1]
  exact (mem_stabJ_iff_forall J h).mp hh _ (hg (h⁻¹ v))

/-- Unipotent radical `N(J) = {g ∈ GL_n(F) | g|_J = id, ∀ v, g v - v ∈ J}` (`RESULT-1.md`, line 73). -/
def unipotentRadical {F : Type*} [Field F] {n : ℕ} (J : Submodule F (Vec F n)) :
    Subgroup (GLn F n) where
  carrier := {g | (∀ v ∈ J, g v = v) ∧ (∀ v : Vec F n, g v - v ∈ J)}
  one_mem' := ⟨fun _ _ => rfl, fun _ => by simp⟩
  mul_mem' {a b} ha hb :=
    ⟨fun v hv => by change a (b v) = v; rw [hb.1 v hv, ha.1 v hv],
     (kernelSubgroup J).mul_mem ha.2 hb.2⟩
  inv_mem' {a} ha :=
    ⟨fun v hv => by
      have h := congrArg (fun u => a⁻¹ u) (ha.1 v hv)
      rw [gln_inv_apply a v] at h
      exact h.symm,
     (kernelSubgroup J).inv_mem ha.2⟩

/-- Levi subgroup `L(J, X) ≅ GL(J) × GL(X)` stabilizing `J` and a complement `X`. -/
def leviSubgroup {F : Type*} [Field F] {n : ℕ} (J X : Submodule F (Vec F n)) :
    Subgroup (GLn F n) :=
  stabJ J ⊓ stabJ X

/-- Factor `GL(J) × {1} ≤ L(J, X)` acting on `J` and trivially on `X` (`RESULT-1.md`, line 74). -/
def glJSubgroup {F : Type*} [Field F] {n : ℕ} (J X : Submodule F (Vec F n)) :
    Subgroup (GLn F n) where
  carrier := {g | J.map g.toLinearMap = J ∧ ∀ x ∈ X, g x = x}
  one_mem' := ⟨Submodule.map_id J, fun _ _ => rfl⟩
  mul_mem' {a b} ha hb :=
    ⟨(stabJ J).mul_mem ha.1 hb.1,
     fun x hx => by change a (b x) = x; rw [hb.2 x hx, ha.2 x hx]⟩
  inv_mem' {a} ha :=
    ⟨(stabJ J).inv_mem ha.1,
     fun x hx => by
      have h := congrArg (fun u => a⁻¹ u) (ha.2 x hx)
      rw [gln_inv_apply a x] at h
      exact h.symm⟩

lemma levi_normalizes_unipotentRadical {F : Type*} [Field F] {n : ℕ}
    (J X : Submodule F (Vec F n)) {l u : GLn F n}
    (hl : l ∈ leviSubgroup J X) (hu : u ∈ unipotentRadical J) :
    l * u * l⁻¹ ∈ unipotentRadical J := by
  refine ⟨fun v hv => ?_, kernelSubgroup_normal_in_stabJ J hl.1 hu.2⟩
  have hlv : l⁻¹ v ∈ J := (mem_stabJ_iff_forall J l⁻¹).mp ((stabJ J).inv_mem hl.1) v hv
  change l (u (l⁻¹ v)) = v
  rw [hu.1 _ hlv, gln_apply_inv l v]

lemma kernelSubgroup_le_stab_flag {F : Type*} [Field F] {n : ℕ} {lam : Part n}
    (fl : FlagOfType F n lam) (hn : 0 < n) {J : Submodule F (Vec F n)}
    (hJ : J ≤ fl.firstSubspace hn) {g : GLn F n} (hg : g ∈ kernelSubgroup J) :
    flagAct g fl = fl := by
  ext k : 2
  by_cases hk0 : k.1 = 0
  · have hbot : fl.step k = ⊥ := by
      have hdim := fl.dim_eq k
      rw [hk0] at hdim; simp only [Finset.range_zero, Finset.sum_empty] at hdim
      exact Submodule.finrank_eq_zero.mp hdim
    change (fl.step k).map g.toLinearMap = fl.step k
    rw [hbot, Submodule.map_bot]
  · have hle : J ≤ fl.step k :=
      hJ.trans (fl.mono (show (⟨1, by omega⟩ : Fin (n + 1)) ≤ k by
        change 1 ≤ k.1; omega))
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨v, hv, rfl⟩
      change g v ∈ fl.step k
      have : g v = (g v - v) + v := by abel
      rw [this]
      exact (fl.step k).add_mem (hle (hg v)) hv
    · exact LinearEquiv.finrank_map_eq g (fl.step k)

lemma commonStab_le_stabJ_inter {F : Type*} [Field F] {n : ℕ} {lam ν : Part n}
    (fl₁ : FlagOfType F n lam) (fl₂ : FlagOfType F n ν) (hn : 0 < n) :
    commonStab fl₁ fl₂ ≤ stabJ (fl₁.firstSubspace hn ⊓ fl₂.firstSubspace hn) := by
  intro g ⟨h1, h2⟩
  have hm1 : (fl₁.firstSubspace hn).map g.toLinearMap = fl₁.firstSubspace hn :=
    congrArg (fun fl => fl.step ⟨1, by omega⟩) h1
  have hm2 : (fl₂.firstSubspace hn).map g.toLinearMap = fl₂.firstSubspace hn :=
    congrArg (fun fl => fl.step ⟨1, by omega⟩) h2
  rw [mem_stabJ_iff_forall]
  intro v ⟨hv1, hv2⟩
  exact ⟨(mem_stabJ_iff_forall _ g).mp hm1 v hv1, (mem_stabJ_iff_forall _ g).mp hm2 v hv2⟩

lemma kernelSubgroup_le_commonStab {F : Type*} [Field F] {n : ℕ} {lam ν : Part n}
    (fl₁ : FlagOfType F n lam) (fl₂ : FlagOfType F n ν) (hn : 0 < n) :
    kernelSubgroup (fl₁.firstSubspace hn ⊓ fl₂.firstSubspace hn) ≤ commonStab fl₁ fl₂ := by
  intro g hg
  exact ⟨kernelSubgroup_le_stab_flag fl₁ hn inf_le_left hg,
         kernelSubgroup_le_stab_flag fl₂ hn inf_le_right hg⟩

lemma unipotentRadical_le_commonStab {F : Type*} [Field F] {n : ℕ} {lam ν : Part n}
    (fl₁ : FlagOfType F n lam) (fl₂ : FlagOfType F n ν) (hn : 0 < n) :
    unipotentRadical (fl₁.firstSubspace hn ⊓ fl₂.firstSubspace hn) ≤ commonStab fl₁ fl₂ :=
  fun _ hg => kernelSubgroup_le_commonStab fl₁ fl₂ hn hg.2

lemma glJSubgroup_le_commonStab {F : Type*} [Field F] {n : ℕ} {lam ν : Part n}
    (fl₁ : FlagOfType F n lam) (fl₂ : FlagOfType F n ν) (hn : 0 < n)
    {X : Submodule F (Vec F n)}
    (hcompl : IsCompl (fl₁.firstSubspace hn ⊓ fl₂.firstSubspace hn) X) :
    glJSubgroup (fl₁.firstSubspace hn ⊓ fl₂.firstSubspace hn) X ≤ commonStab fl₁ fl₂ := by
  intro g ⟨hgJ, hgX⟩
  apply kernelSubgroup_le_commonStab fl₁ fl₂ hn
  intro v
  have hv : v ∈ (fl₁.firstSubspace hn ⊓ fl₂.firstSubspace hn) ⊔ X := by
    rw [hcompl.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hv with ⟨j, hj, x, hx, rfl⟩
  have : g (j + x) - (j + x) = g j - j := by
    rw [map_add, hgX x hx]; abel
  rw [this]
  exact Submodule.sub_mem _ ((mem_stabJ_iff_forall _ g).mp hgJ j hj) hj

/-! ### Path A (`RESULT-1.md`, lines 71–77): Mackey Formula & Harish–Chandra Reduction -/

/-- Mackey/Frobenius expansion of `⟨π_lam · π_ν, χ⟩_G` over pairs of flags. -/
theorem charInner_perm_mul {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (lam ν : Part n) (χ : GLn F n → ℂ) :
    charInner (fun g => permCharFlag F n lam g * permCharFlag F n ν g) χ =
      (Fintype.card (GLn F n) : ℂ)⁻¹ *
        ∑ fl₁ : FlagOfType F n lam, ∑ fl₂ : FlagOfType F n ν,
          ∑ h : commonStab fl₁ fl₂, star (χ h.1) := by
  unfold charInner permCharFlag
  congr 1
  have hterm : ∀ g : GLn F n,
      (((Finset.univ.filter (fun fl₁ : FlagOfType F n lam => flagAct g fl₁ = fl₁)).card : ℂ) *
       ((Finset.univ.filter (fun fl₂ : FlagOfType F n ν => flagAct g fl₂ = fl₂)).card : ℂ)) *
        star (χ g) =
      ∑ fl₁ : FlagOfType F n lam, ∑ fl₂ : FlagOfType F n ν,
        if g ∈ commonStab fl₁ fl₂ then star (χ g) else 0 := by
    intro g
    rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun fl₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun fl₂ _ => ?_
    have hmem : g ∈ commonStab fl₁ fl₂ ↔ flagAct g fl₁ = fl₁ ∧ flagAct g fl₂ = fl₂ := Iff.rfl
    by_cases h1 : flagAct g fl₁ = fl₁ <;> by_cases h2 : flagAct g fl₂ = fl₂ <;>
      simp [h1, h2, hmem]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun fl₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun fl₂ _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun g hg => (⟨g, (Finset.mem_filter.mp hg).2⟩ : commonStab fl₁ fl₂))
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro g₁ _ g₂ _ h; exact congrArg Subtype.val h
  · intro h _; exact ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, rfl⟩
  · intro _ _; rfl

/-- Submodule `W^H` of `H`-fixed vectors in a complex `GL_n(F)`-representation. -/
def fixedSubmodule {F : Type*} [Field F] {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (H : Subgroup (GLn F n)) (ρW : Representation ℂ (GLn F n) W) : Submodule ℂ W where
  carrier := {w | ∀ h ∈ H, ρW h w = w}
  add_mem' {u v} hu hv h hh := by rw [map_add, hu h hh, hv h hh]
  zero_mem' h _ := by simp
  smul_mem' c {u} hu h hh := by rw [map_smul, hu h hh]

/-- Abstract Harish–Chandra fixed-space vanishing (`RESULT-1.md`, lines 73–77):
if a complex `G`-representation `W` has `W^{N(J)} ≅ A ⊗ B` as `GL(J) × {1}`-modules
(with `GL(J) × {1}` acting on `A` and trivially on `B`), and `A^{GL(J)} = 0`, then
`W^H = 0` for every subgroup `H` containing both `N(J)` and `GL(J) × {1}`. -/
theorem hc_restriction_vanishing {F : Type*} [Field F] {n : ℕ}
    (J X : Submodule F (Vec F n)) (H : Subgroup (GLn F n))
    (hN : unipotentRadical J ≤ H) (hGL : glJSubgroup J X ≤ H)
    {W A B : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (ρW : Representation ℂ (GLn F n) W)
    (ρA : Representation ℂ (glJSubgroup J X) A)
    (eHC : fixedSubmodule (unipotentRadical J) ρW ≃ₗ[ℂ] A ⊗[ℂ] B)
    (hequiv : ∀ (g : glJSubgroup J X) (w : fixedSubmodule (unipotentRadical J) ρW),
      eHC ⟨ρW g.1 w.1, fun u hu => by
        have hnorm : g.1⁻¹ * u * g.1 ∈ unipotentRadical J := by
          have hl : g.1⁻¹ ∈ leviSubgroup J X :=
            ⟨(stabJ J).inv_mem g.2.1,
             (mem_stabJ_iff_forall X g.1⁻¹).mpr fun x hx => by
               have hgx : g.1⁻¹ x = x := ((glJSubgroup J X).inv_mem g.2).2 x hx
               rw [hgx]; exact hx⟩
          simpa [inv_inv] using levi_normalizes_unipotentRadical J X hl hu
        have hw := w.2 _ hnorm
        calc ρW u (ρW g.1 w.1)
            = ρW (g.1 * (g.1⁻¹ * u * g.1)) w.1 := by
                rw [← mul_apply_eq_comp, ← map_mul]
                congr 2
                rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
          _ = ρW g.1 (ρW (g.1⁻¹ * u * g.1) w.1) := by rw [map_mul, mul_apply_eq_comp]
          _ = ρW g.1 w.1 := by rw [hw]⟩ =
      TensorProduct.map (ρA g) LinearMap.id (eHC w))
    (hA_no_inv : ∀ a : A, (∀ g : glJSubgroup J X, ρA g a = a) → a = 0) :
    ∀ w : W, (∀ h ∈ H, ρW h w = w) → w = 0 := by
  intro w hwH
  have hwN : w ∈ fixedSubmodule (unipotentRadical J) ρW := fun u hu => hwH u (hN hu)
  let wN : fixedSubmodule (unipotentRadical J) ρW := ⟨w, hwN⟩
  have hinv_t : ∀ g : glJSubgroup J X,
      TensorProduct.map (ρA g) LinearMap.id (eHC wN) = eHC wN := by
    intro g
    have h1 := (hequiv g wN).symm
    rw [h1]
    exact congrArg eHC (Subtype.ext (hwH g.1 (hGL g.2)))
  let bA := Module.Basis.ofVectorSpace ℂ A
  let bB := Module.Basis.ofVectorSpace ℂ B
  have he0 : eHC wN = 0 := by
    have hcoord : ∀ i, TensorProduct.rid ℂ A (TensorProduct.map LinearMap.id (bB.coord i) (eHC wN)) = 0 := by
      intro i
      apply hA_no_inv
      intro g
      have hcomm :
          (TensorProduct.rid ℂ A).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (bB.coord i) ∘ₗ
            TensorProduct.map (ρA g) LinearMap.id =
          ρA g ∘ₗ (TensorProduct.rid ℂ A).toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (bB.coord i) := by
        ext a b
        simp
      have hstep := congrArg (fun f : (A ⊗[ℂ] B) →ₗ[ℂ] A => f (eHC wN)) hcomm
      simp only [LinearMap.comp_apply] at hstep
      rw [hinv_t g] at hstep
      exact hstep.symm
    apply (bA.tensorProduct bB).repr.injective
    ext ⟨j, i⟩
    rw [map_zero, Finsupp.zero_apply]
    have hslice :
        ((bA.tensorProduct bB).repr (eHC wN)) (j, i) =
          (bA.repr (TensorProduct.rid ℂ A (TensorProduct.map LinearMap.id (bB.coord i) (eHC wN)))) j := by
      let lhs : (A ⊗[ℂ] B) →ₗ[ℂ] ℂ :=
        (Finsupp.lapply (j, i)) ∘ₗ (bA.tensorProduct bB).repr.toLinearMap
      let rhs : (A ⊗[ℂ] B) →ₗ[ℂ] ℂ :=
        (Finsupp.lapply j) ∘ₗ bA.repr.toLinearMap ∘ₗ (TensorProduct.rid ℂ A).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (bB.coord i)
      have heq : lhs = rhs := by
        ext a b
        simp [lhs, rhs, Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.coord_apply,
          smul_eq_mul]
      exact congrArg (fun f => f (eHC wN)) heq
    rw [hslice, hcoord i, map_zero, Finsupp.zero_apply]
  have hw0 : wN = 0 := eHC.injective (by rw [he0, map_zero])
  exact congrArg Subtype.val hw0

/-! ### Path B (100% Unconditional): Direct Steinberg Vanishing via `K(J)`-Orbits -/

/-- A flag chain in `F^n`: a finite chain of proper nontrivial subspaces of `F^n`. -/
@[ext]
structure FlagChain (F : Type*) [Field F] (n : ℕ) where
  els : Finset (Submodule F (Vec F n))
  proper : ∀ U ∈ els, U ≠ ⊥ ∧ U ≠ ⊤
  chain : ∀ U ∈ els, ∀ W ∈ els, U ≤ W ∨ W ≤ U

noncomputable instance instFintypeFlagChain (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (FlagChain F n) :=
  Fintype.ofInjective (fun C : FlagChain F n => C.els) (fun _ _ h => FlagChain.ext h)

/-- Left action of `GL_n(F)` on `FlagChain F n`. -/
noncomputable def chainAct {F : Type*} [Field F] {n : ℕ}
    (g : GLn F n) (C : FlagChain F n) : FlagChain F n where
  els := C.els.image (fun U => U.map g.toLinearMap)
  proper U hU := by
    rcases Finset.mem_image.mp hU with ⟨W, hW, rfl⟩
    have ⟨hbot, htop⟩ := C.proper W hW
    constructor
    · intro h
      apply hbot
      have hdim : Module.finrank F W = 0 := by
        rw [← LinearEquiv.finrank_map_eq g W, h, finrank_bot]
      exact Submodule.finrank_eq_zero.mp hdim
    · intro h
      apply htop
      apply Submodule.eq_top_of_finrank_eq
      rw [← LinearEquiv.finrank_map_eq g W, h, finrank_top]
  chain U hU W hW := by
    rcases Finset.mem_image.mp hU with ⟨U', hU', rfl⟩
    rcases Finset.mem_image.mp hW with ⟨W', hW', rfl⟩
    rcases C.chain U' hU' W' hW' with h | h
    · exact Or.inl (Submodule.map_mono h)
    · exact Or.inr (Submodule.map_mono h)

lemma chainAct_one {F : Type*} [Field F] {n : ℕ} (C : FlagChain F n) :
    chainAct (1 : GLn F n) C = C := by
  ext U
  simp [chainAct]

lemma chainAct_mul {F : Type*} [Field F] {n : ℕ} (g₁ g₂ : GLn F n) (C : FlagChain F n) :
    chainAct (g₁ * g₂) C = chainAct g₁ (chainAct g₂ C) := by
  ext U
  simp only [chainAct, Finset.mem_image]
  constructor
  · rintro ⟨W, hW, rfl⟩
    exact ⟨W.map g₂.toLinearMap, ⟨W, hW, rfl⟩,
      (Submodule.map_comp g₂.toLinearMap g₁.toLinearMap W).symm⟩
  · rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩
    exact ⟨W, hW, Submodule.map_comp g₂.toLinearMap g₁.toLinearMap W⟩

private lemma finrank_pos_and_lt_of_proper {F : Type*} [Field F] {n : ℕ}
    {U : Submodule F (Vec F n)} (hbot : U ≠ ⊥) (htop : U ≠ ⊤) :
    0 < Module.finrank F U ∧ Module.finrank F U < n := by
  have h1 : 0 < Module.finrank F U :=
    Nat.pos_of_ne_zero fun h => hbot (Submodule.finrank_eq_zero.mp h)
  have hle : Module.finrank F U ≤ n := by
    calc Module.finrank F U ≤ Module.finrank F (Vec F n) := Submodule.finrank_le U
      _ = n := Module.finrank_fin_fun F
  have hne : Module.finrank F U ≠ n := fun h =>
    htop (Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_fin_fun]))
  exact ⟨h1, lt_of_le_of_ne hle hne⟩

/-- The dimension set of a `FlagChain F n` as a `Finset (Fin (n - 1))`. -/
noncomputable def FlagChain.dimSet {F : Type*} [Field F] {n : ℕ}
    (C : FlagChain F n) : Finset (Fin (n - 1)) :=
  C.els.attach.image fun U =>
    ⟨Module.finrank F U.1 - 1, by
      have ⟨h1, h2⟩ := finrank_pos_and_lt_of_proper (C.proper U.1 U.2).1 (C.proper U.1 U.2).2
      omega⟩

private lemma FlagChain.finrank_inj {F : Type*} [Field F] {n : ℕ} (C : FlagChain F n)
    {U W : Submodule F (Vec F n)} (hU : U ∈ C.els) (hW : W ∈ C.els)
    (heq : Module.finrank F U = Module.finrank F W) : U = W := by
  rcases C.chain U hU W hW with h | h
  · exact Submodule.eq_of_le_of_finrank_eq h heq
  · exact (Submodule.eq_of_le_of_finrank_eq h heq.symm).symm

private lemma FlagChain.card_dimSet {F : Type*} [Field F] {n : ℕ} (C : FlagChain F n) :
    C.dimSet.card = C.els.card := by
  unfold FlagChain.dimSet
  rw [Finset.card_image_of_injective, Finset.card_attach]
  rintro ⟨U, hU⟩ ⟨W, hW⟩ h
  have hval : Module.finrank F U - 1 = Module.finrank F W - 1 := by
    simpa using congrArg Fin.val h
  have hUpos := (finrank_pos_and_lt_of_proper (C.proper U hU).1 (C.proper U hU).2).1
  have hWpos := (finrank_pos_and_lt_of_proper (C.proper W hW).1 (C.proper W hW).2).1
  have hdim_eq : Module.finrank F U = Module.finrank F W := by omega
  exact Subtype.ext (C.finrank_inj hU hW hdim_eq)

private noncomputable def pickSub {F : Type*} [Field F] {n : ℕ}
    (C : FlagChain F n) (a : C.dimSet) : {U : Submodule F (Vec F n) // U ∈ C.els} :=
  Classical.choose (Finset.mem_image.mp a.2)

private lemma pickSub_dim {F : Type*} [Field F] {n : ℕ}
    (C : FlagChain F n) (a : C.dimSet) :
    Module.finrank F (pickSub C a).1 = a.1.1 + 1 := by
  have hspec := Classical.choose_spec (Finset.mem_image.mp a.2)
  have h1 : Module.finrank F (pickSub C a).1 - 1 = a.1.1 := congrArg Fin.val hspec.2
  have hpos := (finrank_pos_and_lt_of_proper
    (C.proper (pickSub C a).1 (pickSub C a).2).1
    (C.proper (pickSub C a).1 (pickSub C a).2).2).1
  omega

/-- Bijection between `Σ S, PartialFlag F n S` and `FlagChain F n` compatible with `GL_n(F)`-action. -/
private noncomputable def partialFlagEquivChain (F : Type*) [Field F] (n : ℕ) :
    (Σ S : Finset (Fin (n - 1)), PartialFlag F n S) ≃ FlagChain F n where
  toFun p :=
    { els := Finset.univ.image (fun a : p.1 => p.2.sub a)
      proper := fun U hU => by
        rcases Finset.mem_image.mp hU with ⟨a, _, rfl⟩
        have hd := p.2.dim_eq a
        have hlt := a.1.2
        constructor
        · intro h; rw [h, finrank_bot] at hd; omega
        · intro h; rw [h, finrank_top, Module.finrank_fin_fun] at hd; omega
      chain := fun U hU W hW => by
        rcases Finset.mem_image.mp hU with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hW with ⟨b, _, rfl⟩
        rcases le_total a.1 b.1 with h | h
        · exact Or.inl (p.2.mono a b h)
        · exact Or.inr (p.2.mono b a h) }
  invFun C :=
    ⟨C.dimSet,
      { sub := fun a => (pickSub C a).1
        mono := fun a b hab => by
          have hda := pickSub_dim C a
          have hdb := pickSub_dim C b
          rcases C.chain (pickSub C a).1 (pickSub C a).2 (pickSub C b).1 (pickSub C b).2 with h | h
          · exact h
          · have hle : Module.finrank F (pickSub C b).1 ≤ Module.finrank F (pickSub C a).1 :=
              Submodule.finrank_mono h
            have heq : Module.finrank F (pickSub C b).1 = Module.finrank F (pickSub C a).1 := by
              have : a.1.1 ≤ b.1.1 := hab; omega
            exact (Submodule.eq_of_le_of_finrank_eq h heq).symm.le
        dim_eq := fun a => pickSub_dim C a }⟩
  left_inv p := by
    rcases p with ⟨S, fl⟩
    let C : FlagChain F n :=
      { els := Finset.univ.image (fun a : S => fl.sub a)
        proper := fun U hU => by
          rcases Finset.mem_image.mp hU with ⟨a, _, rfl⟩
          have hd := fl.dim_eq a; have hlt := a.1.2
          exact ⟨fun h => by rw [h, finrank_bot] at hd; omega,
                 fun h => by rw [h, finrank_top, Module.finrank_fin_fun] at hd; omega⟩
        chain := fun U hU W hW => by
          rcases Finset.mem_image.mp hU with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hW with ⟨b, _, rfl⟩
          rcases le_total a.1 b.1 with h | h
          · exact Or.inl (fl.mono a b h)
          · exact Or.inr (fl.mono b a h) }
    have hS : C.dimSet = S := by
      ext x
      simp only [FlagChain.dimSet, C, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨U, ⟨a, ha, _, rfl⟩, hx⟩
        have hdim := fl.dim_eq ⟨a, ha⟩
        have hval := congrArg Fin.val hx
        dsimp at hval
        rw [hdim] at hval
        dsimp at hval
        have hxa : a = x := Fin.ext (by omega)
        rwa [← hxa]
      · intro hx
        refine ⟨fl.sub ⟨x, hx⟩, ⟨x, hx, Finset.mem_univ _, rfl⟩, ?_⟩
        apply Fin.ext
        change Module.finrank F (fl.sub ⟨x, hx⟩) - 1 = x.1
        rw [fl.dim_eq ⟨x, hx⟩]
        change x.1 + 1 - 1 = x.1
        omega
    have hcast : ∀ (S' : Finset (Fin (n - 1))) (h : S' = S)
        (fl' : PartialFlag F n S'),
        (∀ a : S', fl'.sub a = fl.sub ⟨a.1, h ▸ a.2⟩) →
          (⟨S', fl'⟩ : Σ T : Finset (Fin (n - 1)), PartialFlag F n T) = ⟨S, fl⟩ := by
      rintro _ rfl fl' hall
      congr 1; ext a : 2; exact hall a
    apply hcast C.dimSet hS
    intro a
    dsimp only
    rcases Finset.mem_image.mp (pickSub C a).2 with ⟨b, _, hb⟩
    have hdimU : Module.finrank F (pickSub C a).1 = a.1.1 + 1 := pickSub_dim C a
    have hdimb : Module.finrank F (pickSub C a).1 = b.1.1 + 1 := by rw [← hb, fl.dim_eq b]
    have hba : b = ⟨a.1, hS ▸ a.2⟩ := Subtype.ext (Fin.ext (by change b.1.1 = a.1.1; omega))
    rw [← hb, hba]
  right_inv C := by
    ext U
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      exact (pickSub C a).2
    · intro hU
      have ha : (⟨Module.finrank F U - 1, by
          have ⟨h1, h2⟩ := finrank_pos_and_lt_of_proper (C.proper U hU).1 (C.proper U hU).2
          omega⟩ : Fin (n - 1)) ∈ C.dimSet :=
        Finset.mem_image.mpr ⟨⟨U, hU⟩, Finset.mem_attach _ _, rfl⟩
      refine ⟨⟨_, ha⟩, ?_⟩
      have hUpos := (finrank_pos_and_lt_of_proper (C.proper U hU).1 (C.proper U hU).2).1
      have hdim := pickSub_dim C ⟨_, ha⟩
      exact C.finrank_inj (pickSub C ⟨_, ha⟩).2 hU (by dsimp at hdim; omega)

/-- Expressing the Steinberg character directly as an alternating sum over `g`-fixed flag chains. -/
theorem steinbergChar_eq_sum_chains {F : Type*} [Field F] [Fintype F] (n : ℕ) (g : GLn F n) :
    steinbergChar F n g =
      ∑ C : FlagChain F n,
        if chainAct g C = C then (-1 : ℂ) ^ ((n - 1) - C.els.card) else 0 := by
  unfold steinbergChar permCharPartial
  have h1 : ∀ S : Finset (Fin (n - 1)),
      (-1 : ℂ) ^ ((n - 1) - S.card) *
        ((Finset.univ.filter (fun fl : PartialFlag F n S => partialFlagAct g fl = fl)).card : ℂ) =
      ∑ fl : PartialFlag F n S,
        if partialFlagAct g fl = fl then (-1 : ℂ) ^ ((n - 1) - S.card) else 0 := by
    intro S
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun fl _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  let fSig : (Σ S : Finset (Fin (n - 1)), PartialFlag F n S) → ℂ := fun p =>
    if partialFlagAct g p.2 = p.2 then (-1 : ℂ) ^ ((n - 1) - p.1.card) else 0
  calc (∑ S : Finset (Fin (n - 1)), ∑ fl : PartialFlag F n S, fSig ⟨S, fl⟩)
      = ∑ p : (Σ S : Finset (Fin (n - 1)), PartialFlag F n S), fSig p :=
          (Fintype.sum_sigma fSig).symm
    _ = ∑ C : FlagChain F n,
          if chainAct g C = C then (-1 : ℂ) ^ ((n - 1) - C.els.card) else 0 := by
        refine Fintype.sum_equiv (partialFlagEquivChain F n) _ _ fun ⟨S, fl⟩ => ?_
        have hcard : (partialFlagEquivChain F n ⟨S, fl⟩).els.card = S.card := by
          have hdim := (partialFlagEquivChain F n ⟨S, fl⟩).card_dimSet
          have hS : (partialFlagEquivChain F n ⟨S, fl⟩).dimSet = S :=
            congrArg Sigma.fst ((partialFlagEquivChain F n).left_inv ⟨S, fl⟩)
          rw [← hdim, hS]
        have hfix : partialFlagAct g fl = fl ↔
            chainAct g (partialFlagEquivChain F n ⟨S, fl⟩) = partialFlagEquivChain F n ⟨S, fl⟩ := by
          have hact : chainAct g (partialFlagEquivChain F n ⟨S, fl⟩) =
              partialFlagEquivChain F n ⟨S, partialFlagAct g fl⟩ := by
            ext U
            simp only [chainAct, partialFlagEquivChain, partialFlagAct, Equiv.coe_fn_mk,
              Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
            · rintro ⟨a, rfl⟩; exact ⟨fl.sub a, ⟨a, rfl⟩, rfl⟩
          rw [hact]
          constructor
          · intro h; rw [h]
          · intro h
            have hinj := (partialFlagEquivChain F n).injective h
            exact eq_of_heq (Sigma.ext_iff.mp hinj).2
        dsimp only [fSig]
        rw [hcard]
        by_cases hf : partialFlagAct g fl = fl
        · rw [ite_eq_left hf, ite_eq_left (hfix.mp hf)]
        · rw [ite_eq_right hf, ite_eq_right (fun h => hf (hfix.mpr h))]

/-! #### Adapted Basis & Transitivity of `K(J)` on Orbit Fibers -/

private lemma finrank_map_subtype {F : Type*} [Field F] {W : Type*}
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (U : Submodule F W) (A : Submodule F U) :
    Module.finrank F (A.map U.subtype) = Module.finrank F A :=
  LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U.subtype U.injective_subtype A).symm

private lemma exists_adapted_basis {F : Type*} [Field F] :
    ∀ (m : ℕ) {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
      (E : Fin (m + 1) → Submodule F W),
      Monotone E → E 0 = ⊥ → E (Fin.last m) = ⊤ →
      ∃ b : Module.Basis (Fin (Module.finrank F W)) F W,
        ∀ k : Fin (m + 1),
          E k = Submodule.span F
            (Set.range (fun i : {i : Fin (Module.finrank F W) // i.1 < Module.finrank F (E k)} => b i.1))
  | 0, W, _, _, _, E, _, h0, htop => by
    refine ⟨Module.finBasis F W, fun k => ?_⟩
    have hk : k = 0 := Fin.ext (by omega)
    subst hk
    rw [h0]
    symm
    rw [Submodule.span_eq_bot]
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    rw [finrank_bot] at hi
    omega
  | m + 1, W, _, _, _, E, hmono, h0, htop => by
    let U : Submodule F W := E ⟨m, by omega⟩
    let E' : Fin (m + 1) → Submodule F U := fun k => (E ⟨k.1, by omega⟩).comap U.subtype
    have hmono' : Monotone E' := fun a b hab => Submodule.comap_mono (hmono hab)
    have h0' : E' 0 = ⊥ := by
      ext ⟨v, hv⟩
      simp only [E', Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot,
        Submodule.mk_eq_zero]
      change v ∈ E 0 ↔ v = 0
      rw [h0, Submodule.mem_bot]
    have htop' : E' (Fin.last m) = ⊤ := by
      ext ⟨v, hv⟩
      simp [E', U]
    obtain ⟨bU, hbU⟩ := exists_adapted_basis m E' hmono' h0' htop'
    obtain ⟨Y, hcompl⟩ := Submodule.exists_isCompl U
    let bY : Module.Basis (Fin (Module.finrank F Y)) F Y := Module.finBasis F Y
    have hsum_dim : Module.finrank F U + Module.finrank F Y = Module.finrank F W := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U Y
      rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
      exact h.symm
    let eIdx : Fin (Module.finrank F U) ⊕ Fin (Module.finrank F Y) ≃ Fin (Module.finrank F W) :=
      finSumFinEquiv.trans (finCongr hsum_dim)
    let vecs : Fin (Module.finrank F W) → W := fun i =>
      match eIdx.symm i with
      | Sum.inl a => (bU a : W)
      | Sum.inr a => (bY a : W)
    have hli : LinearIndependent F vecs := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsplit : ∑ i : Fin (Module.finrank F W), c i • vecs i =
          (∑ a : Fin (Module.finrank F U), c (eIdx (Sum.inl a)) • (bU a : W)) +
          (∑ a : Fin (Module.finrank F Y), c (eIdx (Sum.inr a)) • (bY a : W)) := by
        symm
        calc (∑ a : Fin (Module.finrank F U), c (eIdx (Sum.inl a)) • (bU a : W)) +
              (∑ a : Fin (Module.finrank F Y), c (eIdx (Sum.inr a)) • (bY a : W))
            = ∑ p : Fin (Module.finrank F U) ⊕ Fin (Module.finrank F Y),
                c (eIdx p) • vecs (eIdx p) := by
                rw [Fintype.sum_sum_type]
                congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_ <;> simp [vecs]
          _ = ∑ i : Fin (Module.finrank F W), c i • vecs i :=
                Fintype.sum_equiv eIdx _ _ fun _ => rfl
      rw [hsplit] at hc
      have hUmem : (∑ a : Fin (Module.finrank F U), c (eIdx (Sum.inl a)) • (bU a : W)) ∈ U :=
        U.sum_mem fun a _ => U.smul_mem _ (bU a).2
      have hYmem : (∑ a : Fin (Module.finrank F Y), c (eIdx (Sum.inr a)) • (bY a : W)) ∈ Y :=
        Y.sum_mem fun a _ => Y.smul_mem _ (bY a).2
      have hU0 : (∑ a : Fin (Module.finrank F U), c (eIdx (Sum.inl a)) • (bU a : W)) = 0 := by
        have hneg_eq : -(∑ a : Fin (Module.finrank F U), c (eIdx (Sum.inl a)) • (bU a : W)) =
            ∑ a : Fin (Module.finrank F Y), c (eIdx (Sum.inr a)) • (bY a : W) :=
          (eq_neg_of_add_eq_zero_right hc).symm
        have hU_in_Y : (∑ a : Fin (Module.finrank F U), c (eIdx (Sum.inl a)) • (bU a : W)) ∈ Y := by
          have : -(∑ a : Fin (Module.finrank F U), c (eIdx (Sum.inl a)) • (bU a : W)) ∈ Y := by
            rw [hneg_eq]; exact hYmem
          simpa using Y.neg_mem this
        have hbot : (∑ a : Fin (Module.finrank F U), c (eIdx (Sum.inl a)) • (bU a : W)) ∈ U ⊓ Y :=
          ⟨hUmem, hU_in_Y⟩
        rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
        exact hbot
      have hY0 : (∑ a : Fin (Module.finrank F Y), c (eIdx (Sum.inr a)) • (bY a : W)) = 0 := by
        rw [hU0, zero_add] at hc; exact hc
      have hcU : ∀ a, c (eIdx (Sum.inl a)) = 0 := by
        have hsumU : (∑ a : Fin (Module.finrank F U), c (eIdx (Sum.inl a)) • bU a) = 0 := by
          apply Subtype.ext; simpa using hU0
        exact Fintype.linearIndependent_iff.mp bU.linearIndependent _ hsumU
      have hcY : ∀ a, c (eIdx (Sum.inr a)) = 0 := by
        have hsumY : (∑ a : Fin (Module.finrank F Y), c (eIdx (Sum.inr a)) • bY a) = 0 := by
          apply Subtype.ext; simpa using hY0
        exact Fintype.linearIndependent_iff.mp bY.linearIndependent _ hsumY
      intro i
      have hi : i = eIdx (eIdx.symm i) := (eIdx.apply_symm_apply i).symm
      rw [hi]
      rcases eIdx.symm i with a | a
      · exact hcU a
      · exact hcY a
    let b : Module.Basis (Fin (Module.finrank F W)) F W :=
      basisOfLinearIndependentOfCardEqFinrank' vecs hli (Fintype.card_fin _)
    have hb_coe : ∀ i, b i = vecs i := fun i =>
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' vecs hli (Fintype.card_fin _)) i
    refine ⟨b, fun k => ?_⟩
    by_cases hk : k.1 ≤ m
    · let k' : Fin (m + 1) := ⟨k.1, by omega⟩
      have hEk_le_U : E k ≤ U := hmono (show k ≤ ⟨m, by omega⟩ by exact hk)
      have hmap : (E' k').map U.subtype = E k := by
        ext v
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, E', k']
        constructor
        · rintro ⟨⟨w, _⟩, hw, rfl⟩; exact hw
        · intro hv; exact ⟨⟨v, hEk_le_U hv⟩, hv, rfl⟩
      have hdim_eq : Module.finrank F (E' k') = Module.finrank F (E k) := by
        rw [← hmap, finrank_map_subtype]
      have hEk_dim_le : Module.finrank F (E k) ≤ Module.finrank F U :=
        Submodule.finrank_mono hEk_le_U
      have hU_dim_le : Module.finrank F U ≤ Module.finrank F W := Submodule.finrank_le U
      conv_lhs => rw [← hmap, hbU k', Submodule.map_span]
      congr 1
      ext w
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
        refine ⟨⟨⟨a.1, by have := a.2; omega⟩, by rw [← hdim_eq]; exact ha⟩, ?_⟩
        rw [hb_coe]
        have he : eIdx.symm ⟨a.1, by have := a.2; omega⟩ = Sum.inl a := by
          rw [Equiv.symm_apply_eq]
          ext; simp [eIdx]
        simp [vecs, he]
      · rintro ⟨⟨i, hi⟩, rfl⟩
        have hiU : i.1 < Module.finrank F U := lt_of_lt_of_le hi hEk_dim_le
        let a : Fin (Module.finrank F U) := ⟨i.1, hiU⟩
        have he : eIdx.symm i = Sum.inl a := by
          rw [Equiv.symm_apply_eq]
          ext; simp [eIdx, a]
        refine ⟨bU a, ⟨⟨a, by rw [hdim_eq]; exact hi⟩, rfl⟩, ?_⟩
        rw [hb_coe]; simp [vecs, he]
    · have hklast : k = Fin.last (m + 1) := Fin.ext (by have := k.2; change k.1 = m + 1; omega)
      subst hklast
      conv_lhs => rw [htop]
      symm
      rw [eq_top_iff, ← b.span_eq]
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      refine ⟨⟨i, by rw [htop, finrank_top]; exact i.2⟩, rfl⟩

private lemma exists_linearEquiv_of_chains {F : Type*} [Field F] {W : Type*}
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {m : ℕ}
    (E E' : Fin (m + 1) → Submodule F W)
    (hE : Monotone E) (hE0 : E 0 = ⊥) (hEtop : E (Fin.last m) = ⊤)
    (hE' : Monotone E') (hE'0 : E' 0 = ⊥) (hE'top : E' (Fin.last m) = ⊤)
    (hdim : ∀ k : Fin (m + 1), Module.finrank F (E k) = Module.finrank F (E' k)) :
    ∃ f : W ≃ₗ[F] W, ∀ k : Fin (m + 1), (E k).map f.toLinearMap = E' k := by
  obtain ⟨b, hb⟩ := exists_adapted_basis m E hE hE0 hEtop
  obtain ⟨b', hb'⟩ := exists_adapted_basis m E' hE' hE'0 hE'top
  refine ⟨b.equiv b' (Equiv.refl _), fun k => ?_⟩
  rw [hb k, hb' k, Submodule.map_span]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_range, Subtype.exists]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, by rw [← hdim k]; exact hi, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨b i, ⟨i, by rw [hdim k]; exact hi, rfl⟩, by simp⟩

/-! #### `K(J)`-Orbits on `FlagChain F n` & Sign-Reversing Involution -/

/-- Signature `sig J U = ((U + J)/J, dim(U ∩ J))` of a subspace `U ≤ F^n` relative to `J`. -/
noncomputable def sig {F : Type*} [Field F] {n : ℕ} (J U : Submodule F (Vec F n)) :
    Submodule F (Vec F n ⧸ J) × ℕ :=
  (U.map J.mkQ, Module.finrank F (U ⊓ J : Submodule F (Vec F n)))

lemma finrank_eq_sig_sum {F : Type*} [Field F] {n : ℕ} (J U : Submodule F (Vec F n)) :
    Module.finrank F U = Module.finrank F (sig J U).1 + (sig J U).2 := by
  let f : U →ₗ[F] (Vec F n ⧸ J) := J.mkQ.domRestrict U
  have hker : LinearMap.ker f = (U ⊓ J).comap U.subtype := by
    ext ⟨u, hu⟩
    simp [f, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hran : LinearMap.range f = U.map J.mkQ := by
    ext q
    simp [f, Submodule.mem_map]
  have hker_dim : Module.finrank F (LinearMap.ker f) = Module.finrank F (U ⊓ J : Submodule F (Vec F n)) := by
    rw [hker]
    have hmap : ((U ⊓ J).comap U.subtype).map U.subtype = U ⊓ J := by
      ext v
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
      exact ⟨fun ⟨⟨w, _⟩, hw, h⟩ => h ▸ hw, fun hv => ⟨⟨v, hv.1⟩, hv, rfl⟩⟩
    conv_rhs => rw [← hmap]
    exact (finrank_map_subtype U ((U ⊓ J).comap U.subtype)).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hran, hker_dim] at hrn
  exact hrn.symm

lemma sig_mono {F : Type*} [Field F] {n : ℕ} (J : Submodule F (Vec F n))
    {U W : Submodule F (Vec F n)} (h : U ≤ W) : sig J U ≤ sig J W :=
  ⟨Submodule.map_mono h, Submodule.finrank_mono (inf_le_inf_right J h)⟩

lemma sig_strictMono {F : Type*} [Field F] {n : ℕ} (J : Submodule F (Vec F n))
    {U W : Submodule F (Vec F n)} (h : U < W) : sig J U < sig J W := by
  refine lt_of_le_of_ne (sig_mono J h.le) ?_
  intro heq
  have hlt : Module.finrank F U < Module.finrank F W := Submodule.finrank_lt_finrank_of_lt h
  have hd : Module.finrank F U = Module.finrank F W := by
    rw [finrank_eq_sig_sum J U, finrank_eq_sig_sum J W, heq]
  omega

lemma sig_map_of_mem_kernel {F : Type*} [Field F] {n : ℕ} (J : Submodule F (Vec F n))
    {g : GLn F n} (hg : g ∈ kernelSubgroup J) (U : Submodule F (Vec F n)) :
    sig J (U.map g.toLinearMap) = sig J U := by
  ext1
  · ext q
    simp only [sig, Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨u, hu, ?_⟩
      change J.mkQ u = J.mkQ (g u)
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have : u - g u = -(g u - u) := by abel
      rw [this]; exact J.neg_mem (hg u)
    · rintro ⟨u, hu, rfl⟩
      refine ⟨g u, ⟨u, hu, rfl⟩, ?_⟩
      change J.mkQ (g u) = J.mkQ u
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hg u
  · dsimp only [sig]
    have hJ : J.map g.toLinearMap = J := kernelSubgroup_le_stabJ J hg
    have hinf : (U.map g.toLinearMap) ⊓ J = (U ⊓ J).map g.toLinearMap := by
      calc (U.map g.toLinearMap) ⊓ J
          = (U.map g.toLinearMap) ⊓ (J.map g.toLinearMap) := by rw [hJ]
        _ = (U ⊓ J).map g.toLinearMap := (Submodule.map_inf g.toLinearMap g.injective).symm
    rw [hinf, LinearEquiv.finrank_map_eq]

/-- Quotient automorphism of `F^n / J` induced by `h ∈ Stab_G(J)`. -/
noncomputable def quotAction {F : Type*} [Field F] {n : ℕ} (J : Submodule F (Vec F n))
    (h : stabJ J) : (Vec F n ⧸ J) ≃ₗ[F] (Vec F n ⧸ J) :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ J J h.1.toLinearMap (fun v hv =>
      (mem_stabJ_iff_forall J h.1).mp h.2 v hv))
    (Submodule.mapQ J J h.1⁻¹.toLinearMap (fun v hv =>
      (mem_stabJ_iff_forall J h.1⁻¹).mp ((stabJ J).inv_mem h.2) v hv))
    (by
      apply Submodule.linearMap_qext
      ext v; simp [Submodule.mapQ_apply])
    (by
      apply Submodule.linearMap_qext
      ext v; simp [Submodule.mapQ_apply, gln_inv_apply])

lemma quotAction_mkQ {F : Type*} [Field F] {n : ℕ} (J : Submodule F (Vec F n))
    (h : stabJ J) (v : Vec F n) :
    quotAction J h (J.mkQ v) = J.mkQ (h.1 v) := rfl

lemma sig_map_of_mem_stabJ {F : Type*} [Field F] {n : ℕ} (J : Submodule F (Vec F n))
    (h : stabJ J) (U : Submodule F (Vec F n)) :
    sig J (U.map h.1.toLinearMap) =
      ((sig J U).1.map (quotAction J h).toLinearMap, (sig J U).2) := by
  ext1
  · ext q
    simp only [sig, Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨J.mkQ u, ⟨u, hu, rfl⟩, quotAction_mkQ J h u⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨h.1 u, ⟨u, hu, rfl⟩, (quotAction_mkQ J h u).symm⟩
  · dsimp only [sig]
    have hJ : J.map h.1.toLinearMap = J := h.2
    have hinf : (U.map h.1.toLinearMap) ⊓ J = (U ⊓ J).map h.1.toLinearMap := by
      calc (U.map h.1.toLinearMap) ⊓ J
          = (U.map h.1.toLinearMap) ⊓ (J.map h.1.toLinearMap) := by rw [hJ]
        _ = (U ⊓ J).map h.1.toLinearMap := (Submodule.map_inf h.1.toLinearMap h.1.injective).symm
    rw [hinf, LinearEquiv.finrank_map_eq]

/-- Valid `K(J)`-orbit chain: a finite chain in `Submodule F (F^n / J) × ℕ` with `d ≤ dim J`,
strictly avoiding `(⊥, 0)` and `(⊤, dim J)`. -/
@[ext]
structure OrbitChain (F : Type*) [Field F] (n : ℕ) (J : Submodule F (Vec F n)) where
  els : Finset (Submodule F (Vec F n ⧸ J) × ℕ)
  le_dim : ∀ p ∈ els, p.2 ≤ Module.finrank F J
  proper : ∀ p ∈ els, p ≠ (⊥, 0) ∧ p ≠ (⊤, Module.finrank F J)
  chain : ∀ p ∈ els, ∀ q ∈ els, p ≤ q ∨ q ≤ p

noncomputable instance instFintypeSubmoduleQuot (F : Type*) [Field F] [Fintype F]
    (n : ℕ) (J : Submodule F (Vec F n)) : Fintype (Submodule F (Vec F n ⧸ J)) :=
  Fintype.ofInjective (fun A : Submodule F (Vec F n ⧸ J) => (A : Set (Vec F n ⧸ J)))
    SetLike.coe_injective

noncomputable def orbitChainToFinset {F : Type*} [Field F] {n : ℕ}
    (J : Submodule F (Vec F n)) (O : OrbitChain F n J) :
    Finset (Submodule F (Vec F n ⧸ J) × Fin (Module.finrank F J + 1)) :=
  O.els.attach.image fun p =>
    (p.1.1, ⟨p.1.2, Nat.lt_succ_of_le (O.le_dim p.1 p.2)⟩)

noncomputable instance instFintypeOrbitChain (F : Type*) [Field F] [Fintype F]
    (n : ℕ) (J : Submodule F (Vec F n)) : Fintype (OrbitChain F n J) :=
  Fintype.ofInjective (orbitChainToFinset J) fun O₁ O₂ h => by
    ext ⟨A, d⟩
    constructor
    · intro hp
      have hmem : (A, (⟨d, Nat.lt_succ_of_le (O₁.le_dim _ hp)⟩ : Fin (Module.finrank F J + 1))) ∈
          orbitChainToFinset J O₁ :=
        Finset.mem_image.mpr ⟨⟨(A, d), hp⟩, Finset.mem_attach _ _, rfl⟩
      rw [h] at hmem
      rcases Finset.mem_image.mp hmem with ⟨⟨⟨A', d'⟩, hp'⟩, _, heq⟩
      have hA : A' = A := congrArg Prod.fst heq
      have hd : d' = d := congrArg (fun x => x.2.1) heq
      subst hA; subst hd; exact hp'
    · intro hp
      have hmem : (A, (⟨d, Nat.lt_succ_of_le (O₂.le_dim _ hp)⟩ : Fin (Module.finrank F J + 1))) ∈
          orbitChainToFinset J O₂ :=
        Finset.mem_image.mpr ⟨⟨(A, d), hp⟩, Finset.mem_attach _ _, rfl⟩
      rw [← h] at hmem
      rcases Finset.mem_image.mp hmem with ⟨⟨⟨A', d'⟩, hp'⟩, _, heq⟩
      have hA : A' = A := congrArg Prod.fst heq
      have hd : d' = d := congrArg (fun x => x.2.1) heq
      subst hA; subst hd; exact hp'

/-- Signature map `sigChain J : FlagChain F n → OrbitChain F n J`. -/
noncomputable def sigChain {F : Type*} [Field F] {n : ℕ} (J : Submodule F (Vec F n))
    (C : FlagChain F n) : OrbitChain F n J where
  els := C.els.image (sig J)
  le_dim p hp := by
    rcases Finset.mem_image.mp hp with ⟨U, _, rfl⟩
    exact Submodule.finrank_mono inf_le_right
  proper p hp := by
    rcases Finset.mem_image.mp hp with ⟨U, hU, rfl⟩
    have ⟨hbot, htop⟩ := C.proper U hU
    constructor
    · intro heq
      apply hbot
      have hdim : Module.finrank F U = 0 := by
        rw [finrank_eq_sig_sum J U, heq]; simp
      exact Submodule.finrank_eq_zero.mp hdim
    · intro heq
      apply htop
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_eq_sig_sum J U, heq]
      dsimp only
      rw [finrank_top, Submodule.finrank_quotient_add_finrank]
  chain p hp q hq := by
    rcases Finset.mem_image.mp hp with ⟨U, hU, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨W, hW, rfl⟩
    rcases C.chain U hU W hW with h | h
    · exact Or.inl (sig_mono J h)
    · exact Or.inr (sig_mono J h)

lemma sigChain_card {F : Type*} [Field F] {n : ℕ} (J : Submodule F (Vec F n))
    (C : FlagChain F n) : (sigChain J C).els.card = C.els.card := by
  unfold sigChain
  refine Finset.card_image_of_injOn fun U hU W hW heq => ?_
  have hd : Module.finrank F U = Module.finrank F W := by
    rw [finrank_eq_sig_sum J U, finrank_eq_sig_sum J W, heq]
  exact C.finrank_inj hU hW hd

lemma sigChain_act_kernel {F : Type*} [Field F] {n : ℕ} (J : Submodule F (Vec F n))
    {g : GLn F n} (hg : g ∈ kernelSubgroup J) (C : FlagChain F n) :
    sigChain J (chainAct g C) = sigChain J C := by
  ext p
  simp only [sigChain, chainAct, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
    exact ⟨U, hU, (sig_map_of_mem_kernel J hg U).symm⟩
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U.map g.toLinearMap, ⟨U, hU, rfl⟩, sig_map_of_mem_kernel J hg U⟩

/-- Action of `Stab_G(J)` on `OrbitChain F n J`. -/
noncomputable def orbitAct {F : Type*} [Field F] {n : ℕ} (J : Submodule F (Vec F n))
    (h : stabJ J) (O : OrbitChain F n J) : OrbitChain F n J where
  els := O.els.image fun p => (p.1.map (quotAction J h).toLinearMap, p.2)
  le_dim p hp := by
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    exact O.le_dim q hq
  proper p hp := by
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    have ⟨hbot, htop⟩ := O.proper q hq
    constructor
    · intro heq
      apply hbot
      have h1 : q.1.map (quotAction J h).toLinearMap = ⊥ := congrArg Prod.fst heq
      have h2 : q.2 = 0 := congrArg Prod.snd heq
      have hq1 : q.1 = ⊥ := by
        have hd : Module.finrank F q.1 = 0 := by
          rw [← LinearEquiv.finrank_map_eq (quotAction J h) q.1, h1, finrank_bot]
        exact Submodule.finrank_eq_zero.mp hd
      exact Prod.ext hq1 h2
    · intro heq
      apply htop
      have h1 : q.1.map (quotAction J h).toLinearMap = ⊤ := congrArg Prod.fst heq
      have h2 : q.2 = Module.finrank F J := congrArg Prod.snd heq
      have hq1 : q.1 = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [← LinearEquiv.finrank_map_eq (quotAction J h) q.1, h1, finrank_top]
      exact Prod.ext hq1 h2
  chain p hp q hq := by
    rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
    rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
    rcases O.chain p' hp' q' hq' with hle | hle
    · exact Or.inl ⟨Submodule.map_mono hle.1, hle.2⟩
    · exact Or.inr ⟨Submodule.map_mono hle.1, hle.2⟩

lemma sigChain_act_stabJ {F : Type*} [Field F] {n : ℕ} (J : Submodule F (Vec F n))
    (h : stabJ J) (C : FlagChain F n) :
    sigChain J (chainAct h.1 C) = orbitAct J h (sigChain J C) := by
  ext p
  simp only [sigChain, chainAct, orbitAct, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
    exact ⟨sig J U, ⟨U, hU, rfl⟩, (sig_map_of_mem_stabJ J h U).symm⟩
  · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
    exact ⟨U.map h.1.toLinearMap, ⟨U, hU, rfl⟩, sig_map_of_mem_stabJ J h U⟩

/-- Every `OrbitChain F n J` is in the image of `sigChain J`. -/
private lemma sigChain_surjective {F : Type*} [Field F] {n : ℕ} (J : Submodule F (Vec F n))
    (O : OrbitChain F n J) : ∃ C : FlagChain F n, sigChain J C = O := by
  obtain ⟨X, hcompl⟩ := Submodule.exists_isCompl J
  have hkerX : LinearMap.ker (J.mkQ.domRestrict X) = ⊥ := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_bot, Submodule.mk_eq_zero]
    constructor
    · intro hxJ
      have hbot : x ∈ J ⊓ X := ⟨hxJ, hx⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
      exact hbot
    · rintro rfl; exact J.zero_mem
  have hsurjX : Function.Surjective (J.mkQ.domRestrict X) := by
    intro q
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective J q
    have hv : v ∈ J ⊔ X := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hv with ⟨j, hj, x, hx, rfl⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    change Submodule.Quotient.mk x = Submodule.Quotient.mk (j + x)
    rw [Submodule.Quotient.eq]
    have : x - (j + x) = -j := by abel
    rw [this]; exact J.neg_mem hj
  let eX : X ≃ₗ[F] (Vec F n ⧸ J) :=
    LinearEquiv.ofBijective (J.mkQ.domRestrict X)
      ⟨LinearMap.ker_eq_bot.mp hkerX, hsurjX⟩
  let liftX : Submodule F (Vec F n ⧸ J) → Submodule F (Vec F n) :=
    fun A => (A.map eX.symm.toLinearMap).map X.subtype
  have hliftX_le : ∀ A, liftX A ≤ X := fun A => by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  have hliftX_mkQ : ∀ A, (liftX A).map J.mkQ = A := fun A => by
    ext q
    simp only [liftX, Submodule.mem_map, Submodule.coe_subtype]
    constructor
    · rintro ⟨_, ⟨x, ⟨q', hq', rfl⟩, rfl⟩, rfl⟩
      have h1 : J.mkQ ((eX.symm.toLinearMap q' : X) : Vec F n) = q' := eX.apply_symm_apply q'
      rwa [h1]
    · intro hq
      exact ⟨(eX.symm q : Vec F n), ⟨eX.symm q, ⟨q, hq, rfl⟩, rfl⟩, eX.apply_symm_apply q⟩
  let bJ : Module.Basis (Fin (Module.finrank F J)) F J := Module.finBasis F J
  let Jstep : ℕ → Submodule F (Vec F n) := fun d =>
    (Submodule.span F (Set.range (fun i : {i : Fin (Module.finrank F J) // i.1 < d} => bJ i.1))).map J.subtype
  have hJstep_le : ∀ d, Jstep d ≤ J := fun d => by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  have hJstep_mono : Monotone Jstep := fun d₁ d₂ h => by
    apply Submodule.map_mono
    apply Submodule.span_mono
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    exact ⟨⟨i, lt_of_lt_of_le hi h⟩, rfl⟩
  have hJstep_dim : ∀ d ≤ Module.finrank F J, Module.finrank F (Jstep d) = d := fun d hd => by
    rw [finrank_map_subtype]
    have hli : LinearIndependent F (fun i : {i : Fin (Module.finrank F J) // i.1 < d} => bJ i.1) :=
      bJ.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hli]
    have hcard : Fintype.card {i : Fin (Module.finrank F J) // i.1 < d} = d := by
      have heq : Fin d ≃ {i : Fin (Module.finrank F J) // i.1 < d} :=
        { toFun := fun i => ⟨⟨i.1, lt_of_lt_of_le i.2 hd⟩, i.2⟩
          invFun := fun i => ⟨i.1.1, i.2⟩
          left_inv := fun _ => by ext; rfl
          right_inv := fun _ => by ext; rfl }
      rw [← Fintype.card_congr heq, Fintype.card_fin]
    exact hcard
  let build : Submodule F (Vec F n ⧸ J) × ℕ → Submodule F (Vec F n) :=
    fun p => liftX p.1 ⊔ Jstep p.2
  have hbuild_sig : ∀ p : Submodule F (Vec F n ⧸ J) × ℕ,
      p.2 ≤ Module.finrank F J → sig J (build p) = p := by
    intro ⟨A, d⟩ hd
    ext1
    · dsimp only [sig, build]
      rw [Submodule.map_sup, hliftX_mkQ A]
      have hJ0 : (Jstep d).map J.mkQ = ⊥ := by
        ext q
        simp only [Submodule.mem_map, Submodule.mem_bot, Submodule.mkQ_apply]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact (Submodule.Quotient.mk_eq_zero J).mpr (hJstep_le d hv)
        · rintro rfl; exact ⟨0, Submodule.zero_mem _, rfl⟩
      rw [hJ0, sup_bot_eq]
    · dsimp only [sig, build]
      have hinf : (liftX A ⊔ Jstep d) ⊓ J = Jstep d := by
        ext v
        simp only [Submodule.mem_inf, Submodule.mem_sup]
        constructor
        · rintro ⟨⟨x, hx, j, hj, rfl⟩, hvJ⟩
          have hxJ : x ∈ J := by
            have : x = (x + j) - j := by abel
            rw [this]; exact J.sub_mem hvJ (hJstep_le d hj)
          have hx0 : x = 0 := by
            have hbot : x ∈ J ⊓ X := ⟨hxJ, hliftX_le A hx⟩
            rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
            exact hbot
          rw [hx0, zero_add]; exact hj
        · intro hv
          exact ⟨⟨0, Submodule.zero_mem _, v, hv, zero_add v⟩, hJstep_le d hv⟩
      rw [hinf, hJstep_dim d hd]
  refine ⟨{
    els := O.els.image build
    proper := fun U hU => by
      rcases Finset.mem_image.mp hU with ⟨p, hp, rfl⟩
      have ⟨hbot, htop⟩ := O.proper p hp
      have hsig := hbuild_sig p (O.le_dim p hp)
      constructor
      · intro h0
        apply hbot; rw [← hsig, h0]; simp [sig]
      · intro h1
        apply htop; rw [← hsig, h1]
        ext1
        · simp [sig, Submodule.map_top, Submodule.range_mkQ]
        · dsimp only [sig]; rw [top_inf_eq]
    chain := fun U hU W hW => by
      rcases Finset.mem_image.mp hU with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hW with ⟨q, hq, rfl⟩
      rcases O.chain p hp q hq with h | h
      · exact Or.inl (sup_le_sup (Submodule.map_mono (Submodule.map_mono h.1)) (hJstep_mono h.2))
      · exact Or.inr (sup_le_sup (Submodule.map_mono (Submodule.map_mono h.1)) (hJstep_mono h.2))
  }, ?_⟩
  ext p
  simp only [sigChain, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rw [hbuild_sig q (O.le_dim q hq)]; exact hq
  · intro hp
    exact ⟨build p, ⟨p, hp, rfl⟩, hbuild_sig p (O.le_dim p hp)⟩

/-- Helper: two strictly monotone functions `Fin k → α` with the same range are equal. -/
private lemma strictMono_eq_of_range_eq {α : Type*} [PartialOrder α] {k : ℕ}
    {f g : Fin k → α} (hf : StrictMono f) (hg : StrictMono g)
    (hr : Set.range f = Set.range g) : f = g := by
  have hall : ∀ m : ℕ, ∀ (i : Fin k), i.1 < m → f i = g i := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi
      by_cases hlt : i.1 < m
      · exact ih i hlt
      · have hmem_g : f i ∈ Set.range g := by rw [← hr]; exact ⟨i, rfl⟩
        rcases hmem_g with ⟨j, hj⟩
        have hmem_f : g i ∈ Set.range f := by rw [hr]; exact ⟨i, rfl⟩
        rcases hmem_f with ⟨l, hl⟩
        have hji : i ≤ j := by
          by_contra h
          have hjlt : j < i := not_le.mp h
          have hfjeq : f j = g j := ih j (by omega)
          have : f i = f j := hj.symm.trans hfjeq.symm
          exact absurd (hf.injective this) (ne_of_gt hjlt)
        have hli : i ≤ l := by
          by_contra h
          have hllt : l < i := not_le.mp h
          have hfleq : f l = g l := ih l (by omega)
          have : g i = g l := hl.symm.trans hfleq
          exact absurd (hg.injective this) (ne_of_gt hllt)
        have hle1 : g i ≤ f i := hj ▸ hg.monotone hji
        have hle2 : f i ≤ g i := hl ▸ hf.monotone hli
        exact le_antisymm hle2 hle1
  funext i
  exact hall k i i.2

/-- Ordering a `FlagChain F n` into a monotone `(k + 2)`-step flag `⊥ = E_0 ≤ E_1 < ⋯ < E_k ≤ E_{k+1} = ⊤`. -/
private lemma flagChain_exists_sorted {F : Type*} [Field F] {n : ℕ} (C : FlagChain F n) :
    ∃ E : Fin (C.els.card + 2) → Submodule F (Vec F n),
      Monotone E ∧ StrictMono (fun i : Fin C.els.card => E ⟨i.1 + 1, by omega⟩) ∧
      E 0 = ⊥ ∧ E (Fin.last (C.els.card + 1)) = ⊤ ∧
      Finset.univ.image (fun i : Fin C.els.card => E ⟨i.1 + 1, by omega⟩) = C.els := by
  let S : Finset ℕ := C.els.image (fun U : Submodule F (Vec F n) => Module.finrank F U)
  have hScard : S.card = C.els.card :=
    Finset.card_image_of_injOn fun U hU W hW h => C.finrank_inj hU hW h
  let emb : Fin C.els.card ↪o ℕ := S.orderEmbOfFin hScard
  have hex : ∀ i : Fin C.els.card, ∃ U ∈ C.els, Module.finrank F U = emb i := fun i => by
    have hmem : emb i ∈ S := S.orderEmbOfFin_mem hScard i
    exact Finset.mem_image.mp hmem
  choose U hU_mem hU_dim using hex
  let E : Fin (C.els.card + 2) → Submodule F (Vec F n) := fun r =>
    if h0 : r.1 = 0 then ⊥
    else if hlt : r.1 - 1 < C.els.card then U ⟨r.1 - 1, hlt⟩
    else ⊤
  have hE_mid : ∀ i : Fin C.els.card, E ⟨i.1 + 1, by omega⟩ = U i := fun i => by
    simp [E, i.2]
  have hU_strict : StrictMono U := by
    intro a b hab
    rcases C.chain _ (hU_mem a) _ (hU_mem b) with hle | hle
    · refine lt_of_le_of_ne hle fun heq => ?_
      have hd : emb a = emb b := by rw [← hU_dim a, ← hU_dim b, heq]
      exact ne_of_lt hab (emb.injective hd)
    · have hd1 : Module.finrank F (U b) ≤ Module.finrank F (U a) :=
        Submodule.finrank_mono hle
      rw [hU_dim, hU_dim] at hd1
      have hd2 : emb a < emb b := emb.strictMono hab
      omega
  have hE_mono : Monotone E := by
    intro a b hab
    have hab' : a.1 ≤ b.1 := hab
    dsimp only [E]
    by_cases ha0 : a.1 = 0
    · rw [dite_eq_left ha0]; exact bot_le
    · rw [dite_eq_right ha0]
      by_cases hb0 : b.1 = 0
      · omega
      · rw [dite_eq_right hb0]
        by_cases ha1 : a.1 - 1 < C.els.card
        · rw [dite_eq_left ha1]
          by_cases hb1 : b.1 - 1 < C.els.card
          · rw [dite_eq_left hb1]
            exact hU_strict.monotone (show (⟨a.1 - 1, ha1⟩ : Fin C.els.card) ≤ ⟨b.1 - 1, hb1⟩ by
              change a.1 - 1 ≤ b.1 - 1; omega)
          · rw [dite_eq_right hb1]; exact le_top
        · rw [dite_eq_right ha1]
          have hb1 : ¬ b.1 - 1 < C.els.card := by omega
          rw [dite_eq_right hb1]
  refine ⟨E, hE_mono, fun a b hab => by
    dsimp only; rw [hE_mid a, hE_mid b]; exact hU_strict hab,
    by simp [E], by simp [E], ?_⟩
  ext W
  simp only [Finset.mem_image, Finset.mem_univ, true_and, hE_mid]
  constructor
  · rintro ⟨i, rfl⟩; exact hU_mem i
  · intro hW
    have hmem : Module.finrank F W ∈ S :=
      Finset.mem_image_of_mem (fun X : Submodule F (Vec F n) => Module.finrank F X) hW
    have hrange : Module.finrank F W ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    rcases hrange with ⟨i, hi⟩
    exact ⟨i, C.finrank_inj (hU_mem i) hW (by rw [hU_dim i, hi])⟩

/-- Transitivity of `K(J)` on every fiber `{C : FlagChain F n | sigChain J C = O}`! -/
private lemma kernelSubgroup_transitive_on_fiber {F : Type*} [Field F] {n : ℕ}
    (J : Submodule F (Vec F n)) {C₁ C₂ : FlagChain F n}
    (hsig : sigChain J C₁ = sigChain J C₂) :
    ∃ g : kernelSubgroup J, chainAct g.1 C₁ = C₂ := by
  have hcard : C₁.els.card = C₂.els.card := by
    rw [← sigChain_card J C₁, ← sigChain_card J C₂, hsig]
  set k := C₁.els.card
  obtain ⟨E₁, hE₁_mono, hE₁_st, hE₁_0, hE₁_top, hE₁_im⟩ := flagChain_exists_sorted C₁
  obtain ⟨E₂', hE₂'_mono, hE₂'_st, hE₂'_0, hE₂'_top, hE₂'_im⟩ := flagChain_exists_sorted C₂
  let E₂ : Fin (k + 2) → Submodule F (Vec F n) := fun r => E₂' (finCongr (by omega) r)
  have hE₂_mono : Monotone E₂ := fun a b hab => hE₂'_mono (by exact hab)
  have hE₂_st : StrictMono (fun i : Fin k => E₂ ⟨i.1 + 1, by omega⟩) :=
    fun a b hab => hE₂'_st (show (⟨a.1, by omega⟩ : Fin C₂.els.card) < ⟨b.1, by omega⟩ from hab)
  have hE₂_0 : E₂ 0 = ⊥ := hE₂'_0
  have hE₂_top : E₂ (Fin.last (k + 1)) = ⊤ := by
    change E₂' (finCongr (by omega) (Fin.last (k + 1))) = ⊤
    have : finCongr (by omega) (Fin.last (k + 1)) = Fin.last (C₂.els.card + 1) :=
      Fin.ext (by simp [k])
    rw [this]; exact hE₂'_top
  have hE₂_im : Finset.univ.image (fun i : Fin k => E₂ ⟨i.1 + 1, by omega⟩) = C₂.els := by
    rw [← hE₂'_im]
    ext W
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩
  have hE₁_mem : ∀ i : Fin k, E₁ ⟨i.1 + 1, by omega⟩ ∈ C₁.els := fun i =>
    Finset.mem_of_subset hE₁_im.le (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hE₁_surj : ∀ U ∈ C₁.els, ∃ i : Fin k, E₁ ⟨i.1 + 1, by omega⟩ = U := fun U hU => by
    have hU' := Finset.mem_of_subset hE₁_im.symm.le hU
    rcases Finset.mem_image.mp hU' with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  have hE₂_mem : ∀ i : Fin k, E₂ ⟨i.1 + 1, by omega⟩ ∈ C₂.els := fun i =>
    Finset.mem_of_subset hE₂_im.le (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hE₂_surj : ∀ U ∈ C₂.els, ∃ i : Fin k, E₂ ⟨i.1 + 1, by omega⟩ = U := fun U hU => by
    have hU' := Finset.mem_of_subset hE₂_im.symm.le hU
    rcases Finset.mem_image.mp hU' with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  have hsig_mid : (fun i : Fin k => sig J (E₁ ⟨i.1 + 1, by omega⟩)) =
      (fun i : Fin k => sig J (E₂ ⟨i.1 + 1, by omega⟩)) := by
    apply strictMono_eq_of_range_eq
    · intro a b hab; exact sig_strictMono J (hE₁_st hab)
    · intro a b hab; exact sig_strictMono J (hE₂_st hab)
    · ext p
      have h1 : p ∈ Set.range (fun i : Fin k => sig J (E₁ ⟨i.1 + 1, by omega⟩)) ↔
          p ∈ (sigChain J C₁).els := by
        simp only [Set.mem_range, sigChain, Finset.mem_image]
        exact ⟨fun ⟨i, hi⟩ => ⟨E₁ ⟨i.1 + 1, by omega⟩, hE₁_mem i, hi⟩,
               fun ⟨U, hU, hp⟩ => let ⟨i, hi⟩ := hE₁_surj U hU; ⟨i, hi ▸ hp⟩⟩
      have h2 : p ∈ Set.range (fun i : Fin k => sig J (E₂ ⟨i.1 + 1, by omega⟩)) ↔
          p ∈ (sigChain J C₂).els := by
        simp only [Set.mem_range, sigChain, Finset.mem_image]
        exact ⟨fun ⟨i, hi⟩ => ⟨E₂ ⟨i.1 + 1, by omega⟩, hE₂_mem i, hi⟩,
               fun ⟨U, hU, hp⟩ => let ⟨i, hi⟩ := hE₂_surj U hU; ⟨i, hi ▸ hp⟩⟩
      rw [h1, h2, hsig]
  have hsig_all : ∀ r : Fin (k + 2), sig J (E₁ r) = sig J (E₂ r) := by
    intro r
    by_cases h0 : r.1 = 0
    · have hr : r = 0 := Fin.ext h0; subst hr; rw [hE₁_0, hE₂_0]
    · by_cases htop : r.1 = k + 1
      · have hr : r = Fin.last (k + 1) := Fin.ext htop; subst hr; rw [hE₁_top, hE₂_top]
      · have hlt : r.1 - 1 < k := by have := r.2; omega
        have hr : r = ⟨(r.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hr]
        exact congrFun hsig_mid ⟨r.1 - 1, hlt⟩
  -- Step 1: Adapted isomorphism `gJ : J ≃ₗ[F] J` mapping `(E₁ r ⊓ J)` onto `(E₂ r ⊓ J)`
  let EJ₁ : Fin (k + 2) → Submodule F J := fun r => (E₁ r ⊓ J).comap J.subtype
  let EJ₂ : Fin (k + 2) → Submodule F J := fun r => (E₂ r ⊓ J).comap J.subtype
  have hEJ_map1 : ∀ r, (EJ₁ r).map J.subtype = E₁ r ⊓ J := fun r => by
    ext v
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, EJ₁]
    exact ⟨fun ⟨⟨w, _⟩, hw, h⟩ => h ▸ hw, fun hv => ⟨⟨v, hv.2⟩, hv, rfl⟩⟩
  have hEJ_map2 : ∀ r, (EJ₂ r).map J.subtype = E₂ r ⊓ J := fun r => by
    ext v
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, EJ₂]
    exact ⟨fun ⟨⟨w, _⟩, hw, h⟩ => h ▸ hw, fun hv => ⟨⟨v, hv.2⟩, hv, rfl⟩⟩
  have hE₁_top_k : E₁ (Fin.last (k + 1)) = ⊤ := hE₁_top
  obtain ⟨gJ, hgJ⟩ := exists_linearEquiv_of_chains EJ₁ EJ₂
    (fun _ _ h => Submodule.comap_mono (inf_le_inf_right J (hE₁_mono h)))
    (by ext ⟨v, hv⟩; simp [EJ₁, hE₁_0])
    (by ext ⟨v, hv⟩; simp [EJ₁, hE₁_top_k])
    (fun _ _ h => Submodule.comap_mono (inf_le_inf_right J (hE₂_mono h)))
    (by ext ⟨v, hv⟩; simp [EJ₂, hE₂_0])
    (by ext ⟨v, hv⟩; simp [EJ₂, hE₂_top])
    (fun r => by
      rw [← finrank_map_subtype J (EJ₁ r), ← finrank_map_subtype J (EJ₂ r),
        hEJ_map1 r, hEJ_map2 r]
      exact congrArg Prod.snd (hsig_all r))
  -- Step 2: Adapted basis `q` of `F^n / J`
  let A : Fin (k + 2) → Submodule F (Vec F n ⧸ J) := fun r => (E₁ r).map J.mkQ
  have hA2 : ∀ r, (E₂ r).map J.mkQ = A r := fun r => (congrArg Prod.fst (hsig_all r)).symm
  have hA_top : A (Fin.last (k + 1)) = ⊤ := by
    dsimp only [A]; rw [hE₁_top_k, Submodule.map_top, Submodule.range_mkQ]
  obtain ⟨q, hq⟩ := exists_adapted_basis (k + 1) A
    (fun _ _ h => Submodule.map_mono (hE₁_mono h))
    (by simp [A, hE₁_0])
    hA_top
  let t := Module.finrank F (Vec F n ⧸ J)
  have hex_step : ∀ i : Fin t, ∃ r : ℕ, ∃ hr : r < k + 2, i.1 < Module.finrank F (A ⟨r, hr⟩) := fun i =>
    ⟨k + 1, by omega, by
      have : A ⟨k + 1, by omega⟩ = ⊤ := hA_top
      rw [this, finrank_top]; exact i.2⟩
  let stepIdx : Fin t → Fin (k + 2) := fun i =>
    ⟨Nat.find (hex_step i), (Nat.find_spec (hex_step i)).1⟩
  have hstep_lt : ∀ i : Fin t, i.1 < Module.finrank F (A (stepIdx i)) := fun i =>
    (Nat.find_spec (hex_step i)).2
  have hstep_min : ∀ (i : Fin t) (r : Fin (k + 2)), i.1 < Module.finrank F (A r) → stepIdx i ≤ r := by
    intro i r hir
    exact Nat.find_min' (hex_step i) ⟨r.2, hir⟩
  have hq_mem : ∀ i : Fin t, q i ∈ A (stepIdx i) := fun i => by
    rw [hq (stepIdx i)]
    exact Submodule.subset_span ⟨⟨i, hstep_lt i⟩, rfl⟩
  have hex_u : ∀ i : Fin t, ∃ u ∈ E₁ (stepIdx i), J.mkQ u = q i := fun i =>
    Submodule.mem_map.mp (hq_mem i)
  have hex_w : ∀ i : Fin t, ∃ w ∈ E₂ (stepIdx i), J.mkQ w = q i := fun i => by
    have hmem : q i ∈ (E₂ (stepIdx i)).map J.mkQ := by rw [hA2]; exact hq_mem i
    exact Submodule.mem_map.mp hmem
  choose u hu_mem hu_mkQ using hex_u
  choose w hw_mem hw_mkQ using hex_w
  -- Step 3: Build bases `bU` and `bW` of `Vec F n`
  let bJ : Module.Basis (Fin (Module.finrank F J)) F J := Module.finBasis F J
  have hdim_tot : Fintype.card (Fin (Module.finrank F J) ⊕ Fin t) = Module.finrank F (Vec F n) := by
    simp only [Fintype.card_sum, Fintype.card_fin, t]
    rw [add_comm, Submodule.finrank_quotient_add_finrank]
  let mkFullBasis : ∀ (bJ' : Module.Basis (Fin (Module.finrank F J)) F J) (v : Fin t → Vec F n),
      (∀ i, J.mkQ (v i) = q i) →
      Module.Basis (Fin (Module.finrank F J) ⊕ Fin t) F (Vec F n) := fun bJ' v hv =>
    basisOfLinearIndependentOfCardEqFinrank'
      (Sum.elim (fun a => (bJ' a : Vec F n)) v)
      (by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fintype.sum_sum_type] at hc
        simp only [Sum.elim_inl, Sum.elim_inr] at hc
        have hq0 : ∑ i : Fin t, c (Sum.inr i) • q i = 0 := by
          have := congrArg J.mkQ hc
          rw [map_zero, map_add, map_sum, map_sum] at this
          have hJ0 : ∑ a : Fin (Module.finrank F J), J.mkQ (c (Sum.inl a) • (bJ' a : Vec F n)) = 0 := by
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [map_smul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero J).mpr (bJ' a).2, smul_zero]
          rw [hJ0, zero_add] at this
          simpa only [map_smul, hv] using this
        have hc_inr : ∀ i : Fin t, c (Sum.inr i) = 0 :=
          Fintype.linearIndependent_iff.mp q.linearIndependent _ hq0
        have hJsum : ∑ a : Fin (Module.finrank F J), c (Sum.inl a) • (bJ' a : Vec F n) = 0 := by
          have h2 : ∑ i : Fin t, c (Sum.inr i) • v i = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [hc_inr i, zero_smul]
          rw [h2, add_zero] at hc; exact hc
        have hc_inl : ∀ a : Fin (Module.finrank F J), c (Sum.inl a) = 0 := by
          have hsub : ∑ a : Fin (Module.finrank F J), c (Sum.inl a) • bJ' a = 0 := by
            apply Subtype.ext; simpa using hJsum
          exact Fintype.linearIndependent_iff.mp bJ'.linearIndependent _ hsub
        rintro (a | i)
        · exact hc_inl a
        · exact hc_inr i)
      hdim_tot
  let bU := mkFullBasis bJ u hu_mkQ
  let bW := mkFullBasis (bJ.map gJ) w hw_mkQ
  let g : GLn F n := bU.equiv bW (Equiv.refl _)
  have hbU_inl : ∀ a, bU (Sum.inl a) = (bJ a : Vec F n) := fun a =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) (Sum.inl a)
  have hbU_inr : ∀ i, bU (Sum.inr i) = u i := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) (Sum.inr i)
  have hbW_inl : ∀ a, bW (Sum.inl a) = (gJ (bJ a) : Vec F n) := fun a =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) (Sum.inl a)
  have hbW_inr : ∀ i, bW (Sum.inr i) = w i := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) (Sum.inr i)
  have hg_J : ∀ x : J, g (x : Vec F n) = (gJ x : Vec F n) := by
    intro x
    have hx := bJ.sum_repr x
    calc g (x : Vec F n)
        = g (∑ a, bJ.repr x a • (bJ a : Vec F n)) := by
            have hx' : (x : Vec F n) = ∑ a, bJ.repr x a • (bJ a : Vec F n) := by
              conv_lhs => rw [← hx]
              rw [AddSubmonoidClass.coe_finsetSum]
              rfl
            rw [hx']
      _ = ∑ a, bJ.repr x a • g (bU (Sum.inl a)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [map_smul, hbU_inl a]
      _ = ∑ a, bJ.repr x a • (gJ (bJ a) : Vec F n) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Module.Basis.equiv_apply, Equiv.refl_apply, hbW_inl a]
      _ = (gJ x : Vec F n) := by
            have hgx : gJ x = ∑ a, bJ.repr x a • gJ (bJ a) := by
              conv_lhs => rw [← hx]
              rw [map_sum]
              exact Finset.sum_congr rfl fun a _ => map_smul gJ _ _
            rw [hgx]; simp
  have hg_u : ∀ i : Fin t, g (u i) = w i := fun i => by
    rw [← hbU_inr i, Module.Basis.equiv_apply, Equiv.refl_apply, hbW_inr i]
  have hg_mem_K : g ∈ kernelSubgroup J := by
    intro v
    have hv := bU.sum_repr v
    rw [← hv, map_sum, ← Finset.sum_sub_distrib]
    refine J.sum_mem fun idx _ => ?_
    rw [map_smul, ← smul_sub]
    refine J.smul_mem _ ?_
    rcases idx with a | i
    · rw [hbU_inl, hg_J (bJ a)]
      exact J.sub_mem (gJ (bJ a)).2 (bJ a).2
    · rw [hbU_inr, hg_u i]
      rw [← Submodule.Quotient.mk_eq_zero J, ← Submodule.mkQ_apply, map_sub, hw_mkQ, hu_mkQ, sub_self]
  have hg_step : ∀ r : Fin (k + 2), (E₁ r).map g.toLinearMap = E₂ r := by
    intro r
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨v, hv, rfl⟩
      change g v ∈ E₂ r
      have hvq : J.mkQ v ∈ A r := ⟨v, hv, rfl⟩
      rw [hq r] at hvq
      let S_r := {i : Fin t // i.1 < Module.finrank F (A r)}
      have hv_repr : ∃ c : S_r → F, ∑ i : S_r, c i • q i.1 = J.mkQ v := by
        rw [Submodule.mem_span_range_iff_exists_fun] at hvq
        exact hvq
      rcases hv_repr with ⟨c, hc⟩
      let u_sum : Vec F n := ∑ i : S_r, c i • u i.1
      have hu_sum_mem : u_sum ∈ E₁ r :=
        (E₁ r).sum_mem fun i _ =>
          (E₁ r).smul_mem _ (hE₁_mono (hstep_min i.1 r i.2) (hu_mem i.1))
      have hdiff_J : v - u_sum ∈ J := by
        rw [← Submodule.Quotient.mk_eq_zero J, ← Submodule.mkQ_apply, map_sub, ← hc]
        simp only [u_sum, map_sum, map_smul, hu_mkQ, sub_self]
      have hdiff_mem : (⟨v - u_sum, hdiff_J⟩ : J) ∈ EJ₁ r :=
        ⟨(E₁ r).sub_mem hv hu_sum_mem, hdiff_J⟩
      have hg_diff : g (v - u_sum) ∈ E₂ r := by
        have h1 : g (v - u_sum) = (gJ ⟨v - u_sum, hdiff_J⟩ : Vec F n) := hg_J ⟨v - u_sum, hdiff_J⟩
        rw [h1]
        have h2 : gJ ⟨v - u_sum, hdiff_J⟩ ∈ EJ₂ r := by
          rw [← hgJ r]; exact ⟨⟨v - u_sum, hdiff_J⟩, hdiff_mem, rfl⟩
        exact h2.1
      have hg_usum : g u_sum ∈ E₂ r := by
        dsimp only [u_sum]
        rw [map_sum]
        refine (E₂ r).sum_mem fun i _ => ?_
        rw [map_smul, hg_u i.1]
        exact (E₂ r).smul_mem _ (hE₂_mono (hstep_min i.1 r i.2) (hw_mem i.1))
      have hsplit : g v = g (v - u_sum) + g u_sum := by rw [map_sub]; abel
      rw [hsplit]
      exact (E₂ r).add_mem hg_diff hg_usum
    · rw [LinearEquiv.finrank_map_eq, finrank_eq_sig_sum J (E₁ r),
        finrank_eq_sig_sum J (E₂ r), hsig_all r]
  refine ⟨⟨g, hg_mem_K⟩, ?_⟩
  ext W
  rw [← hE₂_im]
  simp only [chainAct, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨U, hU, rfl⟩
    obtain ⟨i, rfl⟩ := hE₁_surj U hU
    exact ⟨i, (hg_step ⟨i.1 + 1, by omega⟩).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨E₁ ⟨i.1 + 1, by omega⟩, hE₁_mem i, hg_step ⟨i.1 + 1, by omega⟩⟩

/-! #### Burnside Counting on Each `K(J)`-Orbit & Fixed-Point-Free Involution -/

private lemma fiber_orbit_count {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (J : Submodule F (Vec F n)) (h : stabJ J) (O : OrbitChain F n J) :
    (∑ C ∈ Finset.univ.filter (fun C : FlagChain F n => sigChain J C = O),
      ((Finset.univ.filter (fun g : kernelSubgroup J => chainAct (h.1 * g.1) C = C)).card : ℂ)) =
    if orbitAct J h O = O then (Fintype.card (kernelSubgroup J) : ℂ) else 0 := by
  by_cases hfix : orbitAct J h O = O
  · rw [ite_eq_left hfix]
    obtain ⟨C₀, hC₀⟩ := sigChain_surjective J O
    have hcard_fiber : ∀ C : FlagChain F n, sigChain J C = O →
        (Finset.univ.filter (fun g : kernelSubgroup J => chainAct (h.1 * g.1) C = C)).card =
          (Finset.univ.filter (fun g : kernelSubgroup J => chainAct g.1 C₀ = C₀)).card := by
      intro C hC
      have hsig_hinv : sigChain J (chainAct h.1⁻¹ C) = O := by
        have hinv : h.1⁻¹ ∈ stabJ J := (stabJ J).inv_mem h.2
        have h1 : orbitAct J h (sigChain J (chainAct h.1⁻¹ C)) = sigChain J C := by
          rw [← sigChain_act_stabJ J h, ← chainAct_mul, mul_inv_cancel, chainAct_one]
        rw [hC] at h1
        have horb_inj : Function.Injective (orbitAct J h) := by
          intro O₁ O₂ heq
          have hcomp : ∀ O' : OrbitChain F n J,
              orbitAct J ⟨h.1⁻¹, hinv⟩ (orbitAct J h O') = O' := fun O' => by
            ext ⟨A, d⟩
            simp only [orbitAct, Finset.mem_image]
            constructor
            · rintro ⟨_, ⟨⟨A', d'⟩, hp, rfl⟩, h2⟩
              have hd' : d' = d := congrArg Prod.snd h2
              have hA' : (A'.map (quotAction J h).toLinearMap).map (quotAction J ⟨h.1⁻¹, hinv⟩).toLinearMap = A :=
                congrArg Prod.fst h2
              have hid : (A'.map (quotAction J h).toLinearMap).map (quotAction J ⟨h.1⁻¹, hinv⟩).toLinearMap = A' := by
                rw [← Submodule.map_comp]
                have hlin : (quotAction J ⟨h.1⁻¹, hinv⟩).toLinearMap.comp (quotAction J h).toLinearMap = LinearMap.id := by
                  apply Submodule.linearMap_qext; ext v; simp [quotAction, Submodule.mapQ_apply, gln_inv_apply]
                rw [hlin, Submodule.map_id]
              rw [hid] at hA'; subst hA'; subst hd'; exact hp
            · intro hp
              refine ⟨(A.map (quotAction J h).toLinearMap, d), ⟨(A, d), hp, rfl⟩, ?_⟩
              ext1
              · rw [← Submodule.map_comp]
                have hlin : (quotAction J ⟨h.1⁻¹, hinv⟩).toLinearMap.comp (quotAction J h).toLinearMap = LinearMap.id := by
                  apply Submodule.linearMap_qext; ext v; simp [quotAction, Submodule.mapQ_apply, gln_inv_apply]
                rw [hlin, Submodule.map_id]
              · rfl
          rw [← hcomp O₁, ← hcomp O₂, heq]
        exact horb_inj (h1.trans hfix.symm)
      obtain ⟨g₁, hg₁⟩ := kernelSubgroup_transitive_on_fiber J (hC.trans hsig_hinv.symm)
      obtain ⟨g₂, hg₂⟩ := kernelSubgroup_transitive_on_fiber J (hC₀.trans hC.symm)
      refine Finset.card_bij (fun g _ => g₂⁻¹ * (g₁⁻¹ * g) * g₂) ?_ ?_ ?_
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        have hgg : chainAct g.1 C = chainAct h.1⁻¹ C := by
          have := congrArg (chainAct h.1⁻¹) hg
          rwa [← chainAct_mul, ← mul_assoc, inv_mul_cancel, one_mul] at this
        have hstabC : chainAct (g₁⁻¹ * g).1 C = C := by
          change chainAct (g₁.1⁻¹ * g.1) C = C
          rw [chainAct_mul, hgg, ← hg₁, ← chainAct_mul, inv_mul_cancel, chainAct_one]
        change chainAct (g₂.1⁻¹ * (g₁⁻¹ * g).1 * g₂.1) C₀ = C₀
        rw [chainAct_mul, chainAct_mul, hg₂, hstabC, ← hg₂, ← chainAct_mul, inv_mul_cancel, chainAct_one]
      · intro a _ b _ heq
        have h1 : g₁⁻¹ * a = g₁⁻¹ * b := by
          have := congrArg (fun x => g₂ * x * g₂⁻¹) heq
          simpa [mul_assoc] using this
        exact mul_left_cancel h1
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        refine ⟨g₁ * (g₂ * s * g₂⁻¹), ?_, by simp [mul_assoc]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : chainAct (g₂ * s * g₂⁻¹).1 C = C := by
          change chainAct (g₂.1 * s.1 * g₂.1⁻¹) C = C
          rw [← hg₂, chainAct_mul, chainAct_mul, ← chainAct_mul g₂.1⁻¹ g₂.1, inv_mul_cancel,
            chainAct_one, hs]
        change chainAct (h.1 * (g₁.1 * (g₂ * s * g₂⁻¹).1)) C = C
        rw [chainAct_mul, chainAct_mul, h1, hg₁, ← chainAct_mul, mul_inv_cancel, chainAct_one]
    have horbit_stab :
        (Finset.univ.filter (fun C : FlagChain F n => sigChain J C = O)).card *
          (Finset.univ.filter (fun g : kernelSubgroup J => chainAct g.1 C₀ = C₀)).card =
        Fintype.card (kernelSubgroup J) := by
      have hsum_fib :
          (∑ C ∈ Finset.univ.filter (fun C : FlagChain F n => sigChain J C = O),
            (Finset.univ.filter (fun g : kernelSubgroup J => chainAct g.1 C₀ = C)).card) =
          Fintype.card (kernelSubgroup J) := by
        rw [← Finset.card_biUnion]
        · have hall : (Finset.univ.filter (fun C : FlagChain F n => sigChain J C = O)).biUnion
              (fun C => Finset.univ.filter (fun g : kernelSubgroup J => chainAct g.1 C₀ = C)) =
              Finset.univ := by
            ext g
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact ⟨chainAct g.1 C₀, (sigChain_act_kernel J g.2 C₀).trans hC₀, rfl⟩
          rw [hall, Finset.card_univ]
        · intro C₁ _ C₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro g h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
      have hfib_eq : ∀ C ∈ Finset.univ.filter (fun C : FlagChain F n => sigChain J C = O),
          (Finset.univ.filter (fun g : kernelSubgroup J => chainAct g.1 C₀ = C)).card =
            (Finset.univ.filter (fun g : kernelSubgroup J => chainAct g.1 C₀ = C₀)).card := by
        intro C hC
        obtain ⟨g₀, hg₀⟩ := kernelSubgroup_transitive_on_fiber J (hC₀.trans (Finset.mem_filter.mp hC).2.symm)
        refine Finset.card_bij (fun g _ => g₀⁻¹ * g) ?_ ?_ ?_
        · intro g hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          change chainAct (g₀.1⁻¹ * g.1) C₀ = C₀
          rw [chainAct_mul, hg, ← hg₀, ← chainAct_mul, inv_mul_cancel, chainAct_one]
        · intro a _ b _ heq; exact mul_left_cancel heq
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          refine ⟨g₀ * s, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change chainAct (g₀.1 * s.1) C₀ = C
          rw [chainAct_mul, hs, hg₀]
      rw [← hsum_fib, Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl fun C hC => congrArg Nat.cast (hcard_fiber C (Finset.mem_filter.mp hC).2)]
    rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_mul, horbit_stab]
  · rw [ite_eq_right hfix]
    refine Finset.sum_eq_zero fun C hC => ?_
    have hCO : sigChain J C = O := (Finset.mem_filter.mp hC).2
    have hempty : Finset.univ.filter (fun g : kernelSubgroup J => chainAct (h.1 * g.1) C = C) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro g _ hact
      apply hfix
      have h1 := congrArg (sigChain J) hact
      rw [chainAct_mul, sigChain_act_stabJ J h, sigChain_act_kernel J g.2, hCO] at h1
      exact h1
    rw [hempty, Finset.card_empty, Nat.cast_zero]

/-- Unique maximum first-coordinate in `Zero(O) = {(⊥, 0)} ∪ {(A, 0) ∈ O}` for an `OrbitChain`. -/
private noncomputable def maxZeroSub {F : Type*} [Field F] {n : ℕ}
    (J : Submodule F (Vec F n)) (O : OrbitChain F n J) : Submodule F (Vec F n ⧸ J) :=
  ((O.els.filter (fun p => p.2 = 0)).image Prod.fst).sup id

private lemma maxZeroSub_spec {F : Type*} [Field F] {n : ℕ}
    (J : Submodule F (Vec F n)) (O : OrbitChain F n J) :
    (maxZeroSub J O = ⊥ ∨ (maxZeroSub J O, 0) ∈ O.els) ∧
      ∀ A, (A, 0) ∈ O.els → A ≤ maxZeroSub J O := by
  let S : Finset (Submodule F (Vec F n ⧸ J)) := (O.els.filter (fun p => p.2 = 0)).image Prod.fst
  have hchain : ∀ A ∈ S, ∀ B ∈ S, A ≤ B ∨ B ≤ A := by
    intro A hA B hB
    rcases Finset.mem_image.mp hA with ⟨⟨A', d₁⟩, h1, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨⟨B', d₂⟩, h2, rfl⟩
    have h1' := Finset.mem_filter.mp h1
    have h2' := Finset.mem_filter.mp h2
    rcases O.chain _ h1'.1 _ h2'.1 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hsup_mem : ∀ T : Finset (Submodule F (Vec F n ⧸ J)),
      (∀ A ∈ T, ∀ B ∈ T, A ≤ B ∨ B ≤ A) → T.sup id = ⊥ ∨ T.sup id ∈ T := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact Or.inl rfl
    | insert a T ha ih =>
      intro hc
      have hcT : ∀ A ∈ T, ∀ B ∈ T, A ≤ B ∨ B ≤ A :=
        fun A hA B hB => hc A (Finset.mem_insert_of_mem hA) B (Finset.mem_insert_of_mem hB)
      rcases ih hcT with hbot | hmem
      · right; rw [Finset.sup_insert, hbot, id, sup_bot_eq]; exact Finset.mem_insert_self a T
      · rcases hc a (Finset.mem_insert_self a T) (T.sup id) (Finset.mem_insert_of_mem hmem) with hle | hle
        · right; rw [Finset.sup_insert, id, sup_eq_right.mpr hle]; exact Finset.mem_insert_of_mem hmem
        · right; rw [Finset.sup_insert, id, sup_eq_left.mpr hle]; exact Finset.mem_insert_self a T
  constructor
  · rcases hsup_mem S hchain with hbot | hmem
    · exact Or.inl hbot
    · right
      rcases Finset.mem_image.mp hmem with ⟨⟨A, d⟩, hAd, hAeq⟩
      have hAd' := Finset.mem_filter.mp hAd
      dsimp only at hAeq hAd'
      change (S.sup id, 0) ∈ O.els
      rw [← hAeq, ← hAd'.2]
      exact hAd'.1
  · intro A hA
    have hmem : A ∈ S :=
      Finset.mem_image.mpr ⟨(A, 0), Finset.mem_filter.mpr ⟨hA, rfl⟩, rfl⟩
    exact Finset.le_sup (f := id) hmem

/-- Fixed-point-free, sign-reversing, `Stab(J)`-equivariant involution on `OrbitChain F n J`
whenever `dim J ≥ 2`: toggles `(maxZeroSub J O, 1)` in or out of `O`. -/
private noncomputable def orbitInvolution {F : Type*} [Field F] {n : ℕ}
    (J : Submodule F (Vec F n)) (hJ : 2 ≤ Module.finrank F J)
    (O : OrbitChain F n J) : OrbitChain F n J :=
  if (maxZeroSub J O, 1) ∈ O.els then
    { els := O.els.erase (maxZeroSub J O, 1)
      le_dim := fun p hp => O.le_dim p (Finset.mem_of_mem_erase hp)
      proper := fun p hp => O.proper p (Finset.mem_of_mem_erase hp)
      chain := fun p hp q hq => O.chain p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) }
  else
    { els := insert (maxZeroSub J O, 1) O.els
      le_dim := fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · dsimp only; omega
        · exact O.le_dim p hp'
      proper := fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · constructor
          · intro h; have := congrArg Prod.snd h; dsimp at this; omega
          · intro h; have := congrArg Prod.snd h; dsimp at this; omega
        · exact O.proper p hp'
      chain := fun p hp q hq => by
        have hpiv_comp : ∀ r ∈ O.els, r ≤ (maxZeroSub J O, 1) ∨ (maxZeroSub J O, 1) ≤ r := by
          intro ⟨A, d⟩ hr
          by_cases hd0 : d = 0
          · subst hd0
            exact Or.inl ⟨(maxZeroSub_spec J O).2 A hr, by omega⟩
          · right
            refine ⟨?_, by dsimp only; omega⟩
            dsimp only
            rcases (maxZeroSub_spec J O).1 with hbot | hmem
            · rw [hbot]; exact bot_le
            · rcases O.chain (maxZeroSub J O, 0) hmem (A, d) hr with hle | hle
              · exact hle.1
              · exfalso; exact hd0 (Nat.eq_zero_of_le_zero hle.2)
        rcases Finset.mem_insert.mp hp with rfl | hp' <;>
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact Or.inl le_rfl
        · exact (hpiv_comp q hq').symm
        · exact hpiv_comp p hp'
        · exact O.chain p hp' q hq' }

private lemma orbitInvolution_els {F : Type*} [Field F] {n : ℕ}
    (J : Submodule F (Vec F n)) (hJ : 2 ≤ Module.finrank F J) (O : OrbitChain F n J) :
    (orbitInvolution J hJ O).els =
      if (maxZeroSub J O, 1) ∈ O.els then O.els.erase (maxZeroSub J O, 1)
      else insert (maxZeroSub J O, 1) O.els := by
  unfold orbitInvolution
  split_ifs <;> rfl

private lemma maxZeroSub_orbitInvolution {F : Type*} [Field F] {n : ℕ}
    (J : Submodule F (Vec F n)) (hJ : 2 ≤ Module.finrank F J) (O : OrbitChain F n J) :
    maxZeroSub J (orbitInvolution J hJ O) = maxZeroSub J O := by
  unfold maxZeroSub
  rw [orbitInvolution_els]
  split_ifs with hmem
  · congr 2; ext ⟨A, d⟩
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => by
      have := congrArg Prod.snd h; dsimp at this; omega, h1⟩, h2⟩⟩
  · congr 2; ext ⟨A, d⟩
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left fun h => by
      have := congrArg Prod.snd h; dsimp at this; omega, h2⟩,
      fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩

private lemma orbitInvolution_involutive {F : Type*} [Field F] {n : ℕ}
    (J : Submodule F (Vec F n)) (hJ : 2 ≤ Module.finrank F J) (O : OrbitChain F n J) :
    orbitInvolution J hJ (orbitInvolution J hJ O) = O := by
  have hpiv : maxZeroSub J (orbitInvolution J hJ O) = maxZeroSub J O :=
    maxZeroSub_orbitInvolution J hJ O
  apply OrbitChain.ext
  rw [orbitInvolution_els, hpiv, orbitInvolution_els]
  split_ifs with h1 h2 h3
  · simp at h2
  · exact Finset.insert_erase h1
  · exact Finset.erase_insert h1
  · exact absurd (Finset.mem_insert_self _ _) h3

private lemma orbitInvolution_sign {F : Type*} [Field F] {n : ℕ}
    (J : Submodule F (Vec F n)) (hJ : 2 ≤ Module.finrank F J) (O : OrbitChain F n J) :
    (-1 : ℂ) ^ ((n - 1) - (orbitInvolution J hJ O).els.card) =
      - ((-1 : ℂ) ^ ((n - 1) - O.els.card)) := by
  have hcard_le : ∀ O' : OrbitChain F n J, O'.els.card ≤ n - 1 := fun O' => by
    obtain ⟨C, hC⟩ := sigChain_surjective J O'
    rw [← hC, sigChain_card J C, ← C.card_dimSet]
    exact (Finset.card_le_univ C.dimSet).trans (by rw [Fintype.card_fin])
  have h1 := hcard_le O
  have h2 := hcard_le (orbitInvolution J hJ O)
  rw [orbitInvolution_els] at h2 ⊢
  split_ifs at h2 ⊢ with hmem
  · have hpos : 0 < O.els.card := Finset.card_pos.mpr ⟨_, hmem⟩
    have hc : (O.els.erase (maxZeroSub J O, 1)).card = O.els.card - 1 := Finset.card_erase_of_mem hmem
    have hexp : (n - 1) - (O.els.erase (maxZeroSub J O, 1)).card = ((n - 1) - O.els.card) + 1 := by omega
    rw [hexp, pow_succ]; ring
  · have hc : (insert (maxZeroSub J O, 1) O.els).card = O.els.card + 1 :=
      Finset.card_insert_of_notMem hmem
    rw [hc] at h2 ⊢
    have hexp : (n - 1) - O.els.card = ((n - 1) - (O.els.card + 1)) + 1 := by omega
    rw [hexp, pow_succ]; ring

private lemma orbitInvolution_equivariant {F : Type*} [Field F] {n : ℕ}
    (J : Submodule F (Vec F n)) (hJ : 2 ≤ Module.finrank F J)
    (h : stabJ J) (O : OrbitChain F n J) (hfix : orbitAct J h O = O) :
    orbitAct J h (orbitInvolution J hJ O) = orbitInvolution J hJ O := by
  have hmax_fix : (maxZeroSub J O).map (quotAction J h).toLinearMap = maxZeroSub J O := by
    have hzero : ∀ A, (A, 0) ∈ O.els → (A.map (quotAction J h).toLinearMap, 0) ∈ O.els := fun A hA => by
      rw [← hfix]; exact Finset.mem_image.mpr ⟨(A, 0), hA, rfl⟩
    apply Submodule.eq_of_le_of_finrank_eq
    · rcases (maxZeroSub_spec J O).1 with hbot | hmem
      · rw [hbot, Submodule.map_bot]
      · exact (maxZeroSub_spec J O).2 _ (hzero _ hmem)
    · exact LinearEquiv.finrank_map_eq (quotAction J h) (maxZeroSub J O)
  have hpiv_fix : ((maxZeroSub J O).map (quotAction J h).toLinearMap, 1) = (maxZeroSub J O, 1) :=
    Prod.ext hmax_fix rfl
  have hact_inj : Function.Injective (fun p : Submodule F (Vec F n ⧸ J) × ℕ =>
      (p.1.map (quotAction J h).toLinearMap, p.2)) := by
    rintro ⟨A₁, d₁⟩ ⟨A₂, d₂⟩ heq
    have hd : d₁ = d₂ := congrArg Prod.snd heq
    have hA : A₁.map (quotAction J h).toLinearMap = A₂.map (quotAction J h).toLinearMap :=
      congrArg Prod.fst heq
    have hA' : A₁ = A₂ := by
      ext q
      have : (quotAction J h) q ∈ A₁.map (quotAction J h).toLinearMap ↔
          (quotAction J h) q ∈ A₂.map (quotAction J h).toLinearMap := by rw [hA]
      simp only [Submodule.mem_map] at this
      constructor
      · intro hq; rcases this.mp ⟨q, hq, rfl⟩ with ⟨q', hq', he⟩
        rwa [← (quotAction J h).injective he]
      · intro hq; rcases this.mpr ⟨q, hq, rfl⟩ with ⟨q', hq', he⟩
        rwa [← (quotAction J h).injective he]
    exact Prod.ext hA' hd
  apply OrbitChain.ext
  change (orbitInvolution J hJ O).els.image (fun p => (p.1.map (quotAction J h).toLinearMap, p.2)) =
    (orbitInvolution J hJ O).els
  rw [orbitInvolution_els]
  split_ifs with hmem
  · ext p
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨q, ⟨hne, hq⟩, rfl⟩
      refine ⟨fun heq => hne (hact_inj (heq.trans hpiv_fix.symm)), ?_⟩
      rw [← hfix]; exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
    · rintro ⟨hne, hp⟩
      have hp' : p ∈ (orbitAct J h O).els := by rw [hfix]; exact hp
      rcases Finset.mem_image.mp hp' with ⟨q, hq, rfl⟩
      exact ⟨q, ⟨fun heq => hne (by rw [heq, hpiv_fix]), hq⟩, rfl⟩
  · ext p
    simp only [Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro ⟨q, rfl | hq, rfl⟩
      · exact Or.inl hpiv_fix
      · right; rw [← hfix]; exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
    · rintro (rfl | hp)
      · exact ⟨(maxZeroSub J O, 1), Or.inl rfl, hpiv_fix⟩
      · have hp' : p ∈ (orbitAct J h O).els := by rw [hfix]; exact hp
        rcases Finset.mem_image.mp hp' with ⟨q, hq, rfl⟩
        exact ⟨q, Or.inr hq, rfl⟩

/-- **Unconditional Coset Vanishing of the Steinberg Character:**
For every subspace `J ≤ F^n` with `dim J ≥ 2` and every `h ∈ Stab_G(J)`,
`∑ g ∈ K(J), St_G(h g) = 0`. -/
theorem steinberg_coset_sum_zero {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (J : Submodule F (Vec F n)) (hJ : 2 ≤ Module.finrank F J) (h : stabJ J) :
    ∑ g : kernelSubgroup J, steinbergChar F n (h.1 * g.1) = 0 := by
  simp_rw [steinbergChar_eq_sum_chains]
  rw [Finset.sum_comm]
  have hgroup :
      (∑ C : FlagChain F n, ∑ g : kernelSubgroup J,
        if chainAct (h.1 * g.1) C = C then (-1 : ℂ) ^ ((n - 1) - C.els.card) else 0) =
      ∑ O : OrbitChain F n J,
        (-1 : ℂ) ^ ((n - 1) - O.els.card) *
          ∑ C ∈ Finset.univ.filter (fun C : FlagChain F n => sigChain J C = O),
            ((Finset.univ.filter (fun g : kernelSubgroup J => chainAct (h.1 * g.1) C = C)).card : ℂ) := by
    have hinner : ∀ C : FlagChain F n,
        (∑ g : kernelSubgroup J,
          if chainAct (h.1 * g.1) C = C then (-1 : ℂ) ^ ((n - 1) - C.els.card) else 0) =
        (-1 : ℂ) ^ ((n - 1) - (sigChain J C).els.card) *
          ((Finset.univ.filter (fun g : kernelSubgroup J => chainAct (h.1 * g.1) C = C)).card : ℂ) := by
      intro C
      rw [sigChain_card J C, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs <;> simp
    simp_rw [hinner]
    rw [← Finset.sum_fiberwise_of_maps_to (g := sigChain J) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun O _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [(Finset.mem_filter.mp hC).2]
  rw [hgroup]
  simp_rw [fiber_orbit_count J h]
  have hfactor :
      (∑ O : OrbitChain F n J,
        (-1 : ℂ) ^ ((n - 1) - O.els.card) *
          if orbitAct J h O = O then (Fintype.card (kernelSubgroup J) : ℂ) else 0) =
      (Fintype.card (kernelSubgroup J) : ℂ) *
        ∑ O ∈ Finset.univ.filter (fun O : OrbitChain F n J => orbitAct J h O = O),
          (-1 : ℂ) ^ ((n - 1) - O.els.card) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun O _ => ?_
    split_ifs <;> ring
  rw [hfactor]
  let Fix := Finset.univ.filter (fun O : OrbitChain F n J => orbitAct J h O = O)
  let S : ℂ := ∑ O ∈ Fix, (-1 : ℂ) ^ ((n - 1) - O.els.card)
  have hS_neg : S = -S := by
    calc S
        = ∑ O ∈ Fix, (-1 : ℂ) ^ ((n - 1) - (orbitInvolution J hJ O).els.card) := by
            refine Finset.sum_bij (fun O _ => orbitInvolution J hJ O) ?_ ?_ ?_ ?_
            · intro O hO
              simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and] at hO ⊢
              exact orbitInvolution_equivariant J hJ h O hO
            · intro O₁ _ O₂ _ heq
              have := congrArg (orbitInvolution J hJ) heq
              rwa [orbitInvolution_involutive, orbitInvolution_involutive] at this
            · intro O hO
              refine ⟨orbitInvolution J hJ O, ?_, orbitInvolution_involutive J hJ O⟩
              simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and] at hO ⊢
              exact orbitInvolution_equivariant J hJ h O hO
            · intro O _; rw [orbitInvolution_involutive]
      _ = ∑ O ∈ Fix, - ((-1 : ℂ) ^ ((n - 1) - O.els.card)) :=
            Finset.sum_congr rfl fun O _ => orbitInvolution_sign J hJ O
      _ = -S := by rw [Finset.sum_neg_distrib]
  have hS0 : S = 0 := by
    have h2 : (2 : ℂ) * S = 0 := by
      calc (2 : ℂ) * S = S + S := by ring
        _ = S + (-S) := by nth_rw 2 [hS_neg]
        _ = 0 := add_neg_cancel S
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [show (∑ O ∈ Fix, (-1 : ℂ) ^ ((n - 1) - O.els.card)) = S from rfl, hS0, mul_zero]

/-- **Unconditional Subgroup Sum Vanishing:**
For every subgroup `H` with `K(J) ≤ H ≤ Stab_G(J)` and `dim J ≥ 2`, `∑ h ∈ H, St_G(h) = 0`. -/
theorem steinberg_subgroup_sum_zero {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (J : Submodule F (Vec F n)) (hJ : 2 ≤ Module.finrank F J)
    (H : Subgroup (GLn F n)) (hKH : kernelSubgroup J ≤ H) (hHS : H ≤ stabJ J) :
    ∑ h : H, steinbergChar F n h.1 = 0 := by
  have hdouble0 : ∑ h : H, ∑ k : kernelSubgroup J, steinbergChar F n (h.1 * k.1) = 0 :=
    Finset.sum_eq_zero fun h _ => steinberg_coset_sum_zero J hJ ⟨h.1, hHS h.2⟩
  have hdouble1 : ∑ h : H, ∑ k : kernelSubgroup J, steinbergChar F n (h.1 * k.1) =
      (Fintype.card (kernelSubgroup J) : ℂ) * ∑ h : H, steinbergChar F n h.1 := by
    rw [Finset.sum_comm]
    have hinner : ∀ k : kernelSubgroup J,
        ∑ h : H, steinbergChar F n (h.1 * k.1) = ∑ h : H, steinbergChar F n h.1 := fun k =>
      Fintype.sum_equiv (Equiv.mulRight (⟨k.1, hKH k.2⟩ : H)) _ _ fun _ => rfl
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hdouble1] at hdouble0
  have hK_ne : (Fintype.card (kernelSubgroup J) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (mul_eq_zero.mp hdouble0).resolve_left hK_ne

/-- **Unconditional Parabolic Tensor-Product Steinberg Vanishing (`RESULT-1.md`, lines 66–77):**
For EVERY finite field `F` and ALL partitions `lam, ν ⊢ n` with `lam₁ + ν₁ ≥ n + 2`,
`⟨π_lam · π_ν, St_G⟩_G = 0`. -/
theorem parabolic_tensor_steinberg_zero {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (lam ν : Part n) (hsum : n + 2 ≤ lam.firstRow + ν.firstRow) :
    charInner (fun g => permCharFlag F n lam g * permCharFlag F n ν g) (steinbergChar F n) = 0 := by
  rw [charInner_perm_mul]
  have hinner : ∀ (fl₁ : FlagOfType F n lam) (fl₂ : FlagOfType F n ν),
      ∑ h : commonStab fl₁ fl₂, star (steinbergChar F n h.1) = 0 := by
    intro fl₁ fl₂
    simp_rw [star_steinbergChar]
    obtain ⟨hn, hdim⟩ := dim_inter_firstSubspace hsum fl₁ fl₂
    let J := fl₁.firstSubspace hn ⊓ fl₂.firstSubspace hn
    exact steinberg_subgroup_sum_zero J hdim (commonStab fl₁ fl₂)
      (kernelSubgroup_le_commonStab fl₁ fl₂ hn)
      (commonStab_le_stabJ_inter fl₁ fl₂ hn)
  simp_rw [hinner]
  simp

/-! ### Unipotent Character Steinberg Vanishing via Inverse Kostka Expansion (`RESULT-1.md`, lines 78–80) -/

/-- Asymmetric unipotent tensor-product Steinberg vanishing (`RESULT-1.md`, lines 59–80):
given Young's rule `π_lam = ∑_ρ K_{ρ, lam} U^ρ`, for ALL `μ, κ ⊢ n` with `μ₁ + κ₁ ≥ n + 2`,
`⟨U^μ · U^κ, St_G⟩_G = 0`. -/
theorem unipotent_tensor_steinberg_zero_asym {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (U : Part n → GLn F n → ℂ)
    (hYoung : ∀ lam : Part n, ∀ g : GLn F n,
      permCharFlag F n lam g = ∑ ρ : Part n, (Part.kostka ρ lam : ℂ) * U ρ g)
    (μ κ : Part n) (hsum : n + 2 ≤ μ.firstRow + κ.firstRow) :
    charInner (fun g => U μ g * U κ g) (steinbergChar F n) = 0 := by
  have hU_exp : ∀ η : Part n, ∀ g : GLn F n,
      U η g = ∑ lam ∈ Finset.univ.filter (fun lam : Part n => Part.Dominates lam η),
        ((Part.invKostka lam η : ℤ) : ℂ) * permCharFlag F n lam g := by
    intro η g
    have hfun := Part.inverse_kostka_expansion (M := ℂ)
      (fun lam => permCharFlag F n lam g) (fun ρ => U ρ g)
      (fun lam => by
        rw [hYoung lam g]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        simp [zsmul_eq_mul])
      η
    rw [hfun]
    refine Finset.sum_congr rfl fun lam _ => ?_
    simp [zsmul_eq_mul]
  have hprod : (fun g => U μ g * U κ g) =
      fun g =>
        ∑ lam ∈ Finset.univ.filter (fun lam : Part n => Part.Dominates lam μ),
        ∑ ν ∈ Finset.univ.filter (fun ν : Part n => Part.Dominates ν κ),
          (((Part.invKostka lam μ : ℤ) : ℂ) * ((Part.invKostka ν κ : ℤ) : ℂ)) *
            (permCharFlag F n lam g * permCharFlag F n ν g) := by
    funext g
    rw [hU_exp μ g, hU_exp κ g, Finset.sum_mul]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    ring
  rw [hprod, charInner_sum_left]
  refine Finset.sum_eq_zero fun lam hlam => ?_
  rw [charInner_sum_left]
  refine Finset.sum_eq_zero fun ν hν => ?_
  rw [charInner_smul_left]
  have hdom1 : Part.Dominates lam μ := (Finset.mem_filter.mp hlam).2
  have hdom2 : Part.Dominates ν κ := (Finset.mem_filter.mp hν).2
  have h1 : μ.firstRow ≤ lam.firstRow := by simpa [Part.firstRow] using hdom1 1
  have h2 : κ.firstRow ≤ ν.firstRow := by simpa [Part.firstRow] using hdom2 1
  rw [parabolic_tensor_steinberg_zero lam ν (by omega), mul_zero]

/-- **Theorem 1, Vanishing Clause (`RESULT-1.md`, lines 57–80):**
For EVERY finite field `F` and EVERY `μ ⊢ n` with `μ₁ > ⌈n/2⌉`,
`⟨U^μ · U^μ, St_G⟩_G = 0`. -/
theorem unipotent_square_steinberg_zero {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (U : Part n → GLn F n → ℂ)
    (hYoung : ∀ lam : Part n, ∀ g : GLn F n,
      permCharFlag F n lam g = ∑ ρ : Part n, (Part.kostka ρ lam : ℂ) * U ρ g)
    (μ : Part n) (hμ : ceilHalf n < μ.firstRow) :
    charInner (fun g => U μ g * U μ g) (steinbergChar F n) = 0 :=
  unipotent_tensor_steinberg_zero_asym U hYoung μ μ
    (by have := two_mul_ge_add_two_of_gt_ceilHalf hμ; omega)

end LetellierNam
