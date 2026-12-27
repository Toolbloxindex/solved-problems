module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.FinGroupCharZero
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.SimpleModule.Isotypic

/-!
# Core Definitions and Character Completeness Engine

This module formalizes:
1. Verbatim definitions from Alexander Moretó, *Alperin's Main Problem of Block Theory*
   (`arXiv:2605.11988v3`, pp. 6–7):
   - `Irr G`: the set of complex irreducible characters of a group `G`, together with
     proofs of equivalence with arbitrary finite-dimensional complex representations
     (`mem_Irr_iff_exists_rep`) and with simple objects of `FDRep ℂ G`
     (`mem_Irr_iff_exists_fdRep`).
   - `IrrX G X`: the subset `{χ ∈ Irr G | ∃ x ∈ X, χ x ≠ 0}`.
   - `IsPicky p P x`: `x ∈ P` and `P` is the unique Sylow `p`-subgroup containing `x`.
   - `MoretoConjecture24`, `MoretoConjecture24_solvable`, and `MoretoConjecture25`,
     with `moretoConjecture25_imp_24`.
2. Matrix-representation helpers (`repOfMatrix`, `char_repOfMatrix`) and group-isomorphism
   invariance (`card_IrrX_congr`).
3. The **Character Completeness Engine** (`Irr_eq_range_of_sum_sq_eq_card` and
   `card_IrrX_of_complete_orthonormal`): for any finite group `G`, any finite orthonormal
   family of complex irreducible representations whose squared degrees sum to `|G|`
   exhausts `Irr G`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators MonoidAlgebra

namespace MoretoPicky

/-! ### 1. Complex Irreducible Characters, Picky Elements, and Moretó's Conjectures -/

/-- The set of complex irreducible characters of a group `G`, realized via finite-dimensional
irreducible representations on `Fin n → ℂ`. -/
def Irr (G : Type*) [Group G] : Set (G → ℂ) :=
  {χ | ∃ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)), ρ.IsIrreducible ∧ χ = ρ.character}

/-- For a subset `X ⊆ G`, `IrrX G X` is the set of complex irreducible characters of `G`
that are nonzero at some element of `X`. -/
def IrrX (G : Type*) [Group G] (X : Set G) : Set (G → ℂ) :=
  {χ ∈ Irr G | ∃ x ∈ X, χ x ≠ 0}

/-- A `p`-element `x` is *picky* in `P ∈ Syl_p(G)` if `x ∈ P` and `P` is the unique Sylow
`p`-subgroup of `G` containing `x`. -/
def IsPicky (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] (P : Sylow p G) (x : G) : Prop :=
  x ∈ P ∧ ∀ Q : Sylow p G, x ∈ Q → Q = P

/-- Every picky element in `P ∈ Syl_p(G)` is a `p`-element (its order is a power of `p`). -/
theorem IsPicky.orderOf_eq_prime_pow {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {P : Sylow p G} {x : G} (hx : IsPicky p P x) :
    ∃ k : ℕ, orderOf x = p ^ k := by
  have hP : IsPGroup p (P : Subgroup G) := P.isPGroup
  rcases hP ⟨x, hx.1⟩ with ⟨k, hk⟩
  have hord : orderOf x = orderOf (⟨x, hx.1⟩ : P) := Subgroup.orderOf_coe ⟨x, hx.1⟩
  have hdvd : orderOf x ∣ p ^ k := by
    rw [hord]
    exact orderOf_dvd_of_pow_eq_one hk
  rcases (Nat.dvd_prime_pow Fact.out).mp hdvd with ⟨k₁, _, hk₁⟩
  exact ⟨k₁, hk₁⟩

/-- The degree of a character `χ : G → ℂ`, extracted as a natural number from `χ 1`. -/
def charDeg {G : Type*} [Group G] (χ : G → ℂ) : ℕ :=
  Nat.floor (χ 1).re

theorem charDeg_of_rep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    charDeg ρ.character = Module.finrank ℂ V := by
  simp [charDeg, Representation.char_one]

/-- The Sylow normalizer `N_G(P)` as a subgroup of `G`. -/
abbrev sylowNormalizer {p : ℕ} {G : Type*} [Group G] (P : Sylow p G) : Subgroup G :=
  Subgroup.normalizer (P : Subgroup G)

/-- Lift a subset `X ⊆ G` into `N_G(P)` via preimage along the subgroup inclusion. -/
def liftToNormalizer {p : ℕ} {G : Type*} [Group G] (P : Sylow p G) (X : Set G) :
    Set (sylowNormalizer P) :=
  Subtype.val ⁻¹' X

/-- Verbatim statement of Moretó's Conjecture 2.4 (`arXiv:2605.11988v3`, p. 7):
for every finite group `G`, prime `p`, `P ∈ Syl_p(G)`, and subset `X ⊆ P` of picky elements,
`|Irr_X(G)| = |Irr_X(N_G(P))|`. -/
def MoretoConjecture24 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (p : ℕ) [Fact p.Prime]
    (P : Sylow p G) (X : Set G),
    (∀ x ∈ X, IsPicky p P x) →
    Nat.card (IrrX G X) = Nat.card (IrrX (sylowNormalizer P) (liftToNormalizer P X))

/-- Solvable restriction of Moretó's Conjecture 2.4. -/
def MoretoConjecture24_solvable : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G] (p : ℕ) [Fact p.Prime]
    (P : Sylow p G) (X : Set G),
    (∀ x ∈ X, IsPicky p P x) →
    Nat.card (IrrX G X) = Nat.card (IrrX (sylowNormalizer P) (liftToNormalizer P X))

/-- Verbatim statement of Moretó's Conjecture 2.5 (`arXiv:2605.11988v3`, p. 7):
there exists a bijection `Irr_X(G) ≃ Irr_X(N_G(P))` preserving degree `p`-parts, fields of
character values at every `x ∈ X`, and individual supports on `X`. -/
def MoretoConjecture25 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (p : ℕ) [Fact p.Prime]
    (P : Sylow p G) (X : Set G) (hX : ∀ x ∈ X, IsPicky p P x),
    ∃ e : IrrX G X ≃ IrrX (sylowNormalizer P) (liftToNormalizer P X),
      ∀ χ : IrrX G X,
        (charDeg χ.1).factorization p = (charDeg (e χ).1).factorization p ∧
        ∀ (x : G) (hx : x ∈ X),
          let xN : sylowNormalizer P := ⟨x, Subgroup.le_normalizer (hX x hx).1⟩
          IntermediateField.adjoin ℚ ({χ.1 x} : Set ℂ) =
            IntermediateField.adjoin ℚ ({(e χ).1 xN} : Set ℂ) ∧
          (χ.1 x ≠ 0 ↔ (e χ).1 xN ≠ 0)

theorem moretoConjecture24_imp_solvable :
    MoretoConjecture24 → MoretoConjecture24_solvable :=
  fun h G _ _ _ p _ P X hX => h G p P X hX

theorem moretoConjecture25_imp_24 :
    MoretoConjecture25 → MoretoConjecture24 := by
  intro h G _ _ p _ P X hX
  obtain ⟨e, _⟩ := h G p P X hX
  exact Nat.card_congr e

/-! ### 2. Transport of Representations, Equivalence with `FDRep`, and Matrix Representations -/

/-- Transport a representation along a `ℂ`-linear equivalence. -/
def transportRep {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (e : V ≃ₗ[ℂ] W) :
    Representation ℂ G W where
  toFun g := e.conj (ρ g)
  map_one' := by ext w; simp
  map_mul' g₁ g₂ := by ext w; simp [LinearEquiv.conj_apply]

/-- The tautological representation equivalence between `ρ` and `transportRep ρ e`. -/
def transportRepEquiv {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (e : V ≃ₗ[ℂ] W) :
    ρ.Equiv (transportRep ρ e) where
  toLinearEquiv := e
  isIntertwining' g := by ext v; simp [transportRep, LinearEquiv.conj_apply]

theorem transportRep_isIrreducible {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (e : V ≃ₗ[ℂ] W)
    [hρ : ρ.IsIrreducible] : (transportRep ρ e).IsIrreducible := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule] at hρ ⊢
  let φ : ρ.asModule ≃ₗ[ℂ[G]] (transportRep ρ e).asModule :=
    LinearEquiv.ofLinearMap
      (Representation.IntertwiningMap.equivLinearMapAsModule ρ (transportRep ρ e)
        (transportRepEquiv ρ e).toIntertwiningMap)
      (Representation.IntertwiningMap.equivLinearMapAsModule (transportRep ρ e) ρ
        (transportRepEquiv ρ e).symm.toIntertwiningMap)
      (by ext w; exact e.apply_symm_apply w)
      (by ext v; exact e.symm_apply_apply v)
  exact IsSimpleModule.congr φ.symm

theorem transportRep_char {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (e : V ≃ₗ[ℂ] W) :
    (transportRep ρ e).character = ρ.character :=
  (Representation.char_iso (transportRepEquiv ρ e)).symm

/-- `χ ∈ Irr G` iff `χ` is the character of some finite-dimensional irreducible complex
representation in an arbitrary universe `u`. -/
theorem mem_Irr_iff_exists_rep.{u} {G : Type*} [Group G] {χ : G → ℂ} :
    χ ∈ Irr G ↔
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
        (ρ : Representation ℂ G V), ρ.IsIrreducible ∧ χ = ρ.character := by
  constructor
  · rintro ⟨n, ρ, hρ, rfl⟩
    let e : (Fin n → ℂ) ≃ₗ[ℂ] ULift.{u} (Fin n → ℂ) := ULift.moduleEquiv.symm
    have : ρ.IsIrreducible := hρ
    exact ⟨ULift.{u} (Fin n → ℂ), inferInstance, inferInstance, inferInstance,
      transportRep ρ e, transportRep_isIrreducible ρ e, (transportRep_char ρ e).symm⟩
  · rintro ⟨V, _, _, _, ρ, hρ, rfl⟩
    have : ρ.IsIrreducible := hρ
    let b := Module.finBasis ℂ V
    let e : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := b.equivFun
    exact ⟨Module.finrank ℂ V, transportRep ρ e, transportRep_isIrreducible ρ e,
      (transportRep_char ρ e).symm⟩

/-- Build a `Representation ℂ G (α → ℂ)` from a group homomorphism into matrices. -/
def repOfMatrix {G α : Type*} [Group G] [Fintype α] [DecidableEq α]
    (M : G →* Matrix α α ℂ) : Representation ℂ G (α → ℂ) where
  toFun g := Matrix.toLin' (M g)
  map_one' := by
    ext v i
    simp
  map_mul' g₁ g₂ := by
    ext v i
    simp [Matrix.toLin'_mul]

@[simp]
theorem char_repOfMatrix {G α : Type*} [Group G] [Fintype α] [DecidableEq α]
    (M : G →* Matrix α α ℂ) (g : G) :
    (repOfMatrix M).character g = Matrix.trace (M g) := by
  simp [Representation.character, repOfMatrix]

theorem trace_mem_Irr_of_isIrreducible.{u} {G : Type*} {α : Type u} [Group G]
    [Fintype α] [DecidableEq α]
    (M : G →* Matrix α α ℂ) (hM : (repOfMatrix M).IsIrreducible) :
    (fun g => Matrix.trace (M g)) ∈ Irr G := by
  rw [mem_Irr_iff_exists_rep.{u}]
  refine ⟨α → ℂ, inferInstance, inferInstance, inferInstance, repOfMatrix M, hM, ?_⟩
  ext g
  exact (char_repOfMatrix M g).symm

/-- Pull back a representation along a group isomorphism. -/
def pullbackRep {G H V : Type*} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    (e : G ≃* H) (ρ : Representation ℂ H V) : Representation ℂ G V :=
  ρ.comp e.toMonoidHom

theorem pullbackRep_isIrreducible {G H V : Type*} [Group G] [Group H] [AddCommGroup V]
    [Module ℂ V] (e : G ≃* H) (ρ : Representation ℂ H V) [hρ : ρ.IsIrreducible] :
    (pullbackRep e ρ).IsIrreducible := by
  let iso : Subrepresentation (pullbackRep e ρ) ≃o Subrepresentation ρ :=
    { toFun := fun W =>
        { toSubmodule := W.toSubmodule
          apply_mem_toSubmodule := fun h v hv => by
            have := W.apply_mem_toSubmodule (e.symm h) hv
            simpa [pullbackRep] using this }
      invFun := fun W =>
        { toSubmodule := W.toSubmodule
          apply_mem_toSubmodule := fun g v hv => W.apply_mem_toSubmodule (e g) hv }
      left_inv := fun W => by cases W; rfl
      right_inv := fun W => by cases W; rfl
      map_rel_iff' := Iff.rfl }
  exact iso.isSimpleOrder_iff.mpr hρ

theorem mem_Irr_comp_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) {χ : H → ℂ} :
    χ ∈ Irr H → (fun g => χ (e g)) ∈ Irr G := by
  rintro ⟨n, ρ, hρ, rfl⟩
  have : ρ.IsIrreducible := hρ
  exact ⟨n, pullbackRep e ρ, pullbackRep_isIrreducible e ρ, rfl⟩

/-- `|Irr_X(G)|` is invariant under group isomorphisms. -/
theorem card_IrrX_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (X : Set G) :
    Nat.card (IrrX G X) = Nat.card (IrrX H (e '' X)) := by
  refine Nat.card_congr
    { toFun := fun ⟨χ, hχIrr, hχX⟩ =>
        ⟨fun h => χ (e.symm h), mem_Irr_comp_mulEquiv e.symm hχIrr,
          by rcases hχX with ⟨x, hxX, hne⟩; exact ⟨e x, ⟨x, hxX, rfl⟩, by simpa using hne⟩⟩
      invFun := fun ⟨ψ, hψIrr, hψX⟩ =>
        ⟨fun g => ψ (e g), mem_Irr_comp_mulEquiv e hψIrr,
          by rcases hψX with ⟨_, ⟨x, hxX, rfl⟩, hne⟩; exact ⟨x, hxX, hne⟩⟩
      left_inv := fun ⟨χ, _, _⟩ => by ext g; simp
      right_inv := fun ⟨ψ, _, _⟩ => by ext h; simp }

/-! ### 3. Character Inner Product, Irreducibility Criterion, and Completeness Engine -/

/-- The character inner product `⟨f, h⟩_G = |G|⁻¹ ∑_{g ∈ G} f(g) h(g⁻¹)`. -/
def charInner {G : Type*} [Group G] [Fintype G] (f h : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g : G, f g * h g⁻¹

theorem charInner_symm {G : Type*} [Group G] [Fintype G] (f h : G → ℂ) :
    charInner f h = charInner h f := by
  simp only [charInner]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ (fun g => ?_)
  simp [mul_comm]

/-- A finite-dimensional complex representation of a finite group is irreducible iff its
intertwining endomorphism algebra is 1-dimensional. -/
theorem isIrreducible_iff_finrank_intertwiningMap_eq_one {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ρ.IsIrreducible ↔ Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) = 1 := by
  constructor
  · intro h
    have : ρ.IsIrreducible := h
    exact Representation.IsIrreducible.finrank_intertwiningMap_self ρ
  · intro hdim
    rw [Representation.irreducible_iff_isSimpleModule_asModule]
    have : NeZero (Nat.card G : ℂ) := ⟨by
      rw [Nat.card_eq_fintype_card, Nat.cast_ne_zero]
      exact Fintype.card_ne_zero⟩
    have hEnd : Module.finrank ℂ (Module.End ℂ[G] ρ.asModule) = 1 := by
      rw [← (Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ).finrank_eq, hdim]
    have hNontriv : Nontrivial ρ.asModule := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have : Subsingleton (Module.End ℂ[G] ρ.asModule) := inferInstance
      have h0 : Module.finrank ℂ (Module.End ℂ[G] ρ.asModule) = 0 :=
        Module.finrank_zero_of_subsingleton
      omega
    rw [isSimpleModule_iff]
    refine ⟨fun S => ?_⟩
    by_cases hSbot : S = ⊥
    · exact Or.inl hSbot
    · right
      by_contra hStop
      obtain ⟨T, hST⟩ := MonoidAlgebra.Submodule.exists_isCompl S
      have hTbot : T ≠ ⊥ := by
        intro hT
        have htop := hST.sup_eq_top
        rw [hT, sup_bot_eq] at htop
        exact hStop htop
      let pS : Module.End ℂ[G] ρ.asModule := S.subtype.comp (S.projectionOnto T hST)
      have h1ne : (1 : Module.End ℂ[G] ρ.asModule) ≠ 0 := by
        intro h10
        obtain ⟨v, hv⟩ := exists_ne (0 : ρ.asModule)
        have := congrArg (fun f : Module.End ℂ[G] ρ.asModule => f v) h10
        exact hv (by simpa using this)
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero'
        (1 : Module.End ℂ[G] ρ.asModule) h1ne).mp hEnd pS
      obtain ⟨s, hsS, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSbot
      have hpSs : pS s = s := by
        simp [pS, Submodule.projectionOnto_apply_of_mem_left hST hsS]
      have hcs : c • s = s := by
        have := congrArg (fun f : Module.End ℂ[G] ρ.asModule => f s) hc
        simpa [hpSs] using this
      have hc1 : c = 1 := by
        have hsub0 : (c - 1) • s = 0 := by
          rw [sub_smul, one_smul, hcs, sub_self]
        rcases smul_eq_zero.mp hsub0 with h0 | h0
        · exact sub_eq_zero.mp h0
        · exact (hs0 h0).elim
      obtain ⟨t, htT, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hTbot
      have hpSt : pS t = 0 := by
        simp [pS, Submodule.projectionOnto_apply_of_mem_right hST htT]
      have hct : c • t = 0 := by
        have := congrArg (fun f : Module.End ℂ[G] ρ.asModule => f t) hc
        simpa [hpSt] using this
      rw [hc1, one_smul] at hct
      exact ht0 hct

/-- Norm-one criterion for irreducibility of a finite-dimensional complex representation. -/
theorem isIrreducible_iff_charInner_self_eq_one {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ρ.IsIrreducible ↔ charInner ρ.character ρ.character = 1 := by
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card, Nat.cast_ne_zero]
    exact Fintype.card_ne_zero)
  rw [isIrreducible_iff_finrank_intertwiningMap_eq_one, charInner,
    Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  exact ⟨fun h => by simp [h], fun h => by exact_mod_cast h⟩

/-- Equivalence of `Irr G` with `CategoryTheory.Simple` objects of `FDRep.{0} ℂ G` for finite `G`. -/
theorem mem_Irr_iff_exists_fdRep {G : Type} [Group G] [Fintype G] {χ : G → ℂ} :
    χ ∈ Irr G ↔ ∃ V : FDRep.{0} ℂ G, CategoryTheory.Simple V ∧ χ = V.character := by
  have : NeZero (Nat.card G : ℂ) := ⟨by
    rw [Nat.card_eq_fintype_card, Nat.cast_ne_zero]
    exact Fintype.card_ne_zero⟩
  have hnorm : ∀ (V : FDRep.{0} ℂ G),
      CategoryTheory.Simple V ↔ Representation.IsIrreducible V.ρ := by
    intro V
    rw [FDRep.simple_iff_char_is_norm_one, isIrreducible_iff_charInner_self_eq_one, charInner]
    have hcard : (Nat.card G : ℂ) ≠ 0 := NeZero.ne _
    change (∑ g : G, Representation.character V.ρ g * Representation.character V.ρ g⁻¹ =
        (Nat.card G : ℂ)) ↔
      (Nat.card G : ℂ)⁻¹ *
        ∑ g : G, Representation.character V.ρ g * Representation.character V.ρ g⁻¹ = 1
    constructor
    · intro h; rw [h, inv_mul_cancel₀ hcard]
    · intro h
      have := congrArg ((Nat.card G : ℂ) * ·) h
      simpa [mul_inv_cancel_left₀ hcard] using this
  constructor
  · rintro ⟨n, ρ, hρ, rfl⟩
    refine ⟨FDRep.of ρ, (hnorm (FDRep.of ρ)).mpr hρ, rfl⟩
  · rintro ⟨V, hV, rfl⟩
    rw [mem_Irr_iff_exists_rep.{0}]
    exact ⟨V.V, inferInstance, inferInstance, inferInstance, V.ρ, (hnorm V).mp hV, rfl⟩

/-- Orthogonality of distinct irreducible characters. -/
theorem charInner_eq_zero_of_ne {G V W : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [ρ.IsIrreducible] [σ.IsIrreducible] (hne : ρ.character ≠ σ.character) :
    charInner ρ.character σ.character = 0 := by
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card, Nat.cast_ne_zero]
    exact Fintype.card_ne_zero)
  have hno : ¬ Nonempty (σ.Equiv ρ) := by
    rintro ⟨e⟩
    exact hne (Representation.char_iso e).symm
  simpa [charInner, hno] using Representation.char_orthonormal ρ σ

/-- Orthogonality implies distinctness of irreducible characters. -/
theorem char_ne_of_charInner_eq_zero {G V W : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [hρ : ρ.IsIrreducible] (h0 : charInner ρ.character σ.character = 0) :
    ρ.character ≠ σ.character := by
  intro heq
  rw [← heq] at h0
  have h1 := (isIrreducible_iff_charInner_self_eq_one ρ).mp hρ
  rw [h1] at h0
  exact one_ne_zero h0

/-! #### Regular representation and the sum-of-squares upper bound -/

section SumOfSquares

variable {G : Type*} [Group G] [Fintype G]

/-- The left regular representation on `ℂ[G]`. -/
private abbrev regRep (G : Type*) [Group G] : Representation ℂ G ℂ[G] :=
  Representation.ofModule' (k := ℂ) (G := G) ℂ[G]

private theorem regRep_character [DecidableEq G] (g : G) :
    (regRep G).character g = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  let b : Module.Basis G ℂ ℂ[G] := MonoidAlgebra.basis G ℂ
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have hentry : ∀ x : G,
      LinearMap.toMatrix b b ((regRep G) g) x x = if g = 1 then 1 else 0 := by
    intro x
    rw [LinearMap.toMatrix_apply]
    have hact : ((regRep G) g) (b x) = MonoidAlgebra.single (g * x) (1 : ℂ) := by
      change (MonoidAlgebra.single g (1 : ℂ)) * (MonoidAlgebra.single x (1 : ℂ)) =
        MonoidAlgebra.single (g * x) (1 : ℂ)
      rw [MonoidAlgebra.single_mul_single, mul_one]
    rw [hact]
    change (MonoidAlgebra.single (g * x) (1 : ℂ)).coeff x = if g = 1 then 1 else 0
    rw [MonoidAlgebra.coeff_single]
    by_cases hg : g = 1
    · subst hg; simp
    · simp [hg]
  simp_rw [Matrix.diag_apply, hentry]
  by_cases hg : g = 1 <;> simp [hg]

omit [Group G] in
private theorem finrank_groupAlgebra :
    Module.finrank ℂ ℂ[G] = Fintype.card G := by
  let b : Module.Basis G ℂ ℂ[G] := MonoidAlgebra.basis G ℂ
  rw [Module.finrank_eq_card_basis b]

private theorem finrank_hom_asModule_groupAlgebra {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    Module.finrank ℂ (ρ.asModule →ₗ[ℂ[G]] ℂ[G]) = Module.finrank ℂ V := by
  classical
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card, Nat.cast_ne_zero]
    exact Fintype.card_ne_zero)
  have h1 : Module.finrank ℂ (Representation.IntertwiningMap ρ (regRep G)) =
      Module.finrank ℂ V := by
    have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ (regRep G)
    simp_rw [regRep_character] at h
    have hsum : ∑ g : G, (if g = 1 then (Fintype.card G : ℂ) else 0) * ρ.character g⁻¹ =
        (Fintype.card G : ℂ) * (Module.finrank ℂ V : ℂ) := by
      rw [Finset.sum_eq_single (1 : G)]
      · simp
      · intro g _ hg; simp [hg]
      · intro h1; exact (h1 (Finset.mem_univ 1)).elim
    rw [hsum, Nat.card_eq_fintype_card] at h
    have hne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul] at h
    exact_mod_cast h.symm
  -- `regRep G` has `asModule` equal to `ℂ[G]` with the same `ℂ[G]`-module action.
  let eReg : (regRep G).asModule ≃ₗ[ℂ[G]] ℂ[G] :=
    { toFun := (regRep G).asModuleEquiv
      invFun := (regRep G).asModuleEquiv.symm
      left_inv := (regRep G).asModuleEquiv.left_inv
      right_inv := (regRep G).asModuleEquiv.right_inv
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        let x0 : ℂ[G] := (regRep G).asModuleEquiv x
        change ((regRep G).asAlgebraHom r) x0 = r * x0
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => simp [map_add, add_mul, ha, hb]
        | single g c =>
          simp only [Representation.asAlgebraHom_single, LinearMap.smul_apply,
            regRep, Representation.ofModule']
          change c • (MonoidAlgebra.single g (1 : ℂ) * x0) = MonoidAlgebra.single g c * x0
          rw [← smul_mul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one] }
  let eHom : Representation.IntertwiningMap ρ (regRep G) ≃ₗ[ℂ] (ρ.asModule →ₗ[ℂ[G]] ℂ[G]) :=
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ (regRep G)).trans
      { toFun := fun f => eReg.toLinearMap.comp f
        invFun := fun f => eReg.symm.toLinearMap.comp f
        left_inv := fun f => by ext x; rfl
        right_inv := fun f => by ext x; rfl
        map_add' := fun _ _ => by ext x; rfl
        map_smul' := fun _ _ => by ext x; rfl }
  rw [← eHom.finrank_eq, h1]

/-- For an irreducible representation `ρ` on `V`, the isotypic component of `ρ.asModule` inside
`ℂ[G]` has `ℂ`-dimension `(finrank ℂ V)^2`. -/
private theorem finrank_isotypicComponent_groupAlgebra {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible] :
    Module.finrank ℂ (isotypicComponent ℂ[G] ℂ[G] ρ.asModule) = (Module.finrank ℂ V) ^ 2 := by
  have : NeZero (Nat.card G : ℂ) := ⟨by
    rw [Nat.card_eq_fintype_card, Nat.cast_ne_zero]
    exact Fintype.card_ne_zero⟩
  have : IsSimpleModule ℂ[G] ρ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hρ
  set C : Submodule ℂ[G] ℂ[G] := isotypicComponent ℂ[G] ℂ[G] ρ.asModule
  have : IsSemisimpleModule ℂ[G] C := inferInstance
  have : FiniteDimensional ℂ ℂ[G] :=
    Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  have : Module.Finite ℂ[G] C := by
    have : FiniteDimensional ℂ C := inferInstance
    exact Module.Finite.of_restrictScalars_finite ℂ ℂ[G] C
  have hIso : IsIsotypicOfType ℂ[G] C ρ.asModule :=
    IsIsotypicOfType.isotypicComponent ℂ[G] ℂ[G] ρ.asModule
  obtain ⟨k, ⟨eC⟩⟩ := hIso.linearEquiv_fun
  -- Every `ℂ[G]`-linear map `ρ.asModule →ₗ[ℂ[G]] ℂ[G]` lands in `C`.
  have hrange : ∀ f : ρ.asModule →ₗ[ℂ[G]] ℂ[G], LinearMap.range f ≤ C := by
    intro f
    rcases LinearMap.injective_or_eq_zero f with hinj | hzero
    · have eRan : LinearMap.range f ≃ₗ[ℂ[G]] ρ.asModule := (LinearEquiv.ofInjective f hinj).symm
      exact le_sSup ⟨eRan⟩
    · rw [hzero, LinearMap.range_zero]; exact bot_le
  let e1 : (ρ.asModule →ₗ[ℂ[G]] ℂ[G]) ≃ₗ[ℂ] (ρ.asModule →ₗ[ℂ[G]] C) :=
    { toFun := fun f => f.codRestrict C (fun x => hrange f ⟨x, rfl⟩)
      invFun := fun f => C.subtype.comp f
      left_inv := fun f => by ext x; rfl
      right_inv := fun f => by ext x; rfl
      map_add' := fun _ _ => by ext x; rfl
      map_smul' := fun _ _ => by ext x; rfl }
  let e2 : (ρ.asModule →ₗ[ℂ[G]] C) ≃ₗ[ℂ] (ρ.asModule →ₗ[ℂ[G]] (Fin k → ρ.asModule)) :=
    { toFun := fun f => eC.toLinearMap.comp f
      invFun := fun f => eC.symm.toLinearMap.comp f
      left_inv := fun f => by ext x; simp
      right_inv := fun f => by ext x; simp
      map_add' := fun _ _ => by ext x; simp
      map_smul' := fun c f => by
        ext x i
        change (eC.restrictScalars ℂ (c • f x)) i = c • (eC (f x)) i
        rw [(eC.restrictScalars ℂ).map_smul c (f x)]
        rfl }
  let e3 : (ρ.asModule →ₗ[ℂ[G]] (Fin k → ρ.asModule)) ≃ₗ[ℂ]
      (Fin k → (ρ.asModule →ₗ[ℂ[G]] ρ.asModule)) :=
    { toFun := fun f i => (LinearMap.proj i).comp f
      invFun := fun F => LinearMap.pi F
      left_inv := fun f => by ext x i; rfl
      right_inv := fun F => by ext i x; rfl
      map_add' := fun _ _ => by ext i x; rfl
      map_smul' := fun _ _ => by ext i x; rfl }
  have hEnd1 : Module.finrank ℂ (ρ.asModule →ₗ[ℂ[G]] ρ.asModule) = 1 := by
    rw [← (Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ).finrank_eq]
    exact Representation.IsIrreducible.finrank_intertwiningMap_self ρ
  have : Module.Finite ℂ (ρ.asModule →ₗ[ℂ[G]] ρ.asModule) :=
    Module.finite_of_finrank_eq_succ hEnd1
  have hk : k = Module.finrank ℂ V := by
    have hfin := (e1.trans (e2.trans e3)).finrank_eq
    rw [finrank_hom_asModule_groupAlgebra, Module.finrank_pi_fintype] at hfin
    simp [hEnd1] at hfin
    exact hfin.symm
  have hC_dim : Module.finrank ℂ C = k * Module.finrank ℂ V := by
    have eC_C : C ≃ₗ[ℂ] (Fin k → ρ.asModule) := eC.restrictScalars ℂ
    have : Module.Finite ℂ ρ.asModule := Module.Finite.equiv ρ.asModuleEquiv.symm
    rw [eC_C.finrank_eq, Module.finrank_pi_fintype]
    have hV : Module.finrank ℂ ρ.asModule = Module.finrank ℂ V := ρ.asModuleEquiv.finrank_eq
    simp [hV]
  rw [hC_dim, hk, sq]

private theorem isotypicComponent_mem_isotypicComponents {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible] :
    isotypicComponent ℂ[G] ℂ[G] ρ.asModule ∈ isotypicComponents ℂ[G] ℂ[G] := by
  have : NeZero (Nat.card G : ℂ) := ⟨by
    rw [Nat.card_eq_fintype_card, Nat.cast_ne_zero]
    exact Fintype.card_ne_zero⟩
  have : IsSimpleModule ℂ[G] ρ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hρ
  have hNontriv : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[G] ρ.asModule
  have hpos : 0 < Module.finrank ℂ (ρ.asModule →ₗ[ℂ[G]] ℂ[G]) := by
    rw [finrank_hom_asModule_groupAlgebra]
    have hNtV : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
    exact @Module.finrank_pos ℂ V _ _ _ _ _ _ _ hNtV
  have : Module.Finite ℂ (ρ.asModule →ₗ[ℂ[G]] ℂ[G]) := by
    have : FiniteDimensional ℂ ℂ[G] := Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
    have : Module.Finite ℂ ρ.asModule := Module.Finite.equiv ρ.asModuleEquiv.symm
    let inc : (ρ.asModule →ₗ[ℂ[G]] ℂ[G]) →ₗ[ℂ] (ρ.asModule →ₗ[ℂ] ℂ[G]) :=
      { toFun := fun f => f.restrictScalars ℂ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective inc := fun f g h => by
      ext x a
      exact congrArg (fun u : ℂ[G] => u.coeff a) (LinearMap.congr_fun h x)
    exact Module.Finite.of_injective inc hinj
  obtain ⟨f, hf0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp hpos
  have hinj : Function.Injective f := (LinearMap.injective_or_eq_zero f).resolve_right hf0
  let e : LinearMap.range f ≃ₗ[ℂ[G]] ρ.asModule := (LinearEquiv.ofInjective f hinj).symm
  exact ⟨LinearMap.range f, IsSimpleModule.congr e, e.isotypicComponent_eq.symm⟩

private theorem char_eq_of_isotypicComponent_eq {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [hρ : ρ.IsIrreducible] [hσ : σ.IsIrreducible]
    (hEq : isotypicComponent ℂ[G] ℂ[G] ρ.asModule = isotypicComponent ℂ[G] ℂ[G] σ.asModule) :
    ρ.character = σ.character := by
  have : NeZero (Nat.card G : ℂ) := ⟨by
    rw [Nat.card_eq_fintype_card, Nat.cast_ne_zero]
    exact Fintype.card_ne_zero⟩
  have : IsSimpleModule ℂ[G] ρ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hρ
  have : IsSimpleModule ℂ[G] σ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule σ).mp hσ
  obtain ⟨S, hSsimp, hSeq⟩ := isotypicComponent_mem_isotypicComponents ρ
  have hSle : S ≤ isotypicComponent ℂ[G] ℂ[G] σ.asModule := by
    rw [← hEq, hSeq]; exact S.le_isotypicComponent
  have : IsSimpleModule ℂ[G] S := hSsimp
  obtain ⟨e1⟩ := isIsotypicOfType_submodule_iff.mp
    (IsIsotypicOfType.isotypicComponent ℂ[G] ℂ[G] ρ.asModule) S
    (by rw [hSeq]; exact S.le_isotypicComponent)
  obtain ⟨e2⟩ := isIsotypicOfType_submodule_iff.mp
    (IsIsotypicOfType.isotypicComponent ℂ[G] ℂ[G] σ.asModule) S hSle
  let eMod : ρ.asModule ≃ₗ[ℂ[G]] σ.asModule := e1.symm.trans e2
  let fInt := (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ).symm eMod.toLinearMap
  let fEquiv : ρ.Equiv σ :=
    { toLinearEquiv := eMod.restrictScalars ℂ
      isIntertwining' := fInt.isIntertwining' }
  exact Representation.char_iso fEquiv

private theorem finrank_biSup_eq_sum_of_sSupIndep {α : Type*} [DecidableEq α]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (s : Finset α) (f : α → Submodule ℂ V)
    (hinj : Set.InjOn f (s : Set α)) (hind : sSupIndep (f '' (s : Set α))) :
    Module.finrank ℂ (⨆ a ∈ s, f a : Submodule ℂ V) = ∑ a ∈ s, Module.finrank ℂ (f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ht_inj : Set.InjOn f (t : Set α) := hinj.mono (by simp)
    have ht_ind : sSupIndep (f '' (t : Set α)) :=
      hind.mono (Set.image_mono (by simp))
    have hdisj : Disjoint (f a) (⨆ b ∈ t, f b) := by
      have h1 := hind (Set.mem_image_of_mem f (Finset.mem_insert_self a t))
      have hsub : (⨆ b ∈ t, f b) ≤ sSup ((f '' ↑(insert a t)) \ {f a}) := by
        refine iSup₂_le fun b hb => le_sSup ?_
        refine ⟨Set.mem_image_of_mem f (Finset.mem_insert_of_mem hb), ?_⟩
        intro hfa
        have hba : b = a := hinj (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self a t) hfa
        exact hat (hba ▸ hb)
      exact h1.mono_right hsub
    rw [Finset.iSup_insert, Finset.sum_insert hat]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (f a) (⨆ b ∈ t, f b)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
    rw [hadd, ih ht_inj ht_ind]

/-- Helper choosing a witnessing irreducible representation for any `χ ∈ Irr G` without
dependent casts. -/
private def chooseIrrRep {χ : G → ℂ} (h : χ ∈ Irr G) :
    Σ n : ℕ, {ρ : Representation ℂ G (Fin n → ℂ) // ρ.IsIrreducible ∧ χ = ρ.character} :=
  ⟨h.choose, ⟨h.choose_spec.choose, h.choose_spec.choose_spec⟩⟩

/-- Sum-of-squares upper bound for any finite set of complex irreducible characters of a finite
group `G`. -/
theorem sum_sq_charDeg_le_card (S : Finset (G → ℂ)) (hS : ∀ χ ∈ S, χ ∈ Irr G) :
    ∑ χ ∈ S, (charDeg χ) ^ 2 ≤ Fintype.card G := by
  classical
  have : NeZero (Nat.card G : ℂ) := ⟨by
    rw [Nat.card_eq_fintype_card, Nat.cast_ne_zero]
    exact Fintype.card_ne_zero⟩
  have : FiniteDimensional ℂ ℂ[G] := Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  let isoMod : {χ : G → ℂ // χ ∈ S} → Submodule ℂ[G] ℂ[G] := fun χ =>
    isotypicComponent ℂ[G] ℂ[G] (chooseIrrRep (hS χ.1 χ.2)).2.1.asModule
  let isoVec : {χ : G → ℂ // χ ∈ S} → Submodule ℂ ℂ[G] := fun χ =>
    (isoMod χ).restrictScalars ℂ
  have hinj_mod : Function.Injective isoMod := by
    intro χ₁ χ₂ hEq
    have := (chooseIrrRep (hS χ₁.1 χ₁.2)).2.2.1
    have := (chooseIrrRep (hS χ₂.1 χ₂.2)).2.2.1
    have hch := char_eq_of_isotypicComponent_eq
      (chooseIrrRep (hS χ₁.1 χ₁.2)).2.1 (chooseIrrRep (hS χ₂.1 χ₂.2)).2.1 hEq
    rw [← (chooseIrrRep (hS χ₁.1 χ₁.2)).2.2.2, ← (chooseIrrRep (hS χ₂.1 χ₂.2)).2.2.2] at hch
    exact Subtype.ext hch
  have hinj_vec : Function.Injective isoVec := fun χ₁ χ₂ hEq =>
    hinj_mod (by ext x; exact SetLike.ext_iff.mp hEq x)
  have hind_mod : sSupIndep (isoMod '' (Finset.univ : Finset {χ : G → ℂ // χ ∈ S})) := by
    refine (sSupIndep_isotypicComponents ℂ[G] ℂ[G]).mono ?_
    rintro _ ⟨χ, _, rfl⟩
    have := (chooseIrrRep (hS χ.1 χ.2)).2.2.1
    exact isotypicComponent_mem_isotypicComponents (chooseIrrRep (hS χ.1 χ.2)).2.1
  have hind_vec : sSupIndep (isoVec '' (Finset.univ : Finset {χ : G → ℂ // χ ∈ S})) := by
    rintro _ ⟨χ, hχ, rfl⟩
    have hdisj := hind_mod (Set.mem_image_of_mem isoMod hχ)
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have hx2' : x ∈ sSup ((isoMod '' ↑(Finset.univ : Finset {χ : G → ℂ // χ ∈ S})) \ {isoMod χ}) := by
      have hsub : sSup ((isoVec '' ↑(Finset.univ : Finset {χ : G → ℂ // χ ∈ S})) \ {isoVec χ}) ≤
          (sSup ((isoMod '' ↑(Finset.univ : Finset {χ : G → ℂ // χ ∈ S})) \ {isoMod χ})).restrictScalars ℂ := by
        refine sSup_le ?_
        rintro U ⟨⟨ψ, hψ, rfl⟩, hne⟩
        have hne_mod : isoMod ψ ≠ isoMod χ := fun heq =>
          hne (congrArg (Submodule.restrictScalars ℂ) heq)
        have hle : isoMod ψ ≤
            sSup ((isoMod '' ↑(Finset.univ : Finset {χ : G → ℂ // χ ∈ S})) \ {isoMod χ}) :=
          le_sSup ⟨Set.mem_image_of_mem isoMod hψ, hne_mod⟩
        exact fun y hy => hle hy
      exact hsub hx2
    exact Submodule.disjoint_def.mp hdisj x hx1 hx2'
  have hsum_eq : ∑ χ ∈ S, (charDeg χ) ^ 2 =
      ∑ χ : {χ : G → ℂ // χ ∈ S}, Module.finrank ℂ (isoVec χ) := by
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun χ _ => ?_
    have := (chooseIrrRep (hS χ.1 χ.2)).2.2.1
    have h1 : Module.finrank ℂ (isoVec χ) = Module.finrank ℂ (isoMod χ) := rfl
    have hch : χ.1 = (chooseIrrRep (hS χ.1 χ.2)).2.1.character :=
      (chooseIrrRep (hS χ.1 χ.2)).2.2.2
    rw [h1, finrank_isotypicComponent_groupAlgebra (chooseIrrRep (hS χ.1 χ.2)).2.1]
    conv_lhs => rw [hch, charDeg_of_rep]
  rw [hsum_eq, ← finrank_biSup_eq_sum_of_sSupIndep Finset.univ isoVec hinj_vec.injOn hind_vec,
    ← finrank_groupAlgebra (G := G)]
  exact Submodule.finrank_le _

/-- **Master Character Completeness Theorem**:
If `ρ : ∀ i : ι, Representation ℂ G (Fin (d i) → ℂ)` is a finite family of irreducible
representations with pairwise distinct characters whose squared degrees sum to `|G|`,
then `{ (ρ i).character | i ∈ ι } = Irr G`. -/
theorem Irr_eq_range_of_sum_sq_eq_card {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (ρ : ∀ i, Representation ℂ G (Fin (d i) → ℂ))
    (hirr : ∀ i, (ρ i).IsIrreducible)
    (hinj : Function.Injective (fun i => (ρ i).character))
    (hsum : ∑ i : ι, (d i) ^ 2 = Fintype.card G) :
    Irr G = Set.range (fun i => (ρ i).character) := by
  classical
  ext ψ
  constructor
  · intro hψ
    by_contra hnot
    let S : Finset (G → ℂ) := Finset.univ.image (fun i => (ρ i).character)
    have hψ_not_S : ψ ∉ S := by
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
      exact hnot
    have hsub : ∀ χ ∈ insert ψ S, χ ∈ Irr G := by
      intro χ hχ
      rcases Finset.mem_insert.mp hχ with rfl | hχS
      · exact hψ
      · rcases Finset.mem_image.mp hχS with ⟨i, _, rfl⟩
        exact ⟨d i, ρ i, hirr i, rfl⟩
    have hle := sum_sq_charDeg_le_card (insert ψ S) hsub
    rw [Finset.sum_insert hψ_not_S] at hle
    have hSsum : ∑ χ ∈ S, (charDeg χ) ^ 2 = Fintype.card G := by
      rw [Finset.sum_image (fun i _ j _ hij => hinj hij)]
      convert hsum using 2 with i
      rw [charDeg_of_rep, Module.finrank_fin_fun]
    rw [hSsum] at hle
    rcases hψ with ⟨n, σ, hσ, rfl⟩
    have : σ.IsIrreducible := hσ
    have hNt : Nontrivial (Fin n → ℂ) := by
      have : IsSimpleModule ℂ[G] σ.asModule :=
        (Representation.irreducible_iff_isSimpleModule_asModule σ).mp hσ
      have : Nontrivial σ.asModule := IsSimpleModule.nontrivial ℂ[G] σ.asModule
      exact σ.asModuleEquiv.symm.toEquiv.nontrivial
    have hpos : 0 < charDeg σ.character := by
      rw [charDeg_of_rep]
      exact @Module.finrank_pos ℂ (Fin n → ℂ) _ _ _ _ _ _ _ hNt
    have hsq : 1 ≤ (charDeg σ.character) ^ 2 := by nlinarith
    omega
  · rintro ⟨i, rfl⟩
    exact ⟨d i, ρ i, hirr i, rfl⟩

/-- Matrix-family specialization of the Master Character Completeness Theorem, plus the
exact counting formula for `Nat.card (IrrX G X)`. -/
theorem card_IrrX_of_complete_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (M : ∀ i, G →* Matrix (α i) (α i) ℂ)
    (horth : ∀ i j, charInner (fun g => Matrix.trace (M i g)) (fun g => Matrix.trace (M j g)) =
      if i = j then 1 else 0)
    (hsum : ∑ i : ι, (Fintype.card (α i)) ^ 2 = Fintype.card G)
    (X : Set G) :
    Irr G = Set.range (fun i => (fun g => Matrix.trace (M i g))) ∧
    Function.Injective (fun i => (fun g => Matrix.trace (M i g))) ∧
    Nat.card (IrrX G X) = Nat.card {i : ι // ∃ x ∈ X, Matrix.trace (M i x) ≠ 0} := by
  let d : ι → ℕ := fun i => Fintype.card (α i)
  let eα : ∀ i, (α i → ℂ) ≃ₗ[ℂ] (Fin (d i) → ℂ) :=
    fun i => LinearEquiv.funCongrLeft ℂ ℂ (Fintype.equivFin (α i)).symm
  let ρ : ∀ i, Representation ℂ G (Fin (d i) → ℂ) :=
    fun i => transportRep (repOfMatrix (M i)) (eα i)
  have hchar : ∀ i, (ρ i).character = fun g => Matrix.trace (M i g) := by
    intro i
    rw [transportRep_char]
    ext g
    exact char_repOfMatrix (M i) g
  have hirr : ∀ i, (ρ i).IsIrreducible := by
    intro i
    rw [isIrreducible_iff_charInner_self_eq_one, hchar i]
    simpa using horth i i
  have hinj : Function.Injective (fun i => (ρ i).character) := by
    intro i j hij
    by_contra hne
    have h0 := horth i j
    simp only [hne, ↓reduceIte, ← hchar i, ← hchar j] at h0
    have := hirr i
    exact char_ne_of_charInner_eq_zero (ρ i) (ρ j) h0 hij
  have hIrr : Irr G = Set.range (fun i => (fun g => Matrix.trace (M i g))) := by
    have h := Irr_eq_range_of_sum_sq_eq_card d ρ hirr hinj hsum
    simpa [hchar] using h
  have hinj' : Function.Injective (fun i => (fun g => Matrix.trace (M i g))) := by
    simpa [hchar] using hinj
  refine ⟨hIrr, hinj', ?_⟩
  have hmem : ∀ {χ : G → ℂ}, χ ∈ Irr G → ∃ i : ι, (fun g => Matrix.trace (M i g)) = χ := by
    intro χ hχ
    rwa [hIrr] at hχ
  let eEquiv : {i : ι // ∃ x ∈ X, Matrix.trace (M i x) ≠ 0} ≃ IrrX G X :=
    { toFun := fun ⟨i, hi⟩ => ⟨fun g => Matrix.trace (M i g),
        by rw [hIrr]; exact ⟨i, rfl⟩, hi⟩
      invFun := fun ⟨χ, hχIrr, hχX⟩ =>
        ⟨(hmem hχIrr).choose, by
          have heq := (hmem hχIrr).choose_spec
          rcases hχX with ⟨x, hxX, hne⟩
          exact ⟨x, hxX, by rw [congrFun heq x]; exact hne⟩⟩
      left_inv := fun ⟨i, _⟩ => by
        apply Subtype.ext
        apply hinj'
        exact (hmem (by rw [hIrr]; exact ⟨i, rfl⟩)).choose_spec
      right_inv := fun ⟨χ, hχIrr, _⟩ => by
        apply Subtype.ext
        exact (hmem hχIrr).choose_spec }
  exact (Nat.card_congr eEquiv).symm

end SumOfSquares

end MoretoPicky
