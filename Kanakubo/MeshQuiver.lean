module

public import Kanakubo.Adapted
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Repetition Quiver, Path Representation, and Mesh Exactness (Symmetric Type)

This file formalizes §3 of `RESULT-3.md` for an arbitrary symmetric generalized Cartan matrix `A`,
an arbitrary adapted sequence `ι`, an arbitrary seed occurrence `b`, and an arbitrary field `K`:
- `IsEdge`, `Arrow`, `InArrow`: vertices `ℕ × I`, parallel arrows with consistent labels
  `Fin (-a_{ij})`, strict topological ordering `posOf z < posOf v`, nondecreasing layers
  `z.1 ≤ v.1`, and the canonical bijection `inArrowSuccEquivOutArrow` pairing every arrow `γ`
  into `(t + 1, i)` with its outgoing partner `γ*` out of `(t, i)`;
- `QPath`: right-appended paths from `b` to `v`, proved finite at every `v` and empty below
  layer `b.1`;
- `FreeP`, `freeR`, `freeLSucc`, and the mesh ideal `meshSub` (proved equal to the smallest
  arrow-closed family of submodules containing all mesh relations (3));
- `PathRep`: quotient path representation `P_v = FreeP_v ⧸ meshSub_v`, proved finite-dimensional
  at every vertex `v`, vanishing below layer `b.1`, with exact three-term complex
  `P_p →[L_P] M_P(v) →[R_P] P_v` (`ker R_P = range L_P`) and `dim (coker R_P) = w_v`.
-/

@[expose] public section

namespace Kanakubo

open Finset

section Quiver

variable {I : Type*} [DecidableEq I]

/-- Edge relation in the repetition quiver of `(A, ι)`: directed from `z` to `v`. -/
def IsEdge (A : SymmGCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (z v : ℕ × I) : Prop :=
  A.entry v.2 z.2 < 0 ∧ z.1 + offset ι hι v.2 z.2 = v.1

lemma isEdge_posOf_lt {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι)
    {z v : ℕ × I} (he : IsEdge A ι hA.valid z v) :
    posOf ι hA.valid z.1 z.2 < posOf ι hA.valid v.1 v.2 := by
  have hneg' : A.entry z.2 v.2 < 0 := by rw [A.symm]; exact he.1
  have hint := (posOf_interlace hA hneg' z.1).1
  rw [he.2] at hint
  exact hint

lemma isEdge_layer_le {A : SymmGCM I} {ι : ℕ → I} {hι : IsValidSeq ι}
    {z v : ℕ × I} (he : IsEdge A ι hι z v) : z.1 ≤ v.1 := by
  have := he.2
  omega

/-- Outgoing edges from `(tp, i)` to `z` coincide identically with incoming edges from `z`
to `(tp + 1, i)` (uses symmetry of `A` and `p_{ij} + p_{ji} = 1`). -/
lemma isEdge_out_iff_in (A : SymmGCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (tp : ℕ) (i : I) (z : ℕ × I) :
    IsEdge A ι hι (tp, i) z ↔ IsEdge A ι hι z (tp + 1, i) := by
  unfold IsEdge
  dsimp only
  constructor
  · rintro ⟨hneg, hlay⟩
    have hneg' : A.entry i z.2 < 0 := by rw [A.symm]; exact hneg
    have hne : i ≠ z.2 := A.toGCM.ne_of_neg hneg'
    have hsum := offset_add_symm ι hι hne
    exact ⟨hneg', by omega⟩
  · rintro ⟨hneg, hlay⟩
    have hneg' : A.entry z.2 i < 0 := by rw [A.symm]; exact hneg
    have hne : i ≠ z.2 := A.toGCM.ne_of_neg hneg
    have hsum := offset_add_symm ι hι hne
    exact ⟨hneg', by omega⟩

/-- Parallel arrows from `z` to `v`, labeled consistently by `Fin (-a_{v.2, z.2})`. -/
@[ext]
structure Arrow (A : SymmGCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (z v : ℕ × I) where
  edge : IsEdge A ι hι z v
  label : Fin (A.toGCM.mult v.2 z.2)

private lemma arrow_heq {A : SymmGCM I} {ι : ℕ → I} {hι : IsValidSeq ι}
    {z₁ z₂ v : ℕ × I} (hz : z₁ = z₂)
    (a₁ : Arrow A ι hι z₁ v) (a₂ : Arrow A ι hι z₂ v)
    (hlab : a₁.label.val = a₂.label.val) : HEq a₁ a₂ := by
  subst hz
  exact heq_of_eq (Arrow.ext (Fin.ext hlab))

private lemma arrow_heq_dst {A : SymmGCM I} {ι : ℕ → I} {hι : IsValidSeq ι}
    {z v₁ v₂ : ℕ × I} (hv : v₁ = v₂)
    (a₁ : Arrow A ι hι z v₁) (a₂ : Arrow A ι hι z v₂)
    (hlab : a₁.label.val = a₂.label.val) : HEq a₁ a₂ := by
  subst hv
  exact heq_of_eq (Arrow.ext (Fin.ext hlab))

/-- Incoming arrows into `v`, indexed by source color, layer compatibility, and parallel label. -/
@[ext]
structure InArrow (A : SymmGCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (v : ℕ × I) where
  srcColor : I
  adj : A.entry v.2 srcColor < 0
  layerLe : offset ι hι v.2 srcColor ≤ v.1
  label : Fin (A.toGCM.mult v.2 srcColor)

/-- Source vertex of an incoming arrow into `v`. -/
noncomputable def InArrow.src {A : SymmGCM I} {ι : ℕ → I} {hι : IsValidSeq ι} {v : ℕ × I}
    (γ : InArrow A ι hι v) : ℕ × I :=
  (v.1 - offset ι hι v.2 γ.srcColor, γ.srcColor)

lemma InArrow.isEdge {A : SymmGCM I} {ι : ℕ → I} {hι : IsValidSeq ι} {v : ℕ × I}
    (γ : InArrow A ι hι v) : IsEdge A ι hι γ.src v := by
  refine ⟨γ.adj, ?_⟩
  unfold InArrow.src
  dsimp only
  exact Nat.sub_add_cancel γ.layerLe

/-- View an incoming arrow `γ : InArrow v` as an `Arrow γ.src v`. -/
noncomputable def InArrow.toArrow {A : SymmGCM I} {ι : ℕ → I} {hι : IsValidSeq ι} {v : ℕ × I}
    (γ : InArrow A ι hι v) : Arrow A ι hι γ.src v :=
  ⟨γ.isEdge, γ.label⟩

/-- Canonical outgoing partner `γ* : (tp, i) → γ.src` paired with `γ : γ.src → (tp + 1, i)`. -/
noncomputable def InArrow.pair {A : SymmGCM I} {ι : ℕ → I} {hι : IsValidSeq ι}
    {tp : ℕ} {i : I} (γ : InArrow A ι hι (tp + 1, i)) :
    Arrow A ι hι (tp, i) γ.src :=
  ⟨(isEdge_out_iff_in A ι hι tp i γ.src).mpr γ.isEdge,
    γ.label.cast (A.mult_symm i γ.srcColor)⟩

noncomputable instance instDecidableEqInArrow (A : SymmGCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (v : ℕ × I) : DecidableEq (InArrow A ι hι v) :=
  Classical.decEq _

/-- `InArrow A ι hι v` is finite (equivalent to a sigma over adjacent colors and parallel labels). -/
noncomputable def inArrowEquivSigma (A : SymmGCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (v : ℕ × I) :
    InArrow A ι hι v ≃
      Σ j : {j : I // A.entry v.2 j < 0 ∧ offset ι hι v.2 j ≤ v.1}, Fin (A.toGCM.mult v.2 j.1) where
  toFun γ := ⟨⟨γ.srcColor, γ.adj, γ.layerLe⟩, γ.label⟩
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeInArrow [Fintype I] (A : SymmGCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (v : ℕ × I) : Fintype (InArrow A ι hι v) :=
  letI := Classical.decPred (fun j : I => A.entry v.2 j < 0 ∧ offset ι hι v.2 j ≤ v.1)
  Fintype.ofEquiv _ (inArrowEquivSigma A ι hι v).symm

/-- Canonical bijection between `InArrow v` and all arrows `(z, δ : Arrow z v)` into `v`. -/
noncomputable def inArrowEquivArrow (A : SymmGCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (v : ℕ × I) :
    InArrow A ι hι v ≃ Σ z : ℕ × I, Arrow A ι hι z v where
  toFun γ := ⟨γ.src, γ.toArrow⟩
  invFun p :=
    ⟨p.1.2, p.2.edge.1, by have := p.2.edge.2; omega, p.2.label⟩
  left_inv γ := by
    ext <;> rfl
  right_inv p := by
    rcases p with ⟨⟨tz, j⟩, ⟨⟨hneg, hlay⟩, lab⟩⟩
    dsimp only at hneg hlay
    have htz : v.1 - offset ι hι v.2 j = tz := by omega
    refine Sigma.ext (Prod.ext htz rfl) ?_
    exact arrow_heq (z₁ := (v.1 - offset ι hι v.2 j, j)) (z₂ := (tz, j)) (Prod.ext htz rfl) _ _ rfl

/-- Canonical bijection between `InArrow (tp + 1, i)` and ALL outgoing arrows out of `(tp, i)`. -/
noncomputable def inArrowSuccEquivOutArrow (A : SymmGCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (tp : ℕ) (i : I) :
    InArrow A ι hι (tp + 1, i) ≃ Σ u : ℕ × I, Arrow A ι hι (tp, i) u where
  toFun γ := ⟨γ.src, γ.pair⟩
  invFun p :=
    let he : IsEdge A ι hι p.1 (tp + 1, i) := (isEdge_out_iff_in A ι hι tp i p.1).mp p.2.edge
    ⟨p.1.2, he.1, by have := he.2; omega, p.2.label.cast (A.mult_symm p.1.2 i)⟩
  left_inv γ := by
    apply InArrow.ext
    · rfl
    · apply heq_of_eq
      ext
      rfl
  right_inv p := by
    rcases p with ⟨⟨tu, j⟩, ⟨hed, lab⟩⟩
    have he : IsEdge A ι hι (tu, j) (tp + 1, i) := (isEdge_out_iff_in A ι hι tp i (tu, j)).mp hed
    have hlay := he.2
    dsimp only at hlay
    have htu : tp + 1 - offset ι hι i j = tu := by omega
    refine Sigma.ext (Prod.ext htu rfl) ?_
    exact arrow_heq_dst (v₁ := (tp + 1 - offset ι hι i j, j)) (v₂ := (tu, j)) (Prod.ext htu rfl) _ _ rfl

/-- Induction principle reducing any incoming arrow `δ : Arrow z v` to `γ.toArrow`. -/
lemma arrow_rec_inArrow {A : SymmGCM I} {ι : ℕ → I} {hι : IsValidSeq ι} {v : ℕ × I}
    {P : ∀ z, Arrow A ι hι z v → Prop}
    (h : ∀ γ : InArrow A ι hι v, P γ.src γ.toArrow) :
    ∀ {z} (δ : Arrow A ι hι z v), P z δ := by
  intro z δ
  have hp := (inArrowEquivArrow A ι hι v).apply_symm_apply ⟨z, δ⟩
  set γ := (inArrowEquivArrow A ι hι v).symm ⟨z, δ⟩
  exact (show (fun p : Σ u, Arrow A ι hι u v => P p.1 p.2) ⟨z, δ⟩ from hp ▸ h γ)

/-- Induction principle reducing any outgoing arrow `δ : Arrow (tp, i) u` to `γ.pair`. -/
lemma arrow_rec_outArrow {A : SymmGCM I} {ι : ℕ → I} {hι : IsValidSeq ι} {tp : ℕ} {i : I}
    {P : ∀ u, Arrow A ι hι (tp, i) u → Prop}
    (h : ∀ γ : InArrow A ι hι (tp + 1, i), P γ.src γ.pair) :
    ∀ {u} (δ : Arrow A ι hι (tp, i) u), P u δ := by
  intro u δ
  have hp := (inArrowSuccEquivOutArrow A ι hι tp i).apply_symm_apply ⟨u, δ⟩
  set γ := (inArrowSuccEquivOutArrow A ι hι tp i).symm ⟨u, δ⟩
  exact (show (fun p : Σ w, Arrow A ι hι (tp, i) w => P p.1 p.2) ⟨u, δ⟩ from hp ▸ h γ)

/-- Weighted sum over `InArrow v` written as a sum over colors `j : I`. -/
lemma sum_inArrow [Fintype I] (A : SymmGCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (v : ℕ × I) (f : ℕ × I → ℕ) :
    (∑ γ : InArrow A ι hι v, f γ.src) =
      ∑ j : I, if A.entry v.2 j < 0 ∧ offset ι hι v.2 j ≤ v.1 then
        A.toGCM.mult v.2 j * f (v.1 - offset ι hι v.2 j, j)
      else 0 := by
  classical
  rw [← Equiv.sum_comp (inArrowEquivSigma A ι hι v).symm]
  rw [Fintype.sum_sigma]
  simp only [inArrowEquivSigma, Equiv.coe_fn_symm_mk, InArrow.src,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun x => x.1) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro j hj
    exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

end Quiver

section PathsAndMesh

variable {I : Type*} [DecidableEq I]

/-- Right-appended paths from seed `b` to vertex `v` in the repetition quiver of `(A, ι)`. -/
inductive QPath (A : SymmGCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (b : ℕ × I) : ℕ × I → Type _
  | nil : QPath A ι hι b b
  | snoc {z v : ℕ × I} (q : QPath A ι hι b z) (δ : Arrow A ι hι z v) : QPath A ι hι b v

lemma QPath.snoc_inj_sigma {A : SymmGCM I} {ι : ℕ → I} {hι : IsValidSeq ι} {b z₁ z₂ v : ℕ × I}
    {q₁ : QPath A ι hι b z₁} {q₂ : QPath A ι hι b z₂}
    {δ₁ : Arrow A ι hι z₁ v} {δ₂ : Arrow A ι hι z₂ v}
    (h : QPath.snoc q₁ δ₁ = QPath.snoc q₂ δ₂) :
    (⟨z₁, δ₁⟩ : Σ u, Arrow A ι hι u v) = ⟨z₂, δ₂⟩ := by
  cases h
  rfl

lemma QPath.posOf_le {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι)
    {b v : ℕ × I} (q : QPath A ι hA.valid b v) :
    posOf ι hA.valid b.1 b.2 ≤ posOf ι hA.valid v.1 v.2 := by
  induction q with
  | nil => exact le_refl _
  | snoc _ δ ih => exact le_trans ih (le_of_lt (isEdge_posOf_lt hA δ.edge))

lemma QPath.layer_le {A : SymmGCM I} {ι : ℕ → I} {hι : IsValidSeq ι}
    {b v : ℕ × I} (q : QPath A ι hι b v) : b.1 ≤ v.1 := by
  induction q with
  | nil => exact le_refl _
  | snoc _ δ ih => exact le_trans ih (isEdge_layer_le δ.edge)

lemma QPath.isEmpty_of_posOf_lt {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι)
    {b v : ℕ × I} (hlt : posOf ι hA.valid v.1 v.2 < posOf ι hA.valid b.1 b.2) :
    IsEmpty (QPath A ι hA.valid b v) :=
  ⟨fun q => not_le_of_gt hlt (QPath.posOf_le hA q)⟩

lemma QPath.isEmpty_of_layer_lt {A : SymmGCM I} {ι : ℕ → I} {hι : IsValidSeq ι}
    {b v : ℕ × I} (hlt : v.1 < b.1) : IsEmpty (QPath A ι hι b v) :=
  ⟨fun q => not_le_of_gt hlt (QPath.layer_le q)⟩

lemma QPath.eq_nil {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι)
    {b : ℕ × I} (q : QPath A ι hA.valid b b) : q = QPath.nil := by
  cases q with
  | nil => rfl
  | snoc q' δ =>
    exfalso
    have h1 := QPath.posOf_le hA q'
    have h2 := isEdge_posOf_lt hA δ.edge
    omega

/-- At the seed vertex `b`, there is only the length-0 path `nil`. -/
def qpathEquivUnit {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I) :
    QPath A ι hA.valid b b ≃ Unit where
  toFun _ := ()
  invFun _ := QPath.nil
  left_inv q := (QPath.eq_nil hA q).symm
  right_inv _ := rfl

/-- Every path space `QPath A ι hA.valid b v` is finite (by strong induction on `posOf v`). -/
lemma qpath_finite [Fintype I] {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I) :
    ∀ v : ℕ × I, Finite (QPath A ι hA.valid b v) := by
  intro v
  suffices h : ∀ n : ℕ, ∀ w : ℕ × I, posOf ι hA.valid w.1 w.2 = n →
      Finite (QPath A ι hA.valid b w) from h _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    by_cases hwb : w = b
    · subst hwb
      exact Finite.of_equiv Unit (qpathEquivUnit hA w).symm
    · have : ∀ γ : InArrow A ι hA.valid w, Finite (QPath A ι hA.valid b γ.src) := fun γ =>
        ih (posOf ι hA.valid γ.src.1 γ.src.2) (by rw [← hw]; exact isEdge_posOf_lt hA γ.isEdge)
          γ.src rfl
      refine Finite.of_surjective
        (fun p : Σ γ : InArrow A ι hA.valid w, QPath A ι hA.valid b γ.src =>
          QPath.snoc p.2 p.1.toArrow) ?_
      intro q
      cases q with
      | nil => exact absurd rfl hwb
      | @snoc z _ q' δ =>
        revert q'
        refine arrow_rec_inArrow (v := w)
          (P := fun z δ => ∀ q' : QPath A ι hA.valid b z,
            ∃ p : Σ γ : InArrow A ι hA.valid w, QPath A ι hA.valid b γ.src,
              QPath.snoc p.2 p.1.toArrow = QPath.snoc q' δ) ?_ δ
        intro γ q'
        exact ⟨⟨γ, q'⟩, rfl⟩

/-- Free `K`-vector space spanned by paths from `b` to `v`. -/
abbrev FreeP (A : SymmGCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (b : ℕ × I)
    (K : Type*) [Field K] (v : ℕ × I) :=
  QPath A ι hι b v →₀ K

/-- Middle direct-sum space `M_{FreeP}(v) = ⨁_{γ : z → v} FreeP z`. -/
abbrev FreeM (A : SymmGCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (b : ℕ × I)
    (K : Type*) [Field K] (v : ℕ × I) :=
  ∀ γ : InArrow A ι hι v, FreeP A ι hι b K γ.src

variable (K : Type*) [Field K]

lemma freeP_finite [Fintype I] {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι)
    (b v : ℕ × I) : Module.Finite K (FreeP A ι hA.valid b K v) := by
  have : Finite (QPath A ι hA.valid b v) := qpath_finite hA b v
  have : Fintype (QPath A ι hA.valid b v) := Fintype.ofFinite _
  exact Module.Finite.of_basis (Finsupp.basisSingleOne)

lemma freeP_subsingleton_of_posOf_lt {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι)
    {b v : ℕ × I} (hlt : posOf ι hA.valid v.1 v.2 < posOf ι hA.valid b.1 b.2) :
    Subsingleton (FreeP A ι hA.valid b K v) := by
  have : IsEmpty (QPath A ι hA.valid b v) := QPath.isEmpty_of_posOf_lt hA hlt
  infer_instance

lemma freeP_subsingleton_of_layer_lt (A : SymmGCM I) {ι : ℕ → I} {hι : IsValidSeq ι}
    {b v : ℕ × I} (hlt : v.1 < b.1) : Subsingleton (FreeP A ι hι b K v) := by
  have : IsEmpty (QPath A ι hι b v) := QPath.isEmpty_of_layer_lt hlt
  infer_instance

/-- Linear map on free path spaces induced by appending a single arrow `δ : z → v`. -/
noncomputable def freeArrow {A : SymmGCM I} {ι : ℕ → I} {hι : IsValidSeq ι} {b z v : ℕ × I}
    (δ : Arrow A ι hι z v) :
    FreeP A ι hι b K z →ₗ[K] FreeP A ι hι b K v :=
  Finsupp.lmapDomain K K (fun q => QPath.snoc q δ)

lemma freeArrow_single {A : SymmGCM I} {ι : ℕ → I} {hι : IsValidSeq ι} {b z v : ℕ × I}
    (δ : Arrow A ι hι z v) (q : QPath A ι hι b z) (c : K) :
    freeArrow K δ (Finsupp.single q c) = Finsupp.single (QPath.snoc q δ) c :=
  Finsupp.mapDomain_single

section FreeMaps

variable [Fintype I]

/-- Incoming summation map `R_{FreeP} : FreeM v →ₗ[K] FreeP v`. -/
noncomputable def freeR (A : SymmGCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (b v : ℕ × I) :
    FreeM A ι hι b K v →ₗ[K] FreeP A ι hι b K v where
  toFun f := ∑ γ : InArrow A ι hι v, freeArrow K γ.toArrow (f γ)
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum]

lemma freeR_apply_single {A : SymmGCM I} {ι : ℕ → I} {hι : IsValidSeq ι} {b v : ℕ × I}
    (γ : InArrow A ι hι v) (x : FreeP A ι hι b K γ.src) :
    freeR K A ι hι b v (Pi.single (M := fun γ' : InArrow A ι hι v => FreeP A ι hι b K γ'.src) γ x) =
      freeArrow K γ.toArrow x := by
  change (∑ γ' : InArrow A ι hι v,
    freeArrow K γ'.toArrow (Pi.single (M := fun γ' : InArrow A ι hι v => FreeP A ι hι b K γ'.src) γ x γ')) = _
  rw [Finset.sum_eq_single γ]
  · simp
  · intro γ' _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ γ) h

/-- Evaluating `freeR v f` at a path `snoc q γ.toArrow` recovers `(f γ) q`. -/
lemma freeR_apply_snoc {A : SymmGCM I} {ι : ℕ → I} {hι : IsValidSeq ι} {b v : ℕ × I}
    (f : FreeM A ι hι b K v) (γ : InArrow A ι hι v) (q : QPath A ι hι b γ.src) :
    freeR K A ι hι b v f (QPath.snoc q γ.toArrow) = f γ q := by
  change (∑ γ' : InArrow A ι hι v, freeArrow K γ'.toArrow (f γ')) (QPath.snoc q γ.toArrow) = f γ q
  rw [Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_single γ]
  · unfold freeArrow
    change Finsupp.mapDomain (fun q' => QPath.snoc q' γ.toArrow) (f γ) (QPath.snoc q γ.toArrow) = _
    apply Finsupp.mapDomain_apply_of_injective
    intro q₁ q₂ h
    cases h
    rfl
  · intro γ' _ hne
    unfold freeArrow
    change Finsupp.mapDomain (fun q' => QPath.snoc q' γ'.toArrow) (f γ') (QPath.snoc q γ.toArrow) = 0
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨q', hq'⟩
    have hsig := QPath.snoc_inj_sigma hq'
    exact hne ((inArrowEquivArrow A ι hι v).injective hsig)
  · intro h; exact absurd (Finset.mem_univ γ) h

/-- For every `v ≠ b`, `freeR v : FreeM v →ₗ[K] FreeP v` is bijective (last-arrow decomposition). -/
lemma freeR_bijective {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι)
    (b : ℕ × I) {v : ℕ × I} (hne : v ≠ b) :
    Function.Bijective (freeR K A ι hA.valid b v) := by
  constructor
  · intro f g hfg
    ext γ q
    have h := congrArg (fun x : FreeP A ι hA.valid b K v => x (QPath.snoc q γ.toArrow)) hfg
    simpa only [freeR_apply_snoc] using h
  · intro y
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add x₁ x₂ h₁ h₂ =>
      rcases h₁ with ⟨f₁, rfl⟩
      rcases h₂ with ⟨f₂, rfl⟩
      exact ⟨f₁ + f₂, map_add _ _ _⟩
    | single q c =>
      cases q with
      | nil => exact absurd rfl hne
      | @snoc z _ q' δ =>
        revert q'
        refine arrow_rec_inArrow (v := v)
          (P := fun z δ => ∀ q' : QPath A ι hA.valid b z,
            ∃ f, freeR K A ι hA.valid b v f = Finsupp.single (QPath.snoc q' δ) c) ?_ δ
        intro γ q'
        refine ⟨Pi.single (M := fun γ' : InArrow A ι hA.valid v => FreeP A ι hA.valid b K γ'.src)
          γ (Finsupp.single q' c), ?_⟩
        rw [freeR_apply_single, freeArrow_single]

/-- Free outgoing map `L_{FreeP} : FreeP (tp, i) →ₗ[K] FreeM (tp + 1, i)` collecting `γ*`. -/
noncomputable def freeLSucc (A : SymmGCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (b : ℕ × I)
    (tp : ℕ) (i : I) :
    FreeP A ι hι b K (tp, i) →ₗ[K] FreeM A ι hι b K (tp + 1, i) where
  toFun x γ := freeArrow K γ.pair x
  map_add' x y := by ext γ q; simp
  map_smul' c x := by ext γ q; simp

/-- Submodule of `FreeM v` generated by `im L_{FreeP}` (0 at first occurrences `v.1 = 0`). -/
noncomputable def LFreeSub (A : SymmGCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (b : ℕ × I) :
    (v : ℕ × I) → Submodule K (FreeM A ι hι b K v)
  | (0, _) => ⊥
  | (tp + 1, i) => LinearMap.range (freeLSucc K A ι hι b tp i)

/-- The mesh element `∑_{γ : z → (tp + 1, i)} γ (γ* q)` in `FreeP (tp + 1, i)` (`RESULT-3.md` (3)). -/
noncomputable def meshElem {A : SymmGCM I} {ι : ℕ → I} {hι : IsValidSeq ι} {b : ℕ × I}
    {tp : ℕ} {i : I} (q : QPath A ι hι b (tp, i)) : FreeP A ι hι b K (tp + 1, i) :=
  ∑ γ : InArrow A ι hι (tp + 1, i),
    Finsupp.single (QPath.snoc (QPath.snoc q γ.pair) γ.toArrow) (1 : K)

lemma meshElem_eq_freeR_freeL {A : SymmGCM I} {ι : ℕ → I} {hι : IsValidSeq ι} {b : ℕ × I}
    {tp : ℕ} {i : I} (q : QPath A ι hι b (tp, i)) :
    meshElem K q = freeR K A ι hι b (tp + 1, i) (freeLSucc K A ι hι b tp i (Finsupp.single q 1)) := by
  unfold meshElem freeR freeLSucc
  apply Finset.sum_congr rfl
  intro γ _
  change Finsupp.single (QPath.snoc (QPath.snoc q γ.pair) γ.toArrow) (1 : K) =
    freeArrow K γ.toArrow (freeArrow K γ.pair (Finsupp.single q 1))
  rw [freeArrow_single, freeArrow_single]

/-- The mesh-relation submodule `meshSub v ≤ FreeP v`, constructed by strong recursion on `posOf v`.
Below we prove it equals the exact two-sided mesh ideal generated by (3). -/
noncomputable def meshSub {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I)
    (v : ℕ × I) : Submodule K (FreeP A ι hA.valid b K v) :=
  if _hv : v = b then ⊥
  else
    let J : Submodule K (FreeM A ι hA.valid b K v) :=
      Submodule.pi Set.univ (fun γ : InArrow A ι hA.valid v => meshSub hA b γ.src)
    Submodule.map (freeR K A ι hA.valid b v) (J ⊔ LFreeSub K A ι hA.valid b v)
termination_by posOf ι hA.valid v.1 v.2
decreasing_by exact isEdge_posOf_lt hA γ.isEdge

/-- Product submodule `J_v = ⨁_{γ : z → v} meshSub z ≤ FreeM v`. -/
noncomputable def meshSubM {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b v : ℕ × I) :
    Submodule K (FreeM A ι hA.valid b K v) :=
  Submodule.pi Set.univ (fun γ : InArrow A ι hA.valid v => meshSub K hA b γ.src)

lemma meshSub_seed {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I) :
    meshSub K hA b b = ⊥ := by
  rw [meshSub]
  simp

lemma meshSub_ne {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I)
    {v : ℕ × I} (hne : v ≠ b) :
    meshSub K hA b v =
      Submodule.map (freeR K A ι hA.valid b v)
        (meshSubM K hA b v ⊔ LFreeSub K A ι hA.valid b v) := by
  rw [meshSub, dite_eq_right hne]
  rfl

/-- `meshSub` is closed under appending any arrow `δ : z → v`. -/
lemma meshSub_arrow_closed {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I)
    {z v : ℕ × I} (δ : Arrow A ι hA.valid z v) :
    Submodule.map (freeArrow K δ) (meshSub K hA b z) ≤ meshSub K hA b v := by
  by_cases hvb : v = b
  · subst hvb
    have : Subsingleton (FreeP A ι hA.valid v K z) :=
      freeP_subsingleton_of_posOf_lt K hA (isEdge_posOf_lt hA δ.edge)
    intro y hy
    rcases hy with ⟨x, _, rfl⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, map_zero]
    exact Submodule.zero_mem _
  · refine arrow_rec_inArrow (v := v)
      (P := fun z δ => Submodule.map (freeArrow K δ) (meshSub K hA b z) ≤ meshSub K hA b v) ?_ δ
    intro γ
    rw [meshSub_ne K hA b hvb]
    rintro y ⟨x, hx, rfl⟩
    refine ⟨Pi.single (M := fun γ' : InArrow A ι hA.valid v => FreeP A ι hA.valid b K γ'.src) γ x,
      Submodule.mem_sup_left ?_, freeR_apply_single K γ x⟩
    intro γ' _
    by_cases heq : γ' = γ
    · subst heq; simp [hx]
    · simp [Pi.single_eq_of_ne heq]

/-- Every mesh relation (3) belongs to `meshSub (tp + 1, i)`. -/
lemma meshElem_mem_meshSub {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I)
    {tp : ℕ} {i : I} (q : QPath A ι hA.valid b (tp, i)) :
    meshElem K q ∈ meshSub K hA b (tp + 1, i) := by
  by_cases hvb : (tp + 1, i) = b
  · exfalso
    have h1 := QPath.posOf_le hA q
    rw [← hvb] at h1
    dsimp only at h1
    have h2 := posOf_lt_succ ι hA.valid tp i
    omega
  · rw [meshSub_ne K hA b hvb, meshElem_eq_freeR_freeL]
    exact ⟨freeLSucc K A ι hA.valid b tp i (Finsupp.single q 1),
      Submodule.mem_sup_right ⟨Finsupp.single q 1, rfl⟩, rfl⟩

/-- Minimality: `meshSub` is the smallest arrow-closed family of submodules containing all mesh
elements (3), i.e., the exact two-sided mesh ideal. -/
theorem meshSub_le_of_closed_mesh {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I)
    (N : ∀ v : ℕ × I, Submodule K (FreeP A ι hA.valid b K v))
    (h_arrow : ∀ {z v : ℕ × I} (δ : Arrow A ι hA.valid z v),
      Submodule.map (freeArrow K δ) (N z) ≤ N v)
    (h_mesh : ∀ {tp : ℕ} {i : I} (q : QPath A ι hA.valid b (tp, i)),
      meshElem K q ∈ N (tp + 1, i)) :
    ∀ v : ℕ × I, meshSub K hA b v ≤ N v := by
  intro v
  suffices h : ∀ n : ℕ, ∀ w : ℕ × I, posOf ι hA.valid w.1 w.2 = n →
      meshSub K hA b w ≤ N w from h _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    by_cases hwb : w = b
    · subst hwb
      rw [meshSub_seed]
      exact bot_le
    · rw [meshSub_ne K hA b hwb, Submodule.map_sup]
      refine sup_le ?_ ?_
      · rintro y ⟨f, hf, rfl⟩
        change (∑ γ : InArrow A ι hA.valid w, freeArrow K γ.toArrow (f γ)) ∈ N w
        apply Submodule.sum_mem
        intro γ _
        have hle := ih (posOf ι hA.valid γ.src.1 γ.src.2)
          (by rw [← hw]; exact isEdge_posOf_lt hA γ.isEdge) γ.src rfl
        exact h_arrow γ.toArrow ⟨f γ, hle (hf γ trivial), rfl⟩
      · rcases w with ⟨tw, i⟩
        cases tw with
        | zero =>
          simp [LFreeSub]
        | succ tp =>
          rintro y ⟨f, ⟨x, rfl⟩, rfl⟩
          induction x using Finsupp.induction_linear with
          | zero => simp
          | add x₁ x₂ h₁ h₂ =>
            rw [map_add, map_add]
            exact Submodule.add_mem _ h₁ h₂
          | single q c =>
            have h1 : Finsupp.single q c = c • Finsupp.single q (1 : K) := by
              rw [Finsupp.smul_single, smul_eq_mul, mul_one]
            rw [h1, map_smul, map_smul, ← meshElem_eq_freeR_freeL]
            exact Submodule.smul_mem _ c (h_mesh q)

end FreeMaps

end PathsAndMesh

section PathRepresentation

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (K : Type*) [Field K]

/-- The mesh-quotient path representation `P_v = FreeP_v ⧸ meshSub_v` (`RESULT-3.md` §3). -/
def PathRep {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b v : ℕ × I) : Type _ :=
  FreeP A ι hA.valid b K v ⧸ meshSub K hA b v

noncomputable instance pathRep_addCommGroup {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι)
    (b v : ℕ × I) : AddCommGroup (PathRep K hA b v) :=
  inferInstanceAs (AddCommGroup (FreeP A ι hA.valid b K v ⧸ meshSub K hA b v))

noncomputable instance pathRep_module {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι)
    (b v : ℕ × I) : Module K (PathRep K hA b v) :=
  inferInstanceAs (Module K (FreeP A ι hA.valid b K v ⧸ meshSub K hA b v))

/-- Quotient projection `FreeP v →ₗ[K] PathRep v`. -/
noncomputable def pathRepMk {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b v : ℕ × I) :
    FreeP A ι hA.valid b K v →ₗ[K] PathRep K hA b v :=
  (meshSub K hA b v).mkQ

lemma pathRepMk_surjective {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b v : ℕ × I) :
    Function.Surjective (pathRepMk K hA b v) :=
  Submodule.Quotient.mk_surjective (meshSub K hA b v)

lemma pathRepMk_eq_zero {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b v : ℕ × I)
    (x : FreeP A ι hA.valid b K v) :
    pathRepMk K hA b v x = 0 ↔ x ∈ meshSub K hA b v :=
  Submodule.Quotient.mk_eq_zero (meshSub K hA b v)

/-- Middle direct sum `M_P(v) = ⨁_{γ : z → v} P_z`. -/
abbrev M_P {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b v : ℕ × I) :=
  ∀ γ : InArrow A ι hA.valid v, PathRep K hA b γ.src

instance pathRep_finite {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b v : ℕ × I) :
    Module.Finite K (PathRep K hA b v) := by
  have := freeP_finite K hA b v
  exact inferInstanceAs (Module.Finite K (FreeP A ι hA.valid b K v ⧸ meshSub K hA b v))

lemma pathRep_subsingleton_of_posOf_lt {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι)
    {b v : ℕ × I} (hlt : posOf ι hA.valid v.1 v.2 < posOf ι hA.valid b.1 b.2) :
    Subsingleton (PathRep K hA b v) := by
  have := freeP_subsingleton_of_posOf_lt K hA hlt
  exact ⟨fun x y => by
    obtain ⟨x', rfl⟩ := pathRepMk_surjective K hA b v x
    obtain ⟨y', rfl⟩ := pathRepMk_surjective K hA b v y
    rw [Subsingleton.elim x' y']⟩

lemma pathRep_subsingleton_of_layer_lt {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι)
    {b v : ℕ × I} (hlt : v.1 < b.1) : Subsingleton (PathRep K hA b v) := by
  have := freeP_subsingleton_of_layer_lt K A (hι := hA.valid) hlt
  exact ⟨fun x y => by
    obtain ⟨x', rfl⟩ := pathRepMk_surjective K hA b v x
    obtain ⟨y', rfl⟩ := pathRepMk_surjective K hA b v y
    rw [Subsingleton.elim x' y']⟩

/-- Action of an arrow `δ : z → v` on the path representation `P`. -/
noncomputable def P_arrow {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I)
    {z v : ℕ × I} (δ : Arrow A ι hA.valid z v) :
    PathRep K hA b z →ₗ[K] PathRep K hA b v :=
  Submodule.mapQ (meshSub K hA b z) (meshSub K hA b v) (freeArrow K δ)
    (by
      intro x hx
      exact meshSub_arrow_closed K hA b δ ⟨x, hx, rfl⟩)

@[simp]
lemma P_arrow_mk {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I)
    {z v : ℕ × I} (δ : Arrow A ι hA.valid z v) (x : FreeP A ι hA.valid b K z) :
    P_arrow K hA b δ (pathRepMk K hA b z x) = pathRepMk K hA b v (freeArrow K δ x) := rfl

/-- Incoming summation map `R_P(v) : M_P(v) →ₗ[K] P_v` (`RESULT-3.md` eq. (4)). -/
noncomputable def R_P {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b v : ℕ × I) :
    M_P K hA b v →ₗ[K] PathRep K hA b v where
  toFun f := ∑ γ : InArrow A ι hA.valid v, P_arrow K hA b γ.toArrow (f γ)
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum]

/-- Outgoing map `L_P : P_{(tp, i)} →ₗ[K] M_P(tp + 1, i)` (`RESULT-3.md` eq. (4)). -/
noncomputable def L_P_succ {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I)
    (tp : ℕ) (i : I) :
    PathRep K hA b (tp, i) →ₗ[K] M_P K hA b (tp + 1, i) where
  toFun x γ := P_arrow K hA b γ.pair x
  map_add' x y := by ext γ; simp
  map_smul' c x := by ext γ; simp

/-- Quotient projection `FreeM v →ₗ[K] M_P v`. -/
noncomputable def mkM {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b v : ℕ × I) :
    FreeM A ι hA.valid b K v →ₗ[K] M_P K hA b v where
  toFun f γ := pathRepMk K hA b γ.src (f γ)
  map_add' f g := by ext γ; exact map_add (pathRepMk K hA b γ.src) _ _
  map_smul' c f := by ext γ; exact map_smul (pathRepMk K hA b γ.src) _ _

private lemma mkM_surjective {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b v : ℕ × I) :
    Function.Surjective (mkM K hA b v) := by
  intro y
  choose f hf using fun γ => pathRepMk_surjective K hA b γ.src (y γ)
  exact ⟨f, funext hf⟩

private lemma R_P_comp_mkM {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b v : ℕ × I)
    (f : FreeM A ι hA.valid b K v) :
    R_P K hA b v (mkM K hA b v f) = pathRepMk K hA b v (freeR K A ι hA.valid b v f) := by
  change (∑ γ : InArrow A ι hA.valid v, pathRepMk K hA b v (freeArrow K γ.toArrow (f γ))) =
    pathRepMk K hA b v (freeR K A ι hA.valid b v f)
  rw [← map_sum]
  rfl

private lemma L_P_succ_mk {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I)
    (tp : ℕ) (i : I) (x : FreeP A ι hA.valid b K (tp, i)) :
    L_P_succ K hA b tp i (pathRepMk K hA b (tp, i) x) =
      mkM K hA b (tp + 1, i) (freeLSucc K A ι hA.valid b tp i x) := rfl

/-- Complex property `R_P ∘ L_P = 0` at every non-first occurrence. -/
theorem R_P_comp_L_P_succ {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I)
    (tp : ℕ) (i : I) :
    (R_P K hA b (tp + 1, i)).comp (L_P_succ K hA b tp i) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨x', rfl⟩ := pathRepMk_surjective K hA b (tp, i) x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  rw [L_P_succ_mk, R_P_comp_mkM, pathRepMk_eq_zero]
  by_cases hvb : (tp + 1, i) = b
  · have : Subsingleton (FreeP A ι hA.valid b K (tp, i)) := by
      apply freeP_subsingleton_of_posOf_lt K hA
      rw [← hvb]
      exact posOf_lt_succ ι hA.valid tp i
    rw [Subsingleton.elim x' 0, map_zero, map_zero]
    exact Submodule.zero_mem _
  · rw [meshSub_ne K hA b hvb]
    exact ⟨freeLSucc K A ι hA.valid b tp i x',
      Submodule.mem_sup_right ⟨x', rfl⟩, rfl⟩

/-- Exactness at a first occurrence `v = (0, i)`: `ker R_P = ⊥`. -/
theorem ker_R_P_zero {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I) (i : I) :
    LinearMap.ker (R_P K hA b (0, i)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  by_cases hvb : (0, i) = b
  · ext γ
    have : Subsingleton (PathRep K hA b γ.src) := by
      apply pathRep_subsingleton_of_posOf_lt K hA
      rw [← hvb]
      exact isEdge_posOf_lt hA γ.isEdge
    exact Subsingleton.elim _ _
  · obtain ⟨f, rfl⟩ := mkM_surjective K hA b (0, i) y
    rw [LinearMap.mem_ker, R_P_comp_mkM, pathRepMk_eq_zero,
      meshSub_ne K hA b hvb] at hy
    rcases hy with ⟨g, hg, hfg⟩
    have hgf : g = f := (freeR_bijective K hA b hvb).1 hfg
    rw [← hgf]
    simp only [LFreeSub, sup_bot_eq] at hg
    ext γ
    exact (pathRepMk_eq_zero K hA b γ.src _).mpr (hg γ trivial)

/-- Exactness at every non-first occurrence `v = (tp + 1, i)`: `ker R_P = im L_P`. -/
theorem ker_R_P_succ {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I)
    (tp : ℕ) (i : I) :
    LinearMap.ker (R_P K hA b (tp + 1, i)) = LinearMap.range (L_P_succ K hA b tp i) := by
  apply le_antisymm
  · intro y hy
    by_cases hvb : (tp + 1, i) = b
    · have hy0 : y = 0 := by
        ext γ
        have : Subsingleton (PathRep K hA b γ.src) := by
          apply pathRep_subsingleton_of_posOf_lt K hA
          rw [← hvb]
          exact isEdge_posOf_lt hA γ.isEdge
        exact Subsingleton.elim _ _
      rw [hy0]
      exact Submodule.zero_mem _
    · obtain ⟨f, rfl⟩ := mkM_surjective K hA b (tp + 1, i) y
      rw [LinearMap.mem_ker, R_P_comp_mkM, pathRepMk_eq_zero,
        meshSub_ne K hA b hvb] at hy
      rcases hy with ⟨g, hg, hfg⟩
      have hgf : g = f := (freeR_bijective K hA b hvb).1 hfg
      rw [← hgf]
      have hg' : g ∈ meshSubM K hA b (tp + 1, i) ⊔ LFreeSub K A ι hA.valid b (tp + 1, i) := hg
      rw [Submodule.mem_sup] at hg'
      rcases hg' with ⟨j, hj, l, hl, rfl⟩
      rcases hl with ⟨x, rfl⟩
      refine ⟨pathRepMk K hA b (tp, i) x, ?_⟩
      rw [L_P_succ_mk]
      ext γ
      have hj0 : pathRepMk K hA b γ.src (j γ) = 0 :=
        (pathRepMk_eq_zero K hA b γ.src _).mpr (hj γ trivial)
      change pathRepMk K hA b γ.src (freeLSucc K A ι hA.valid b tp i x γ) =
        pathRepMk K hA b γ.src (j γ + freeLSucc K A ι hA.valid b tp i x γ)
      rw [map_add, hj0, zero_add]
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    have h := congrArg (fun f => f x) (R_P_comp_L_P_succ K hA b tp i)
    simpa using h

/-- For `v ≠ b`, `R_P v` is surjective (`range (R_P v) = ⊤`). -/
lemma range_R_P_ne {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I)
    {v : ℕ × I} (hne : v ≠ b) : LinearMap.range (R_P K hA b v) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨y', rfl⟩ := pathRepMk_surjective K hA b v y
  obtain ⟨f, hf⟩ := (freeR_bijective K hA b hne).2 y'
  exact ⟨mkM K hA b v f, by rw [R_P_comp_mkM, hf]⟩

/-- At the seed `v = b`, `R_P b = 0` and `P_b ≃ₗ[K] K`. -/
lemma R_P_seed_eq_zero {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I) :
    R_P K hA b b = 0 := by
  apply LinearMap.ext
  intro f
  have : ∀ γ : InArrow A ι hA.valid b, Subsingleton (PathRep K hA b γ.src) := fun γ =>
    pathRep_subsingleton_of_posOf_lt K hA (isEdge_posOf_lt hA γ.isEdge)
  have hf0 : f = 0 := funext (fun γ => Subsingleton.elim _ _)
  rw [hf0, map_zero, LinearMap.zero_apply]

/-- Cokernel dimension formula `dim (coker R_P(v)) = w_v` (`1` if `v = b`, `0` otherwise). -/
theorem finrank_coker_R_P {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b v : ℕ × I) :
    Module.finrank K (PathRep K hA b v ⧸ LinearMap.range (R_P K hA b v)) =
      if v = b then 1 else 0 := by
  by_cases hvb : v = b
  · subst hvb
    rw [ite_eq_left rfl, R_P_seed_eq_zero, LinearMap.range_zero]
    have e1 : (PathRep K hA v v ⧸ (⊥ : Submodule K (PathRep K hA v v))) ≃ₗ[K] PathRep K hA v v :=
      Submodule.quotEquivOfEqBot ⊥ rfl
    have e2 : PathRep K hA v v ≃ₗ[K] FreeP A ι hA.valid v K v :=
      Submodule.quotEquivOfEqBot (meshSub K hA v v) (meshSub_seed K hA v)
    have e3 : FreeP A ι hA.valid v K v ≃ₗ[K] (Unit →₀ K) :=
      Finsupp.domLCongr (qpathEquivUnit hA v)
    have e4 : (Unit →₀ K) ≃ₗ[K] (Unit → K) := Finsupp.linearEquivFunOnFinite K K Unit
    have e5 : (Unit → K) ≃ₗ[K] K := LinearEquiv.funUnique Unit K K
    rw [(e1.trans (e2.trans (e3.trans (e4.trans e5)))).finrank_eq]
    exact Module.finrank_self K
  · rw [ite_eq_right hvb, range_R_P_ne K hA b hvb]
    have : Subsingleton (PathRep K hA b v ⧸ (⊤ : Submodule K (PathRep K hA b v))) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_zero_of_subsingleton

end PathRepresentation

end Kanakubo
