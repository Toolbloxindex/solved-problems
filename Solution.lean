module

public import Mathlib

/-!
# A trivial cofibration that is not a transfinite horn attachment

A Quillen trivial cofibration of simplicial sets need not itself be a transfinite composition of pushouts of the generating horn inclusions.

Mathematical source: https://mathoverflow.net/questions/188003
-/

@[expose] public section

namespace OMA.S_mo_188003

open CategoryTheory

universe u

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ (X Y : SSet.{u}) (f : X ⟶ Y),
    (SSet.anodyneExtensions f →
      MorphismProperty.transfiniteCompositions.{u} SSet.modelCategoryQuillen.J.pushouts f)

end OMA.S_mo_188003

open CategoryTheory CategoryTheory.Limits Simplicial Opposite
open scoped Simplicial SSet.modelCategoryQuillen

namespace OMA.Mo188003

universe u

-- Identify the three edges of the standard triangle degreewise.
def DunceRel (m : SimplexCategory) (a b : m ⟶ ⦋2⦌) : Prop :=
  ∃ (s : m ⟶ ⦋1⦌) (i j : Fin 3),
    a = s ≫ SimplexCategory.δ i ∧ b = s ≫ SimplexCategory.δ j

def dunce : SSet.{u} where
  obj m := ULift.{u} (Quot (DunceRel m.unop))
  map f := ↾fun x => ULift.up (Quot.lift (fun a => Quot.mk _ (f.unop ≫ a)) (by
    rintro a b ⟨s, i, j, rfl, rfl⟩
    exact Quot.sound ⟨f.unop ≫ s, i, j, by simp, by simp⟩) x.down)
  map_id m := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨x⟩ := x
    induction x using Quot.ind
    rename_i a
    change ULift.up (Quot.mk _ ((𝟙 _) ≫ a)) = _
    rw [Category.id_comp]
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨x⟩ := x
    induction x using Quot.ind
    rename_i a
    change ULift.up (Quot.mk _ ((g.unop ≫ f.unop) ≫ a)) =
      ULift.up (Quot.mk _ (g.unop ≫ f.unop ≫ a))
    rw [Category.assoc]

def dunceSimplex {m : SimplexCategory} (a : m ⟶ ⦋2⦌) :
    dunce.{u}.obj (op m) :=
  ULift.up (Quot.mk _ a)

abbrev face {n : ℕ} (i : Fin (n + 2)) : Δ[n] ⟶ Δ[n + 1] :=
  SSet.stdSimplex.δ i

abbrev degen {n : ℕ} (i : Fin (n + 1)) : Δ[n + 1] ⟶ Δ[n] :=
  SSet.stdSimplex.σ i

def dunceQuot : Δ[2] ⟶ dunce.{u} where
  app m := ↾fun a => dunceSimplex (SSet.stdSimplex.objEquiv.{u} a)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

lemma dunce_faces (i j : Fin 3) :
    face i ≫ dunceQuot.{u} = face j ≫ dunceQuot.{u} := by
  ext m : 1
  apply ConcreteCategory.hom_ext
  intro x
  exact congrArg ULift.up (Quot.sound ⟨SSet.stdSimplex.objEquiv.{u} x, i, j, rfl, rfl⟩)

def vertex : Δ[0] ⟶ dunce.{u} :=
  face 0 ≫ face 0 ≫ dunceQuot

def dunceDesc {X : SSet.{u}} (t : Δ[2] ⟶ X)
    (h : ∀ i j : Fin 3, face i ≫ t = face j ≫ t) : dunce.{u} ⟶ X where
  app m := ↾fun x => Quot.lift
    (fun (a : m.unop ⟶ ⦋2⦌) => t.app m (SSet.stdSimplex.objEquiv.{u}.symm a)) (by
      rintro a b ⟨s, i, j, rfl, rfl⟩
      exact congrArg (fun η : Δ[1] ⟶ X => η.app m (SSet.stdSimplex.objEquiv.{u}.symm s)) (h i j))
    x.down
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨x⟩ := x
    induction x using Quot.ind
    rename_i a
    exact ConcreteCategory.congr_hom (t.naturality f) (SSet.stdSimplex.objEquiv.{u}.symm a)

lemma dunceDesc_fac {X : SSet.{u}} (t : Δ[2] ⟶ X)
    (h : ∀ i j : Fin 3, face i ≫ t = face j ≫ t) :
    dunceQuot ≫ dunceDesc t h = t := by
  ext m : 1
  apply ConcreteCategory.hom_ext
  intro x
  change t.app m (SSet.stdSimplex.objEquiv.{u}.symm (SSet.stdSimplex.objEquiv.{u} x)) = _
  rw [Equiv.symm_apply_apply]

lemma dunce_hom_ext {X : SSet.{u}} {f g : dunce.{u} ⟶ X}
    (h : dunceQuot ≫ f = dunceQuot ≫ g) : f = g := by
  ext m : 1
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨x⟩ := x
  induction x using Quot.ind
  rename_i a
  have H := congrArg (fun η : Δ[2] ⟶ X => η.app m (SSet.stdSimplex.objEquiv.{u}.symm a)) h
  change f.app m (dunceSimplex (SSet.stdSimplex.objEquiv.{u}
    (SSet.stdSimplex.objEquiv.{u}.symm a))) = g.app m (dunceSimplex
      (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm a))) at H
  rwa [Equiv.apply_symm_apply] at H

lemma face_face {n : ℕ} (i j : Fin (n + 2)) (h : i ≤ j) :
    face i ≫ face j.succ = face j ≫ face i.castSucc :=
  SSet.stdSimplex.δ_comp_δ h

lemma face_face_zero {n : ℕ} (j : Fin (n + 2)) :
    face j ≫ face 0 = face 0 ≫ face j.succ := by
  have H : (0 : Fin (n + 2)).castSucc = 0 := Fin.ext rfl
  simpa only [H] using (face_face 0 j (Fin.zero_le j)).symm

lemma face_degen_zero {n : ℕ} :
    face (n := n) 0 ≫ degen 0 = 𝟙 _ :=
  SSet.stdSimplex.δ_comp_σ_self (i := 0)

lemma face_degen_one {n : ℕ} :
    face (n := n) 1 ≫ degen 0 = 𝟙 _ :=
  SSet.stdSimplex.δ_comp_σ_succ (i := 0)

lemma face_degen_gt {n : ℕ} (j : Fin (n + 3)) (hj : 0 < j) :
    face j.succ ≫ degen (0 : Fin (n + 3)) = degen 0 ≫ face j :=
  SSet.stdSimplex.δ_comp_σ_of_gt (i := j) (j := 0) hj

-- Fill four horns to lift a triangle whose three faces agree.
lemma vertex_anodyne : SSet.anodyneExtensions vertex.{u} := by
  intro E B p hp
  let : HomotopicalAlgebra.Fibration p := (HomotopicalAlgebra.fibration_iff p).mpr hp
  constructor
  intro a g sq
  let t := dunceQuot ≫ g
  let e := face 0 ≫ t
  have he (j : Fin 3) : face j ≫ t = e := by
    simpa only [t, e, ← Category.assoc] using
      congrArg (fun k : Δ[1] ⟶ dunce.{u} => k ≫ g) (dunce_faces j 0)
  have ha : a ≫ p = face 0 ≫ e := by
    simpa only [e, t, vertex, Category.assoc] using sq.w
  let faces₁ : (j : Fin 2) → j ≠ 1 → (Δ[0] ⟶ E) := fun _ _ => a
  have hc₁ : SSet.horn.IsCompatible faces₁ := trivial
  obtain ⟨b, hb, hbp⟩ := hc₁.exists_lift p e (by
    intro j hj
    fin_cases j
    · exact ha
    · exact (hj rfl).elim)
  have hb₀ : face 0 ≫ b = a := hb 0 (by decide)
  let faces₂ : (j : Fin 3) → j ≠ 0 → (Δ[1] ⟶ E) := fun _ _ => b
  have hc₂ : SSet.horn.IsCompatible faces₂ := by
    rw [SSet.horn.isCompatible_iff]
    intro j k hj hk hjk
    have H : ∀ j k : Fin 3, j ≠ 0 → k ≠ 0 → j < k → j = 1 ∧ k = 2 := by decide
    obtain ⟨rfl, rfl⟩ := H j k hj hk hjk
    rfl
  obtain ⟨U, hU, hUp⟩ := hc₂.exists_lift p t (by
    intro j hj
    exact hbp.trans (he j).symm)
  have hU₁ : face 1 ≫ U = b := hU 1 (by decide)
  have hU₂ : face 2 ≫ U = b := hU 2 (by decide)
  let x := face 0 ≫ U
  have hx₀ : face 0 ≫ x = a := by
    calc
      face 0 ≫ x = face 0 ≫ face 1 ≫ U := by
        have H : (0 : Fin 2).succ = 1 := by decide
        simpa only [x, Category.assoc, H] using
          congrArg (fun k : Δ[0] ⟶ Δ[2] => k ≫ U) (face_face_zero 0)
      _ = a := by rw [hU₁, hb₀]
  have hxp : x ≫ p = e := by simp only [x, Category.assoc, hUp, he]
  let faces₃ : (j : Fin 3) → j ≠ 2 → (Δ[1] ⟶ E) :=
    fun j _ => if j = 0 then x else b
  have hc₃ : SSet.horn.IsCompatible faces₃ := by
    rw [SSet.horn.isCompatible_iff]
    intro j k hj hk hjk
    have H : ∀ j k : Fin 3, j ≠ 2 → k ≠ 2 → j < k → j = 0 ∧ k = 1 := by decide
    obtain ⟨rfl, rfl⟩ := H j k hj hk hjk
    change face 0 ≫ x = face 0 ≫ b
    exact hx₀.trans hb₀.symm
  obtain ⟨V, hV, hVp⟩ := hc₃.exists_lift p (degen 0 ≫ e) (by
    intro j hj
    fin_cases j
    · change x ≫ p = face 0 ≫ degen 0 ≫ e
      rw [← Category.assoc, face_degen_zero, Category.id_comp, hxp]
    · change b ≫ p = face 1 ≫ degen 0 ≫ e
      rw [← Category.assoc, face_degen_one, Category.id_comp, hbp]
    · exact (hj rfl).elim)
  have hV₀ : face 0 ≫ V = x := hV 0 (by decide)
  have hV₁ : face 1 ≫ V = b := hV 1 (by decide)
  let faces₄ : (j : Fin 4) → j ≠ 0 → (Δ[2] ⟶ E) :=
    fun j _ => if j = 1 then U else V
  have hc₄ : SSet.horn.IsCompatible faces₄ := by
    rw [SSet.horn.isCompatible_iff]
    intro j k hj hk hjk
    have H : ∀ j k : Fin 4, j ≠ 0 → k ≠ 0 → j < k →
        (j = 1 ∧ k = 2) ∨ (j = 1 ∧ k = 3) ∨ (j = 2 ∧ k = 3) := by decide
    rcases H j k hj hk hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change face 1 ≫ U = face 1 ≫ V
      exact hU₁.trans hV₁.symm
    · change face 2 ≫ U = face 1 ≫ V
      exact hU₂.trans hV₁.symm
    · rfl
  obtain ⟨T, hT, hTp⟩ := hc₄.exists_lift p (degen 0 ≫ t) (by
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · change U ≫ p = face 1 ≫ degen 0 ≫ t
      rw [← Category.assoc, face_degen_one, Category.id_comp, hUp]
    · change V ≫ p = face 2 ≫ degen 0 ≫ t
      rw [← Category.assoc, show face 2 ≫ degen 0 = degen 0 ≫ face 1 from
        face_degen_gt 1 (by decide), Category.assoc, he, hVp]
    · change V ≫ p = face 3 ≫ degen 0 ≫ t
      rw [← Category.assoc, show face 3 ≫ degen 0 = degen 0 ≫ face 2 from
        face_degen_gt 2 (by decide), Category.assoc, he, hVp])
  have hT₁ : face 1 ≫ T = U := hT 1 (by decide)
  have hT₂ : face 2 ≫ T = V := hT 2 (by decide)
  have hT₃ : face 3 ≫ T = V := hT 3 (by decide)
  let w := face 0 ≫ T
  have hw (j : Fin 3) : face j ≫ w = x := by
    calc
      face j ≫ w = face 0 ≫ face j.succ ≫ T := by
        simpa only [w, Category.assoc] using
          congrArg (fun k : Δ[1] ⟶ Δ[3] => k ≫ T) (face_face_zero j)
      _ = x := by
        fin_cases j
        · change face 0 ≫ face 1 ≫ T = x
          rw [hT₁]
        · change face 0 ≫ face 2 ≫ T = x
          rw [hT₂, hV₀]
        · change face 0 ≫ face 3 ≫ T = x
          rw [hT₃, hV₀]
  have hwp : w ≫ p = t := by
    rw [show w = face 0 ≫ T from rfl, Category.assoc, hTp,
      ← Category.assoc, face_degen_zero, Category.id_comp]
  let l := dunceDesc w (fun i j => (hw i).trans (hw j).symm)
  have hl : dunceQuot ≫ l = w := dunceDesc_fac _ _
  refine ⟨⟨l, ?_, ?_⟩⟩
  · rw [vertex, Category.assoc, Category.assoc, hl, hw, hx₀]
  · apply dunce_hom_ext
    rw [← Category.assoc, hl, hwp]

def constSimplex {m : SimplexCategory} {n : ℕ} (a : Fin (n + 1)) : m ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk (OrderHom.const _ a)

def base {m : SimplexCategory} : dunce.{u}.obj (op m) :=
  dunceSimplex (constSimplex (n := 2) 2)

lemma const_class {m : SimplexCategory} (a : Fin 3) :
    dunceSimplex.{u} (m := m) (constSimplex a) = base := by
  have h01 : dunceSimplex.{u} (m := m) (constSimplex (n := 2) 0) =
      dunceSimplex (constSimplex (n := 2) 1) :=
    congrArg ULift.up (Quot.sound ⟨constSimplex 0, 2, 0, rfl, rfl⟩)
  have h12 : dunceSimplex.{u} (m := m) (constSimplex (n := 2) 1) = base :=
    congrArg ULift.up (Quot.sound ⟨constSimplex 1, 2, 0, rfl, rfl⟩)
  fin_cases a
  · exact h01.trans h12
  · exact h12
  · rfl

lemma vertex_agrees {m : SimplexCategory} (x : Δ[0].obj (op m)) :
    vertex.{u}.app (op m) x = base := by
  change dunceSimplex (SSet.stdSimplex.objEquiv x ≫ SimplexCategory.δ 0 ≫
    SimplexCategory.δ 0) = dunceSimplex (constSimplex (n := 2) 2)
  congr 1
  ext j
  have hj : (SSet.stdSimplex.objEquiv x).toOrderHom j = (0 : Fin 1) :=
    @Subsingleton.elim (Fin 1) inferInstance _ _
  change ((0 : Fin 3).succAbove ((0 : Fin 2).succAbove
    ((SSet.stdSimplex.objEquiv x).toOrderHom j))).val = 2
  rw [hj]
  rfl

-- Edge identifications preserve which positions of a simplex have equal values.
def sameValue {m : SimplexCategory} (z : dunce.{u}.obj (op m))
    (p q : Fin (m.len + 1)) : Prop :=
  Quot.lift (fun (a : m ⟶ ⦋2⦌) => a.toOrderHom p = a.toOrderHom q)
    (by
      rintro a b ⟨s, i, j, rfl, rfl⟩
      change (i.succAbove (s.toOrderHom p) = i.succAbove (s.toOrderHom q)) =
        (j.succAbove (s.toOrderHom p) = j.succAbove (s.toOrderHom q))
      exact propext (Fin.succAbove_right_injective.eq_iff.trans Fin.succAbove_right_injective.eq_iff.symm))
    z.down

-- If the faces of a horn are constant, its omitted face is constant as well.
lemma missing_face_base {n : ℕ} (i : Fin (n + 2)) (z : dunce.{u}.obj (op ⦋n + 1⦌))
    (h : ∀ j : Fin (n + 2), j ≠ i → dunce.map (SimplexCategory.δ j).op z = base) :
    dunce.map (SimplexCategory.δ i).op z = base := by
  obtain ⟨z⟩ := z
  induction z using Quot.ind
  rename_i a
  have hEq {r s j : Fin (n + 2)} (hr : r ≠ j) (hs : s ≠ j) (hj : j ≠ i) :
      a.toOrderHom r = a.toOrderHom s := by
    obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hr
    obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hs
    have hj' : dunce.map (SimplexCategory.δ j).op (dunceSimplex.{u} a) = base := h j hj
    have H : sameValue (dunce.map (SimplexCategory.δ j).op (dunceSimplex.{u} a)) p q := by
      rw [hj']
      rfl
    exact H
  have hConst (p q : Fin (n + 1)) : a.toOrderHom (i.succAbove p) =
      a.toOrderHom (i.succAbove q) := by
    by_cases hpq : p = q
    · rw [hpq]
    have hne : i.succAbove p ≠ i.succAbove q :=
      fun h => hpq (Fin.succAbove_right_injective h)
    have hp : i.succAbove p ≠ i := Fin.succAbove_ne _ _
    have hq : i.succAbove q ≠ i := Fin.succAbove_ne _ _
    exact (hEq hne hq.symm hq).trans (hEq hp.symm hne.symm hp)
  change dunceSimplex (SimplexCategory.δ i ≫ a) = base
  have hHom : SimplexCategory.δ i ≫ a = constSimplex (a.toOrderHom (i.succAbove 0)) := by
    ext p
    exact congrArg Fin.val (hConst p 0)
  rw [hHom]
  exact const_class _

lemma vertex_not_iso : ¬ IsIso vertex.{u} := by
  intro hi
  let : IsIso vertex.{u} := hi
  have he : Epi (vertex.{u}.app (op ⦋1⦌)) := inferInstance
  obtain ⟨x, hx⟩ := (epi_iff_surjective _).1 he (dunceSimplex (SimplexCategory.δ (0 : Fin 3)))
  rw [vertex_agrees] at hx
  have H : sameValue (dunceSimplex.{u} (SimplexCategory.δ (0 : Fin 3))) 0 1 := by
    rw [← hx]
    rfl
  change (1 : Fin 3) = 2 at H
  exact (by decide : (1 : Fin 3) ≠ 2) H

lemma horn_pushout_data {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : SSet.modelCategoryQuillen.J.pushouts f) :
    ∃ (n : ℕ) (i : Fin (n + 2)) (a : Λ[n + 1, i].toSSet ⟶ X)
      (b : Δ[n + 1] ⟶ Y), IsPushout a Λ[n + 1, i].ι f b := by
  obtain ⟨A, B, k, a, b, hk, h⟩ := hf
  obtain ⟨n, hn⟩ := (MorphismProperty.iSup_iff _ _).1 hk
  obtain ⟨i, hi⟩ := (MorphismProperty.ofHoms_iff _ _).1 hn
  let P (p : Arrow SSet.{u}) : Prop :=
    ∃ (a : p.left ⟶ X) (b : p.right ⟶ Y), IsPushout a p.hom f b
  have H : P (Arrow.mk k) := ⟨a, b, h⟩
  rw [hi] at H
  exact ⟨n, i, H⟩

lemma horn_pushout_mono {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : SSet.modelCategoryQuillen.J.pushouts f) : Mono f := by
  obtain ⟨n, i, a, b, h⟩ := horn_pushout_data f hf
  apply (NatTrans.mono_iff_mono_app f).2
  intro m
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj m
  have hh := h.flip.map ev
  have hι : Mono (ev.map Λ[n + 1, i].ι) :=
    (mono_iff_injective _).2 (fun x y heq => Subtype.ext heq)
  exact Types.pushoutCocone_inr_mono_of_isColimit hh.isColimit

def simplexId (n : ℕ) : Δ[n].obj (op ⦋n⦌) :=
  SSet.stdSimplex.objEquiv.{u}.symm (𝟙 _)

lemma missing_outside_horn {n : ℕ} (i : Fin (n + 2)) :
    SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ i) ∉
      Λ[n + 1, i].obj (op ⦋n⦌) := by
  change ¬ (Set.range i.succAbove ∪ {i} ≠ Set.univ)
  rw [Fin.range_succAbove]
  intro h
  apply h
  ext j
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  by_cases hj : j = i
  · exact Or.inr hj
  · exact Or.inl hj

lemma no_first_horn {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : SSet.modelCategoryQuillen.J.pushouts f) (e : X ≅ Δ[0])
    (k : Y ⟶ dunce.{u}) [Mono k] (hfk : f ≫ k = e.hom ≫ vertex) : False := by
  obtain ⟨n, i, a, b, hp⟩ := horn_pushout_data f hf
  let z := (b ≫ k).app (op ⦋n + 1⦌) (simplexId (n + 1))
  let x (j : Fin (n + 2)) : Δ[n + 1].obj (op ⦋n⦌) :=
    SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ j)
  have hface (j : Fin (n + 2)) :
      dunce.map (SimplexCategory.δ j).op z = (b ≫ k).app (op ⦋n⦌) (x j) := by
    have H := ConcreteCategory.congr_hom ((b ≫ k).naturality (SimplexCategory.δ j).op)
      (simplexId (n + 1))
    change (b ≫ k).app (op ⦋n⦌)
      (SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ j ≫ 𝟙 _)) =
      dunce.map (SimplexCategory.δ j).op z at H
    rw [Category.comp_id] at H
    exact H.symm
  have hOther (j : Fin (n + 2)) (hj : j ≠ i) :
      dunce.map (SimplexCategory.δ j).op z = base := by
    have hcomp :
        face j ≫ b ≫ k = SSet.horn.ι i j hj ≫ a ≫ e.hom ≫ vertex := by
      calc
        _ = (SSet.horn.ι i j hj ≫ Λ[n + 1, i].ι) ≫ b ≫ k := by rw [SSet.horn.ι_ι]
        _ = SSet.horn.ι i j hj ≫ (Λ[n + 1, i].ι ≫ b) ≫ k := by
          simp only [Category.assoc]
        _ = _ := by rw [← hp.w, Category.assoc, hfk]
    have H := congrArg (fun l : Δ[n] ⟶ dunce.{u} =>
      l.app (op ⦋n⦌) (simplexId n)) hcomp
    change (b ≫ k).app (op ⦋n⦌)
      (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 _ ≫ SimplexCategory.δ j)) =
      vertex.app (op ⦋n⦌) _ at H
    rw [Category.id_comp, vertex_agrees] at H
    exact (hface j).trans H
  -- The omitted face and the old vertex give the same image in the dunce cap.
  have hMissing := (hface i).symm.trans (missing_face_base i z hOther)
  let y := e.inv.app (op ⦋n⦌) (SSet.stdSimplex.objEquiv.{u}.symm (constSimplex 0))
  have hy : (f ≫ k).app (op ⦋n⦌) y = base := by
    rw [hfk]
    change vertex.app (op ⦋n⦌) _ = _
    exact vertex_agrees _
  have hEq : b.app (op ⦋n⦌) (x i) = f.app (op ⦋n⦌) y := by
    apply (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app k).1 inferInstance _)
    exact hMissing.trans hy.symm
  -- The pointwise pushout can identify these simplices only through the horn.
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌)
  have heval := hp.flip.map ev
  obtain ⟨w, hw, _⟩ := (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit heval.isColimit
    (fun p q h => Subtype.ext h) (x i) y).1 hEq
  let w' : {s : Δ[n + 1].obj (op ⦋n⦌) // s ∈ Λ[n + 1, i].obj (op ⦋n⦌)} := w
  have hw' : w'.val = x i := hw
  have hm : x i ∈ Λ[n + 1, i].obj (op ⦋n⦌) := hw' ▸ w'.property
  exact missing_outside_horn i hm

lemma vertex_not_cell :
    ¬ MorphismProperty.transfiniteCompositions.{u} SSet.modelCategoryQuillen.J.pushouts vertex.{u} := by
  intro hc
  obtain ⟨K, hlin, hsucc, hbot, hwf, ⟨s⟩⟩ :=
    (MorphismProperty.transfiniteCompositions_iff _ _).1 hc
  by_cases hm : IsMax (⊥ : K)
  · have hb (j : K) : j = ⊥ := hm.eq_of_ge bot_le
    let jMap (j : K) : j ⟶ (⊥ : K) := homOfLE (by rw [hb j])
    let c : Cocone s.F :=
      { pt := Δ[0]
        ι := {
          app := fun j => s.F.map (jMap j) ≫ s.isoBot.hom
          naturality := by
            intro j k f
            simp only [Category.assoc, Functor.const_obj_map,
              ← Functor.map_comp_assoc]
            congr 2 } }
    let v := s.isColimit.desc c
    have hv : s.incl.app ⊥ ≫ v = s.isoBot.hom := by
      have H := s.isColimit.fac c (⊥ : K)
      change s.incl.app ⊥ ≫ v = s.F.map (jMap ⊥) ≫ s.isoBot.hom at H
      rw [show jMap ⊥ = 𝟙 _ from Subsingleton.elim _ _, s.F.map_id, Category.id_comp] at H
      exact H
    apply vertex_not_iso
    refine ⟨⟨v, ?_, ?_⟩⟩
    · calc
        vertex ≫ v = (s.isoBot.inv ≫ s.incl.app ⊥) ≫ v :=
          congrArg (fun m : Δ[0] ⟶ dunce.{u} => m ≫ v) s.fac.symm
        _ = _ := by rw [Category.assoc, hv, Iso.inv_hom_id]
    · apply s.isColimit.hom_ext
      intro j
      rw [hb j]
      change s.incl.app ⊥ ≫ v ≫ vertex = s.incl.app ⊥ ≫ 𝟙 _
      have H := congrArg (fun m : Δ[0] ⟶ dunce.{u} => s.isoBot.hom ≫ m) s.fac.symm
      rw [← Category.assoc, hv, Category.comp_id]
      exact H.trans (by simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp])
  · let sm : (MorphismProperty.monomorphisms SSet.{u}).TransfiniteCompositionOfShape K vertex :=
      ⟨s.toTransfiniteCompositionOfShape, fun j hj => horn_pushout_mono _ (s.map_mem j hj)⟩
    have : Mono (s.incl.app (Order.succ (⊥ : K))) :=
      sm.mem_incl_app (Order.succ (⊥ : K))
    apply no_first_horn (s.map_mem ⊥ hm) s.isoBot (s.incl.app (Order.succ (⊥ : K)))
    have H := congrArg (fun m : Δ[0] ⟶ dunce.{u} => s.isoBot.hom ≫ m) s.fac
    calc
      _ = s.incl.app ⊥ := by simp
      _ = _ := by simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using H

end OMA.Mo188003

theorem OMA.disproof : ¬ (@OMA.S_mo_188003.claim) := by
  intro h
  exact OMA.Mo188003.vertex_not_cell (h _ _ _ OMA.Mo188003.vertex_anodyne)
