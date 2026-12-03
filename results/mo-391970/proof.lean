-- sprint: S122
-- model: gpt-6.2-sol
-- Counterexample construction and Lean draft from factory attempt 99f243f422d64fe796f8c1e9b15ab60f.
import OMAStatements.S_mo_391970

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open OMA.S_mo_391970

namespace OMA.Mo391970

universe u

variable (R : Type u) [CommRing R]

abbrev Vertex (n : ℕ) := Fin (n + 1) → R

def edgeSubmodule (n : ℕ) : Submodule R (Fin (n + 1) → Fin (n + 1) → R) where
  carrier := {x | ∀ i, x i i = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro x y hx hy i
    change x i i + y i i = 0
    rw [hx i, hy i, add_zero]
  smul_mem' := by
    intro c x hx i
    change c * x i i = 0
    rw [hx i, mul_zero]

abbrev Edge (n : ℕ) := edgeSubmodule R n

def vertexPull {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    Vertex R n →ₗ[R] Vertex R m where
  toFun x i := x (f i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def edgePull {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    Edge R n →ₗ[R] Edge R m where
  toFun x := ⟨fun i j => x.val (f i) (f j), fun i => x.property (f i)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def vertexDiff (n : ℕ) : Vertex R n →ₗ[R] Edge R n where
  toFun x := ⟨fun i j => x j - x i, fun _ => sub_self _⟩
  map_add' x y := by
    apply Subtype.ext
    funext i j
    change (x j + y j) - (x i + y i) = (x j - x i) + (y j - y i)
    abel
  map_smul' c x := by
    apply Subtype.ext
    funext i j
    change c * x j - c * x i = c * (x j - x i)
    rw [mul_sub]

def squareZeroMap {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] [Module Rᵐᵒᵖ V] [Module Rᵐᵒᵖ W]
    [IsCentralScalar R V] [IsCentralScalar R W] (F : V →ₗ[R] W) :
    TrivSqZeroExt R V →+* TrivSqZeroExt R W :=
  (TrivSqZeroExt.map F).toRingHom.copy (fun x => ⟨x.fst, F x.snd⟩) (by
    funext x
    apply TrivSqZeroExt.ext
    · exact (TrivSqZeroExt.fst_map F x).symm
    · exact (TrivSqZeroExt.snd_map F x).symm)

def vertices : SimplicialObject CommRingCat.{u} where
  obj n := CommRingCat.of (TrivSqZeroExt R (Vertex R n.unop.len))
  map g := CommRingCat.ofHom (squareZeroMap R (vertexPull R g.unop.toOrderHom))
  map_id _ := by
    ext x <;> simp only [CommRingCat.hom_ofHom, CommRingCat.hom_id, RingHom.id_apply, unop_id, SimplexCategory.id_toOrderHom] <;> rfl
  map_comp _ _ := by
    ext x <;> simp only [CommRingCat.hom_ofHom, CommRingCat.hom_comp, RingHom.comp_apply, unop_comp, SimplexCategory.comp_toOrderHom] <;> rfl

def edges : SimplicialObject CommRingCat.{u} where
  obj n := CommRingCat.of (TrivSqZeroExt R (Edge R n.unop.len))
  map g := CommRingCat.ofHom (squareZeroMap R (edgePull R g.unop.toOrderHom))
  map_id _ := by
    ext x <;> simp only [CommRingCat.hom_ofHom, CommRingCat.hom_id, RingHom.id_apply, unop_id, SimplexCategory.id_toOrderHom] <;> rfl
  map_comp _ _ := by
    ext x <;> simp only [CommRingCat.hom_ofHom, CommRingCat.hom_comp, RingHom.comp_apply, unop_comp, SimplexCategory.comp_toOrderHom] <;> rfl

def comparison : vertices R ⟶ edges R where
  app n := CommRingCat.ofHom (squareZeroMap R (vertexDiff R n.unop.len))
  naturality _ _ _ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, vertices, edges]
    apply TrivSqZeroExt.ext
    · rfl
    · apply Subtype.ext
      funext i j
      rfl

def triangle : Edge R 2 →ₗ[R] R where
  toFun x := x.val 0 1 + x.val 1 2 - x.val 0 2
  map_add' x y := by
    change (x.val 0 1 + y.val 0 1) + (x.val 1 2 + y.val 1 2) -
      (x.val 0 2 + y.val 0 2) = _
    dsimp
    abel
  map_smul' c x := by
    change c * x.val 0 1 + c * x.val 1 2 - c * x.val 0 2 =
      c * (x.val 0 1 + x.val 1 2 - x.val 0 2)
    ring

def edgeCycle : Edge R 2 :=
  ⟨fun i j => if i = 1 ∧ j = 2 then 1 else if i = 2 ∧ j = 1 then -1 else 0,
    by intro i; fin_cases i <;> simp⟩

theorem triangle_edgeCycle : triangle R (edgeCycle R) = 1 := by
  change (if (0 : Fin 3) = 1 ∧ (1 : Fin 3) = 2 then 1 else
        if (0 : Fin 3) = 2 ∧ (1 : Fin 3) = 1 then -1 else 0) +
    (if (1 : Fin 3) = 1 ∧ (2 : Fin 3) = 2 then 1 else
        if (1 : Fin 3) = 2 ∧ (2 : Fin 3) = 1 then -1 else 0) -
    (if (0 : Fin 3) = 1 ∧ (2 : Fin 3) = 2 then 1 else
        if (0 : Fin 3) = 2 ∧ (2 : Fin 3) = 1 then -1 else 0) = (1 : R)
  simp

def edgeCycleVertex : Vertex R 1 := fun i => if i = 0 then 0 else 1

theorem edgeCycle_face_zero :
    edgePull R ((SimplexCategory.δ (0 : Fin 3)).toOrderHom) (edgeCycle R) =
      vertexDiff R 1 (edgeCycleVertex R) := by
  apply Subtype.ext
  funext i j
  fin_cases i <;> fin_cases j <;> simp [edgePull, edgeCycle, vertexDiff, edgeCycleVertex,
    SimplexCategory.δ, Fin.succAbove]

theorem edgeCycle_face_pos (k : Fin 2) :
    edgePull R ((SimplexCategory.δ k.succ).toOrderHom) (edgeCycle R) = 0 := by
  apply Subtype.ext
  funext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [edgePull, edgeCycle, SimplexCategory.δ, Fin.succAbove]

theorem triangle_vertexDiff (x : Vertex R 2) : triangle R (vertexDiff R 2 x) = 0 := by
  change (x 1 - x 0) + (x 2 - x 1) - (x 2 - x 0) = 0
  abel

abbrev simplex (n : ℕ) : SimplexCategoryᵒᵖ := Opposite.op (SimplexCategory.mk n)

abbrev vertexRing (n : ℕ) := TrivSqZeroExt R (Vertex R n)
abbrev edgeRing (n : ℕ) := TrivSqZeroExt R (Edge R n)

abbrev vertexToEdge (n : ℕ) : vertexRing R n →+* edgeRing R n :=
  squareZeroMap R (vertexDiff R n)

instance edgeAlgebra (n : ℕ) : Algebra (vertexRing R n) (edgeRing R n) :=
  (vertexToEdge R n).toAlgebra

def edgeProj (n : ℕ) : edgeRing R n →+* R :=
  { toFun := TrivSqZeroExt.fst
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }

instance edgeModule (n : ℕ) : Module (edgeRing R n) R := Module.compHom R (edgeProj R n)

instance vertexModule (n : ℕ) : Module (vertexRing R n) R :=
  Module.compHom R ((edgeProj R n).comp (vertexToEdge R n))

instance edgeTower (n : ℕ) : IsScalarTower (vertexRing R n) (edgeRing R n) R where
  smul_assoc a b x := by
    rw [Algebra.smul_def]
    change (a.fst * b.fst) * x = a.fst * (b.fst * x)
    exact mul_assoc _ _ _

def triangleDerivation : Derivation (vertexRing R 2) (edgeRing R 2) R :=
  Derivation.mk'
    { toFun := fun x => triangle R x.snd
      map_add' := fun x y => (triangle R).map_add x.snd y.snd
      map_smul' := by
        intro a b
        rw [RingHom.id_apply, Algebra.smul_def]
        change triangle R (((vertexToEdge R 2) a * b).snd) = _
        have h₁ : ((vertexToEdge R 2) a).fst = a.fst := rfl
        have h₂ : ((vertexToEdge R 2) a).snd = vertexDiff R 2 a.snd := rfl
        rw [TrivSqZeroExt.snd_mul, h₁, h₂]
        simp only [op_smul_eq_smul, map_add, map_smul, triangle_vertexDiff, smul_zero, add_zero]
        rfl }
    (by
      intro a b
      change triangle R (a * b).snd =
        a • triangle R b.snd + b • triangle R a.snd
      rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul, map_add, map_smul, map_smul]
      rfl)

noncomputable def triangleDetector : KaehlerDifferential (vertexRing R 2) (edgeRing R 2) →ₗ[edgeRing R 2] R :=
  (triangleDerivation R).liftKaehlerDifferential

theorem triangleDetector_D (b : edgeRing R 2) :
    triangleDetector R (KaehlerDifferential.D (vertexRing R 2) (edgeRing R 2) b) =
      triangle R b.snd := by
  simp [triangleDetector, triangleDerivation]
  rfl

theorem triangle_cocycle (x : Edge R 3) :
    triangle R (edgePull R ((SimplexCategory.δ (0 : Fin 4)).toOrderHom) x) -
    triangle R (edgePull R ((SimplexCategory.δ (1 : Fin 4)).toOrderHom) x) +
    triangle R (edgePull R ((SimplexCategory.δ (2 : Fin 4)).toOrderHom) x) -
    triangle R (edgePull R ((SimplexCategory.δ (3 : Fin 4)).toOrderHom) x) = 0 := by
  change (x.val 1 2 + x.val 2 3 - x.val 1 3) -
    (x.val 0 2 + x.val 2 3 - x.val 0 3) +
    (x.val 0 1 + x.val 1 3 - x.val 0 3) -
    (x.val 0 1 + x.val 1 2 - x.val 0 2) = 0
  abel


noncomputable abbrev N (X : SimplicialObject AddCommGrpCat.{u}) :=
  (normalizedMooreComplex AddCommGrpCat).obj X

noncomputable abbrev mooreIncl (X : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    (N X).X n ⟶ X.obj (simplex n) := (NormalizedMooreComplex.objX X n).arrow

theorem mooreIncl_injective (X : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    Function.Injective (mooreIncl X n) := by
  change Function.Injective ((NormalizedMooreComplex.objX X n).arrow)
  exact (AddCommGrpCat.mono_iff_injective _).1 inferInstance

theorem mooreIncl_face {X : SimplicialObject AddCommGrpCat.{u}} {n : ℕ}
    (j : Fin (n + 1)) (x : (N X).X (n + 1)) :
    X.δ j.succ (mooreIncl X (n + 1) x) = 0 := by
  have h : NormalizedMooreComplex.objX X (n + 1) ≤ kernelSubobject (X.δ j.succ) := by
    rw [NormalizedMooreComplex.objX_add_one]
    exact Finset.inf_le (Finset.mem_univ j)
  have he : mooreIncl X (n + 1) ≫ X.δ j.succ = 0 := by
    change (NormalizedMooreComplex.objX X (n + 1)).arrow ≫ X.δ j.succ = 0
    rw [← Subobject.ofLE_arrow h, Category.assoc, kernelSubobject_arrow_comp, comp_zero]
  exact congrArg (fun f : (N X).X (n + 1) ⟶ X.obj (simplex n) => f x) he

theorem mooreIncl_d {X : SimplicialObject AddCommGrpCat.{u}} (n : ℕ)
    (x : (N X).X (n + 1)) :
    mooreIncl X n ((N X).d (n + 1) n x) = X.δ 0 (mooreIncl X (n + 1) x) := by
  have he :
      NormalizedMooreComplex.objD X n ≫ mooreIncl X n =
        mooreIncl X (n + 1) ≫ X.δ 0 := by
    cases n with
    | zero => simp [NormalizedMooreComplex.objD, mooreIncl, NormalizedMooreComplex.objX_zero] <;> rfl
    | succ n =>
      change NormalizedMooreComplex.objD X (n + 1) ≫
        (NormalizedMooreComplex.objX X (n + 1)).arrow =
        (NormalizedMooreComplex.objX X (n + 2)).arrow ≫ X.δ 0
      rw [NormalizedMooreComplex.objD]
      erw [Subobject.factorThru_arrow]
  rw [normalizedMooreComplex_objD]
  exact congrArg (fun f : (N X).X (n + 1) ⟶ X.obj (simplex n) => f x) he

theorem mooreLift {X : SimplicialObject AddCommGrpCat.{u}} {n : ℕ}
    (x : X.obj (simplex (n + 1))) (hx : ∀ i : Fin (n + 1), X.δ i.succ x = 0) :
    ∃ y : (N X).X (n + 1), mooreIncl X (n + 1) y = x := by
  let f : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ X.obj (simplex (n + 1)) :=
    AddCommGrpCat.ofHom
      { toFun := fun k => k.down • x
        map_zero' := zero_zsmul _
        map_add' := fun a b => add_zsmul x a.down b.down }
  have hf : (NormalizedMooreComplex.objX X (n + 1)).Factors f := by
    rw [NormalizedMooreComplex.objX_add_one]
    apply (Subobject.finset_inf_factors f).2
    intro i hi
    apply kernelSubobject_factors
    apply AddCommGrpCat.ext
    intro k
    change X.δ i.succ (k.down • x) = 0
    rw [map_zsmul, hx, zsmul_zero]
  refine ⟨(NormalizedMooreComplex.objX X (n + 1)).factorThru f hf (ULift.up 1), ?_⟩
  have e := congrArg (fun g : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ X.obj (simplex (n + 1)) =>
      g (ULift.up 1)) (Subobject.factorThru_arrow _ _ hf)
  exact e.trans (one_zsmul x)


abbrev additiveForget : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

def vertexInsert (n : ℕ) : Vertex R n →ₗ[R] Vertex R (n + 1) where
  toFun x := Fin.cases 0 x
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i
    · simp
    · rfl
  map_smul' c x := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i
    · simp
    · rfl

def edgeInsert (n : ℕ) : Edge R n →ₗ[R] Edge R (n + 1) where
  toFun x := ⟨fun i j => Fin.cases (motive := fun _ => R) 0
      (fun a => Fin.cases (motive := fun _ => R) 0 (x.val a) j) i,
    by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact x.property j⟩
  map_add' x y := by
    apply Subtype.ext
    funext i j
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · rfl
  map_smul' c x := by
    apply Subtype.ext
    funext i j
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · rfl

def vertexAug : SimplicialObject.Augmented AddCommGrpCat.{u} where
  left := vertices R ⋙ additiveForget
  right := AddCommGrpCat.of R
  hom :=
    { app := fun _ => AddCommGrpCat.ofHom
        { toFun := TrivSqZeroExt.fst
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      naturality := by intros; apply AddCommGrpCat.ext; intro x; rfl }

def edgeAug : SimplicialObject.Augmented AddCommGrpCat.{u} where
  left := edges R ⋙ additiveForget
  right := AddCommGrpCat.of R
  hom :=
    { app := fun _ => AddCommGrpCat.ofHom
        { toFun := TrivSqZeroExt.fst
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      naturality := by intros; apply AddCommGrpCat.ext; intro x; rfl }

theorem face_index {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (SimplexCategory.δ i).toOrderHom j = i.succAbove j := rfl

theorem degeneracy_index {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    (SimplexCategory.σ i).toOrderHom j = i.predAbove j := by
  rfl

def vertexExtra : (vertexAug R).ExtraDegeneracy where
  s' := AddCommGrpCat.ofHom
    { toFun := fun a => ⟨a, 0⟩
      map_zero' := rfl
      map_add' := by
        intro a b
        apply TrivSqZeroExt.ext
        · rfl
        · exact (add_zero (0 : _)).symm }
  s := fun n => AddCommGrpCat.ofHom (squareZeroMap R (vertexInsert R n)).toAddMonoidHom
  s'_comp_ε := by
    apply AddCommGrpCat.ext
    intro x
    rfl
  s₀_comp_δ₁ := by
    apply AddCommGrpCat.ext
    intro x
    apply TrivSqZeroExt.ext
    · rfl
    · funext i
      have hi : i = (0 : Fin 1) := Fin.eq_zero i
      subst i
      rfl
  s_comp_δ₀ n := by
    apply AddCommGrpCat.ext
    intro x
    apply TrivSqZeroExt.ext
    · rfl
    · funext j
      change Fin.cases (motive := fun _ => R) 0 x.snd ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom j) = x.snd j
      rw [face_index, Fin.zero_succAbove]
      rfl
  s_comp_δ n i := by
    apply AddCommGrpCat.ext
    intro x
    apply TrivSqZeroExt.ext
    · rfl
    · funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · change Fin.cases (motive := fun _ => R) 0 x.snd ((SimplexCategory.δ i.succ).toOrderHom 0) = 0
        rw [face_index, Fin.succ_succAbove_zero]
        rfl
      · change Fin.cases (motive := fun _ => R) 0 x.snd ((SimplexCategory.δ i.succ).toOrderHom j.succ) =
          x.snd ((SimplexCategory.δ i).toOrderHom j)
        rw [face_index, Fin.succ_succAbove_succ, face_index]
        rfl
  s_comp_σ n i := by
    apply AddCommGrpCat.ext
    intro x
    apply TrivSqZeroExt.ext
    · rfl
    · funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · change Fin.cases (motive := fun _ => R) 0 x.snd ((SimplexCategory.σ i.succ).toOrderHom 0) = 0
        rw [degeneracy_index]
        simp [Fin.predAbove]
      · change Fin.cases (motive := fun _ => R) 0 x.snd ((SimplexCategory.σ i.succ).toOrderHom j.succ) =
          x.snd ((SimplexCategory.σ i).toOrderHom j)
        rw [degeneracy_index, Fin.succ_predAbove_succ, degeneracy_index]
        rfl

theorem edgeInsert_shift {m n : ℕ} (f : Fin (m + 2) → Fin (n + 2))
    (g : Fin (m + 1) → Fin (n + 1)) (h0 : f 0 = 0)
    (hs : ∀ i, f i.succ = (g i).succ) (x : Edge R n)
    (i j : Fin (m + 2)) :
    (edgeInsert R n x).val (f i) (f j) =
      (edgeInsert R m (edgePull R g x)).val i j := by
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [h0]
    rfl
  · rw [hs]
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [h0]
      rfl
    · rw [hs]
      rfl

def edgeExtra : (edgeAug R).ExtraDegeneracy where
  s' := AddCommGrpCat.ofHom
    { toFun := fun a => ⟨a, 0⟩
      map_zero' := rfl
      map_add' := by
        intro a b
        apply TrivSqZeroExt.ext
        · rfl
        · exact (add_zero (0 : _)).symm }
  s := fun n => AddCommGrpCat.ofHom (squareZeroMap R (edgeInsert R n)).toAddMonoidHom
  s'_comp_ε := by
    apply AddCommGrpCat.ext
    intro x
    rfl
  s₀_comp_δ₁ := by
    apply AddCommGrpCat.ext
    intro x
    apply TrivSqZeroExt.ext
    · rfl
    · apply Subtype.ext
      funext i j
      have hi : i = (0 : Fin 1) := Fin.eq_zero i
      have hj : j = (0 : Fin 1) := Fin.eq_zero j
      subst i
      subst j
      rfl
  s_comp_δ₀ n := by
    apply AddCommGrpCat.ext
    intro x
    apply TrivSqZeroExt.ext
    · rfl
    · apply Subtype.ext
      funext i j
      change (edgeInsert R n x.snd).val ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i)
        ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom j) = x.snd.val i j
      simp only [face_index, Fin.zero_succAbove]
      rfl
  s_comp_δ n i := by
    apply AddCommGrpCat.ext
    intro x
    apply TrivSqZeroExt.ext
    · rfl
    · apply Subtype.ext
      funext j k
      exact edgeInsert_shift R
        (SimplexCategory.δ i.succ).toOrderHom (SimplexCategory.δ i).toOrderHom
        (by rw [face_index, Fin.succ_succAbove_zero])
        (by intro a; simp only [face_index, Fin.succ_succAbove_succ]) x.snd j k
  s_comp_σ n i := by
    apply AddCommGrpCat.ext
    intro x
    apply TrivSqZeroExt.ext
    · rfl
    · apply Subtype.ext
      funext j k
      exact edgeInsert_shift R
        (SimplexCategory.σ i.succ).toOrderHom (SimplexCategory.σ i).toOrderHom
        (by rw [degeneracy_index]; simp [Fin.predAbove])
        (by intro a; simp only [degeneracy_index, Fin.succ_predAbove_succ]) x.snd j k


set_option maxHeartbeats 800000 in
theorem comparison_quasiIso : QuasiIso (additiveMooreMap (comparison R)) := by
  let f := Functor.whiskerRight (comparison R) additiveForget
  let F : vertexAug R ⟶ edgeAug R :=
    { left := f
      right := 𝟙 (AddCommGrpCat.of R)
      w := by
        ext i x
        rfl }
  let alt := alternatingFaceMapComplex AddCommGrpCat.{u}
  let single := ChainComplex.single₀ AddCommGrpCat.{u}
  let P := AddCommGrpCat.of R
  let a : HomotopyEquiv (alt.obj (vertices R ⋙ additiveForget)) (single.obj P) :=
    (vertexExtra R).homotopyEquiv
  let b : HomotopyEquiv (alt.obj (edges R ⋙ additiveForget)) (single.obj P) :=
    (edgeExtra R).homotopyEquiv
  letI : QuasiIso a.hom := a.quasiIso_hom
  letI : QuasiIso b.hom := b.quasiIso_hom
  have he : alt.map f ≫ b.hom = a.hom := by
    have H := (AlternatingFaceMapComplex.ε (C := AddCommGrpCat.{u})).naturality F
    calc
      alt.map f ≫ b.hom = a.hom ≫ single.map (𝟙 P) := H
      _ = a.hom ≫ 𝟙 _ := congrArg (fun g => a.hom ≫ g) (single.map_id P)
      _ = a.hom := Category.comp_id _
  letI : QuasiIso (alt.map f) := (quasiIso_iff_comp_right _ b.hom).1
    (Eq.mpr (congrArg (fun g => QuasiIso g) he) a.quasiIso_hom)
  let a' : HomotopyEquiv (N (vertices R ⋙ additiveForget)) (alt.obj (vertices R ⋙ additiveForget)) :=
    DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
  let b' : HomotopyEquiv (N (edges R ⋙ additiveForget)) (alt.obj (edges R ⋙ additiveForget)) :=
    DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
  letI : QuasiIso a'.hom := a'.quasiIso_hom
  letI : QuasiIso b'.hom := b'.quasiIso_hom
  have hn : additiveMooreMap (comparison R) ≫ b'.hom = a'.hom ≫ alt.map f := by
    exact (inclusionOfMooreComplex AddCommGrpCat.{u}).naturality f
  exact (quasiIso_iff_comp_right _ b'.hom).1
    (Eq.mpr (congrArg (fun g => QuasiIso g) hn) (quasiIso_comp a'.hom (alt.map f)))


abbrev Diff (n : ℕ) := KaehlerDifferential (vertexRing R n) (edgeRing R n)

def edgeFace {n : ℕ} (i : Fin (n + 2)) (b : edgeRing R (n + 1)) : edgeRing R n :=
  (edges R).δ i b

theorem edge_face_fst {n : ℕ} (i : Fin (n + 2)) (b : edgeRing R (n + 1)) :
    (edgeFace R i b).fst = b.fst := by
  rfl

theorem edge_face_snd {n : ℕ} (i : Fin (n + 2)) (b : edgeRing R (n + 1)) :
    (edgeFace R i b).snd = edgePull R (SimplexCategory.δ i).toOrderHom b.snd := by
  rfl

theorem edge_face_cycle (i : Fin 3) :
    ∃ a : vertexRing R 1, edgeFace R i (TrivSqZeroExt.inr (edgeCycle R)) =
      vertexToEdge R 1 a := by
  refine Fin.cases ?_ (fun j => ?_) i
  · refine ⟨TrivSqZeroExt.inr (edgeCycleVertex R), ?_⟩
    apply TrivSqZeroExt.ext
    · rfl
    · exact edgeCycle_face_zero R
  · refine ⟨0, ?_⟩
    rw [map_zero]
    apply TrivSqZeroExt.ext
    · rfl
    · exact edgeCycle_face_pos R j

set_option maxHeartbeats 800000 in
theorem differential_nonacyclic [Nontrivial R] (M : SimplicialObject AddCommGrpCat.{u})
    (hM : IsDifferentialDiagram (comparison R) M) : ¬ (N M).Acyclic := by
  obtain ⟨e, he⟩ := hM
  let E (n : ℕ) : M.obj (simplex n) ≅ AddCommGrpCat.of (Diff R n) :=
    e (simplex n)
  let F {n : ℕ} (i : Fin (n + 2)) : Diff R (n + 1) →+ Diff R n :=
    ((E (n + 1)).inv ≫ M.δ i ≫ (E n).hom).hom
  have FD {n : ℕ} (i : Fin (n + 2)) (b : edgeRing R (n + 1)) :
      F i (KaehlerDifferential.D (vertexRing R (n + 1)) (edgeRing R (n + 1)) b) =
        KaehlerDifferential.D (vertexRing R n) (edgeRing R n) (edgeFace R i b) :=
    (he (SimplexCategory.δ i).op).2 b
  have FS {n : ℕ} (i : Fin (n + 2)) (b : edgeRing R (n + 1)) (w : Diff R (n + 1)) :
      F i (b • w) = edgeFace R i b • F i w :=
    (he (SimplexCategory.δ i).op).1 b w
  have cocycle (w : Diff R 3) :
      triangleDetector R (F (0 : Fin 4) w) - triangleDetector R (F (1 : Fin 4) w) +
      triangleDetector R (F (2 : Fin 4) w) - triangleDetector R (F (3 : Fin 4) w) = 0 := by
    let T (i : Fin 4) : Diff R 3 →+ R := (triangleDetector R).toAddMonoidHom.comp (F i)
    have TS (i : Fin 4) (b : edgeRing R 3) (z : Diff R 3) :
        T i (b • z) = b.fst * T i z := by
      change triangleDetector R (F i (b • z)) = b.fst * triangleDetector R (F i z)
      rw [FS, map_smul]
      change (edgeFace R i b).fst * triangleDetector R (F i z) =
        b.fst * triangleDetector R (F i z)
      rw [edge_face_fst]
    let U : Diff R 3 →+ R := T 0 - T 1 + T 2 - T 3
    change U w = 0
    have hu : w ∈ Submodule.span (edgeRing R 3)
        (Set.range (KaehlerDifferential.D (vertexRing R 3) (edgeRing R 3))) := by
      rw [KaehlerDifferential.span_range_derivation]
      exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b, rfl⟩ := hw
      have hD (i : Fin 4) : T i (KaehlerDifferential.D (vertexRing R 3) (edgeRing R 3) b) =
          triangle R (edgePull R (SimplexCategory.δ i).toOrderHom b.snd) := by
        change triangleDetector R (F i (KaehlerDifferential.D (vertexRing R 3) (edgeRing R 3) b)) = _
        rw [FD, triangleDetector_D, edge_face_snd]
      change T 0 _ - T 1 _ + T 2 _ - T 3 _ = 0
      simpa only [hD] using (triangle_cocycle R b.snd)
    | zero => exact map_zero U
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul b z _ hz =>
      change T 0 (b • z) - T 1 (b • z) + T 2 (b • z) - T 3 (b • z) = 0
      simp only [TS, ← mul_sub, ← mul_add]
      change b.fst * U z = 0
      rw [hz, mul_zero]
  let b : edgeRing R 2 := TrivSqZeroExt.inr (edgeCycle R)
  let db : Diff R 2 := KaehlerDifferential.D (vertexRing R 2) (edgeRing R 2) b
  let x : M.obj (simplex 2) := (E 2).inv db
  have hx (i : Fin 3) : M.δ i x = 0 := by
    apply (AddCommGrpCat.mono_iff_injective (E 1).hom).1 inferInstance
    rw [map_zero]
    change F i (KaehlerDifferential.D (vertexRing R 2) (edgeRing R 2) b) = 0
    rw [FD]
    obtain ⟨a, ha⟩ := edge_face_cycle R i
    rw [show edgeFace R i b = vertexToEdge R 1 a from ha]
    exact (KaehlerDifferential.D (vertexRing R 1) (edgeRing R 1)).map_algebraMap a
  obtain ⟨z, hz⟩ := mooreLift x (fun i => hx i.succ)
  have hz0 : (N M).d 2 1 z = 0 := by
    apply mooreIncl_injective M 1
    rw [map_zero, mooreIncl_d, hz, hx]
  intro ac
  have hprev : (ComplexShape.down ℕ).prev 2 = 3 := by
    exact ComplexShape.prev_eq' (ComplexShape.down ℕ) rfl
  have hnext : (ComplexShape.down ℕ).next 2 = 1 := by
    exact ChainComplex.next_nat_succ 1
  have ex := (ShortComplex.ab_exact_iff ((N M).sc' 3 2 1)).1
    ((HomologicalComplex.exactAt_iff' (N M) 3 2 1 hprev hnext).1 (ac 2))
  obtain ⟨y, hy⟩ := ex z hz0
  change (N M).d 3 2 y = z at hy
  let y' : M.obj (simplex 3) := mooreIncl M 3 y
  have hy0 : M.δ (0 : Fin 4) y' = x := by
    rw [← mooreIncl_d 2 y, hy, hz]
  have hypos (i : Fin 3) : M.δ i.succ y' = 0 := mooreIncl_face i y
  let v : Diff R 3 := (E 3).hom y'
  have hv (i : Fin 4) : F i v = (E 2).hom (M.δ i y') := by
    change (E 2).hom (M.δ i ((E 3).inv ((E 3).hom y'))) = _
    rw [← AddCommGrpCat.comp_apply (E 3).hom (E 3).inv y', Iso.hom_inv_id,
      AddCommGrpCat.id_apply]
  have hv0 : F (0 : Fin 4) v = db := by
    rw [hv, hy0]
    change (E 2).hom ((E 2).inv db) = db
    rw [← AddCommGrpCat.comp_apply, Iso.inv_hom_id, AddCommGrpCat.id_apply]
  have hvpos (i : Fin 3) : F i.succ v = 0 := by
    simp only [hv, hypos, map_zero]
  have h1 := hvpos (0 : Fin 3)
  have h2 := hvpos (1 : Fin 3)
  have h3 := hvpos (2 : Fin 3)
  change F (1 : Fin 4) v = 0 at h1
  change F (2 : Fin 4) v = 0 at h2
  change F (3 : Fin 4) v = 0 at h3
  have hc := cocycle v
  simp only [hv0, h1, h2, h3, map_zero, sub_zero, add_zero] at hc
  change triangleDetector R (KaehlerDifferential.D (vertexRing R 2) (edgeRing R 2) b) = 0 at hc
  rw [triangleDetector_D] at hc
  exact one_ne_zero ((triangle_edgeCycle R).symm.trans hc)

end OMA.Mo391970

open OMA.Mo391970

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391970.main) := by
  intro h
  let R := ULift ℤ
  obtain ⟨M, hM, ha⟩ := h (vertices R) (edges R) (comparison R) (comparison_quasiIso R)
  exact differential_nonacyclic R M hM ha
