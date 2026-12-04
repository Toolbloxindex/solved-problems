module

public import OriginalClaim

@[expose] public section

open CategoryTheory AlgebraicGeometry BigOperators
open scoped Simplicial

namespace OMA.Mo393635

universe u

noncomputable section

abbrev Vert (m : SimplexCategory) := Fin (m.len + 1)

instance liftedIntegersDomain : IsDomain (ULift.{u} ℤ) :=
  Function.Injective.isDomain ULift.ringEquiv.toRingHom ULift.ringEquiv.injective

abbrev Poly (m : SimplexCategory) := MvPolynomial (Fin m.len) (ULift.{u} ℤ)

def coord (m : SimplexCategory) : Vert m → Poly.{u} m :=
  Fin.cases (1 - ∑ i : Fin m.len, MvPolynomial.X i) MvPolynomial.X

@[simp] theorem coord_succ (m : SimplexCategory) (i : Fin m.len) :
    coord.{u} m i.succ = MvPolynomial.X i := rfl

theorem sum_coord (m : SimplexCategory) : ∑ i, coord.{u} m i = 1 := by
  rw [Fin.sum_univ_succ]
  simp [coord]

def subst {m : SimplexCategory} {R : Type u} [CommRing R] (p : Vert m → R) :
    Poly.{u} m →+* R :=
  MvPolynomial.eval₂Hom ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom)
    (fun i => p i.succ)

theorem subst_coord {m : SimplexCategory} {R : Type u} [CommRing R]
    (p : Vert m → R) (hp : ∑ i, p i = 1) (i : Vert m) :
    subst p (coord m i) = p i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.sum_univ_succ] at hp
    simp [coord, subst]
    rw [← hp, add_sub_cancel_right]
  · simp [subst]

theorem poly_ext {m : SimplexCategory} {R : Type u} [CommRing R]
    {f g : Poly.{u} m →+* R}
    (h : ∀ i, f (coord m i) = g (coord m i)) : f = g := by
  apply MvPolynomial.ringHom_ext
  · intro r
    have hr : r = (r.down : ULift.{u} ℤ) := rfl
    rw [hr, map_intCast, map_intCast, map_intCast]
  · exact fun i => h i.succ

theorem sum_push {A B R : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    [AddCommMonoid R] (f : A → B) (p : A → R) :
    ∑ j, FunOnFinite.map f p j = ∑ i, p i := by
  classical
  simpa only [FunOnFinite.map_apply_apply] using
    (Finset.sum_fiberwise Finset.univ f p)

theorem map_push {A B R T : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    [CommRing R] [CommRing T] (f : A → B) (p : A → R) (g : R →+* T) (j : B) :
    g (FunOnFinite.map f p j) = FunOnFinite.map f (g ∘ p) j := by
  simp [FunOnFinite.map_apply_apply, map_sum, Function.comp_def]

def change {m k : SimplexCategory} (f : Vert m → Vert k) :
    Poly.{u} k →+* Poly.{u} m :=
  subst (FunOnFinite.map f (coord m))

@[simp] theorem change_coord {m k : SimplexCategory} (f : Vert m → Vert k) (j : Vert k) :
    change.{u} f (coord k j) = FunOnFinite.map f (coord m) j :=
  subst_coord _ ((sum_push _ _).trans (sum_coord _)) _

theorem change_id (m : SimplexCategory) : change.{u} (id : Vert m → Vert m) = RingHom.id _ := by
  apply poly_ext
  intro i
  simp [FunOnFinite.map_id]

theorem change_comp {m k l : SimplexCategory} (f : Vert m → Vert k) (g : Vert k → Vert l) :
    change.{u} (g ∘ f) = (change f).comp (change g) := by
  apply poly_ext
  intro i
  simp only [change_coord, RingHom.comp_apply, map_push, FunOnFinite.map_comp, Function.comp_apply]
  congr 1
  funext j
  exact (change_coord f j).symm

abbrev rings : SimplexCategoryᵒᵖ ⥤ CommRingCat.{u} where
  obj m := CommRingCat.of (Poly.{u} m.unop)
  map f := CommRingCat.ofHom (change f.unop.toOrderHom)
  map_id m := CommRingCat.hom_ext (change_id m.unop)
  map_comp f g := CommRingCat.hom_ext (change_comp g.unop.toOrderHom f.unop.toOrderHom)

def boundaryIdeal (n : SimplexCategory) : Ideal (Poly.{u} n) :=
  Ideal.span {∏ i, coord n i}

abbrev boundaryRing (n : SimplexCategory) : CommRingCat.{u} :=
  CommRingCat.of (Poly.{u} n ⧸ boundaryIdeal n)

abbrev diagram : CosimplicialObject Scheme.{u} := rings.rightOp ⋙ Scheme.Spec

def target (n : SimplexCategory) : Scheme.{u} := Scheme.Spec.obj (Opposite.op (boundaryRing n))

abbrev Simps (n m : SimplexCategory) :=
  {p : Vert n → Poly.{u} m // (∑ i, p i = 1) ∧ ∃ i, p i = 0}

def mapSimps {n m k : SimplexCategory} (f : Vert m → Vert k) (p : Simps.{u} n k) :
    Simps.{u} n m :=
  ⟨change f ∘ p.val, by
    constructor
    · simp [← map_sum, p.property.1]
    · obtain ⟨i, hi⟩ := p.property.2
      exact ⟨i, by simp [hi]⟩⟩

abbrev algBoundary (n : SimplexCategory) : SSet.{u} where
  obj m := Simps.{u} n m.unop
  map f := TypeCat.ofHom (fun p => mapSimps f.unop.toOrderHom p)
  map_id m := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    funext i
    change change (id : Vert m.unop → Vert m.unop) (p.val i) = p.val i
    rw [change_id]
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    funext i
    exact DFunLike.congr_fun (change_comp g.unop.toOrderHom f.unop.toOrderHom) _

def ringToSimplex {n m : SimplexCategory}
    (f : (Poly.{u} n ⧸ boundaryIdeal n) →+* Poly.{u} m) : Simps.{u} n m := by
  let g := f.comp (Ideal.Quotient.mk (boundaryIdeal n))
  refine ⟨fun i => g (coord n i), ?_, ?_⟩
  · rw [← map_sum, sum_coord, map_one]
  · have hprod : ∏ i, g (coord n i) = 0 := by
      rw [← map_prod]
      change f (Ideal.Quotient.mk _ _) = 0
      have hmem : (∏ i, coord.{u} n i) ∈ boundaryIdeal.{u} n :=
        Ideal.subset_span (Set.mem_singleton _)
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
    exact ⟨i, hi⟩

def simplexToRing {n m : SimplexCategory} (p : Simps.{u} n m) :
    (Poly.{u} n ⧸ boundaryIdeal n) →+* Poly.{u} m :=
  Ideal.Quotient.lift _ (subst p.val) (by
    intro a ha
    have h : boundaryIdeal.{u} n ≤ RingHom.ker (subst p.val) := by
      apply Ideal.span_le.mpr
      intro b hb
      obtain rfl : b = ∏ i, coord.{u} n i := hb
      change subst p.val _ = 0
      rw [map_prod]
      simp only [subst_coord _ p.property.1]
      obtain ⟨i, hi⟩ := p.property.2
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    exact RingHom.mem_ker.mp (h ha))

def ringSimplexEquiv (n m : SimplexCategory) :
    ((Poly.{u} n ⧸ boundaryIdeal n) →+* Poly.{u} m) ≃ Simps.{u} n m where
  toFun := ringToSimplex
  invFun := simplexToRing
  left_inv f := by
    apply Ideal.Quotient.ringHom_ext
    apply poly_ext
    intro i
    simp only [RingHom.comp_apply, simplexToRing, Ideal.Quotient.lift_mk]
    exact subst_coord _ (ringToSimplex f).property.1 i
  right_inv p := by
    apply Subtype.ext
    funext i
    change simplexToRing p (Ideal.Quotient.mk _ (coord n i)) = p.val i
    simp only [simplexToRing, Ideal.Quotient.lift_mk]
    exact subst_coord _ p.property.1 i

def schemeSimplex (n m : SimplexCategory) :
    (diagram.{u}.obj m ⟶ target.{u} n) ≃ Simps.{u} n m :=
  ((Functor.FullyFaithful.ofFullyFaithful Scheme.Spec).homEquiv.symm).trans
    ((show ((Opposite.op (CommRingCat.of (Poly.{u} m))) ⟶ Opposite.op (boundaryRing.{u} n)) ≃
        ((Poly.{u} n ⧸ boundaryIdeal n) →+* Poly.{u} m) from
        { toFun := fun f => f.unop.hom
          invFun := fun f => (CommRingCat.ofHom f).op
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }).trans (ringSimplexEquiv n m))

def schemeIso (n : SimplexCategory) :
    diagram.{u}.op ⋙ yoneda.obj (target.{u} n) ≅ algBoundary.{u} n :=
  NatIso.ofComponents (fun m => (schemeSimplex n m.unop).toIso) (by
    intro m k f
    apply ConcreteCategory.hom_ext
    intro g
    apply Subtype.ext
    funext j
    have hg := Scheme.Spec.preimage_comp (diagram.{u}.map f.unop) g
    change (ringToSimplex (Scheme.Spec.preimage (diagram.{u}.map f.unop ≫ g)).unop.hom).val j =
      change f.unop.toOrderHom ((ringToSimplex (Scheme.Spec.preimage g).unop.hom).val j)
    erw [hg]
    have e : Scheme.Spec.preimage (diagram.{u}.map f.unop) =
        (CommRingCat.ofHom (change f.unop.toOrderHom)).op := by
      exact Functor.preimage_map (F := Scheme.Spec) _
    erw [e]
    rfl)

abbrev Points (m : SimplexCategory) := stdSimplex ℝ (Vert m)

/-- The two representations of a finite standard simplex have identical coordinates. -/
def simplexCoordinates (m : SimplexCategory) :
    Convexity.StdSimplex ℝ (Vert m) ≃ₜ Points m :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Vert m)).toHomeomorph.trans
    (Homeomorph.setCongr (by
      change Set.range (fun p : Convexity.StdSimplex ℝ (Vert m) =>
        (p.weights : Vert m → ℝ)) = stdSimplex ℝ (Vert m)
      rw [Convexity.StdSimplex.range_toFun_comp_weights, stdSimplex_eq_inter]))

theorem simplexCoordinates_map {m k : SimplexCategory} (f : m ⟶ k)
    (p : Convexity.StdSimplex ℝ (Vert m)) :
    simplexCoordinates k (Convexity.StdSimplex.map f.toOrderHom p) =
      stdSimplex.map f.toOrderHom (simplexCoordinates m p) := by
  apply Subtype.ext
  change ((Convexity.StdSimplex.map f.toOrderHom p).weights : Vert k → ℝ) =
    FunOnFinite.linearMap ℝ ℝ f.toOrderHom (fun i => p.weights i)
  rw [Convexity.StdSimplex.weights_map]
  have h : (Finsupp.linearEquivFunOnFinite ℝ ℝ (Vert m)).symm
      (fun i => p.weights i) = p.weights := by
    exact Finsupp.linearEquivFunOnFinite_symm_coe ℝ ℝ (Vert m) p.weights
  change _ = (Finsupp.linearEquivFunOnFinite ℝ ℝ (Vert k))
    (Finsupp.lmapDomain ℝ ℝ f.toOrderHom
      ((Finsupp.linearEquivFunOnFinite ℝ ℝ (Vert m)).symm (fun i => p.weights i)))
  rw [h]
  rfl

def pullCell (X : SSet.{u}) (m : SimplexCategory) (x : X.obj (Opposite.op m)) :
    C(Points m, SSet.toTop.obj X) :=
  (((sSetTopAdj.unit.app X).app (Opposite.op m) x).down.hom).comp
    ((⟨ULift.up, Homeomorph.ulift.continuous_invFun⟩ :
      C(Convexity.StdSimplex ℝ (Vert m), SimplexCategory.toTop.{u}.obj m)).comp
      ⟨(simplexCoordinates m).symm, (simplexCoordinates m).continuous_invFun⟩)

theorem pullCell_natural (X : SSet.{u}) {m k : SimplexCategory} (f : m ⟶ k)
    (x : X.obj (Opposite.op k)) (p : Points m) :
    pullCell X m (X.map f.op x) p =
      pullCell X k x (stdSimplex.map f.toOrderHom p) := by
  have h := (sSetTopAdj.unit.app X).naturality f.op
  have hv := congrArg (fun g : X.obj (Opposite.op k) ⟶ _ => g x) h
  have hc := congrArg (fun g : ULift (SimplexCategory.toTop.{u}.obj m ⟶ SSet.toTop.obj X) =>
    g.down (ULift.up ((simplexCoordinates m).symm p))) hv
  change pullCell X m (X.map f.op x) p =
    (((sSetTopAdj.unit.app X).app (Opposite.op k) x).down.hom)
      (ULift.up (Convexity.StdSimplex.map f.toOrderHom ((simplexCoordinates m).symm p))) at hc
  rw [hc]
  change _ = (((sSetTopAdj.unit.app X).app (Opposite.op k) x).down.hom)
    (ULift.up ((simplexCoordinates k).symm (stdSimplex.map f.toOrderHom p)))
  have h := simplexCoordinates_map f ((simplexCoordinates m).symm p)
  rw [Homeomorph.apply_symm_apply] at h
  rw [← h, Homeomorph.symm_apply_apply]

def cellFamily {X : SSet.{u}} {Z : TopCat.{u}}
    (F : ∀ m : SimplexCategory, X.obj (Opposite.op m) → C(Points m, Z))
    (hF : ∀ {m k : SimplexCategory} (f : m ⟶ k) (x : X.obj (Opposite.op k)) (p : Points m),
      F m (X.map f.op x) p = F k x (stdSimplex.map f.toOrderHom p)) :
    X ⟶ TopCat.toSSet.obj Z := {
    app m := TypeCat.ofHom fun x =>
      ⟨TopCat.ofHom ((F m.unop x).comp
        ((⟨simplexCoordinates m.unop, (simplexCoordinates m.unop).continuous_toFun⟩ :
          C(Convexity.StdSimplex ℝ (Vert m.unop), Points m.unop)).comp
          ⟨ULift.down, Homeomorph.ulift.continuous_toFun⟩))⟩
    naturality := by
      intro m k f
      apply ConcreteCategory.hom_ext
      intro x
      apply ULift.ext
      apply TopCat.Hom.ext
      ext p
      change F k.unop (X.map f x) (simplexCoordinates k.unop p.down) =
        F m.unop x (simplexCoordinates m.unop (Convexity.StdSimplex.map f.unop.toOrderHom p.down))
      rw [simplexCoordinates_map]
      exact hF f.unop x (simplexCoordinates k.unop p.down) }

def glueCells {X : SSet.{u}} {Z : TopCat.{u}}
    (F : ∀ m : SimplexCategory, X.obj (Opposite.op m) → C(Points m, Z))
    (hF : ∀ {m k : SimplexCategory} (f : m ⟶ k) (x : X.obj (Opposite.op k)) (p : Points m),
      F m (X.map f.op x) p = F k x (stdSimplex.map f.toOrderHom p)) :
    SSet.toTop.obj X ⟶ Z :=
  (sSetTopAdj.homEquiv X Z).symm (cellFamily F hF)

theorem glueCells_apply {X : SSet.{u}} {Z : TopCat.{u}}
    (F : ∀ m : SimplexCategory, X.obj (Opposite.op m) → C(Points m, Z))
    (hF : ∀ {m k : SimplexCategory} (f : m ⟶ k) (x : X.obj (Opposite.op k)) (p : Points m),
      F m (X.map f.op x) p = F k x (stdSimplex.map f.toOrderHom p))
    (m : SimplexCategory) (x : X.obj (Opposite.op m)) (p : Points m) :
    glueCells F hF (pullCell X m x p) = F m x p := by
  have h := (sSetTopAdj.homEquiv X Z).apply_symm_apply (cellFamily F hF)
  change (sSetTopAdj.homEquiv X Z) (glueCells F hF) = _ at h
  rw [Adjunction.homEquiv_unit] at h
  have hv := congrArg (fun g : X ⟶ TopCat.toSSet.obj Z =>
    (show SimplexCategory.toTop.{u}.obj m ⟶ Z from (g.app (Opposite.op m) x).down)
      (ULift.up ((simplexCoordinates m).symm p))) h
  change glueCells F hF (pullCell X m x p) =
    F m x (simplexCoordinates m ((simplexCoordinates m).symm p)) at hv
  simpa only [Homeomorph.apply_symm_apply] using hv

theorem geom_ext {X : SSet.{u}} {Z : TopCat.{u}} {f g : SSet.toTop.obj X ⟶ Z}
    (h : ∀ m x p, f (pullCell X m x p) = g (pullCell X m x p)) : f = g := by
  apply (sSetTopAdj.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  apply ULift.ext
  apply TopCat.Hom.ext
  ext p
  have hv := h m.unop x (simplexCoordinates m.unop p.down)
  change f ((((sSetTopAdj.unit.app X).app m x).down.hom)
      (ULift.up ((simplexCoordinates m.unop).symm (simplexCoordinates m.unop p.down)))) =
    g ((((sSetTopAdj.unit.app X).app m x).down.hom)
      (ULift.up ((simplexCoordinates m.unop).symm (simplexCoordinates m.unop p.down)))) at hv
  rw [Homeomorph.symm_apply_apply] at hv
  cases p
  exact hv

theorem geom_homotopic {X : SSet.{u}} {Z : TopCat.{u}} {f g : SSet.toTop.obj X ⟶ Z}
    (H : ∀ m : SimplexCategory, X.obj (Opposite.op m) → C(Points m × unitInterval, Z))
    (hH : ∀ {m k : SimplexCategory} (a : m ⟶ k) (x : X.obj (Opposite.op k))
      (p : Points m) (t : unitInterval),
        H m (X.map a.op x) (p, t) = H k x (stdSimplex.map a.toOrderHom p, t))
    (h0 : ∀ m x p, H m x (p, 0) = f (pullCell X m x p))
    (h1 : ∀ m x p, H m x (p, 1) = g (pullCell X m x p)) :
    f.hom.Homotopic g.hom := by
  let G := fun m x => (H m x).curry
  have hG : ∀ {m k : SimplexCategory} (a : m ⟶ k) (x : X.obj (Opposite.op k))
      (p : Points m), G m (X.map a.op x) p = G k x (stdSimplex.map a.toOrderHom p) := by
    intro m k a x p
    ext t
    exact hH a x p t
  let F : SSet.toTop.obj X ⟶ TopCat.of C(unitInterval, Z) := glueCells G hG
  have key (t : unitInterval) (j : SSet.toTop.obj X ⟶ Z)
      (hj : ∀ m x p, H m x (p, t) = j (pullCell X m x p)) :
      F ≫ TopCat.ofHom ⟨fun x => x t, continuous_eval_const t⟩ = j := by
    apply geom_ext
    intro m x p
    change F (pullCell X m x p) t = _
    rw [glueCells_apply]
    exact hj m x p
  refine ⟨⟨F.hom.uncurry.comp ⟨Prod.swap, continuous_swap⟩, ?_, ?_⟩⟩
  · intro x
    exact congrArg (fun k : SSet.toTop.obj X ⟶ Z => k x) (key 0 f h0)
  · intro x
    exact congrArg (fun k : SSet.toTop.obj X ⟶ Z => k x) (key 1 g h1)

abbrev push := @FunOnFinite.map

theorem push_sum {A B R : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    [AddCommMonoid R] (f : A → B) (p q : A → R) :
    push f (p + q) = push f p + push f q := by
  ext i
  simp [push, FunOnFinite.map_apply_apply, Finset.sum_add_distrib]

theorem push_mul {A B R : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    [CommRing R] (f : A → B) (p : A → R) (a : R) :
    push f (fun i => a * p i) = fun j => a * push f p j := by
  ext i
  simp [push, FunOnFinite.map_apply_apply, Finset.mul_sum]

theorem push_zero {A B R : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    [AddCommMonoid R] (f : A → B) : push f (0 : A → R) = 0 := by
  ext i
  simp [push, FunOnFinite.map_apply_apply]

theorem push_comp {A B C R : Type*} [Finite A] [Finite B] [Finite C]
    [AddCommMonoid R] (g : B → C) (f : A → B) (p : A → R) :
    push g (push f p) = push (g ∘ f) p :=
  (congrFun (FunOnFinite.map_comp g f) p).symm

theorem push_point {A B : Type*} [Fintype A] [Fintype B] (f : A → B)
    (p : stdSimplex ℝ A) : (stdSimplex.map f p).val = push f p.val := rfl

def vertexValue {m : SimplexCategory} (j : Vert m) : Poly.{u} m →+* ULift.{u} ℤ :=
  subst (m := m) (R := ULift.{u} ℤ) (Pi.single j 1)

theorem vertexValue_coord {m : SimplexCategory} (j i : Vert m) :
    vertexValue.{u} j (coord m i) = (Pi.single j (1 : ULift.{u} ℤ) : Vert m → ULift.{u} ℤ) i :=
  subst_coord (m := m) (Pi.single j (1 : ULift.{u} ℤ)) (by simp) i

theorem vertexValue_change {m k : SimplexCategory} (f : Vert m → Vert k) (i : Vert m) :
    (vertexValue.{u} i).comp (change f) = vertexValue (f i) := by
  apply poly_ext
  intro j
  simp only [RingHom.comp_apply, change_coord, map_push, vertexValue_coord]
  have hv : (vertexValue.{u} i : Poly m → ULift.{u} ℤ) ∘ coord m = Pi.single i 1 :=
    funext (vertexValue_coord i)
  rw [hv, FunOnFinite.map_piSingle]

theorem markExists {n : SimplexCategory} (p : Vert n → ULift.{u} ℤ)
    (hp : ∑ i, p i = 1) : ∃ i, p i ≠ 0 := by
  by_contra! h
  simp [h] at hp

def marked {n : SimplexCategory} (p : Vert n → ULift.{u} ℤ) (hp : ∑ i, p i = 1) :
    Vert n := Classical.choose (markExists p hp)

theorem marked_nonzero {n : SimplexCategory} (p : Vert n → ULift.{u} ℤ) (hp : ∑ i, p i = 1) :
    p (marked p hp) ≠ 0 := Classical.choose_spec (markExists p hp)

def labels {n m : SimplexCategory} (p : Simps.{u} n m) (i : Vert m) : Vert n :=
  marked (fun j => vertexValue i (p.val j)) (by rw [← map_sum, p.property.1, map_one])

theorem labels_map {n m k : SimplexCategory} (f : Vert m → Vert k) (p : Simps.{u} n k) :
    labels (mapSimps f p) = labels p ∘ f := by
  funext i
  unfold labels
  congr 1
  funext j
  exact DFunLike.congr_fun (vertexValue_change f i) (p.val j)

theorem labels_ne {n m : SimplexCategory} (p : Simps.{u} n m) {j : Vert n}
    (hj : p.val j = 0) : ∀ i, labels p i ≠ j := by
  intro i h
  have hn := marked_nonzero (fun j => vertexValue i (p.val j)) (by rw [← map_sum, p.property.1, map_one])
  change vertexValue i (p.val (labels p i)) ≠ 0 at hn
  exact hn (by rw [h, hj, map_zero])

def linearSimplex {n m : SimplexCategory} (f : Vert m → Vert n)
    (hf : ∃ j, ∀ i, f i ≠ j) : Simps.{u} n m :=
  ⟨push f (coord m), by
    constructor
    · exact (sum_push _ _).trans (sum_coord _)
    · obtain ⟨j, hj⟩ := hf
      exact ⟨j, by simp [push, FunOnFinite.map_apply_apply, hj]⟩⟩

theorem linear_map {n m k : SimplexCategory} (f : Vert m → Vert k) (g : Vert k → Vert n)
    (hg : ∃ j, ∀ i, g i ≠ j) :
    mapSimps f (linearSimplex.{u} g hg) =
      linearSimplex (g ∘ f) (hg.imp fun _ hj i => hj (f i)) := by
  apply Subtype.ext
  funext j
  change change f (push g (coord k) j) = push (g ∘ f) (coord m) j
  rw [map_push]
  have e : (change.{u} f : Poly k → Poly m) ∘ coord k = push f (coord m) :=
    funext (change_coord f)
  rw [e]
  exact congrFun (push_comp g f (coord m)) j

theorem linear_congr {n m : SimplexCategory} {f g : Vert m → Vert n}
    {hf : ∃ j, ∀ i, f i ≠ j} {hg : ∃ j, ∀ i, g i ≠ j} (h : f = g) :
    linearSimplex.{u} f hf = linearSimplex g hg := by
  subst g
  rfl

theorem labels_linear {n m : SimplexCategory} (f : Vert m → Vert n)
    (hf : ∃ j, ∀ i, f i ≠ j) : labels (linearSimplex.{u} f hf) = f := by
  funext i
  have h := marked_nonzero (fun j => vertexValue i ((linearSimplex.{u} f hf).val j)) (by rw [← map_sum, (linearSimplex.{u} f hf).property.1, map_one])
  change vertexValue i ((linearSimplex.{u} f hf).val (labels (linearSimplex.{u} f hf) i)) ≠ 0 at h
  have e : (fun j => vertexValue i ((linearSimplex.{u} f hf).val j)) =
      Pi.single (f i) (1 : ULift.{u} ℤ) := by
    funext j
    rw [show (linearSimplex.{u} f hf).val j = push f (coord m) j from rfl, map_push]
    have hv : (vertexValue.{u} i : Poly m → ULift.{u} ℤ) ∘ coord m = Pi.single i 1 :=
      funext (vertexValue_coord i)
    rw [hv, FunOnFinite.map_piSingle]
  by_contra hn
  apply h
  exact (congrFun e _).trans (by simp [hn])

def straight {n m : SimplexCategory} (p : Simps.{u} n m) : Simps.{u} n m :=
  linearSimplex (labels p) (p.property.2.imp fun _ => labels_ne p)

abbrev joinOrd (m k : SimplexCategory) := SimplexCategory.mk (m.len + k.len + 1)

def joinCast (m k : SimplexCategory) :
    Vert (joinOrd m k) ≃o Fin ((m.len + 1) + (k.len + 1)) :=
  Fin.castOrderIso (by change m.len + k.len + 1 + 1 = _; omega)

def jleft (m k : SimplexCategory) (i : Vert m) : Vert (joinOrd m k) :=
  (joinCast m k).symm (Fin.castAdd _ i)

def jright (m k : SimplexCategory) (i : Vert k) : Vert (joinOrd m k) :=
  (joinCast m k).symm (Fin.natAdd _ i)

def pack {m k : SimplexCategory} {A : Type*} (p : Vert m → A) (q : Vert k → A)
    (i : Vert (joinOrd m k)) : A :=
  Fin.addCases p q (joinCast m k i)

@[simp] theorem pack_left {m k : SimplexCategory} {A : Type*}
    (p : Vert m → A) (q : Vert k → A) (i : Vert m) :
    pack p q (jleft m k i) = p i := by simp [pack, jleft]

@[simp] theorem pack_right {m k : SimplexCategory} {A : Type*}
    (p : Vert m → A) (q : Vert k → A) (i : Vert k) :
    pack p q (jright m k i) = q i := by simp [pack, jright]

theorem join_cases {m k : SimplexCategory} (i : Vert (joinOrd m k)) :
    (∃ j, i = jleft m k j) ∨ ∃ j, i = jright m k j := by
  have e := (joinCast m k).symm_apply_apply i
  rw [← e]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) (joinCast m k i)
  · exact Or.inl ⟨j, rfl⟩
  · exact Or.inr ⟨j, rfl⟩

theorem sum_join {m k : SimplexCategory} {R : Type*} [AddCommMonoid R]
    (p : Vert (joinOrd m k) → R) :
    ∑ i, p i = (∑ i, p (jleft m k i)) + ∑ i, p (jright m k i) := by
  rw [← (joinCast m k).symm.toEquiv.sum_comp p, Fin.sum_univ_add]
  rfl

abbrev jleftHom (m k : SimplexCategory) : m ⟶ joinOrd m k :=
  SimplexCategory.Hom.mk ⟨jleft m k, fun _ _ h => (joinCast m k).symm.monotone h⟩

abbrev jrightHom (m k : SimplexCategory) : k ⟶ joinOrd m k :=
  SimplexCategory.Hom.mk ⟨jright m k, fun _ _ h => (joinCast m k).symm.monotone (by
    simp only [Fin.le_iff_val_le_val, Fin.val_natAdd]
    exact Nat.add_le_add_left h _)⟩

def joinHom {m m' k k' : SimplexCategory} (f : m ⟶ m') (g : k ⟶ k') :
    joinOrd m k ⟶ joinOrd m' k' :=
  SimplexCategory.Hom.mk ⟨pack (jleft m' k' ∘ f.toOrderHom) (jright m' k' ∘ g.toOrderHom), by
    intro a b hab
    obtain (⟨a, rfl⟩ | ⟨a, rfl⟩) := join_cases a <;>
      obtain (⟨b, rfl⟩ | ⟨b, rfl⟩) := join_cases b
    all_goals simp only [pack_left, pack_right, Function.comp_apply]
    all_goals have h := (joinCast m k).monotone hab
    all_goals simp only [jleft, jright, OrderIso.apply_symm_apply, Fin.le_iff_val_le_val,
      Fin.val_castAdd, Fin.val_natAdd] at h
    · exact (jleftHom m' k').toOrderHom.monotone (f.toOrderHom.monotone h)
    · apply (joinCast m' k').symm.monotone
      change ((f.toOrderHom a : Vert m') : ℕ) ≤ m'.len + 1 + ((g.toOrderHom b : Vert k') : ℕ)
      omega
    · have hb := b.isLt
      omega
    · exact (jrightHom m' k').toOrderHom.monotone (g.toOrderHom.monotone (by omega))⟩

theorem push_join_left {m m' k k' : SimplexCategory} {R : Type*} [AddCommMonoid R]
    (f : m ⟶ m') (g : k ⟶ k') (x : Vert (joinOrd m k) → R) (i : Vert m') :
    push (joinHom f g).toOrderHom x (jleft m' k' i) =
      push f.toOrderHom (x ∘ jleft m k) i := by
  classical
  simp only [push, FunOnFinite.map_apply_apply, Finset.sum_filter, sum_join,
    Function.comp_apply]
  have e (a : Vert m) : (joinHom f g).toOrderHom (jleft m k a) = jleft m' k' (f.toOrderHom a) :=
    pack_left _ _ _
  have e' (b : Vert k) : (joinHom f g).toOrderHom (jright m k b) = jright m' k' (g.toOrderHom b) :=
    pack_right _ _ _
  simp only [e, e']
  have inj : Function.Injective (jleft m' k') := by
    intro a b h
    apply Fin.ext
    simpa only [Fin.val_castAdd] using congrArg (fun x : Fin ((m'.len + 1) + (k'.len + 1)) => x.val) ((joinCast m' k').symm.injective h)
  have dis (b : Vert k') : jright m' k' b ≠ jleft m' k' i := by
    intro h
    have := congrArg Fin.val ((joinCast m' k').symm.injective h)
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  simp [inj.eq_iff, dis]

theorem push_join_right {m m' k k' : SimplexCategory} {R : Type*} [AddCommMonoid R]
    (f : m ⟶ m') (g : k ⟶ k') (x : Vert (joinOrd m k) → R) (i : Vert k') :
    push (joinHom f g).toOrderHom x (jright m' k' i) =
      push g.toOrderHom (x ∘ jright m k) i := by
  classical
  simp only [push, FunOnFinite.map_apply_apply, Finset.sum_filter, sum_join,
    Function.comp_apply]
  have e (a : Vert m) : (joinHom f g).toOrderHom (jleft m k a) = jleft m' k' (f.toOrderHom a) :=
    pack_left _ _ _
  have e' (b : Vert k) : (joinHom f g).toOrderHom (jright m k b) = jright m' k' (g.toOrderHom b) :=
    pack_right _ _ _
  simp only [e, e']
  have inj : Function.Injective (jright m' k') := by
    intro a b h
    apply Fin.ext
    have := congrArg Fin.val ((joinCast m' k').symm.injective h)
    simp only [Fin.val_natAdd] at this
    omega
  have dis (a : Vert m') : jleft m' k' a ≠ jright m' k' i := by
    intro h
    have := congrArg Fin.val ((joinCast m' k').symm.injective h)
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  simp [inj.eq_iff, dis]

theorem left_inj (m k : SimplexCategory) : Function.Injective (jleft m k) := by
  intro a b h
  apply Fin.ext
  simpa only [Fin.val_castAdd] using congrArg (fun x : Fin ((m.len + 1) + (k.len + 1)) => x.val) ((joinCast m k).symm.injective h)

theorem right_inj (m k : SimplexCategory) : Function.Injective (jright m k) := by
  intro a b h
  apply Fin.ext
  have h' := congrArg Fin.val ((joinCast m k).symm.injective h)
  simp only [Fin.val_natAdd] at h'
  omega

theorem left_ne_right (m k : SimplexCategory) (i : Vert m) (j : Vert k) :
    jleft m k i ≠ jright m k j := by
  intro h
  have h' := congrArg Fin.val ((joinCast m k).symm.injective h)
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
  omega

@[simp] theorem push_ll {m k : SimplexCategory} {R : Type*} [AddCommMonoid R]
    (p : Vert m → R) (i : Vert m) : push (jleft m k) p (jleft m k i) = p i := by
  rw [push, FunOnFinite.map_apply_apply]
  simp only [(left_inj m k).eq_iff]
  rw [show Finset.univ.filter (fun x : Vert m => x = i) = {i} by ext j; simp, Finset.sum_singleton]

@[simp] theorem push_lr {m k : SimplexCategory} {R : Type*} [AddCommMonoid R]
    (p : Vert m → R) (i : Vert k) : push (jleft m k) p (jright m k i) = 0 := by
  simp [push, FunOnFinite.map_apply_apply, left_ne_right]

@[simp] theorem push_rl {m k : SimplexCategory} {R : Type*} [AddCommMonoid R]
    (p : Vert k → R) (i : Vert m) : push (jright m k) p (jleft m k i) = 0 := by
  simp [push, FunOnFinite.map_apply_apply, fun j => Ne.symm (left_ne_right m k i j)]

@[simp] theorem push_rr {m k : SimplexCategory} {R : Type*} [AddCommMonoid R]
    (p : Vert k → R) (i : Vert k) : push (jright m k) p (jright m k i) = p i := by
  rw [push, FunOnFinite.map_apply_apply]
  simp only [(right_inj m k).eq_iff]
  rw [show Finset.univ.filter (fun x : Vert k => x = i) = {i} by ext j; simp, Finset.sum_singleton]

def mix {m k : SimplexCategory} (a : Points m) (b : Points k) (t : unitInterval) :
    Points (joinOrd m k) :=
  ⟨pack (fun i => (1 - (t : ℝ)) * a.val i) (fun j => (t : ℝ) * b.val j), by
    constructor
    · intro i
      obtain (⟨j, rfl⟩ | ⟨j, rfl⟩) := join_cases i
      · simpa only [pack_left] using mul_nonneg (sub_nonneg.mpr t.property.2) (a.property.1 j)
      · simpa only [pack_right] using mul_nonneg t.property.1 (b.property.1 j)
    · rw [sum_join]
      simp only [pack_left, pack_right, ← Finset.mul_sum, a.property.2, b.property.2, mul_one]
      ring⟩

theorem mix_continuous {m k : SimplexCategory} {T : Type*} [TopologicalSpace T]
    {a : T → Points m} {b : T → Points k} {t : T → unitInterval}
    (ha : Continuous a) (hb : Continuous b) (ht : Continuous t) :
    Continuous (fun x => mix (a x) (b x) (t x)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have ht' : Continuous (fun x => (t x : ℝ)) := continuous_subtype_val.comp ht
  have ha' (j : Vert m) : Continuous (fun x => (a x).val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp ha)
  have hb' (j : Vert k) : Continuous (fun x => (b x).val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp hb)
  obtain (⟨j, rfl⟩ | ⟨j, rfl⟩) := join_cases i
  · simp only [mix, pack_left]
    exact (continuous_const.sub ht').mul (ha' j)
  · simp only [mix, pack_right]
    exact ht'.mul (hb' j)

theorem mix_left_coord {m k : SimplexCategory} (a : Points m) (b : Points k)
    (t : unitInterval) (i : Vert m) :
    (mix a b t).val (jleft m k i) = (1 - (t : ℝ)) * a.val i :=
  pack_left (m := m) (k := k)
    (fun j => (1 - (t : ℝ)) * a.val j) (fun j => (t : ℝ) * b.val j) i

theorem mix_right_coord {m k : SimplexCategory} (a : Points m) (b : Points k)
    (t : unitInterval) (i : Vert k) :
    (mix a b t).val (jright m k i) = (t : ℝ) * b.val i :=
  pack_right (m := m) (k := k)
    (fun j => (1 - (t : ℝ)) * a.val j) (fun j => (t : ℝ) * b.val j) i

theorem mix_natural {m m' k k' : SimplexCategory} (f : m ⟶ m') (g : k ⟶ k')
    (a : Points m) (b : Points k) (t : unitInterval) :
    stdSimplex.map (joinHom f g).toOrderHom (mix a b t) =
      mix (stdSimplex.map f.toOrderHom a) (stdSimplex.map g.toOrderHom b) t := by
  apply Subtype.ext
  funext i
  obtain (⟨j, rfl⟩ | ⟨j, rfl⟩) := join_cases i
  · have e : (mix a b t).val ∘ jleft m k = fun i => (1 - (t : ℝ)) * a.val i :=
      funext (mix_left_coord a b t)
    rw [push_point, push_join_left f g, e, push_mul, mix_left_coord, push_point]
  · have e : (mix a b t).val ∘ jright m k = fun i => (t : ℝ) * b.val i :=
      funext (mix_right_coord a b t)
    rw [push_point, push_join_right f g, e, push_mul, mix_right_coord, push_point]

@[simp] theorem mix_zero {m k : SimplexCategory} (a : Points m) (b : Points k) :
    mix a b 0 = stdSimplex.map (jleft m k) a := by
  apply Subtype.ext
  funext i
  rw [push_point]
  obtain (⟨j, rfl⟩ | ⟨j, rfl⟩) := join_cases i
  · simp [mix]
  · simp [mix]

@[simp] theorem mix_one {m k : SimplexCategory} (a : Points m) (b : Points k) :
    mix a b 1 = stdSimplex.map (jright m k) b := by
  apply Subtype.ext
  funext i
  rw [push_point]
  obtain (⟨j, rfl⟩ | ⟨j, rfl⟩) := join_cases i
  · simp [mix]
  · simp [mix]

def joinedSimplex {n m : SimplexCategory} (p : Simps.{u} n m) :
    Simps.{u} n (joinOrd m m) :=
  ⟨fun j =>
    (∑ i, coord (joinOrd m m) (jleft m m i)) * change (pack id id) (p.val j) +
      push (labels p) (coord (joinOrd m m) ∘ jright m m) j, by
    constructor
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum, p.property.1, map_one,
        mul_one, sum_push]
      exact (sum_join (coord (joinOrd m m))).symm.trans (sum_coord _)
    · obtain ⟨j, hj⟩ := p.property.2
      refine ⟨j, ?_⟩
      simp [hj, push, FunOnFinite.map_apply_apply, labels_ne p hj]⟩

theorem joined_natural {n m k : SimplexCategory} (f : m ⟶ k) (p : Simps.{u} n k) :
    mapSimps (joinHom f f).toOrderHom (joinedSimplex p) =
      joinedSimplex (mapSimps f.toOrderHom p) := by
  have hfold : (pack (m := k) (k := k) id id : Vert (joinOrd k k) → Vert k) ∘
      (joinHom f f).toOrderHom = f.toOrderHom ∘ (pack (m := m) (k := m) id id) := by
    funext j
    obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) := join_cases j
    · change pack id id (pack _ _ (jleft m m i)) = f.toOrderHom (pack id id (jleft m m i))
      simp
    · change pack id id (pack _ _ (jright m m i)) = f.toOrderHom (pack id id (jright m m i))
      simp
  let a := (joinHom f f).toOrderHom
  have hl : (change.{u} a : Poly (joinOrd k k) → Poly (joinOrd m m)) ∘
      (coord (joinOrd k k) ∘ jleft k k) =
        push f.toOrderHom (coord (joinOrd m m) ∘ jleft m m) := by
    funext j
    exact (change_coord a _).trans (push_join_left f f (coord (joinOrd m m)) j)
  have hr : (change.{u} a : Poly (joinOrd k k) → Poly (joinOrd m m)) ∘
      (coord (joinOrd k k) ∘ jright k k) =
        push f.toOrderHom (coord (joinOrd m m) ∘ jright m m) := by
    funext j
    exact (change_coord a _).trans (push_join_right f f (coord (joinOrd m m)) j)
  have hm : change a (∑ i, coord (joinOrd k k) (jleft k k i)) =
      ∑ i, coord.{u} (joinOrd m m) (jleft m m i) := by
    rw [map_sum]
    change (∑ i, ((change a : Poly (joinOrd k k) → Poly (joinOrd m m)) ∘
      (coord (joinOrd k k) ∘ jleft k k)) i) = _
    rw [hl, sum_push]
    rfl
  have hchange : (change.{u} a).comp (change (pack id id)) =
      (change (pack id id)).comp (change f.toOrderHom) := by
    rw [← change_comp, ← change_comp, hfold]
  apply Subtype.ext
  funext j
  change change a ((joinedSimplex p).val j) = (joinedSimplex (mapSimps f.toOrderHom p)).val j
  simp only [joinedSimplex, map_add, map_mul, hm, map_push, hr, labels_map]
  change _ * ((change a).comp (change (pack id id))) (p.val j) + _ =
    _ * ((change (pack id id)).comp (change f.toOrderHom)) (p.val j) + _
  rw [hchange]
  congr 1
  exact congrFun (push_comp (labels p) f.toOrderHom (coord (joinOrd m m) ∘ jright m m)) j

theorem joined_left {n m : SimplexCategory} (p : Simps.{u} n m) :
    mapSimps (jleft m m) (joinedSimplex p) = p := by
  have hfold : (pack (m := m) (k := m) id id : Vert (joinOrd m m) → Vert m) ∘ jleft m m = id :=
    funext (pack_left _ _)
  have hm : change (jleft m m) (∑ i, coord (joinOrd m m) (jleft m m i)) = (1 : Poly.{u} m) := by
    simp only [map_sum, change_coord, push_ll, sum_coord]
  have hr : (change.{u} (jleft m m) : Poly (joinOrd m m) → Poly m) ∘
      (coord (joinOrd m m) ∘ jright m m) = (0 : Vert m → Poly m) := by
    funext i
    exact (change_coord (jleft m m) _).trans (push_lr (coord m) i)
  apply Subtype.ext
  funext j
  change change (jleft m m) ((joinedSimplex p).val j) = p.val j
  simp only [joinedSimplex, map_add, map_mul, hm, map_push, hr, one_mul]
  change ((change (jleft m m)).comp (change (pack id id))) (p.val j) + _ = _
  rw [← change_comp, hfold, change_id]
  have hz := congrFun (push_zero (R := Poly.{u} m) (labels p)) j
  exact (congrArg (fun x => p.val j + x) hz).trans (add_zero _)

theorem joined_right {n m : SimplexCategory} (p : Simps.{u} n m) :
    mapSimps (jright m m) (joinedSimplex p) = straight p := by
  have hm : change (jright m m) (∑ i, coord (joinOrd m m) (jleft m m i)) = (0 : Poly.{u} m) := by
    simp only [map_sum, change_coord, push_rl, Finset.sum_const_zero]
  have hr : (change.{u} (jright m m) : Poly (joinOrd m m) → Poly m) ∘
      (coord (joinOrd m m) ∘ jright m m) = coord m := by
    funext i
    exact (change_coord (jright m m) _).trans (push_rr (coord m) i)
  apply Subtype.ext
  funext j
  change change (jright m m) ((joinedSimplex p).val j) = push (labels p) (coord m) j
  simp only [joinedSimplex, map_add, map_mul, hm, zero_mul, zero_add, map_push, hr]

theorem algCell_natural {n m k : SimplexCategory} (f : m ⟶ k) (p : Simps.{u} n k) (a : Points m) :
    pullCell (algBoundary n) m (mapSimps f.toOrderHom p) a =
      pullCell (algBoundary n) k p (stdSimplex.map f.toOrderHom a) :=
  pullCell_natural (algBoundary n) f p a

def firstCell {n : SimplexCategory} (m : SimplexCategory) (p : Simps.{u} n m) :
    C(Points m × unitInterval, SSet.toTop.obj (algBoundary.{u} n)) :=
  (pullCell (algBoundary n) (joinOrd m m) (joinedSimplex p)).comp
    ⟨fun x => mix x.1 x.1 x.2, mix_continuous continuous_fst continuous_fst continuous_snd⟩

theorem firstCell_natural {n m k : SimplexCategory} (f : m ⟶ k)
    (p : Simps.{u} n k) (a : Points m) (t : unitInterval) :
    firstCell m (mapSimps f.toOrderHom p) (a, t) =
    firstCell k p (stdSimplex.map f.toOrderHom a, t) := by
  change pullCell (algBoundary n) _ (joinedSimplex (mapSimps f.toOrderHom p)) (mix a a t) =
    pullCell (algBoundary n) _ (joinedSimplex p) (mix _ _ t)
  rw [← joined_natural, algCell_natural (joinHom f f), mix_natural]

@[simp] theorem firstCell_zero {n m : SimplexCategory} (p : Simps.{u} n m) (a : Points m) :
    firstCell m p (a, 0) = pullCell (algBoundary n) m p a := by
  change pullCell (algBoundary n) _ (joinedSimplex p) (mix a a 0) = _
  exact (congrArg (fun x => pullCell (algBoundary n) (joinOrd m m) (joinedSimplex p) x)
    (mix_zero a a)).trans
    ((algCell_natural (jleftHom m m) (joinedSimplex p) a).symm.trans
      (congrArg (fun q : Simps n m => pullCell (algBoundary n) m q a) (joined_left p)))

@[simp] theorem firstCell_one {n m : SimplexCategory} (p : Simps.{u} n m) (a : Points m) :
    firstCell m p (a, 1) = pullCell (algBoundary n) m (straight p) a := by
  change pullCell (algBoundary n) _ (joinedSimplex p) (mix a a 1) = _
  exact (congrArg (fun x => pullCell (algBoundary n) (joinOrd m m) (joinedSimplex p) x)
    (mix_one a a)).trans
    ((algCell_natural (jrightHom m m) (joinedSimplex p) a).symm.trans
      (congrArg (fun q : Simps n m => pullCell (algBoundary n) m q a) (joined_right p)))

theorem point_map_comp {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B) (g : B → C) (x : stdSimplex ℝ A) :
    stdSimplex.map g (stdSimplex.map f x) = stdSimplex.map (g ∘ f) x :=
  Subtype.ext (push_comp g f x.val)

theorem point_map_support {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    {f g : A → B} (x : stdSimplex ℝ A) (h : ∀ i, x.val i ≠ 0 → f i = g i) :
    stdSimplex.map f x = stdSimplex.map g x := by
  apply Subtype.ext
  funext j
  simp only [push_point, push, FunOnFinite.map_apply_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x.val i = 0
  · simp [hi]
  · rw [h i hi]

theorem point_map_id {A : Type*} [Fintype A] (x : stdSimplex ℝ A) : stdSimplex.map id x = x :=
  Subtype.ext (congrFun (FunOnFinite.map_id ℝ) x.val)

abbrev faceOrd {n : SimplexCategory} (s : Finset (Vert n)) : SimplexCategory :=
  SimplexCategory.mk (s.card - 1)

def faceIso {n : SimplexCategory} (s : Finset (Vert n)) (hs : s.Nonempty) :
    Vert (faceOrd s) ≃o s :=
  s.orderIsoOfFin (by
    change s.card = s.card - 1 + 1
    have := Finset.card_pos.mpr hs
    omega)

def embedFace {n : SimplexCategory} (s : Finset (Vert n)) (hs : s.Nonempty) :
    Vert (faceOrd s) → Vert n := fun i => (faceIso s hs i).val

theorem embedFace_mem {n : SimplexCategory} (s : Finset (Vert n)) (hs : s.Nonempty)
    (i : Vert (faceOrd s)) : embedFace s hs i ∈ s := (faceIso s hs i).property

theorem embedFace_proper {n : SimplexCategory} {s : Finset (Vert n)} (hs : s.Nonempty)
    (hp : ∃ j, j ∉ s) : ∃ j, ∀ i, embedFace s hs i ≠ j :=
  hp.imp fun _ hj i e => hj (e ▸ embedFace_mem s hs i)

def backFace {n : SimplexCategory} (s : Finset (Vert n)) (hs : s.Nonempty) (i : Vert n) :
    Vert (faceOrd s) := if hi : i ∈ s then (faceIso s hs).symm ⟨i, hi⟩ else 0

@[simp] theorem back_embed {n : SimplexCategory} (s : Finset (Vert n)) (hs : s.Nonempty)
    (i : Vert (faceOrd s)) : backFace s hs (embedFace s hs i) = i := by
  simp [backFace, embedFace, (faceIso s hs i).property]

theorem embed_back {n : SimplexCategory} (s : Finset (Vert n)) (hs : s.Nonempty)
    {i : Vert n} (hi : i ∈ s) : embedFace s hs (backFace s hs i) = i := by
  simp [backFace, embedFace, hi]

def faceInclusion {n : SimplexCategory} {s t : Finset (Vert n)} (hs : s.Nonempty) (ht : t.Nonempty)
    (hst : s ⊆ t) : faceOrd s ⟶ faceOrd t :=
  SimplexCategory.Hom.mk ⟨fun i => (faceIso t ht).symm ⟨embedFace s hs i, hst (faceIso s hs i).property⟩,
    fun _ _ h => (faceIso t ht).symm.monotone ((faceIso s hs).monotone h)⟩

theorem face_embed_comp {n : SimplexCategory} {s t : Finset (Vert n)} (hs : s.Nonempty)
    (ht : t.Nonempty) (hst : s ⊆ t) :
    embedFace t ht ∘ (faceInclusion hs ht hst).toOrderHom = embedFace s hs := by
  funext i
  simp [faceInclusion, embedFace]

def facePoint {n : SimplexCategory} (s : Finset (Vert n)) (hs : s.Nonempty) (x : Points n) :
    Points (faceOrd s) :=
  stdSimplex.map (backFace s hs) x

theorem facePoint_embed {n : SimplexCategory} (s : Finset (Vert n)) (hs : s.Nonempty)
    (x : Points n) (hx : ∀ i, x.val i ≠ 0 → i ∈ s) :
    stdSimplex.map (embedFace s hs) (facePoint s hs x) = x := by
  rw [facePoint, point_map_comp]
  refine (point_map_support x ?_).trans (point_map_id x)
  intro i hi
  exact embed_back s hs (hx i hi)

theorem facePoint_inclusion {n : SimplexCategory} {s t : Finset (Vert n)} (hs : s.Nonempty)
    (ht : t.Nonempty) (hst : s ⊆ t) (x : Points n) (hx : ∀ i, x.val i ≠ 0 → i ∈ s) :
    stdSimplex.map (faceInclusion hs ht hst).toOrderHom (facePoint s hs x) = facePoint t ht x := by
  have he : backFace t ht ∘ embedFace t ht = id := funext (back_embed t ht)
  have hinj : Function.Injective (stdSimplex.map (S := ℝ) (embedFace t ht)) := by
    intro a b h
    have hh := congrArg (stdSimplex.map (S := ℝ) (backFace t ht)) h
    simpa only [point_map_comp, he, point_map_id] using hh
  apply hinj
  rw [point_map_comp, face_embed_comp, facePoint_embed s hs x hx,
    facePoint_embed t ht x (fun i hi => hst (hx i hi))]

abbrev Geo (n : SimplexCategory) := SSet.toTop.obj (algBoundary.{u} n)

abbrev RealBoundary (n : SimplexCategory) := {x : Points n // ∃ j, x.val j = 0}

theorem pointMap_continuous {m k : SimplexCategory} (f : Vert m → Vert k) :
    Continuous (stdSimplex.map (S := ℝ) f) :=
  (FunOnFinite.continuous_map ℝ f |>.comp continuous_subtype_val).subtype_mk _

def faceCell {n : SimplexCategory} (s : Finset (Vert n)) (hs : s.Nonempty)
    (hp : ∃ j, j ∉ s) : C(Points n, Geo.{u} n) :=
  (pullCell (algBoundary n) (faceOrd s)
    (linearSimplex (embedFace s hs) (embedFace_proper hs hp))).comp
      ⟨facePoint s hs, pointMap_continuous _⟩

theorem faceCell_inclusion {n : SimplexCategory} {s t : Finset (Vert n)} (hs : s.Nonempty)
    (ht : t.Nonempty) (hst : s ⊆ t) (hp : ∃ j, j ∉ t) (x : Points n)
    (hx : ∀ i, x.val i ≠ 0 → i ∈ s) :
    faceCell.{u} s hs (hp.imp (fun _ hj hi => hj (hst hi))) x = faceCell t ht hp x := by
  let f := faceInclusion hs ht hst
  have he : embedFace t ht ∘ f.toOrderHom = embedFace s hs := face_embed_comp hs ht hst
  have hp' : ∃ j, j ∉ s := hp.imp fun _ hj hi => hj (hst hi)
  have hlin : mapSimps f.toOrderHom (linearSimplex.{u} (embedFace t ht) (embedFace_proper ht hp)) =
      linearSimplex (embedFace s hs) (embedFace_proper hs hp') :=
    (linear_map _ _ _).trans (linear_congr he)
  change pullCell (algBoundary n) (faceOrd s) _ (facePoint s hs x) =
    pullCell (algBoundary n) (faceOrd t) _ (facePoint t ht x)
  rw [← hlin, algCell_natural f, facePoint_inclusion hs ht hst x hx]

def omittedFace {n : SimplexCategory} (j : Vert n) : Finset (Vert n) := Finset.univ.erase j

theorem point_nonzero {n : SimplexCategory} (x : Points n) : ∃ i, x.val i ≠ 0 := by
  by_contra! h
  have hsum := x.property.2
  simp [h] at hsum

theorem omitted_nonempty {n : SimplexCategory} {x : Points n} {j : Vert n} (h : x.val j = 0) :
    (omittedFace j).Nonempty := by
  obtain ⟨i, hi⟩ := point_nonzero x
  exact ⟨i, by simp [omittedFace, show i ≠ j from fun e => by
    apply hi
    rw [e]
    exact h]⟩

def boundarySection {n : SimplexCategory} (x : RealBoundary n) : Geo.{u} n :=
  faceCell (omittedFace (Classical.choose x.property)) (omitted_nonempty (Classical.choose_spec x.property))
    ⟨Classical.choose x.property, by simp [omittedFace]⟩ x.val

theorem boundarySection_eq {n : SimplexCategory} (x : RealBoundary n) (s : Finset (Vert n))
    (hs : s.Nonempty) (hp : ∃ j, j ∉ s) (hx : ∀ i, x.val.val i ≠ 0 → i ∈ s) :
    boundarySection.{u} x = faceCell s hs hp x.val := by
  let t := omittedFace (Classical.choose x.property)
  have htz := Classical.choose_spec x.property
  have ht := omitted_nonempty htz
  have htx (i) (hi : x.val.val i ≠ 0) : i ∈ t := by
    simp [t, omittedFace, show i ≠ Classical.choose x.property from fun e => by
      apply hi
      rw [e]
      exact htz]
  have he : (s ∩ t).Nonempty := by
    obtain ⟨i, hi⟩ := point_nonzero x.val
    exact ⟨i, Finset.mem_inter.mpr ⟨hx i hi, htx i hi⟩⟩
  have hex (i) (hi : x.val.val i ≠ 0) : i ∈ s ∩ t := Finset.mem_inter.mpr ⟨hx i hi, htx i hi⟩
  change faceCell t ht _ x.val = _
  rw [← faceCell_inclusion he ht Finset.inter_subset_right _ _ hex,
    faceCell_inclusion he hs Finset.inter_subset_left hp _ hex]

theorem boundarySection_continuous {n : SimplexCategory} (hn : 0 < n.len) :
    Continuous (boundarySection.{u} (n := n)) := by
  have he (j : Vert n) : (omittedFace j).Nonempty := by
    have hcard : (omittedFace j).card = n.len := by
      simp [omittedFace, Finset.card_erase_of_mem]
    exact Finset.card_pos.mp (hcard ▸ hn)
  have hclosed (j : Vert n) : IsClosed ((fun x : RealBoundary n => x.val.val j = 0)) :=
    isClosed_eq ((continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val))
      continuous_const
  have onFace (x : RealBoundary n) (j : Vert n) (hj : x.val.val j = 0) :
      boundarySection.{u} x = faceCell (omittedFace j) (he j) ⟨j, by simp [omittedFace]⟩ x.val := by
    apply boundarySection_eq
    intro i hi
    have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
    exact Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
  rw [continuous_iff_isClosed]
  intro c hc
  have eq : boundarySection.{u} (n := n) ⁻¹' c =
      ⋃ j : Vert n, ((fun x : RealBoundary n => x.val.val j = 0)) ∩
        (fun x : RealBoundary n => faceCell.{u} (omittedFace j) (he j) ⟨j, by simp [omittedFace]⟩ x.val) ⁻¹' c := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := x.property
      exact ⟨j, hj, Eq.mp (congrArg (fun y : Geo.{u} n => y ∈ c) (onFace x j hj)) hx⟩
    · rintro ⟨j, hj, hx⟩
      exact Eq.mpr (congrArg (fun y : Geo.{u} n => y ∈ c) (onFace x j hj)) hx
  rw [eq]
  exact isClosed_iUnion_of_finite fun j =>
    (hclosed j).inter (hc.preimage ((faceCell _ (he j) ⟨j, by simp [omittedFace]⟩).continuous.comp continuous_subtype_val))

def labelFace {n m : SimplexCategory} (p : Simps.{u} n m) : Finset (Vert n) :=
  Finset.univ.image (labels p)

theorem labelFace_ne {n m : SimplexCategory} (p : Simps.{u} n m) : (labelFace p).Nonempty :=
  ⟨labels p 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem labelFace_proper {n m : SimplexCategory} (p : Simps.{u} n m) : ∃ j, j ∉ labelFace p := by
  obtain ⟨j, hj⟩ := p.property.2
  exact ⟨j, by simp [labelFace, labels_ne p hj]⟩

def boundaryPoint {n m : SimplexCategory} (p : Simps.{u} n m) (a : Points m) :
    RealBoundary n :=
  ⟨stdSimplex.map (labels p) a, by
    obtain ⟨j, hj⟩ := p.property.2
    exact ⟨j, by simp [push_point, push, FunOnFinite.map_apply_apply, labels_ne p hj]⟩⟩

theorem boundaryPoint_support {n m : SimplexCategory} (p : Simps.{u} n m) (a : Points m) :
    ∀ i, (boundaryPoint p a).val.val i ≠ 0 → i ∈ labelFace p := by
  intro i hi
  by_contra hn
  have he (j : Vert m) : labels p j ≠ i := fun e => hn (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
  exact hi (by simp [boundaryPoint, push_point, push, FunOnFinite.map_apply_apply, he])

theorem boundaryPoint_natural {n m k : SimplexCategory} (f : Vert m → Vert k)
    (p : Simps.{u} n k) (a : Points m) :
    boundaryPoint (mapSimps f p) a = boundaryPoint p (stdSimplex.map f a) := by
  apply Subtype.ext
  exact (congrArg (fun g => stdSimplex.map g a) (labels_map f p)).trans (point_map_comp _ _ _).symm

def secondSimplex {n m : SimplexCategory} (p : Simps.{u} n m) :
    Simps.{u} n (joinOrd m (faceOrd (labelFace p))) :=
  linearSimplex (pack (labels p) (embedFace (labelFace p) (labelFace_ne p))) (by
    obtain ⟨j, hj⟩ := labelFace_proper p
    refine ⟨j, fun i e => ?_⟩
    obtain (⟨k, rfl⟩ | ⟨k, rfl⟩) := join_cases i
    · rw [pack_left] at e
      exact hj (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
    · rw [pack_right] at e
      exact hj (e ▸ embedFace_mem (labelFace p) (labelFace_ne p) k))

theorem second_natural {n m k : SimplexCategory} (f : m ⟶ k) (p : Simps.{u} n k)
    (h : labelFace (mapSimps f.toOrderHom p) ⊆ labelFace p) :
    mapSimps (joinHom f (faceInclusion (labelFace_ne _) (labelFace_ne p) h)).toOrderHom
      (secondSimplex p) = secondSimplex (mapSimps f.toOrderHom p) := by
  let s := labelFace (mapSimps f.toOrderHom p)
  let t := labelFace p
  let g := faceInclusion (labelFace_ne (mapSimps f.toOrderHom p)) (labelFace_ne p) h
  have he : pack (labels p) (embedFace t (labelFace_ne p)) ∘ (joinHom f g).toOrderHom =
      pack (labels (mapSimps f.toOrderHom p)) (embedFace s (labelFace_ne _)) := by
    funext j
    obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) := join_cases j
    · change pack _ _ (pack _ _ (jleft m (faceOrd s) i)) = pack _ _ (jleft m (faceOrd s) i)
      simp only [pack_left (m := m) (k := faceOrd s), Function.comp_apply]
      exact (pack_left (m := k) (k := faceOrd t) (labels p) (embedFace t (labelFace_ne p)) _).trans
        (congrFun (labels_map f.toOrderHom p) i).symm
    · change pack _ _ (pack _ _ (jright m (faceOrd s) i)) = pack _ _ (jright m (faceOrd s) i)
      simp only [pack_right (m := m) (k := faceOrd s), Function.comp_apply]
      exact (pack_right (m := k) (k := faceOrd t) (labels p) (embedFace t (labelFace_ne p)) _).trans
        (congrFun (face_embed_comp (labelFace_ne _) (labelFace_ne p) h) i)
  unfold secondSimplex
  rw [linear_map]
  exact linear_congr he

def secondCell {n : SimplexCategory} (m : SimplexCategory) (p : Simps.{u} n m) :
    C(Points m × unitInterval, Geo.{u} n) :=
  (pullCell (algBoundary n) _ (secondSimplex p)).comp
    ⟨fun x => mix x.1 (facePoint _ (labelFace_ne p) (boundaryPoint p x.1).val) x.2, by
      apply mix_continuous continuous_fst _ continuous_snd
      exact (pointMap_continuous _).comp ((pointMap_continuous _).comp continuous_fst)⟩

theorem secondCell_natural {n m k : SimplexCategory} (f : m ⟶ k)
    (p : Simps.{u} n k) (a : Points m) (r : unitInterval) :
    secondCell m (mapSimps f.toOrderHom p) (a, r) =
    secondCell k p (stdSimplex.map f.toOrderHom a, r) := by
  let q := mapSimps f.toOrderHom p
  have h : labelFace q ⊆ labelFace p := by
    intro i hi
    simp only [labelFace, Finset.mem_image, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨j, rfl⟩ := hi
    exact ⟨f.toOrderHom j, (congrFun (labels_map f.toOrderHom p) j).symm⟩
  let g := faceInclusion (labelFace_ne q) (labelFace_ne p) h
  change pullCell (algBoundary n) _ (secondSimplex q)
      (mix a (facePoint _ (labelFace_ne q) (boundaryPoint q a).val) r) =
    pullCell (algBoundary n) _ (secondSimplex p)
      (mix _ (facePoint _ (labelFace_ne p) (boundaryPoint p (stdSimplex.map f.toOrderHom a)).val) r)
  rw [← second_natural f p h, algCell_natural (joinHom f g), mix_natural,
    facePoint_inclusion (labelFace_ne q) (labelFace_ne p) h _ (boundaryPoint_support q a),
    boundaryPoint_natural f.toOrderHom]

theorem secondCell_zero {n m : SimplexCategory} (p : Simps.{u} n m) (a : Points m) :
    secondCell m p (a, 0) = pullCell (algBoundary n) m (straight p) a := by
  change pullCell (algBoundary n) _ (secondSimplex p) (mix a _ 0) = _
  let k := faceOrd (labelFace p)
  let b := facePoint (labelFace p) (labelFace_ne p) (boundaryPoint p a).val
  refine (congrArg (pullCell (algBoundary n) (joinOrd m k) (secondSimplex p))
    (mix_zero a b)).trans ((algCell_natural (jleftHom m k) (secondSimplex p) a).symm.trans ?_)
  change pullCell (algBoundary n) m (mapSimps (jleft m k) (secondSimplex p)) a = _
  apply congrArg (fun q : Simps.{u} n m => pullCell (algBoundary n) m q a)
  unfold secondSimplex straight
  have e : pack (labels p) (embedFace (labelFace p) (labelFace_ne p)) ∘
      jleft m (faceOrd (labelFace p)) = labels p := funext (pack_left _ _)
  rw [linear_map]
  exact linear_congr e

theorem secondCell_one {n m : SimplexCategory} (p : Simps.{u} n m) (a : Points m) :
    secondCell m p (a, 1) = boundarySection.{u} (boundaryPoint p a) := by
  change pullCell (algBoundary n) _ (secondSimplex p) (mix a _ 1) = _
  let k := faceOrd (labelFace p)
  let b := facePoint (labelFace p) (labelFace_ne p) (boundaryPoint p a).val
  refine (congrArg (pullCell (algBoundary n) (joinOrd m k) (secondSimplex p))
    (mix_one a b)).trans ((algCell_natural (jrightHom m k) (secondSimplex p) b).symm.trans ?_)
  change pullCell (algBoundary n) k (mapSimps (jright m k) (secondSimplex p)) b = _
  rw [boundarySection_eq _ (labelFace p) (labelFace_ne p) (labelFace_proper p)
      (boundaryPoint_support p a)]
  unfold faceCell secondSimplex
  simp only [ContinuousMap.comp_apply]
  apply congrArg (fun q : Simps.{u} n (faceOrd (labelFace p)) =>
    pullCell (algBoundary n) (faceOrd (labelFace p)) q
      (facePoint _ (labelFace_ne p) (boundaryPoint p a).val))
  have e : pack (labels p) (embedFace (labelFace p) (labelFace_ne p)) ∘
      jright m (faceOrd (labelFace p)) = embedFace (labelFace p) (labelFace_ne p) :=
    funext (pack_right _ _)
  rw [linear_map]
  exact linear_congr e

def toBoundaryCell {n : SimplexCategory} (m : SimplexCategory) (p : Simps.{u} n m) :
    C(Points m, ULift.{u} (RealBoundary n)) :=
  ⟨fun a => ⟨boundaryPoint p a⟩,
    Homeomorph.ulift.continuous_invFun.comp ((pointMap_continuous (labels p)).subtype_mk _)⟩

theorem toBoundary_natural {n m k : SimplexCategory} (f : m ⟶ k) (p : Simps.{u} n k) (a : Points m) :
    toBoundaryCell m (mapSimps f.toOrderHom p) a =
      toBoundaryCell k p (stdSimplex.map f.toOrderHom a) :=
  congrArg ULift.up (boundaryPoint_natural f.toOrderHom p a)

def toBoundary (n : SimplexCategory) : Geo.{u} n ⟶ TopCat.of (ULift.{u} (RealBoundary n)) :=
  glueCells (toBoundaryCell (n := n)) (fun f p a => toBoundary_natural f p a)

theorem toBoundary_apply {n m : SimplexCategory} (p : Simps.{u} n m) (a : Points m) :
    toBoundary n (pullCell (algBoundary n) m p a) = ULift.up (boundaryPoint p a) :=
  glueCells_apply (X := algBoundary n) (Z := TopCat.of (ULift.{u} (RealBoundary n)))
    (toBoundaryCell (n := n)) (fun f q b => toBoundary_natural f q b) m p a

def fromBoundary (n : SimplexCategory) (hn : 0 < n.len) :
    TopCat.of (ULift.{u} (RealBoundary n)) ⟶ Geo.{u} n :=
  TopCat.ofHom ⟨fun x => boundarySection x.down,
    (boundarySection_continuous hn).comp Homeomorph.ulift.continuous_toFun⟩

theorem straight_natural {n m k : SimplexCategory} (f : m ⟶ k) (p : Simps.{u} n k) (a : Points m) :
    pullCell (algBoundary n) m (straight (mapSimps f.toOrderHom p)) a =
      pullCell (algBoundary n) k (straight p) (stdSimplex.map f.toOrderHom a) := by
  have e : straight (mapSimps f.toOrderHom p) = mapSimps f.toOrderHom (straight p) := by
    unfold straight
    rw [linear_map]
    exact linear_congr (labels_map f.toOrderHom p)
  rw [e]
  exact algCell_natural f _ a

def straightRealization (n : SimplexCategory) : Geo.{u} n ⟶ Geo.{u} n :=
  glueCells (X := algBoundary n) (Z := Geo n)
    (fun m p => pullCell (algBoundary n) m (straight p)) (fun f p a => straight_natural f p a)

theorem straightRealization_apply {n m : SimplexCategory} (p : Simps.{u} n m) (a : Points m) :
    straightRealization n (pullCell (algBoundary n) m p a) =
      pullCell (algBoundary n) m (straight p) a :=
  glueCells_apply (X := algBoundary n) (Z := Geo n)
    (fun k q => pullCell (algBoundary n) k (straight q)) (fun f q b => straight_natural f q b) m p a

theorem realBoundaryEquiv (n : SimplexCategory) (hn : 0 < n.len) :
    Nonempty (ContinuousMap.HomotopyEquiv (Geo.{u} n) (ULift.{u} (RealBoundary n))) := by
  have first : (ContinuousMap.id (Geo.{u} n)).Homotopic (straightRealization.{u} n).hom :=
    geom_homotopic (X := algBoundary n) (f := 𝟙 (Geo.{u} n)) (g := straightRealization.{u} n) (firstCell (n := n)) (fun f p a r => firstCell_natural f p a r)
      (fun m p a => firstCell_zero p a)
      (by
        intro m p a
        change firstCell m p (a, 1) = straightRealization.{u} n (pullCell (algBoundary n) m p a)
        rw [firstCell_one, straightRealization_apply])
  have second : (straightRealization.{u} n).hom.Homotopic (TopCat.Hom.hom (toBoundary.{u} n ≫ fromBoundary.{u} n hn)) :=
    geom_homotopic (X := algBoundary n) (f := straightRealization.{u} n) (g := toBoundary.{u} n ≫ fromBoundary.{u} n hn) (secondCell (n := n)) (fun f p a r => secondCell_natural f p a r)
      (by
        intro m p a
        change secondCell m p (a, 0) = straightRealization.{u} n (pullCell (algBoundary n) m p a)
        rw [secondCell_zero, straightRealization_apply])
      (by
        intro m p a
        rw [secondCell_one]
        change boundarySection (boundaryPoint p a) = boundarySection ((toBoundary.{u} n) (pullCell _ m p a)).down
        rw [toBoundary_apply])
  refine ⟨⟨(toBoundary.{u} n).hom, (fromBoundary.{u} n hn).hom, (first.trans second).symm, ?_⟩⟩
  suffices hh : (toBoundary.{u} n).hom.comp (fromBoundary.{u} n hn).hom = ContinuousMap.id _ by
    rw [hh]
  apply ContinuousMap.ext
  intro x
  apply ULift.ext
  let j := Classical.choose x.down.property
  have hz : x.down.val.val j = 0 := Classical.choose_spec x.down.property
  let s := omittedFace j
  have hs : s.Nonempty := omitted_nonempty hz
  have hp : ∃ i, i ∉ s := ⟨j, by simp [s, omittedFace]⟩
  let a := facePoint s hs x.down.val
  change ((toBoundary.{u} n) (faceCell s hs hp x.down.val)).down = x.down
  unfold faceCell
  simp only [ContinuousMap.comp_apply]
  rw [toBoundary_apply]
  apply Subtype.ext
  change stdSimplex.map (labels (linearSimplex _ _)) a = x.down.val
  rw [labels_linear]
  exact facePoint_embed s hs x.down.val (fun i hi => by
    simp [s, omittedFace, show i ≠ j from fun e => by
      apply hi
      rw [e]
      exact hz])

abbrev SphereSpace (k : ℕ) := EuclideanSpace ℝ (Fin (k + 1))

abbrev SphereBoundary (k : ℕ) := RealBoundary (SimplexCategory.mk (k + 1))

def center (k : ℕ) : ℝ := ((k : ℝ) + 2)⁻¹

theorem center_pos (k : ℕ) : 0 < center k := by unfold center; positivity

theorem sum_center (k : ℕ) : (∑ _ : Fin (k + 2), center k) = 1 := by
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
    Nat.cast_ofNat, center]
  exact mul_inv_cancel₀ (by positivity)

def direction {k : ℕ} (p : SphereBoundary k) : SphereSpace k :=
  (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm (fun i => p.val.val i.succ - center k)

def augment {k : ℕ} (v : SphereSpace k) : Fin (k + 2) → ℝ :=
  Fin.cases (-∑ i, EuclideanSpace.equiv (Fin (k + 1)) ℝ v i)
    (EuclideanSpace.equiv (Fin (k + 1)) ℝ v)

theorem sum_augment {k : ℕ} (v : SphereSpace k) : ∑ i, augment v i = 0 := by
  rw [Fin.sum_univ_succ]
  simp [augment]

theorem augment_direction {k : ℕ} (p : SphereBoundary k) (i : Fin (k + 2)) :
    augment (direction p) i = p.val.val i - center k := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := p.val.property.2
    change (∑ i : Fin (k + 2), p.val.val i) = 1 at h
    rw [Fin.sum_univ_succ] at h
    have hc := sum_center k
    rw [Fin.sum_univ_succ] at hc
    simp only [augment, direction, Fin.cases_zero, ContinuousLinearEquiv.apply_symm_apply,
      Finset.sum_sub_distrib]
    linarith
  · simp [augment, direction]

theorem direction_ne_zero {k : ℕ} (p : SphereBoundary k) : direction p ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := p.property
  have he := augment_direction p i
  rw [h, hi] at he
  have hz : augment (0 : SphereSpace k) i = 0 := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [augment]
  linarith [center_pos k]

theorem augment_smul {k : ℕ} (c : ℝ) (v : SphereSpace k) (i : Fin (k + 2)) :
    augment (c • v) i = c * augment v i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [augment, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  · simp [augment, Pi.smul_apply, smul_eq_mul]

def radialMap {k : ℕ} (p : SphereBoundary k) : Metric.sphere (0 : SphereSpace k) 1 :=
  ⟨‖direction p‖⁻¹ • direction p, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (direction_ne_zero p))⟩

theorem radialMap_continuous (k : ℕ) : Continuous (radialMap (k := k)) := by
  have hd : Continuous (direction (k := k)) := by
    apply (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm.continuous.comp
    exact continuous_pi fun i =>
      ((continuous_apply i.succ).comp (continuous_subtype_val.comp continuous_subtype_val)).sub
        continuous_const
  exact ((hd.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (direction_ne_zero p))).smul hd).subtype_mk _

theorem radialMap_bijective (k : ℕ) : Function.Bijective (radialMap (k := k)) := by
  constructor
  · intro p q hpq
    have eq (i : Fin (k + 2)) :
        ‖direction p‖⁻¹ * (p.val.val i - center k) =
        ‖direction q‖⁻¹ * (q.val.val i - center k) := by
      have e := congrArg (fun z : Metric.sphere (0 : SphereSpace k) 1 => augment z.val i) hpq
      simpa only [radialMap, augment_smul, augment_direction] using e
    let a := ‖direction p‖⁻¹
    let b := ‖direction q‖⁻¹
    have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr (direction_ne_zero p))
    have hb : 0 < b := inv_pos.mpr (norm_pos_iff.mpr (direction_ne_zero q))
    obtain ⟨i, hi⟩ := p.property
    obtain ⟨j, hj⟩ := q.property
    have hc := center_pos k
    have h₁ : a ≤ b := by
      apply le_of_mul_le_mul_right _ hc
      have e : a * (p.val.val i - center k) = b * (q.val.val i - center k) := eq i
      rw [hi] at e
      nlinarith [mul_nonneg hb.le (q.val.property.1 i)]
    have h₂ : b ≤ a := by
      apply le_of_mul_le_mul_right _ hc
      have e : a * (p.val.val j - center k) = b * (q.val.val j - center k) := eq j
      rw [hj] at e
      nlinarith [mul_nonneg ha.le (p.val.property.1 j)]
    have he := le_antisymm h₁ h₂
    apply Subtype.ext
    apply Subtype.ext
    funext l
    have e : a * (p.val.val l - center k) = b * (q.val.val l - center k) := eq l
    rw [← he] at e
    have heq := mul_left_cancel₀ ha.ne' e
    linarith
  · intro v
    have hv : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (augment v.val) Finset.univ_nonempty
    have hneg : augment v.val i < 0 := by
      by_contra! h
      have hnon (j : Fin (k + 2)) : 0 ≤ augment v.val j :=
        h.trans (hi j (Finset.mem_univ _))
      have hall : ∀ j ∈ Finset.univ, augment v.val j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnon j)).mp (sum_augment v.val)
      have hz : v.val = 0 := by
        apply (EuclideanSpace.equiv (Fin (k + 1)) ℝ).injective
        funext j
        simpa [augment] using hall j.succ (Finset.mem_univ _)
      simp [hz] at hv
    let c := center k / (-augment v.val i)
    have hc : 0 < c := div_pos (center_pos k) (by linarith)
    have hm : c * augment v.val i = -center k := by
      dsimp [c]
      field_simp [hneg.ne]
      <;> ring
    let w : Fin (k + 2) → ℝ := fun j => center k + c * augment v.val j
    have hw (j) : 0 ≤ w j := by
      have h := mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) hc.le
      dsimp [w]
      linarith
    have hzero : w i = 0 := by dsimp [w]; linarith
    have hsum : ∑ j, w j = 1 := by
      simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, sum_augment, mul_zero,
        add_zero, sum_center]
    let p : SphereBoundary k := ⟨⟨w, hw, hsum⟩, ⟨i, hzero⟩⟩
    have hp : direction p = c • v.val := by
      apply (EuclideanSpace.equiv (Fin (k + 1)) ℝ).injective
      funext j
      simp [direction, p, w, augment, Pi.smul_apply, smul_eq_mul]
    refine ⟨p, Subtype.ext ?_⟩
    change ‖direction p‖⁻¹ • direction p = v.val
    rw [hp, norm_smul, Real.norm_eq_abs, abs_of_pos hc, hv, mul_one, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul]

def radialHomeo (k : ℕ) : SphereBoundary k ≃ₜ Metric.sphere (0 : SphereSpace k) 1 := by
  let F : Fin (k + 2) → Set (Points (SimplexCategory.mk (k + 1))) :=
    fun j => (fun p => p.val j = 0)
  have he : (fun p : Points (SimplexCategory.mk (k + 1)) => ∃ j, p.val j = 0) =
      ⋃ j, F j := by
    apply Set.ext
    intro p
    change (∃ j, p.val j = 0) ↔ p ∈ ⋃ j, F j
    constructor
    · rintro ⟨j, hj⟩
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    · intro hp
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
      exact ⟨j, hj⟩
  have hs : IsClosed ((fun p : Points (SimplexCategory.mk (k + 1)) => ∃ j, p.val j = 0)) := by
    rw [he]
    exact isClosed_iUnion_of_finite fun j =>
      isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const
  letI : CompactSpace (Points (SimplexCategory.mk (k + 1))) := inferInstance
  letI : CompactSpace (SphereBoundary k) := isCompact_iff_compactSpace.mp hs.isCompact
  let e := Equiv.ofBijective radialMap (radialMap_bijective k)
  have hc : Continuous e := radialMap_continuous k
  exact hc.homeoOfEquivCompactToT2

end

end OMA.Mo393635

open CategoryTheory OMA.Mo393635

theorem OMA.solution : @OMA.S_mo_393635.claim := by
  refine ⟨diagram, fun n => target (SimplexCategory.mk ((n : ℕ) + 1)), ?_⟩
  intro n
  let k := SimplexCategory.mk ((n : ℕ) + 1)
  have hk : 0 < k.len := by
    change 0 < (n : ℕ) + 1
    omega
  obtain ⟨e⟩ := realBoundaryEquiv k hk
  let h₁ := (TopCat.homeoOfIso (SSet.toTop.mapIso (schemeIso k))).toHomotopyEquiv
  let h₂ := (Homeomorph.ulift : ULift (SphereBoundary (n : ℕ)) ≃ₜ SphereBoundary (n : ℕ)).toHomotopyEquiv
  exact ⟨h₁.trans (e.trans (h₂.trans (radialHomeo (n : ℕ)).toHomotopyEquiv))⟩
