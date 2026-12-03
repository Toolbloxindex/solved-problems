import OMAStatements.S_mo_143998

open CategoryTheory
open scoped DirectSum

namespace OMA.Mo143998
open OMA.S_mo_143998
universe u

noncomputable section

variable {ι A B : Type*} [DecidableEq ι] [AddCommGroup A] [AddCommGroup B]

def coord (P : ι → AddSubgroup A) [DirectSum.Decomposition P] (i : ι) : A →+ A where
  toFun x := ((DirectSum.decomposeAddEquiv P x) i : P i)
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add]; rfl

theorem coord_mem (P : ι → AddSubgroup A) [DirectSum.Decomposition P] (i : ι) (x : A) :
    coord P i x ∈ P i :=
  ((DirectSum.decomposeAddEquiv P x) i).property

theorem coord_same {P : ι → AddSubgroup A} [DirectSum.Decomposition P]
    {i : ι} {x : A} (hx : x ∈ P i) : coord P i x = x := by
  change ((DirectSum.decompose P x i : P i) : A) = x
  rw [DirectSum.decompose_of_mem P hx]
  change ((DFinsupp.single (β := fun k => P k) i ⟨x, hx⟩ i : P i) : A) = x
  rw [DFinsupp.single_eq_same]

theorem coord_other {P : ι → AddSubgroup A} [DirectSum.Decomposition P]
    {i j : ι} {x : A} (hx : x ∈ P j) (h : i ≠ j) : coord P i x = 0 := by
  change ((DirectSum.decompose P x i : P i) : A) = 0
  rw [DirectSum.decompose_of_mem P hx]
  change ((DFinsupp.single (β := fun k => P k) j ⟨x, hx⟩ i : P i) : A) = 0
  rw [DFinsupp.single_eq_of_ne h]
  rfl

theorem graded_induction (P : ι → AddSubgroup A) [DirectSum.Decomposition P]
    {p : A → Prop} (x : A) (hz : p 0) (hh : ∀ i x, x ∈ P i → p x)
    (ha : ∀ x y, p x → p y → p (x + y)) : p x := by
  obtain ⟨z, rfl⟩ := (DirectSum.decomposeAddEquiv P).symm.surjective x
  change p (DirectSum.coeAddMonoidHom P z)
  induction z using DirectSum.induction_on with
  | zero => simpa only [map_zero] using hz
  | of i y => simpa only [DirectSum.coeAddMonoidHom_of] using hh i y y.property
  | add a b ia ib => simpa only [map_add] using ha _ _ ia ib

theorem coord_natural {κ : Type*} [DecidableEq κ] {P : ι → AddSubgroup A} {Q : κ → AddSubgroup B}
    [DirectSum.Decomposition P] [DirectSum.Decomposition Q]
    (e : ι → κ) (he : Function.Injective e) (f : A →+ B)
    (hf : ∀ i x, x ∈ P i → f x ∈ Q (e i)) (i : ι) (x : A) :
    coord Q (e i) (f x) = f (coord P i x) := by
  induction x using graded_induction P with
  | hz => simp
  | hh j y hy =>
    by_cases h : i = j
    · subst j
      rw [coord_same hy, coord_same (hf i y hy)]
    · rw [coord_other hy h, coord_other (hf j y hy) (fun h' => h (he h')), map_zero]
  | ha a b ia ib => simp only [map_add, ia, ib]

theorem internal_of_coord (P : ι → AddSubgroup A) (p : ι → A →+ A)
    (hs : ∀ i x, x ∈ P i → p i x = x)
    (ho : ∀ i j x, i ≠ j → x ∈ P j → p i x = 0)
    (hr : Function.Surjective (DirectSum.coeAddMonoidHom P)) : DirectSum.IsInternal P := by
  refine ⟨?_, hr⟩
  intro a b hab
  apply DFinsupp.ext
  intro i
  have eq (z : ⨁ i, P i) : p i (DirectSum.coeAddMonoidHom P z) = (z i : A) := by
    induction z using DirectSum.induction_on with
    | zero => simp
    | of j y =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases h : i = j
      · subst j
        rw [hs i y y.property]
        change (y : A) = ((DFinsupp.single (β := fun k => P k) i y i : P i) : A)
        rw [DFinsupp.single_eq_same]
      · rw [ho i j y h y.property]
        change (0 : A) = ((DFinsupp.single (β := fun k => P k) j y i : P i) : A)
        rw [DFinsupp.single_eq_of_ne h]
        rfl
    | add a b ia ib =>
      rw [map_add, map_add, ia, ib]
      rfl
  exact Subtype.ext ((eq a).symm.trans ((congrArg (p i) hab).trans (eq b)))

variable {R : Type u} [Ring R] {G : ℕ → AddSubgroup R}
local instance modDecomp (M : GradedRightModule G) : DirectSum.Decomposition M.piece :=
  M.isInternal.chooseDecomposition M.piece

def lin {M N : GradedRightModule G} (f : M ⟶ N) : M.underlying →ₗ[Rᵐᵒᵖ] N.underlying :=
  f.val.hom

theorem lin_coord {M N : GradedRightModule G} (f : M ⟶ N) (i : ℤ) (x : M.underlying) :
    coord N.piece i (lin f x) = lin f (coord M.piece i x) :=
  coord_natural id Function.injective_id (lin f).toAddMonoidHom f.property i x

-- A submodule closed under the degree projections inherits the internal grading.
def gradedSub (M : GradedRightModule G) (S : Submodule Rᵐᵒᵖ M.underlying)
    (hS : ∀ i x, x ∈ S → coord M.piece i x ∈ S) : GradedRightModule G where
  underlying := ModuleCat.of _ S
  piece i := (M.piece i).comap S.subtype.toAddMonoidHom
  isInternal := by
    let P (i : ℤ) := (M.piece i).comap S.subtype.toAddMonoidHom
    let p (i : ℤ) : S →+ S :=
      { toFun := fun x => ⟨coord M.piece i x, hS i x x.property⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ _ _) }
    apply internal_of_coord P p
    · intro i x hx
      exact Subtype.ext (@coord_same _ _ _ _ M.piece _ i x.val hx)
    · intro i j x hij hx
      exact Subtype.ext (@coord_other _ _ _ _ M.piece _ i j x.val hx hij)
    · intro x
      classical
      let d := DirectSum.decompose M.piece x.val
      let t := d.support
      refine ⟨∑ i ∈ t, DirectSum.of (fun i => P i) i
        (⟨⟨coord M.piece i x, hS i x x.property⟩, coord_mem M.piece i x⟩ : P i), ?_⟩
      rw [map_sum]
      simp only [DirectSum.coeAddMonoidHom_of]
      apply Subtype.ext
      change S.subtype (∑ i ∈ t, (⟨coord M.piece i x, hS i x x.property⟩ : S)) = x.val
      calc
        _ = ∑ i ∈ t, coord M.piece i x :=
          map_sum S.subtype (fun i => (⟨coord M.piece i x, hS i x x.property⟩ : S)) t
        _ = x.val := DirectSum.sum_support_decompose M.piece x.val
  mul_mem hr hx := M.mul_mem hr hx

def incl (M : GradedRightModule G) (S : Submodule Rᵐᵒᵖ M.underlying)
    (hS : ∀ i x, x ∈ S → coord M.piece i x ∈ S) : gradedSub M S hS ⟶ M :=
  ⟨ModuleCat.ofHom S.subtype, fun _ _ h => h⟩

def gradedProd (M N : GradedRightModule G) : GradedRightModule G where
  underlying := ModuleCat.of _ (M.underlying × N.underlying)
  piece i := (M.piece i).prod (N.piece i)
  isInternal := by
    let P (i : ℤ) := (M.piece i).prod (N.piece i)
    let p (i : ℤ) : (M.underlying × N.underlying) →+ (M.underlying × N.underlying) :=
      (coord M.piece i).prodMap (coord N.piece i)
    apply internal_of_coord P p
    · intro i x hx
      exact Prod.ext (@coord_same _ _ _ _ M.piece _ i x.1 hx.1)
        (@coord_same _ _ _ _ N.piece _ i x.2 hx.2)
    · intro i j x hij hx
      exact Prod.ext (@coord_other _ _ _ _ M.piece _ i j x.1 hx.1 hij)
        (@coord_other _ _ _ _ N.piece _ i j x.2 hx.2 hij)
    · intro x
      have hl (a : M.underlying) : (a, (0 : N.underlying)) ∈
          AddMonoidHom.range (DirectSum.coeAddMonoidHom P) := by
        induction a using graded_induction M.piece with
        | hz => exact (AddMonoidHom.range _).zero_mem
        | hh i a ha =>
          exact ⟨DirectSum.of (fun i => P i) i ⟨(a, 0), ha, (N.piece i).zero_mem⟩,
            DirectSum.coeAddMonoidHom_of P i _⟩
        | ha a b ha hb => simpa using (AddMonoidHom.range (DirectSum.coeAddMonoidHom P)).add_mem ha hb
      have hr (b : N.underlying) : ((0 : M.underlying), b) ∈
          AddMonoidHom.range (DirectSum.coeAddMonoidHom P) := by
        induction b using graded_induction N.piece with
        | hz => exact (AddMonoidHom.range _).zero_mem
        | hh i b hb =>
          exact ⟨DirectSum.of (fun i => P i) i ⟨(0, b), (M.piece i).zero_mem, hb⟩,
            DirectSum.coeAddMonoidHom_of P i _⟩
        | ha a b ha hb => simpa using (AddMonoidHom.range (DirectSum.coeAddMonoidHom P)).add_mem ha hb
      simpa using (AddMonoidHom.range (DirectSum.coeAddMonoidHom P)).add_mem (hl x.1) (hr x.2)
  mul_mem hr hx := ⟨M.mul_mem hr hx.1, N.mul_mem hr hx.2⟩

def fstG (M N : GradedRightModule G) : gradedProd M N ⟶ M :=
  ⟨ModuleCat.ofHom (LinearMap.fst _ _ _), fun _ _ h => h.1⟩

def sndG (M N : GradedRightModule G) : gradedProd M N ⟶ N :=
  ⟨ModuleCat.ofHom (LinearMap.snd _ _ _), fun _ _ h => h.2⟩

def subG {M N : GradedRightModule G} (f g : M ⟶ N) : M ⟶ N :=
  ⟨ModuleCat.ofHom (lin f - lin g), fun i x hx => (N.piece i).sub_mem
    (f.property i x hx) (g.property i x hx)⟩

def zeroG (M N : GradedRightModule G) : M ⟶ N :=
  ⟨ModuleCat.ofHom 0, fun i _ _ => (N.piece i).zero_mem⟩

theorem hom_ext {M N : GradedRightModule G} {f g : M ⟶ N}
    (h : ∀ x, lin f x = lin g x) : f = g := by
  apply Subtype.ext
  exact ModuleCat.hom_ext (LinearMap.ext h)

theorem ker_closed {M N : GradedRightModule G} (f : M ⟶ N) (i : ℤ) (x : M.underlying)
    (hx : x ∈ (lin f).ker) : coord M.piece i x ∈ (lin f).ker := by
  change lin f (coord M.piece i x) = 0
  rw [← lin_coord, LinearMap.mem_ker.mp hx, map_zero]

def kerG {M N : GradedRightModule G} (f : M ⟶ N) :=
  gradedSub M (lin f).ker (ker_closed f)

def kerIn {M N : GradedRightModule G} (f : M ⟶ N) : kerG f ⟶ M :=
  incl M (lin f).ker (ker_closed f)

theorem mono_iff_inj {M N : GradedRightModule G} (f : M ⟶ N) :
    Mono f ↔ Function.Injective (lin f) := by
  constructor
  · intro hm
    apply (LinearMap.ker_eq_bot.mp ?_)
    apply bot_unique
    intro x hx
    have hh : kerIn f ≫ f = zeroG _ _ ≫ f :=
      hom_ext (fun y => by
        change lin f y.val = lin f 0
        rw [map_zero]
        exact LinearMap.mem_ker.mp y.property)
    have h := (cancel_mono f).mp hh
    have hz := congrArg (fun a => lin a (⟨x, hx⟩ : (kerG f).underlying)) h
    exact (Submodule.mem_bot _).mpr hz
  · intro hi
    constructor
    intro Z a b h
    exact hom_ext fun x => hi (congrArg (fun k => lin k x) h)

def squareObj {X Y Z : GradedRightModule G} (a : X ⟶ Z) (b : Y ⟶ Z) :=
  kerG (subG (fstG X Y ≫ a) (sndG X Y ≫ b))

def squareFst {X Y Z : GradedRightModule G} (a : X ⟶ Z) (b : Y ⟶ Z) :
    squareObj a b ⟶ X :=
  kerIn _ ≫ fstG X Y

def squareSnd {X Y Z : GradedRightModule G} (a : X ⟶ Z) (b : Y ⟶ Z) :
    squareObj a b ⟶ Y :=
  kerIn _ ≫ sndG X Y

theorem square_comm {X Y Z : GradedRightModule G} (a : X ⟶ Z) (b : Y ⟶ Z) :
    squareFst a b ≫ a = squareSnd a b ≫ b :=
  hom_ext fun x => sub_eq_zero.mp x.property

def squareElem {X Y Z : GradedRightModule G} (a : X ⟶ Z) (b : Y ⟶ Z)
    (x : X.underlying) (y : Y.underlying) (h : lin a x = lin b y) :
    (squareObj a b).underlying :=
  ⟨(x, y), sub_eq_zero.mpr h⟩

theorem square_mem {X Y Z : GradedRightModule G} (a : X ⟶ Z) (b : Y ⟶ Z)
    (hb : torsionEquivalences G b) : torsionEquivalences G (squareFst a b) := by
  constructor
  · intro x hx
    have hz : lin b x.val.2 = 0 := by
      have hh : lin a x.val.1 = lin b x.val.2 := sub_eq_zero.mp x.property
      rw [show x.val.1 = 0 from hx, map_zero] at hh
      exact hh.symm
    obtain ⟨n, hn⟩ := hb.1 x.val.2 hz
    refine ⟨n, fun d hd r => ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change MulOpposite.op (r : R) • x.val.1 = 0
      rw [show x.val.1 = 0 from hx, smul_zero]
    · exact hn d hd r
  · intro x
    obtain ⟨n, hn⟩ := hb.2 (lin a x)
    refine ⟨n, fun d hd r => ?_⟩
    obtain ⟨y, hy⟩ := hn d hd r
    refine ⟨squareElem a b (MulOpposite.op (r : R) • x) y ?_, rfl⟩
    change lin b y = _ at hy
    rw [map_smul, hy]

theorem span_test {K U V : Type*} [Semiring K] [AddCommMonoid U] [Module K U]
    [AddCommGroup V] {T : Set U} (p : U →+ V) (S : AddSubgroup V)
    (h : ∀ a : K, ∀ x ∈ T, p (a • x) ∈ S) {x : U} (hx : x ∈ Submodule.span K T) :
    p x ∈ S := by
  have H := Submodule.span_induction (p := fun y _ => ∀ a : K, p (a • y) ∈ S)
    (fun y hy a => h a y hy)
    (fun a => by rw [smul_zero, map_zero]; exact S.zero_mem)
    (fun y z _ _ ihy ihz a => by rw [smul_add, map_add]; exact S.add_mem (ihy a) (ihz a))
    (fun a y _ ih b => by rw [smul_smul]; exact ih (b * a)) hx
  simpa only [one_smul] using H 1

abbrev L := (torsionEquivalences G).Q

theorem inverted : (torsionEquivalences G).IsInvertedBy (L (G := G)) :=
  (torsionEquivalences G).Q_inverts

theorem eq_on_dense {M N : GradedRightModule G} (f g : M ⟶ N)
    (h : ∀ x : M.underlying, IsTorsionElement G (lin f x - lin g x)) :
    ∃ (V : GradedRightModule G) (s : V ⟶ M), torsionEquivalences G s ∧ s ≫ f = s ≫ g := by
  refine ⟨kerG (subG f g), kerIn (subG f g), ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    have hz : x = 0 := Subtype.ext hx
    exact ⟨0, fun _ _ _ => by rw [hz, smul_zero]⟩
  · intro x
    obtain ⟨n, hn⟩ := h x
    refine ⟨n, fun d hd r => ⟨⟨_, ?_⟩, rfl⟩⟩
    change lin f (MulOpposite.op (r : R) • x) - lin g (MulOpposite.op (r : R) • x) = 0
    rw [map_smul, map_smul, ← smul_sub, hn d hd r]
  · exact hom_ext fun x => sub_eq_zero.mp x.property

section
variable [GradedRing G] [IsNoetherianRing Rᵐᵒᵖ]

def eventuallyIn {M : GradedRightModule G} (S : Submodule Rᵐᵒᵖ M.underlying)
    (x : M.underlying) : Prop :=
  ∃ n : ℕ, ∀ d ≥ n, ∀ r : G d, MulOpposite.op (r : R) • x ∈ S

-- A finite set of homogeneous generators gives a uniform bound for the second multiplication.
theorem eventuallyIn_twice {M : GradedRightModule G}
    (S : Submodule Rᵐᵒᵖ M.underlying) (x : M.underlying)
    (h : ∃ n : ℕ, ∀ d ≥ n, ∀ r : G d, eventuallyIn S (MulOpposite.op (r : R) • x)) :
    eventuallyIn S x := by
  classical
  obtain ⟨n, hn⟩ := h
  let T : Set Rᵐᵒᵖ := {a | ∃ j ≥ n, a.unop ∈ G j}
  obtain ⟨F, hFT, hF⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := Rᵐᵒᵖ) (s := T)).mp
      (IsNoetherian.noetherian (Submodule.span _ T))
  have hg (a : {a // a ∈ F}) : ∃ j, a.val.unop ∈ G j ∧ ∃ k : ℕ,
      ∀ d ≥ k, ∀ r : G d, MulOpposite.op (r : R) • (a.val • x) ∈ S := by
    obtain ⟨j, hj, ha⟩ := hFT a.property
    exact ⟨j, ha, hn j hj ⟨a.val.unop, ha⟩⟩
  choose j hj k hk using hg
  let b := F.attach.sup (fun a => j a + k a)
  refine ⟨max n b, fun d hd r => ?_⟩
  let p : Rᵐᵒᵖ →+ M.underlying :=
    { toFun := fun a => MulOpposite.op (coord G d a.unop) • x
      map_zero' := by simp
      map_add' := by intro a c; simp [add_smul] }
  have hspan : MulOpposite.op (r : R) ∈ Submodule.span Rᵐᵒᵖ (↑F : Set Rᵐᵒᵖ) := by
    rw [← hF]
    exact Submodule.subset_span ⟨d, le_trans (le_max_left _ _) hd, r.property⟩
  have result := span_test p S.toAddSubgroup ?_ hspan
  · change MulOpposite.op (coord G d (r : R)) • x ∈ S at result
    rwa [coord_same r.property] at result
  · intro c a ha
    let aa : {a // a ∈ F} := ⟨a, ha⟩
    have hbound : j aa + k aa ≤ d :=
      (Finset.le_sup (f := fun a => j a + k a) (F.mem_attach aa)).trans
        ((le_max_right n b).trans hd)
    have he : j aa + (d - j aa) = d := by omega
    have hcoord := coord_natural (P := G) (Q := G) (fun v => j aa + v)
      (by intro i l h; exact Nat.add_left_cancel h) (AddMonoidHom.mulLeft a.unop)
      (fun i z hz => SetLike.GradedMul.mul_mem (hj aa) hz) (d - j aa) c.unop
    change coord G (j aa + (d - j aa)) (a.unop * c.unop) =
      a.unop * coord G (d - j aa) c.unop at hcoord
    rw [he] at hcoord
    change MulOpposite.op (coord G d (a.unop * c.unop)) • x ∈ S
    rw [hcoord]
    rw [show MulOpposite.op (a.unop * coord G (d - j aa) c.unop) =
      MulOpposite.op (coord G (d - j aa) c.unop) * a from rfl, mul_smul]
    exact hk aa (d - j aa) (by omega) ⟨_, coord_mem G _ _⟩

theorem torsion_twice {M : GradedRightModule G} (x : M.underlying)
    (h : ∃ n : ℕ, ∀ d ≥ n, ∀ r : G d,
      IsTorsionElement G (MulOpposite.op (r : R) • x)) : IsTorsionElement G x := by
  have H := eventuallyIn_twice (⊥ : Submodule Rᵐᵒᵖ M.underlying) x
  simpa only [eventuallyIn, Submodule.mem_bot, IsTorsionElement] using H h

theorem torsion_comp {M N P : GradedRightModule G} (f : M ⟶ N) (g : N ⟶ P)
    (hf : torsionEquivalences G f) (hg : torsionEquivalences G g) :
    torsionEquivalences G (f ≫ g) := by
  constructor
  · intro x hx
    obtain ⟨n, hn⟩ := hg.1 (lin f x) hx
    apply torsion_twice
    refine ⟨n, fun d hd r => hf.1 _ ?_⟩
    change lin f (MulOpposite.op (r : R) • x) = 0
    rw [map_smul, hn d hd r]
  · intro z
    have H := eventuallyIn_twice (lin (f ≫ g)).range z
    change eventuallyIn (lin (f ≫ g)).range z
    apply H
    obtain ⟨n, hn⟩ := hg.2 z
    refine ⟨n, fun d hd r => ?_⟩
    obtain ⟨y, hy⟩ := hn d hd r
    obtain ⟨m, hm⟩ := hf.2 y
    refine ⟨m, fun e he s => ?_⟩
    obtain ⟨x, hx⟩ := hm e he s
    refine ⟨x, ?_⟩
    change lin g (lin f x) = _
    change lin f x = _ at hx
    change lin g y = _ at hy
    rw [hx, map_smul, hy]

end

local instance [GradedRing G] [IsNoetherianRing Rᵐᵒᵖ] :
    (torsionEquivalences G).HasRightCalculusOfFractions where
  id_mem M := by
    constructor
    · intro x hx
      change x = 0 at hx
      exact ⟨0, fun d hd r => by rw [hx, smul_zero]⟩
    · exact fun y => ⟨0, fun d hd r => ⟨_, rfl⟩⟩
  comp_mem := torsion_comp
  exists_rightFraction := by
    intro X Y φ
    exact ⟨⟨squareFst φ.f φ.s, square_mem φ.f φ.s φ.hs, squareSnd φ.f φ.s⟩,
      square_comm φ.f φ.s⟩
  ext := by
    intro X Y Y' f g s hs he
    obtain ⟨V, w, hw, h⟩ := eq_on_dense f g (fun x => hs.1 (lin f x - lin g x) (by
      change lin s (lin f x - lin g x) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg (fun a => lin a x) he)))
    exact ⟨V, w, hw, h⟩

section
variable [GradedRing G] [IsNoetherianRing Rᵐᵒᵖ]

theorem loc_eq_refine {M N : GradedRightModule G} (f g : M ⟶ N)
    (h : L.map f = L.map g) :
    ∃ (V : GradedRightModule G) (s : V ⟶ M), torsionEquivalences G s ∧ s ≫ f = s ≫ g := by
  let a := MorphismProperty.RightFraction.ofHom (torsionEquivalences G) f
  let b := MorphismProperty.RightFraction.ofHom (torsionEquivalences G) g
  have he : a.map L inverted = b.map L inverted := by
    simpa only [a, b, MorphismProperty.RightFraction.map_ofHom] using h
  obtain ⟨V, s, t, hs, ht, hw⟩ :=
    (MorphismProperty.RightFraction.map_eq_iff L (torsionEquivalences G) a b).mp he
  change (V ⟶ M) at s t
  change s ≫ 𝟙 M = t ≫ 𝟙 M at hs
  change s ≫ f = t ≫ g at ht
  change torsionEquivalences G (s ≫ 𝟙 M) at hw
  rw [Category.comp_id, Category.comp_id] at hs
  subst t
  exact ⟨V, s, by simpa only [Category.comp_id] using hw, ht⟩

-- A localized map is monic exactly when its kernel consists of torsion elements.
theorem loc_mono_iff {M N : GradedRightModule G} (f : M ⟶ N) :
    Mono (L.map f) ↔ ∀ x : M.underlying, lin f x = 0 → IsTorsionElement G x := by
  constructor
  · intro hf x hx
    have h : kerIn f ≫ f = zeroG _ _ ≫ f :=
      hom_ext (fun y => by
        change lin f y.val = lin f 0
        rw [map_zero]
        exact LinearMap.mem_ker.mp y.property)
    have hloc : L.map (kerIn f) = L.map (zeroG _ _) := (cancel_mono (L.map f)).mp (by
      rw [← L.map_comp, ← L.map_comp, h])
    obtain ⟨V, w, hw, he⟩ := loc_eq_refine _ _ hloc
    obtain ⟨n, hn⟩ := hw.2 (⟨x, hx⟩ : (kerG f).underlying)
    refine ⟨n, fun d hd r => ?_⟩
    obtain ⟨y, hy⟩ := hn d hd r
    have hh := congrArg (fun a => lin a y) he
    change (lin w y).val = (0 : M.underlying) at hh
    change lin w y = _ at hy
    exact (congrArg Subtype.val hy).symm.trans hh
  · intro hf
    let : (L (G := G)).EssSurj := Localization.essSurj L (torsionEquivalences G)
    constructor
    intro Z a b h
    let e := L.objObjPreimageIso Z
    apply (cancel_epi e.hom).mp
    have hh : (e.hom ≫ a) ≫ L.map f = (e.hom ≫ b) ≫ L.map f := by
      simpa only [Category.assoc] using congrArg (e.hom ≫ ·) h
    obtain ⟨p, hp⟩ := Localization.exists_rightFraction L (torsionEquivalences G) (e.hom ≫ a)
    obtain ⟨q, hq⟩ := Localization.exists_rightFraction L (torsionEquivalences G) (e.hom ≫ b)
    rw [hp, hq] at hh ⊢
    let p' : (torsionEquivalences G).RightFraction _ _ := ⟨p.s, p.hs, p.f ≫ f⟩
    let q' : (torsionEquivalences G).RightFraction _ _ := ⟨q.s, q.hs, q.f ≫ f⟩
    have hcomp (r : (torsionEquivalences G).RightFraction (L.objPreimage Z) M) :
        r.map L inverted ≫ L.map f =
          (MorphismProperty.RightFraction.mk r.s r.hs (r.f ≫ f)).map L inverted := by
      have : IsIso (L.map r.s) := inverted _ r.hs
      apply (cancel_epi (L.map r.s)).mp
      rw [← Category.assoc, r.map_s_comp_map, ← L.map_comp]
      exact ((MorphismProperty.RightFraction.mk r.s r.hs (r.f ≫ f)).map_s_comp_map L inverted).symm
    have h' : p'.map L inverted = q'.map L inverted :=
      (hcomp p).symm.trans (hh.trans (hcomp q))
    obtain ⟨V, s, t, hst, hnum, hw⟩ :=
      (MorphismProperty.RightFraction.map_eq_iff L (torsionEquivalences G) p' q').mp h'
    change s ≫ p.s = t ≫ q.s at hst
    change s ≫ (p.f ≫ f) = t ≫ (q.f ≫ f) at hnum
    change torsionEquivalences G (s ≫ p.s) at hw
    obtain ⟨U, w, hw', he⟩ := eq_on_dense (s ≫ p.f) (t ≫ q.f) (fun x => hf _ (by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg (fun a => lin a x) hnum)))
    apply (MorphismProperty.RightFraction.map_eq_iff L (torsionEquivalences G) p q).mpr
    refine ⟨U, w ≫ s, w ≫ t, ?_, ?_, ?_⟩
    · simp only [Category.assoc, hst]
    · simpa only [Category.assoc] using he
    · simpa only [Category.assoc] using torsion_comp w (s ≫ p.s) hw' hw

theorem loc_mono {M N : GradedRightModule G} (f : M ⟶ N) [Mono f] : Mono (L.map f) :=
  (loc_mono_iff f).mpr fun x hx => by
    have hz : x = 0 := (mono_iff_inj f).mp inferInstance (hx.trans (map_zero _).symm)
    exact ⟨0, fun _ _ _ => by rw [hz, smul_zero]⟩

end

def quotPiece (M : GradedRightModule G) (S : Submodule Rᵐᵒᵖ M.underlying) (i : ℤ) :
    AddSubgroup (M.underlying ⧸ S) :=
  (M.piece i).map S.mkQ.toAddMonoidHom

def gradedQuot (M : GradedRightModule G) (S : Submodule Rᵐᵒᵖ M.underlying)
    (hS : ∀ i x, x ∈ S → coord M.piece i x ∈ S) : GradedRightModule G where
  underlying := ModuleCat.of _ (M.underlying ⧸ S)
  piece := quotPiece M S
  isInternal := by
    let P := quotPiece M S
    let p (i : ℤ) : (M.underlying ⧸ S) →+ (M.underlying ⧸ S) :=
      QuotientAddGroup.lift S.toAddSubgroup (S.mkQ.toAddMonoidHom.comp (coord M.piece i))
        (fun x hx => (Submodule.Quotient.mk_eq_zero S).mpr (hS i x hx))
    have eval (i : ℤ) (x : M.underlying) : p i (S.mkQ x) = S.mkQ (coord M.piece i x) := rfl
    apply internal_of_coord P p
    · intro i x hx
      obtain ⟨y, hy, rfl⟩ := hx
      change p i (S.mkQ y) = S.mkQ y
      rw [eval, coord_same hy]
    · intro i j x hij hx
      obtain ⟨y, hy, rfl⟩ := hx
      change p i (S.mkQ y) = 0
      rw [eval, coord_other hy hij, map_zero]
    · intro x
      obtain ⟨y, rfl⟩ := S.mkQ_surjective x
      change S.mkQ y ∈ (DirectSum.coeAddMonoidHom P).range
      induction y using graded_induction M.piece with
      | hz => rw [map_zero]; exact (AddMonoidHom.range _).zero_mem
      | hh i y hy =>
        exact ⟨DirectSum.of (fun i => P i) i ⟨S.mkQ y, ⟨y, hy, rfl⟩⟩,
          DirectSum.coeAddMonoidHom_of P i _⟩
      | ha a b ha hb => rw [map_add]; exact (AddMonoidHom.range _).add_mem ha hb
  mul_mem hr hx := by
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨MulOpposite.op _ • y, M.mul_mem hr hy, ?_⟩
    exact map_smul S.mkQ _ _

def quotMap (M : GradedRightModule G) (S : Submodule Rᵐᵒᵖ M.underlying)
    (hS : ∀ i x, x ∈ S → coord M.piece i x ∈ S) : M ⟶ gradedQuot M S hS :=
  ⟨ModuleCat.ofHom S.mkQ, fun _ x hx => ⟨x, hx, rfl⟩⟩

theorem essential_inter {M N : GradedRightModule G} (f : M ⟶ N) (hf : IsEssentialExtension f)
    (S : Submodule Rᵐᵒᵖ N.underlying) (hS : ∀ i x, x ∈ S → coord N.piece i x ∈ S)
    (h : ∀ x ∈ S, x ∈ (lin f).range → x = 0) : ∀ x ∈ S, x = 0 := by
  let q := quotMap N S hS
  have hm : Mono (f ≫ q) := by
    apply (mono_iff_inj (f ≫ q)).mpr
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    have he : S.mkQ (lin f x) = 0 := hx
    have hy := h _ ((Submodule.Quotient.mk_eq_zero S).mp he) ⟨x, rfl⟩
    have hz : x = 0 := (mono_iff_inj f).mp hf.1 (hy.trans (map_zero _).symm)
    exact (Submodule.mem_bot _).mpr hz
  have hi := (mono_iff_inj q).mp (hf.2 _ q hm)
  intro x hx
  exact hi (((Submodule.Quotient.mk_eq_zero S).mpr hx).trans (map_zero _).symm)

theorem coord_smul_scalar {M : GradedRightModule G} {d : ℕ} {r : R} (hr : r ∈ G d)
    (i : ℤ) (x : M.underlying) :
    coord M.piece i (MulOpposite.op r • x) =
      MulOpposite.op r • coord M.piece (i - d) x := by
  let a : M.underlying →+ M.underlying :=
    { toFun := fun y => MulOpposite.op r • y
      map_zero' := smul_zero _
      map_add' := smul_add _ }
  have h := coord_natural (P := M.piece) (Q := M.piece) (fun j => j + (d : ℤ))
    (by intro j k h; exact add_right_cancel h) a (fun j y hy => M.mul_mem hr hy) (i - d) x
  have hi : i - (d : ℤ) + (d : ℤ) = i := sub_add_cancel _ _
  rw [hi] at h
  exact h

theorem range_closed {M N : GradedRightModule G} (f : M ⟶ N)
    (i : ℤ) (x : N.underlying) (hx : x ∈ (lin f).range) :
    coord N.piece i x ∈ (lin f).range := by
  obtain ⟨y, rfl⟩ := hx
  rw [lin_coord]
  exact ⟨_, rfl⟩

section
variable [GradedRing G]

theorem coord_smul_elem {M : GradedRightModule G} {j : ℤ} {x : M.underlying}
    (hx : x ∈ M.piece j) (i : ℤ) (r : R) :
    coord M.piece i (MulOpposite.op r • x) =
      if j ≤ i then MulOpposite.op (coord G (i - j).toNat r) • x else 0 := by
  classical
  by_cases h : j ≤ i
  · rw [if_pos h]
    let a : R →+ M.underlying :=
      { toFun := fun s => MulOpposite.op s • x
        map_zero' := zero_smul _ _
        map_add' := fun s t => add_smul (MulOpposite.op s) (MulOpposite.op t) x }
    have hh := coord_natural (P := G) (Q := M.piece) (fun d : ℕ => j + (d : ℤ))
      (by intro d e hde; exact_mod_cast (add_left_cancel hde)) a
      (fun d s hs => M.mul_mem hs hx) (i - j).toNat r
    have hi : j + ((i - j).toNat : ℤ) = i := by omega
    change coord M.piece (j + ((i - j).toNat : ℤ)) _ = _ at hh
    rwa [hi] at hh
  · rw [if_neg h]
    induction r using graded_induction G with
    | hz => simp
    | hh d r hr =>
      exact coord_other (M.mul_mem hr hx) (by omega)
    | ha a b ha hb => simp only [MulOpposite.op_add, add_smul, map_add, ha, hb, add_zero]

def tail (M : GradedRightModule G) (b : ℤ) : Submodule Rᵐᵒᵖ M.underlying where
  carrier := {x | ∀ i < b, coord M.piece i x = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro x y hx hy i hi
    change coord M.piece i (x + y) = 0
    rw [map_add, hx i hi, hy i hi, add_zero]
  smul_mem' := by
    intro a x hx i hi
    change coord M.piece i (MulOpposite.op a.unop • x) = 0
    induction a.unop using graded_induction G with
    | hz => simp
    | hh d r hr =>
      rw [coord_smul_scalar hr, hx (i - d) (by omega), smul_zero]
    | ha a b ha hb =>
      simp only [MulOpposite.op_add, add_smul, map_add, ha, hb, add_zero]

theorem tail_closed (M : GradedRightModule G) (b j : ℤ) (x : M.underlying)
    (hx : x ∈ tail M b) : coord M.piece j x ∈ tail M b := by
  intro i hi
  by_cases h : i = j
  · subst i
    rw [coord_same (coord_mem M.piece j x), hx j hi]
  · exact coord_other (coord_mem M.piece j x) h

theorem hom_in_tail {M : GradedRightModule G} {i b : ℤ} {x : M.underlying}
    (hi : b ≤ i) (hx : x ∈ M.piece i) : x ∈ tail M b :=
  fun j hj => coord_other hx (by omega)

theorem cycle_closed {M : GradedRightModule G} {j : ℤ} {y : M.underlying}
    (hy : y ∈ M.piece j) (i : ℤ) (x : M.underlying)
    (hx : x ∈ Submodule.span Rᵐᵒᵖ {y}) :
    coord M.piece i x ∈ Submodule.span Rᵐᵒᵖ {y} := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  change coord M.piece i (MulOpposite.op a.unop • y) ∈ _
  rw [coord_smul_elem hy]
  split
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y))
  · exact Submodule.zero_mem _

-- A finitely generated graded torsion submodule has bounded degrees.
theorem high_coord_zero {M : GradedRightModule G} (S : Submodule Rᵐᵒᵖ M.underlying)
    (hS : ∀ i x, x ∈ S → coord M.piece i x ∈ S) (hfg : S.FG)
    (hT : ∀ x ∈ S, IsTorsionElement G x) :
    ∃ b : ℤ, ∀ i ≥ b, ∀ x ∈ S, coord M.piece i x = 0 := by
  classical
  let T : Set M.underlying := {x | x ∈ S ∧ ∃ i, x ∈ M.piece i}
  have eq : Submodule.span Rᵐᵒᵖ T = S := by
    apply le_antisymm (Submodule.span_le.mpr (fun x hx => hx.1))
    intro x hx
    rw [← DirectSum.sum_support_decompose M.piece x]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.subset_span ⟨hS i x hx, i, coord_mem M.piece i x⟩
  have fg : (Submodule.span Rᵐᵒᵖ T).FG := eq.symm ▸ hfg
  obtain ⟨F, hFT, hF⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := Rᵐᵒᵖ) (s := T)).mp fg
  have hg (a : {a // a ∈ F}) : ∃ j, a.val ∈ M.piece j ∧
      ∃ k : ℕ, ∀ d ≥ k, ∀ r : G d, MulOpposite.op (r : R) • a.val = 0 := by
    obtain ⟨ha, j, hj⟩ := hFT a.property
    exact ⟨j, hj, hT _ ha⟩
  choose j hj k hk using hg
  let b := F.attach.sup (fun a => (j a + (k a : ℤ)).toNat)
  refine ⟨(b : ℤ), fun i hi x hx => ?_⟩
  have hspan : x ∈ Submodule.span Rᵐᵒᵖ (↑F : Set M.underlying) := by
    rwa [← hF, eq]
  have result := span_test (coord M.piece i) (⊥ : AddSubgroup M.underlying) ?_ hspan
  · exact AddSubgroup.mem_bot.mp result
  · intro c a ha
    let aa : {a // a ∈ F} := ⟨a, ha⟩
    have hb : (j aa + (k aa : ℤ)).toNat ≤ b :=
      Finset.le_sup (f := fun a => (j a + (k a : ℤ)).toNat) (F.mem_attach aa)
    have hij : j aa + (k aa : ℤ) ≤ i := by omega
    change coord M.piece i (MulOpposite.op c.unop • a) ∈ (⊥ : AddSubgroup _)
    rw [coord_smul_elem (hj aa), if_pos (show j aa ≤ i by omega)]
    exact AddSubgroup.mem_bot.mpr (hk aa _ (by omega) ⟨_, coord_mem G _ _⟩)

theorem essential_cyclic_torsion [IsNoetherianRing Rᵐᵒᵖ]
    {M N : GradedRightModule G} (f : M ⟶ N) (hf : IsEssentialExtension f)
    {j : ℤ} {y : N.underlying} (hy : y ∈ N.piece j)
    (h : ∀ z ∈ (Submodule.span Rᵐᵒᵖ {y} : Submodule Rᵐᵒᵖ N.underlying),
      z ∈ (lin f).range → IsTorsionElement G z) : IsTorsionElement G y := by
  let C := Submodule.span Rᵐᵒᵖ ({y} : Set N.underlying)
  let K := C ⊓ (lin f).range
  have hK : ∀ i x, x ∈ K → coord N.piece i x ∈ K :=
    fun i x hx => ⟨cycle_closed hy i x hx.1, range_closed f i x hx.2⟩
  have fg : K.FG := (Submodule.fg_span_singleton y).of_le inf_le_left
  obtain ⟨b, hb⟩ := high_coord_zero K hK fg (fun x hx => h x hx.1 hx.2)
  -- The tail of the cyclic submodule misses the range of the essential extension.
  let S := C ⊓ tail N b
  have hS : ∀ i x, x ∈ S → coord N.piece i x ∈ S :=
    fun i x hx => ⟨cycle_closed hy i x hx.1, tail_closed N b i x hx.2⟩
  have eq : ∀ x ∈ S, x ∈ (lin f).range → x = 0 := by
    intro x hx h'
    apply (DirectSum.decompose N.piece).injective
    apply DFinsupp.ext
    intro i
    apply Subtype.ext
    change coord N.piece i x = coord N.piece i 0
    rw [map_zero]
    by_cases hi : b ≤ i
    · exact hb i hi x ⟨hx.1, h'⟩
    · exact hx.2 i (lt_of_not_ge hi)
  have hz := essential_inter f hf S hS eq
  refine ⟨(b - j).toNat, fun d hd r => hz _ ⟨?_, ?_⟩⟩
  · exact Submodule.smul_mem C _ (Submodule.subset_span (Set.mem_singleton y))
  · exact hom_in_tail (by omega) (N.mul_mem r.property hy)

end

section
variable [GradedRing G] [IsNoetherianRing Rᵐᵒᵖ]

theorem fraction_essential {M N Z : GradedRightModule G} (f : M ⟶ N)
    (hf : IsEssentialExtension f) (g : L.obj N ⟶ L.obj Z)
    (hg : Mono (L.map f ≫ g)) : Mono g := by
  obtain ⟨p, hp⟩ := Localization.exists_rightFraction L (torsionEquivalences G) g
  let s := p.s
  let t := p.f
  have he : L.map s ≫ g = L.map t := by
    rw [hp]
    exact p.map_s_comp_map L inverted
  -- Pull the denominator back along the essential extension.
  let a := squareFst f s
  let b := squareSnd f s
  have ha := square_mem f s p.hs
  have hb : L.map (b ≫ t) = L.map a ≫ (L.map f ≫ g) := by
    rw [L.map_comp, ← he, ← Category.assoc, ← L.map_comp,
      ← square_comm f s, L.map_comp, Category.assoc]
  have : IsIso (L.map a) := inverted _ ha
  have hbt : Mono (L.map (b ≫ t)) := hb.symm ▸ mono_comp (L.map a) (L.map f ≫ g)
  have hk := (loc_mono_iff (b ≫ t)).mp hbt
  have hhom (j : ℤ) (y : p.X'.underlying) (hy : y ∈ p.X'.piece j) (hx : lin t y = 0) :
      IsTorsionElement G y := by
    have hsy : IsTorsionElement G (lin s y) := by
      apply essential_cyclic_torsion f hf (s.property j y hy)
      intro z hz hzf
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      obtain ⟨m, hm⟩ := hzf
      have eq : lin f m = lin s (r • y) := hm.trans (map_smul _ _ _).symm
      let v := squareElem f s m (r • y) eq
      have hv : lin (b ≫ t) v = 0 := by
        change lin t (r • y) = 0
        rw [map_smul, hx, smul_zero]
      obtain ⟨n, hn⟩ := hk v hv
      refine ⟨n, fun d hd c => ?_⟩
      have hzero := congrArg (lin b) (hn d hd c)
      rw [map_smul, map_zero] at hzero
      change MulOpposite.op (c : R) • (r • y) = 0 at hzero
      calc
        MulOpposite.op (c : R) • (r • lin s y) =
            lin s (MulOpposite.op (c : R) • (r • y)) := by rw [map_smul, map_smul]
        _ = 0 := by rw [hzero, map_zero]
    obtain ⟨n, hn⟩ := hsy
    exact torsion_twice y ⟨n, fun d hd r => p.hs.1 _ (by
      change lin s (MulOpposite.op (r : R) • y) = 0
      rw [map_smul, hn d hd r])⟩
  have htor (x : p.X'.underlying) (hx : lin t x = 0) : IsTorsionElement G x := by
    classical
    let F := (DirectSum.decompose p.X'.piece x).support
    have hc (i : ℤ) : IsTorsionElement G (coord p.X'.piece i x) :=
      hhom i _ (coord_mem p.X'.piece i x) (LinearMap.mem_ker.mp (ker_closed t i x hx))
    have hsum (T : Finset ℤ) : IsTorsionElement G (∑ i ∈ T, coord p.X'.piece i x) := by
      induction T using Finset.induction_on with
      | empty => exact ⟨0, fun _ _ _ => by simp⟩
      | insert i T hi ih =>
        obtain ⟨n, hn⟩ := hc i
        obtain ⟨m, hm⟩ := ih
        refine ⟨max n m, fun d hd r => ?_⟩
        rw [Finset.sum_insert hi, smul_add, hn d ((le_max_left _ _).trans hd) r,
          hm d ((le_max_right _ _).trans hd) r, add_zero]
    have eq : ∑ i ∈ F, coord p.X'.piece i x = x :=
      DirectSum.sum_support_decompose p.X'.piece x
    exact eq ▸ hsum F
  have : Mono (L.map s ≫ g) := he.symm ▸ (loc_mono_iff t).mpr htor
  have : IsIso (L.map s) := inverted _ p.hs
  let e := inv (L.map s)
  have heq : e ≫ (L.map s ≫ g) = g := by simp [e]
  rw [← heq]
  exact mono_comp _ _

end

end
end OMA.Mo143998

open OMA.S_mo_143998 OMA.Mo143998

theorem OMA.solution : type_of% @OMA.S_mo_143998.main := by
  intro R _ _ G _ M N f hf
  change IsEssentialExtension (L.map f)
  let : Mono f := hf.1
  refine ⟨loc_mono f, ?_⟩
  intro Z g hg
  let : (L (G := G)).EssSurj := Localization.essSurj L (torsionEquivalences G)
  let e := L.objObjPreimageIso Z
  have hh : Mono (L.map f ≫ (g ≫ e.inv)) := by
    rw [← Category.assoc]
    exact mono_comp _ _
  have hm := fraction_essential f hf (g ≫ e.inv) hh
  exact mono_of_mono g e.inv
