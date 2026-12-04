import OMAStatements.S_mo_360848
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

namespace OMA.P360848

open OMA.S_mo_360848
open scoped BigOperators

noncomputable section

abbrev Fiber {X I : Type*} (f : X → I) (i : I) := {x : X // f x = i}

-- A label-preserving bijection is a bijection on each vertex fiber.
abbrev Aligned {X Y I : Type*} (f : X → I) (g : Y → I) :=
  {p : X ≃ Y // ∀ x, g (p x) = f x}

def restrictAligned {X Y I : Type*} {f : X → I} {g : Y → I}
    (p : Aligned f g) (i : I) : Fiber f i ≃ Fiber g i :=
  p.val.subtypeEquiv (fun x => by rw [p.property])

def assembleAligned {X Y I : Type*} {f : X → I} {g : Y → I}
    (p : (i : I) → Fiber f i ≃ Fiber g i) : Aligned f g :=
  ⟨(Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight p).trans (Equiv.sigmaFiberEquiv g)),
    fun x => (p (f x) ⟨x, rfl⟩).property⟩

def alignedEquiv {X Y I : Type*} (f : X → I) (g : Y → I) :
    Aligned f g ≃ ((i : I) → Fiber f i ≃ Fiber g i) where
  toFun := restrictAligned
  invFun := assembleAligned
  left_inv := by
    intro p
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl
  right_inv := by
    intro p
    funext i
    apply Equiv.ext
    rintro ⟨x, hx⟩
    apply Subtype.ext
    change (p (f x) ⟨x, rfl⟩).val = (p i ⟨x, hx⟩).val
    subst i
    rfl

theorem cardFiber {X I : Type*} [Fintype X] (f : X → I) (i : I)
    [DecidablePred (fun x => f x = i)] :
    Fintype.card (Fiber f i) = (Finset.univ.filter (fun x => f x = i)).card :=
  Fintype.card_subtype _

theorem cardAligned {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
    (f : X → I) (g : Y → I) (d : I → Nat)
    [DecidableEq X] [DecidableEq Y] [DecidableEq I]
    [DecidablePred (fun p : X ≃ Y => ∀ x, g (p x) = f x)]
    (hf : ∀ i, Fintype.card (Fiber f i) = d i)
    (hg : ∀ i, Fintype.card (Fiber g i) = d i) :
    Fintype.card (Aligned f g) = ∏ i, (d i).factorial := by
  rw [Fintype.card_congr (alignedEquiv f g), Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  let e : Fiber f i ≃ Fiber g i := Fintype.equivOfCardEq ((hf i).trans (hg i).symm)
  rw [← Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e),
    Fintype.card_perm, hf]

def existsAligned {X Y I : Type*} [Fintype X] [Fintype Y]
    [DecidableEq I] {f : X → I} {g : Y → I}
    (h : ∀ i, Fintype.card (Fiber f i) = Fintype.card (Fiber g i)) : Aligned f g :=
  assembleAligned (fun i => Fintype.equivOfCardEq (h i))

theorem cardByFibers {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (k : Nat) (h : ∀ y, Fintype.card (Fiber f y) = k) :
    Fintype.card X = Fintype.card Y * k := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  simp [h, Nat.mul_comm]

-- A true matrix entry represents one directed edge.
abbrev Edge {U V : Type*} (A : U → V → Bool) :=
  {x : U × V // A x.1 x.2 = true}

abbrev row {U V : Type*} {A : U → V → Bool} (x : Edge A) : U := x.val.1
abbrev col {U V : Type*} {A : U → V → Bool} (x : Edge A) : V := x.val.2

def rowEquiv {U V : Type*} (A : U → V → Bool) (i : U) :
    Fiber (@row _ _ A) i ≃ {j : V // A i j = true} where
  toFun x := ⟨col x.val, by simpa only [x.property] using x.val.property⟩
  invFun j := ⟨⟨(i, j.val), j.property⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨k, j⟩, h⟩, hk⟩
    change k = i at hk
    subst k
    rfl
  right_inv := by intro x; rfl

def colEquiv {U V : Type*} (A : U → V → Bool) (j : V) :
    Fiber (@col _ _ A) j ≃ {i : U // A i j = true} where
  toFun x := ⟨row x.val, by simpa only [x.property] using x.val.property⟩
  invFun i := ⟨⟨(i.val, j), i.property⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨i, k⟩, h⟩, hk⟩
    change k = j at hk
    subst k
    rfl
  right_inv := by intro x; rfl

-- The adjacency matrix records the image of the endpoint map.
def matrixOf {X U V : Type*} (f : X → U × V) (i : U) (j : V) : Bool := by
  classical
  exact decide (∃ x, f x = (i, j))

theorem matrixOf_true {X U V : Type*} {f : X → U × V} {i : U} {j : V} :
    matrixOf f i j = true ↔ ∃ x, f x = (i, j) := by
  classical
  simp [matrixOf]

def matrixEquiv {X U V : Type*} {f : X → U × V} (hf : Function.Injective f) :
    X ≃ Edge (matrixOf f) :=
  Equiv.ofBijective (fun x => ⟨f x, matrixOf_true.mpr ⟨x, rfl⟩⟩)
    ⟨fun _ _ h => hf (congrArg Subtype.val h), by
      rintro ⟨⟨i, j⟩, h⟩
      obtain ⟨x, hx⟩ := matrixOf_true.mp h
      exact ⟨x, Subtype.ext hx⟩⟩

theorem matrix_eq {X U V : Type*} {f : X → U × V} {A : U → V → Bool}
    (q : X ≃ Edge A) (hq : ∀ x, (q x).val = f x) : matrixOf f = A := by
  funext i j
  have h : matrixOf f i j = true ↔ A i j = true := by
    rw [matrixOf_true]
    constructor
    · rintro ⟨x, hx⟩
      have he := (q x).property
      rw [hq x, hx] at he
      exact he
    · intro hij
      let e : Edge A := ⟨(i, j), hij⟩
      refine ⟨q.symm e, ?_⟩
      rw [← hq, q.apply_symm_apply]
  cases h₁ : matrixOf f i j <;> cases h₂ : A i j <;> simp_all

def equivalenceForMatrix {X U V : Type*} {f : X → U × V} (hf : Function.Injective f)
    {A : U → V → Bool} (h : matrixOf f = A) : X ≃ Edge A :=
  (matrixEquiv hf).trans (Equiv.subtypeEquiv (Equiv.refl _) (by intro x; rw [h]; rfl))

@[simp] theorem equivalenceForMatrix_val {X U V : Type*} {f : X → U × V}
    (hf : Function.Injective f) {A : U → V → Bool} (h : matrixOf f = A) (x : X) :
    (equivalenceForMatrix hf h x).val = f x := rfl

theorem cardFiberAligned {X Y I : Type*} [Fintype X] [Fintype Y] [DecidableEq I]
    {f : X → I} {g : Y → I} (p : Aligned f g) (i : I) :
    Fintype.card (Fiber f i) = Fintype.card (Fiber g i) :=
  Fintype.card_congr (restrictAligned p i)

abbrev BipPerm {n r m : Nat} (v : Fin m → Fin n) (w : Fin m → Fin r) :=
  {p : Equiv.Perm (Fin m) // ∀ i j : Fin m, i ≠ j → ¬ (v i = v j ∧ w (p i) = w (p j))}

abbrev BipGraph {n r : Nat} (d : Fin n → Nat) (e : Fin r → Nat) :=
  {A : Fin n → Fin r → Bool //
    (∀ i, (Finset.univ.filter (fun j => A i j = true)).card = d i) ∧
    (∀ j, (Finset.univ.filter (fun i => A i j = true)).card = e j)}

abbrev bipEnds {n r m : Nat} (v : Fin m → Fin n) (w : Fin m → Fin r)
    (p : Equiv.Perm (Fin m)) (i : Fin m) : Fin n × Fin r := (v i, w (p i))

theorem bipSimple_iff {n r m : Nat} (v : Fin m → Fin n) (w : Fin m → Fin r)
    (p : Equiv.Perm (Fin m)) :
    (∀ i j : Fin m, i ≠ j → ¬ (v i = v j ∧ w (p i) = w (p j))) ↔
      Function.Injective (bipEnds v w p) := by
  constructor
  · intro h i j hij
    by_contra hn
    exact h i j hn ⟨congrArg Prod.fst hij, congrArg Prod.snd hij⟩
  · intro h i j hn hij
    exact hn (h (Prod.ext hij.1 hij.2))

def bipLeft {n r m : Nat} {v : Fin m → Fin n} {w : Fin m → Fin r}
    {p : Equiv.Perm (Fin m)} {A : Fin n → Fin r → Bool}
    (q : Fin m ≃ Edge A) (hq : ∀ i, (q i).val = bipEnds v w p i) :
    Aligned v (@row _ _ A) :=
  ⟨q, fun i => congrArg Prod.fst (hq i)⟩

def bipRight {n r m : Nat} {v : Fin m → Fin n} {w : Fin m → Fin r}
    {p : Equiv.Perm (Fin m)} {A : Fin n → Fin r → Bool}
    (q : Fin m ≃ Edge A) (hq : ∀ i, (q i).val = bipEnds v w p i) :
    Aligned w (@col _ _ A) :=
  ⟨p.symm.trans q, fun j => by
    change (q (p.symm j)).val.2 = w j
    rw [hq]
    simp⟩

def bipGraphOf {n r m : Nat} {d : Fin n → Nat} {e : Fin r → Nat}
    (v : Fin m → Fin n) (w : Fin m → Fin r)
    (hv : ∀ i, (Finset.univ.filter (fun s => v s = i)).card = d i)
    (hw : ∀ j, (Finset.univ.filter (fun s => w s = j)).card = e j)
    (p : BipPerm v w) : BipGraph d e := by
  let f := bipEnds v w p.val
  let q := matrixEquiv ((bipSimple_iff v w p.val).mp p.property)
  refine ⟨matrixOf f, ?_, ?_⟩
  · intro i
    rw [← cardFiber (fun j => matrixOf f i j) true, ← Fintype.card_congr (rowEquiv (matrixOf f) i),
      ← cardFiberAligned (bipLeft q (fun _ => rfl)) i, cardFiber, hv]
  · intro j
    rw [← cardFiber (fun i => matrixOf f i j) true, ← Fintype.card_congr (colEquiv (matrixOf f) j),
      ← cardFiberAligned (bipRight q (fun _ => rfl)) j, cardFiber, hw]

-- Assign the left and right stubs independently to the edges of a fixed matrix.
def bipFiberEquiv {n r m : Nat} {d : Fin n → Nat} {e : Fin r → Nat}
    {v : Fin m → Fin n} {w : Fin m → Fin r}
    (hv : ∀ i, (Finset.univ.filter (fun s => v s = i)).card = d i)
    (hw : ∀ j, (Finset.univ.filter (fun s => w s = j)).card = e j)
    (A : BipGraph d e) :
    Fiber (bipGraphOf v w hv hw) A ≃
      Aligned v (@row _ _ A.val) × Aligned w (@col _ _ A.val) where
  toFun z :=
    let p := z.val.val
    let q := equivalenceForMatrix ((bipSimple_iff v w p).mp z.val.property)
      (congrArg Subtype.val z.property)
    ⟨bipLeft q (fun _ => rfl), bipRight q (fun _ => rfl)⟩
  invFun z := by
    let p := z.1.val.trans z.2.val.symm
    have h : ∀ i, (z.1.val i).val = bipEnds v w p i := by
      intro i
      apply Prod.ext (z.1.property i)
      change col (z.1.val i) = w (z.2.val.symm (z.1.val i))
      rw [← z.2.property (z.2.val.symm (z.1.val i)), Equiv.apply_symm_apply]
    have hi : Function.Injective (bipEnds v w p) := by
      intro i j hij
      apply z.1.val.injective
      apply Subtype.ext
      rw [h, h, hij]
    exact ⟨⟨p, (bipSimple_iff v w p).mpr hi⟩, Subtype.ext (matrix_eq z.1.val h)⟩
  left_inv := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro i
    let q := equivalenceForMatrix ((bipSimple_iff v w z.val.val).mp z.val.property)
      (congrArg Subtype.val z.property)
    change (z.val.val.symm.trans q).symm (q i) = z.val.val i
    rw [Equiv.symm_apply_eq, Equiv.trans_apply, Equiv.symm_apply_apply]
  right_inv := by
    intro z
    apply Prod.ext
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      apply Subtype.ext
      change bipEnds v w (z.1.val.trans z.2.val.symm) i = (z.1.val i).val
      apply Prod.ext (z.1.property i).symm
      change w (z.2.val.symm (z.1.val i)) = col (z.1.val i)
      rw [← z.2.property (z.2.val.symm (z.1.val i)), Equiv.apply_symm_apply]
    · apply Subtype.ext
      apply Equiv.ext
      intro j
      apply Subtype.ext
      let p := z.1.val.trans z.2.val.symm
      change bipEnds v w p (p.symm j) = (z.2.val j).val
      apply Prod.ext
      · change v (z.1.val.symm (z.2.val j)) = row (z.2.val j)
        rw [← z.1.property (z.1.val.symm (z.2.val j)), Equiv.apply_symm_apply]
      · change w (p (p.symm j)) = col (z.2.val j)
        rw [Equiv.apply_symm_apply, z.2.property]

theorem bipCounting {n r m : Nat} (d : Fin n → Nat) (e : Fin r → Nat)
    (v : Fin m → Fin n) (w : Fin m → Fin r)
    (hv : ∀ i, (Finset.univ.filter (fun s => v s = i)).card = d i)
    (hw : ∀ j, (Finset.univ.filter (fun s => w s = j)).card = e j) :
    bipGood n r m v w = bipCount n r d e * (∏ i, (d i).factorial) *
      (∏ j, (e j).factorial) := by
  classical
  have hc : ∀ A : BipGraph d e, Fintype.card (Fiber (bipGraphOf v w hv hw) A) =
      (∏ i, (d i).factorial) * (∏ j, (e j).factorial) := by
    intro A
    rw [Fintype.card_congr (bipFiberEquiv hv hw A), Fintype.card_prod,
      cardAligned v _ d (by simpa only [cardFiber] using hv) ?_,
      cardAligned w _ e (by simpa only [cardFiber] using hw) ?_]
    · intro j
      rw [Fintype.card_congr (colEquiv A.val j), Fintype.card_subtype]
      exact A.property.2 j
    · intro i
      rw [Fintype.card_congr (rowEquiv A.val i), Fintype.card_subtype]
      exact A.property.1 i
  have h := cardByFibers (bipGraphOf v w hv hw) _ hc
  rw [Fintype.card_subtype, Fintype.card_subtype, ← Nat.mul_assoc] at h
  exact h

abbrev toggle {X : Type*} (x : X × Bool) : X × Bool := (x.1, !x.2)

abbrev OrdinaryPerm {n m : Nat} (v : Stub m → Fin n) :=
  {p : Equiv.Perm (Stub m) // ordinarySimple n m v p}

abbrev OrdinaryGraph {n : Nat} (d : Fin n → Nat) :=
  {A : Fin n → Fin n → Bool //
    (∀ i, A i i = false) ∧ (∀ i j, A i j = A j i) ∧
    (∀ i, (Finset.univ.filter (fun j => A i j = true)).card = d i)}

abbrev ordEnds {n m : Nat} (v : Stub m → Fin n) (p : Equiv.Perm (Stub m))
    (s : Stub m) : Fin n × Fin n := (v (p s), v (p (toggle s)))

@[simp] theorem ordEnds_toggle {n m : Nat} (v : Stub m → Fin n) (p : Equiv.Perm (Stub m))
    (s : Stub m) : ordEnds v p (toggle s) = (ordEnds v p s).swap := by
  rcases s with ⟨i, b⟩
  cases b <;> rfl

theorem ordSimple_iff {n m : Nat} (v : Stub m → Fin n) (p : Equiv.Perm (Stub m)) :
    ordinarySimple n m v p ↔ Function.Injective (ordEnds v p) := by
  constructor
  · intro h
    rintro ⟨i, b⟩ ⟨j, c⟩ he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    by_cases hij : i = j
    · subst j
      cases b <;> cases c
      · rfl
      · exact False.elim (h.1 i h₁)
      · exact False.elim (h.1 i h₁.symm)
      · rfl
    · exfalso
      apply h.2 i j hij
      cases b <;> cases c
      · exact Or.inl ⟨h₁, h₂⟩
      · exact Or.inr ⟨h₁, h₂⟩
      · exact Or.inr ⟨h₂, h₁⟩
      · exact Or.inl ⟨h₂, h₁⟩
  · intro h
    constructor
    · intro i he
      have hh := h (show ordEnds v p (i, false) = ordEnds v p (i, true) from Prod.ext he he.symm)
      cases congrArg Prod.snd hh
    · intro i j hij he
      apply hij
      rcases he with he | he
      · exact congrArg Prod.fst (h (show ordEnds v p (i, false) = ordEnds v p (j, false) from
          Prod.ext he.1 he.2))
      · exact congrArg Prod.fst (h (show ordEnds v p (i, false) = ordEnds v p (j, true) from
          Prod.ext he.1 he.2))

def reverseEdge {n : Nat} {A : Fin n → Fin n → Bool}
    (hs : ∀ i j, A i j = A j i) (x : Edge A) : Edge A :=
  ⟨x.val.swap, (hs _ _).trans x.property⟩

@[simp] theorem reverseEdge_reverseEdge {n : Nat} {A : Fin n → Fin n → Bool}
    (hs : ∀ i j, A i j = A j i) (x : Edge A) :
    reverseEdge hs (reverseEdge hs x) = x := by
  apply Subtype.ext
  rfl

theorem edge_ne {n : Nat} {A : Fin n → Fin n → Bool}
    (hd : ∀ i, A i i = false) (x : Edge A) : row x ≠ col x := by
  intro h
  have he := x.property
  change A (row x) (col x) = true at he
  rw [← h, hd] at he
  cases he

def ordGraphOf {n m : Nat} {d : Fin n → Nat} (v : Stub m → Fin n)
    (hv : ∀ i, (Finset.univ.filter (fun s => v s = i)).card = d i)
    (p : OrdinaryPerm v) : OrdinaryGraph d := by
  let f := ordEnds v p.val
  let q := matrixEquiv ((ordSimple_iff v p.val).mp p.property)
  refine ⟨matrixOf f, ?_, ?_, ?_⟩
  · intro i
    cases hi : matrixOf f i i with
    | false => rfl
    | true =>
      obtain ⟨⟨j, b⟩, hj⟩ := matrixOf_true.mp hi
      have hh := (congrArg Prod.fst hj).trans (congrArg Prod.snd hj).symm
      cases b
      · exact False.elim (p.property.1 j hh)
      · exact False.elim (p.property.1 j hh.symm)
  · intro i j
    have he (a b : Fin n) (h : matrixOf f a b = true) : matrixOf f b a = true := by
      obtain ⟨s, hs⟩ := matrixOf_true.mp h
      refine matrixOf_true.mpr ⟨toggle s, ?_⟩
      change ordEnds v p.val (toggle s) = (b, a)
      rw [ordEnds_toggle, show ordEnds v p.val s = (a, b) from hs]
      rfl
    change matrixOf f i j = matrixOf f j i
    cases h₁ : matrixOf f i j <;> cases h₂ : matrixOf f j i
    · rfl
    · simpa only [h₁] using he j i h₂
    · simpa only [h₂] using (he i j h₁).symm
    · rfl
  · intro i
    have hq : Aligned (fun s => v (p.val s)) (@row _ _ (matrixOf f)) := ⟨q, fun _ => rfl⟩
    have hp : Aligned (fun s => v (p.val s)) v := ⟨p.val, fun _ => rfl⟩
    rw [← cardFiber (fun j => matrixOf f i j) true, ← Fintype.card_congr (rowEquiv (matrixOf f) i),
      ← cardFiberAligned hq i, cardFiberAligned hp i, cardFiber, hv]

abbrev Matched {n : Nat} (m : Nat) (A : Fin n → Fin n → Bool)
    (hs : ∀ i j, A i j = A j i) :=
  {q : Stub m ≃ Edge A // ∀ s, q (toggle s) = reverseEdge hs (q s)}

-- First label and orient the edges, then assign stubs at each vertex.
def ordFiberEquiv {n m : Nat} {d : Fin n → Nat} {v : Stub m → Fin n}
    (hv : ∀ i, (Finset.univ.filter (fun s => v s = i)).card = d i)
    (A : OrdinaryGraph d) :
    Fiber (ordGraphOf v hv) A ≃
      Matched m A.val A.property.2.1 × Aligned (@row _ _ A.val) v where
  toFun z :=
    let p := z.val.val
    let q := equivalenceForMatrix ((ordSimple_iff v p).mp z.val.property)
      (congrArg Subtype.val z.property)
    ⟨⟨q, fun s => by
        apply Subtype.ext
        exact ordEnds_toggle v p s⟩,
      ⟨q.symm.trans p, fun e => by
        have h := congrArg Prod.fst
          (equivalenceForMatrix_val ((ordSimple_iff v p).mp z.val.property)
            (congrArg Subtype.val z.property) (q.symm e))
        change row (q (q.symm e)) = v (p (q.symm e)) at h
        rw [q.apply_symm_apply] at h
        exact h.symm⟩⟩
  invFun z := by
    let p := z.1.val.trans z.2.val
    have h : ∀ s, (z.1.val s).val = ordEnds v p s := by
      intro s
      apply Prod.ext (z.2.property (z.1.val s)).symm
      change col (z.1.val s) = v (z.2.val (z.1.val (toggle s)))
      rw [z.2.property, z.1.property]
      rfl
    have hi : Function.Injective (ordEnds v p) := by
      intro i j hij
      apply z.1.val.injective
      apply Subtype.ext
      rw [h, h, hij]
    exact ⟨⟨p, (ordSimple_iff v p).mpr hi⟩, Subtype.ext (matrix_eq z.1.val h)⟩
  left_inv := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro s
    let q := equivalenceForMatrix ((ordSimple_iff v z.val.val).mp z.val.property)
      (congrArg Subtype.val z.property)
    change z.val.val (q.symm (q s)) = z.val.val s
    rw [Equiv.symm_apply_apply]
  right_inv := by
    intro z
    let p := z.1.val.trans z.2.val
    have h (s : Stub m) : ordEnds v p s = (z.1.val s).val := by
      apply Prod.ext (z.2.property (z.1.val s))
      change v (z.2.val (z.1.val (toggle s))) = col (z.1.val s)
      rw [z.2.property, z.1.property]
      rfl
    apply Prod.ext
    · apply Subtype.ext
      apply Equiv.ext
      intro s
      exact Subtype.ext (h s)
    · apply Subtype.ext
      apply Equiv.ext
      intro e
      have hcomp (q : Stub m ≃ Edge A.val)
          (hq : ∀ s, (q s).val = ordEnds v p s) : p (q.symm e) = z.2.val e := by
        change z.2.val (z.1.val (q.symm e)) = z.2.val e
        apply congrArg z.2.val
        have he : z.1.val (q.symm e) = q (q.symm e) :=
          Subtype.ext ((h (q.symm e)).symm.trans (hq (q.symm e)).symm)
        rw [he, Equiv.apply_symm_apply]
      exact hcomp _ (fun _ => rfl)

-- The strict upper triangle contains one representative of each undirected edge.
abbrev Upper {n : Nat} (A : Fin n → Fin n → Bool) :=
  {x : Edge A // row x < col x}

def orient {n : Nat} {A : Fin n → Fin n → Bool}
    (hd : ∀ i, A i i = false) (hs : ∀ i j, A i j = A j i) :
    Upper A × Bool ≃ Edge A where
  toFun x := if x.2 then reverseEdge hs x.1.val else x.1.val
  invFun x := if h : row x < col x then (⟨x, h⟩, false)
    else (⟨reverseEdge hs x, lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (edge_ne hd x))⟩, true)
  left_inv := by
    rintro ⟨⟨x, hx⟩, b⟩
    cases b
    · simp [hx]
    · have h : ¬ row (reverseEdge hs x) < col (reverseEdge hs x) := not_lt_of_gt hx
      simp [h]
  right_inv := by
    intro x
    by_cases h : row x < col x <;> simp [h]

theorem orient_toggle {n : Nat} {A : Fin n → Fin n → Bool}
    (hd : ∀ i, A i i = false) (hs : ∀ i j, A i j = A j i)
    (x : Upper A × Bool) : orient hd hs (toggle x) = reverseEdge hs (orient hd hs x) := by
  rcases x with ⟨x, b⟩
  cases b
  · rfl
  · exact (reverseEdge_reverseEdge hs x.val).symm

abbrev ToggleEquiv (X Y : Type*) :=
  {q : X × Bool ≃ Y × Bool // ∀ s, q (toggle s) = toggle (q s)}

def toggleSymm {X Y : Type*} (q : ToggleEquiv X Y) : ToggleEquiv Y X :=
  ⟨q.val.symm, fun y => by
    apply q.val.injective
    rw [Equiv.apply_symm_apply, q.property, Equiv.apply_symm_apply]⟩

theorem toggle_fst {X Y : Type*} (q : ToggleEquiv X Y) (x : X) (b : Bool) :
    (q.val (x, b)).1 = (q.val (x, false)).1 := by
  cases b
  · rfl
  · have h := congrArg (fun z : Y × Bool => z.1) (q.property (x, false))
    exact h

def toggleBase {X Y : Type*} (q : ToggleEquiv X Y) : X ≃ Y where
  toFun x := (q.val (x, false)).1
  invFun y := (q.val.symm (y, false)).1
  left_inv := by
    intro x
    change (q.val.symm ((q.val (x, false)).1, false)).1 = x
    calc
      _ = (q.val.symm (q.val (x, false))).1 :=
        (toggle_fst (toggleSymm q) _ (q.val (x, false)).2).symm
      _ = x := congrArg Prod.fst (q.val.symm_apply_apply (x, false))
  right_inv := by
    intro y
    change (q.val ((q.val.symm (y, false)).1, false)).1 = y
    rw [← toggle_fst q _ (q.val.symm (y, false)).2]
    exact congrArg Prod.fst (q.val.apply_symm_apply (y, false))

def togglePack {X Y : Type*} (e : X ≃ Y) (flags : X → Bool) : ToggleEquiv X Y :=
  ⟨{
    toFun := fun x => (e x.1, if flags x.1 then !x.2 else x.2)
    invFun := fun y => (e.symm y.1, if flags (e.symm y.1) then !y.2 else y.2)
    left_inv := by
      rintro ⟨x, b⟩
      simp only [Equiv.symm_apply_apply]
      cases flags x <;> simp
    right_inv := by
      rintro ⟨y, b⟩
      simp only [Equiv.apply_symm_apply]
      cases flags (e.symm y) <;> simp
  }, by
    rintro ⟨x, b⟩
    change (e x, if flags x then !!b else !b) =
      (e x, !(if flags x then !b else b))
    cases flags x <;> rfl⟩

-- Each bijection commuting with the flips permutes pairs and chooses one flip per pair.
def toggleDecompose (X Y : Type*) : ToggleEquiv X Y ≃ (X ≃ Y) × (X → Bool) where
  toFun q := (toggleBase q, fun x => (q.val (x, false)).2)
  invFun z := togglePack z.1 z.2
  left_inv := by
    intro q
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨x, b⟩
    change ((q.val (x, false)).1, if (q.val (x, false)).2 then !b else b) = q.val (x, b)
    cases b
    · apply Prod.ext
      · rfl
      · change (if (q.val (x, false)).2 then !false else false) = (q.val (x, false)).2
        cases (q.val (x, false)).2 <;> rfl
    · have h := q.property (x, false)
      change q.val (x, true) = toggle (q.val (x, false)) at h
      rw [h]
      cases hc : (q.val (x, false)).2 <;> simp [hc]
  right_inv := by
    rintro ⟨e, flags⟩
    apply Prod.ext
    · apply Equiv.ext
      intro x
      rfl
    · funext x
      change (if flags x then !false else false) = flags x
      cases flags x <;> rfl

def matchedEquiv {n m : Nat} {A : Fin n → Fin n → Bool}
    (hd : ∀ i, A i i = false) (hs : ∀ i j, A i j = A j i) :
    Matched m A hs ≃ ToggleEquiv (Fin m) (Upper A) := by
  let e := orient hd hs
  refine Equiv.subtypeEquiv (Equiv.equivCongr (Equiv.refl _) e.symm) (fun q => ?_)
  change (∀ s, q (toggle s) = reverseEdge hs (q s)) ↔
    (∀ s, e.symm (q (toggle s)) = toggle (e.symm (q s)))
  constructor
  · intro h s
    apply e.injective
    rw [Equiv.apply_symm_apply, orient_toggle, Equiv.apply_symm_apply, h]
  · intro h s
    have hh := congrArg e (h s)
    rwa [Equiv.apply_symm_apply, orient_toggle, Equiv.apply_symm_apply] at hh

theorem cardMatched {n m : Nat} {A : Fin n → Fin n → Bool}
    (hd : ∀ i, A i i = false) (hs : ∀ i j, A i j = A j i)
    (h : Fintype.card (Edge A) = m * 2)
    [DecidablePred (fun q : Stub m ≃ Edge A => ∀ s, q (toggle s) = reverseEdge hs (q s))] :
    Fintype.card (Matched m A hs) = 2^m * m.factorial := by
  classical
  have he := Fintype.card_congr (orient hd hs)
  rw [Fintype.card_prod, Fintype.card_bool, h] at he
  let e : Fin m ≃ Upper A := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_congr (matchedEquiv hd hs), Fintype.card_congr (toggleDecompose _ _),
    Fintype.card_prod, ← Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e),
    Fintype.card_perm, Fintype.card_fin, Fintype.card_pi]
  simp [Nat.mul_comm]

theorem ordinaryCounting {n m : Nat} (d : Fin n → Nat) (v : Stub m → Fin n)
    (hv : ∀ i, (Finset.univ.filter (fun s => v s = i)).card = d i) :
    ordinaryGood n m v = ordinaryCount n d * (∏ i, (d i).factorial) * 2^m * m.factorial := by
  classical
  have hc : ∀ A : OrdinaryGraph d, Fintype.card (Fiber (ordGraphOf v hv) A) =
      (∏ i, (d i).factorial) * 2^m * m.factorial := by
    intro A
    have hrow (i : Fin n) : Fintype.card (Fiber (@row _ _ A.val) i) = d i := by
      rw [Fintype.card_congr (rowEquiv A.val i), Fintype.card_subtype]
      exact A.property.2.2 i
    have hvCard : ∀ i, Fintype.card (Fiber v i) = d i := by
      simpa only [cardFiber] using hv
    let t := existsAligned (fun i => (hrow i).trans (hvCard i).symm)
    have he : Fintype.card (Edge A.val) = m * 2 := by
      rw [Fintype.card_congr t.val, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    rw [Fintype.card_congr (ordFiberEquiv hv A), Fintype.card_prod,
      cardMatched A.property.1 A.property.2.1 he, cardAligned _ v d hrow hvCard]
    ac_rfl
  have h := cardByFibers (ordGraphOf v hv) _ hc
  rw [Fintype.card_subtype, Fintype.card_subtype, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
  exact h

end

end OMA.P360848

open OMA.P360848 in
theorem OMA.solution : type_of% @OMA.S_mo_360848.main := by
  constructor
  · intro n m d v hv
    exact ordinaryCounting d v hv
  · intro n r m d e v w hv hw
    exact bipCounting d e v w hv hw
