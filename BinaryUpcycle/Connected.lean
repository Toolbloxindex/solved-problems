module

public import BinaryUpcycle.Matching
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 Tomás Correia.
Released under MIT license (adapted from Apache 2.0 original).
Formalized with AI assistance (OpenAI Codex, GPT-6).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace BinaryUpcycle

open Relation (ReflTransGen)

def toggle {n : ℕ} (j : Fin n) (p : Word n) : Word n :=
  fun i => if i = j then !p i else p i

@[simp] theorem toggle_at {n : ℕ} (j : Fin n) (p : Word n) :
    toggle j p j = !p j := by simp [toggle]

theorem toggle_ne {n : ℕ} (j : Fin n) (p : Word n) : toggle j p ≠ p := by
  intro h
  have hh := congrFun h j
  rw [toggle_at] at hh
  cases hp : p j <;> simp [hp] at hh

@[simp] theorem toggle_twice {n : ℕ} (j : Fin n) (p : Word n) :
    toggle j (toggle j p) = p := by
  funext i
  by_cases h : i = j <;> simp [toggle, h]

theorem toggle_xor_right {n : ℕ} (j : Fin n) (p q : Word n) :
    xorWord p (toggle j q) = toggle j (xorWord p q) := by
  funext i
  by_cases h : i = j
  · subst i
    simp only [xorWord, toggle_at]
    cases p j <;> cases q j <;> rfl
  · simp [xorWord, toggle, h]

theorem toggle_xor_both {n : ℕ} (j : Fin n) (p q : Word n) :
    xorWord (toggle j p) (toggle j q) = xorWord p q := by
  funext i
  by_cases h : i = j
  · subst i
    simp only [xorWord, toggle_at]
    cases p j <;> cases q j <;> rfl
  · simp [xorWord, toggle, h]

theorem leftIndex_injective {n : ℕ} : Function.Injective (@leftIndex n) := by
  intro a b h
  exact Fin.ext (congrArg (fun z => z.val) h)

theorem rightIndex_injective {n : ℕ} : Function.Injective (@rightIndex n) := by
  intro a b h
  have hh := congrArg (fun z => z.val) h
  simp [rightIndex] at hh
  exact Fin.ext hh

theorem middle_ne_left {n : ℕ} (i : Fin n) : middleIndex n ≠ leftIndex i := by
  intro h
  have hh := congrArg (fun z => z.val) h
  change n = i.val at hh
  exact i.isLt.ne hh.symm

theorem middle_ne_right {n : ℕ} (i : Fin n) : middleIndex n ≠ rightIndex i := by
  intro h
  have hh := congrArg (fun z => z.val) h
  change n = n + 1 + i.val at hh
  omega

theorem left_ne_right {n : ℕ} (i j : Fin n) : leftIndex i ≠ rightIndex j := by
  intro h
  have hh := congrArg (fun z => z.val) h
  change i.val = n + 1 + j.val at hh
  omega

theorem toggle_pack_left {n : ℕ} (j : Fin n) (p q : Word n) (t : Bool) :
    toggle (leftIndex j) (pack p t q) = pack (toggle j p) t q := by
  apply context_ext
  · intro i
    by_cases h : i = j
    · subst i
      simp
    · have h' : leftIndex i ≠ leftIndex j := fun he => h (leftIndex_injective he)
      simp [toggle, h, h']
  · simp [toggle, middle_ne_left]
  · intro i
    simp [toggle, Ne.symm (left_ne_right j i)]

theorem toggle_pack_right {n : ℕ} (j : Fin n) (p q : Word n) (t : Bool) :
    toggle (rightIndex j) (pack p t q) = pack p t (toggle j q) := by
  apply context_ext
  · intro i
    simp [toggle, left_ne_right]
  · simp [toggle, middle_ne_right]
  · intro i
    by_cases h : i = j
    · subst i
      simp
    · have h' : rightIndex i ≠ rightIndex j := fun he => h (rightIndex_injective he)
      simp [toggle, h, h']

theorem toggle_pack_middle {n : ℕ} (p q : Word n) (t : Bool) :
    toggle (middleIndex n) (pack p t q) = pack p (!t) q := by
  apply context_ext
  · intro i
    simp [toggle, Ne.symm (middle_ne_left i)]
  · simp
  · intro i
    simp [toggle, Ne.symm (middle_ne_right i)]

/-- A relation on a cube that can perform every bit flip connects the cube. -/
theorem cube_paths {n : ℕ} {R : Word n → Word n → Prop}
    (hflip : ∀ p j, ReflTransGen R p (toggle j p)) (p q : Word n) :
    ReflTransGen R p q := by
  let changeOn (s : Finset (Fin n)) : Word n := fun i => if i ∈ s then q i else p i
  have path (s : Finset (Fin n)) : ReflTransGen R p (changeOn s) := by
    induction s using Finset.induction_on with
    | empty => simpa [changeOn] using (ReflTransGen.refl : ReflTransGen R p p)
    | @insert j s hj ih =>
      have change_at : changeOn (insert j s) j = q j := by simp [changeOn]
      have old_at : changeOn s j = p j := by simp [changeOn, hj]
      by_cases he : q j = p j
      · have hh : changeOn (insert j s) = changeOn s := by
          funext i
          by_cases h : i = j
          · subst i
            rw [change_at, old_at, he]
          · simp [changeOn, h]
        rwa [hh]
      · have hh : changeOn (insert j s) = toggle j (changeOn s) := by
          funext i
          by_cases h : i = j
          · subst i
            rw [change_at, toggle_at, old_at]
            cases hp : p j <;> cases hq : q j <;> simp_all
          · simp [changeOn, toggle, h]
        rw [hh]
        exact ih.trans (hflip _ j)
  simpa [changeOn] using path Finset.univ

/-- Admissible matching contexts together with a connected, coordinate-labelled
Hamming subgraph and a distinguished leaf. The subgraph need not be a tree. -/
structure Seed (n : ℕ) (ι : Type*) where
  label : ι → Word n
  inj : Function.Injective label
  matching : Matching label
  edge : Fin n → ι → ι → Prop
  edge_flip : ∀ {j a b}, edge j a b → label b = toggle j (label a)
  edge_symm : ∀ {j a b}, edge j a b → edge j b a
  connected : ∀ a b, ReflTransGen (fun a b => ∃ j, edge j a b) a b
  spans : ∀ j, ∃ a b, edge j a b
  leaf : ι
  neighbor : ι
  leafCoord : Fin n
  leafEdge : edge leafCoord leaf neighbor
  leaf_unique : ∀ {j b}, edge j leaf b → j = leafCoord ∧ b = neighbor

namespace Seed

variable {n : ℕ} {ι : Type*} (S : Seed n ι)

theorem edge_ne {j : Fin n} {a b : ι} (h : S.edge j a b) : a ≠ b := by
  intro he
  subst b
  exact toggle_ne j (S.label a) (S.edge_flip h).symm

def removed : ι × Word n := (S.leaf, zeroWord n)

def bridgeEnd : ι × Word n := (S.leaf, complement (zeroWord n))

theorem bridgeEnd_ne : S.bridgeEnd ≠ S.removed := by
  intro h
  have hh := congrFun (congrArg Prod.snd h) S.leafCoord
  cases hh

/-- An edge in the middle-zero layer either preserves the first block or
toggles it at the same coordinate as the lower edge. -/
def layer (a b : ι × Word n) : Prop :=
  ∃ j, S.edge j a.1 b.1 ∧ (b.2 = a.2 ∨ b.2 = toggle j a.2)

theorem layer_symm {a b : ι × Word n} (h : S.layer a b) : S.layer b a := by
  obtain ⟨j, hj, h⟩ := h
  refine ⟨j, S.edge_symm hj, ?_⟩
  rcases h with he | he
  · exact Or.inl he.symm
  · right
    rw [he, toggle_twice]

theorem fixed_first_path (a b : ι) (p : Word n) :
    ReflTransGen S.layer (a, p) (b, p) :=
  (S.connected a b).lift (fun x => (x, p)) (fun _ _ ⟨j, h⟩ => ⟨j, h, Or.inl rfl⟩)

theorem layer_connected (a b : ι × Word n) : ReflTransGen S.layer a b := by
  rcases a with ⟨a, p⟩
  rcases b with ⟨b, q⟩
  refine (S.fixed_first_path a b p).trans ?_
  let R : Word n → Word n → Prop := fun p q => ReflTransGen S.layer (b, p) (b, q)
  have hc : ReflTransGen R p q := cube_paths (R := R) (fun u j => .single (by
    obtain ⟨c, d, hj⟩ := S.spans j
    have h₁ : S.layer (c, u) (d, u) := ⟨j, hj, Or.inl rfl⟩
    have h₂ : S.layer (d, u) (c, toggle j u) := ⟨j, S.edge_symm hj, Or.inr rfl⟩
    exact (((S.fixed_first_path b c u).tail h₁).tail h₂).trans
      (S.fixed_first_path c b (toggle j u)))) p q
  exact hc.lift' (fun u => (b, u)) (fun _ _ h => h)

def punctured (a b : ι × Word n) : Prop :=
  a ≠ S.removed ∧ b ≠ S.removed ∧ S.layer a b

theorem punctured_symm {a b : ι × Word n} (h : S.punctured a b) : S.punctured b a :=
  ⟨h.2.1, h.1, S.layer_symm h.2.2⟩

private theorem from_leaf {b : ι × Word n} (h : S.layer S.removed b) :
    b = (S.neighbor, zeroWord n) ∨ b = (S.neighbor, toggle S.leafCoord (zeroWord n)) := by
  obtain ⟨j, hj, hp⟩ := h
  obtain ⟨rfl, hb⟩ := S.leaf_unique hj
  exact hp.imp (Prod.ext hb) (Prod.ext hb)

/-- Remove the designated vertex, bypassing it along the other two sides
of the square over the lower leaf edge. -/
theorem punctured_connected (a b : ι × Word n)
    (ha : a ≠ S.removed) (hb : b ≠ S.removed) : ReflTransGen S.punctured a b := by
  classical
  let z := zeroWord n
  let u := toggle S.leafCoord z
  let x := (S.neighbor, z)
  let y := (S.leaf, u)
  let w := (S.neighbor, u)
  have hd := (S.edge_ne S.leafEdge).symm
  have hx : x ≠ S.removed := fun h => hd (congrArg Prod.fst h)
  have hw : w ≠ S.removed := fun h => hd (congrArg Prod.fst h)
  have hy : y ≠ S.removed := fun h => toggle_ne S.leafCoord z (congrArg Prod.snd h)
  have hxy : S.punctured x y :=
    ⟨hx, hy, S.leafCoord, S.edge_symm S.leafEdge, Or.inr rfl⟩
  have hyw : S.punctured y w := ⟨hy, hw, S.leafCoord, S.leafEdge, Or.inl rfl⟩
  let f : ι × Word n → ι × Word n := fun e => if e = S.removed then x else e
  have forward (c : ι × Word n) (hc : S.layer S.removed c) :
      ReflTransGen S.punctured (f S.removed) (f c) := by
    rcases S.from_leaf hc with h | h
    · rw [h]
      change ReflTransGen S.punctured (f S.removed) (f x)
      simpa only [f, ite_eq_left rfl, ite_eq_right hx] using
        (ReflTransGen.refl : ReflTransGen S.punctured x x)
    · rw [h]
      change ReflTransGen S.punctured (f S.removed) (f w)
      simpa only [f, ite_eq_left rfl, ite_eq_right hw] using (ReflTransGen.single hxy).tail hyw
  have reverse {c d : ι × Word n} (h : ReflTransGen S.punctured c d) :
      ReflTransGen S.punctured d c := by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.head (S.punctured_symm h)
  have sim (c d : ι × Word n) (h : S.layer c d) :
      ReflTransGen S.punctured (f c) (f d) := by
    by_cases hc : c = S.removed
    · subst c
      exact forward d h
    · by_cases hd' : d = S.removed
      · subst d
        exact reverse (forward c (S.layer_symm h))
      · simpa only [f, ite_eq_right hc, ite_eq_right hd'] using
          ReflTransGen.single (show S.punctured c d from ⟨hc, hd', h⟩)
  have hpath : ReflTransGen S.punctured (f a) (f b) :=
    (S.layer_connected a b).lift' f sim
  simpa only [f, ite_eq_right ha, ite_eq_right hb] using hpath

/-- The selected Hamming subgraph after the sign change. -/
def upperEdge (i : Fin (LiftDim n)) (a b : ι × Word n) : Prop :=
  (a ≠ S.removed ∧ b ≠ S.removed ∧
    ∃ j, S.edge j a.1 b.1 ∧
      ((i = leftIndex j ∧ b.2 = toggle j a.2) ∨ (i = rightIndex j ∧ b.2 = a.2))) ∨
    (i = middleIndex n ∧
      ((a = S.removed ∧ b = S.bridgeEnd) ∨ (b = S.removed ∧ a = S.bridgeEnd)))

theorem upper_symm {i : Fin (LiftDim n)} {a b : ι × Word n}
    (h : S.upperEdge i a b) : S.upperEdge i b a := by
  rcases h with ⟨ha, hb, j, hj, ⟨hi, hp⟩ | ⟨hi, hp⟩⟩ | ⟨hi, h | h⟩
  · exact Or.inl ⟨hb, ha, j, S.edge_symm hj, Or.inl ⟨hi, by rw [hp, toggle_twice]⟩⟩
  · exact Or.inl ⟨hb, ha, j, S.edge_symm hj, Or.inr ⟨hi, hp.symm⟩⟩
  · exact Or.inr ⟨hi, Or.inr h⟩
  · exact Or.inr ⟨hi, Or.inl h⟩

theorem upper_flip {i : Fin (LiftDim n)} {a b : ι × Word n}
    (h : S.upperEdge i a b) :
    liftLabel S.label S.leaf b = toggle i (liftLabel S.label S.leaf a) := by
  rcases h with ⟨ha, hb, j, hj, ⟨hi, hp⟩ | ⟨hi, hp⟩⟩ | ⟨hi, h | h⟩
  · subst i
    change a ≠ (S.leaf, zeroWord n) at ha
    change b ≠ (S.leaf, zeroWord n) at hb
    simp only [liftLabel, ite_eq_right ha, ite_eq_right hb, hp, S.edge_flip hj,
      toggle_pack_left, toggle_xor_both]
  · subst i
    change a ≠ (S.leaf, zeroWord n) at ha
    change b ≠ (S.leaf, zeroWord n) at hb
    simp only [liftLabel, ite_eq_right ha, ite_eq_right hb, hp, S.edge_flip hj,
      toggle_pack_right, toggle_xor_right]
  · obtain ⟨ha, hb⟩ := h
    subst i
    rw [ha, hb]
    have hn : (S.leaf, complement (zeroWord n)) ≠ (S.leaf, zeroWord n) := S.bridgeEnd_ne
    unfold removed bridgeEnd liftLabel
    dsimp only
    rw [ite_eq_right hn, ite_eq_left rfl, complement_pack, toggle_pack_middle]
    congr 1
    funext j
    change (true ^^ S.label S.leaf j) = !(false ^^ S.label S.leaf j)
    cases S.label S.leaf j <;> rfl
  · obtain ⟨hb, ha⟩ := h
    subst i
    rw [ha, hb]
    have hn : (S.leaf, complement (zeroWord n)) ≠ (S.leaf, zeroWord n) := S.bridgeEnd_ne
    unfold removed bridgeEnd liftLabel
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right hn, complement_pack, toggle_pack_middle]
    congr 1
    funext j
    change (!(false ^^ S.label S.leaf j)) = (true ^^ S.label S.leaf j)
    cases S.label S.leaf j <;> rfl

theorem upper_bridge : S.upperEdge (middleIndex n) S.removed S.bridgeEnd :=
  Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem upper_connected (a b : ι × Word n) :
    ReflTransGen (fun a b => ∃ j, S.upperEdge j a b) a b := by
  classical
  let R := fun a b => ∃ j, S.upperEdge j a b
  have rest (c d : ι × Word n) (hc : c ≠ S.removed) (hd : d ≠ S.removed) :
      ReflTransGen R c d :=
    ReflTransGen.mono (r := S.punctured) (p := R) (by
      rintro x y ⟨hx, hy, j, hj, h | h⟩
      · exact ⟨rightIndex j, Or.inl ⟨hx, hy, j, hj, Or.inr ⟨rfl, h⟩⟩⟩
      · exact ⟨leftIndex j, Or.inl ⟨hx, hy, j, hj, Or.inl ⟨rfl, h⟩⟩⟩) c d (S.punctured_connected c d hc hd)
  have bridge : R S.removed S.bridgeEnd := ⟨_, S.upper_bridge⟩
  have back : R S.bridgeEnd S.removed := ⟨_, S.upper_symm S.upper_bridge⟩
  by_cases ha : a = S.removed <;> by_cases hb : b = S.removed
  · rw [ha, hb]
  · rw [ha]
    exact (rest _ _ S.bridgeEnd_ne hb).head bridge
  · rw [hb]
    exact (rest _ _ ha S.bridgeEnd_ne).tail back
  · exact rest _ _ ha hb

private theorem choose_layer {a b : ι} (hab : a ≠ b) (f : Word n → Word n)
    (hf : Function.Injective f) :
    ∃ p, (a, p) ≠ S.removed ∧ (b, f p) ≠ S.removed := by
  classical
  let z := zeroWord n
  let o := complement z
  have hzo : z ≠ o := by
    intro h
    have hh := congrFun h S.leafCoord
    cases hh
  by_cases ha : (a, z) = S.removed
  · refine ⟨o, ?_, ?_⟩
    · intro h
      exact hzo (congrArg Prod.snd (ha.trans h.symm))
    · intro h
      exact hab (congrArg Prod.fst (ha.trans h.symm))
  · by_cases hb : (b, f z) = S.removed
    · refine ⟨o, ?_, ?_⟩
      · intro h
        exact hab (congrArg Prod.fst (h.trans hb.symm))
      · intro h
        exact hzo (hf (congrArg Prod.snd (hb.trans h.symm)))
    · exact ⟨z, ha, hb⟩

theorem upper_spans (i : Fin (LiftDim n)) : ∃ a b, S.upperEdge i a b := by
  refine Fin.addCases ?_ ?_ i
  · intro k
    refine Fin.lastCases ?_ ?_ k
    · exact ⟨_, _, S.upper_bridge⟩
    · intro j
      obtain ⟨a, b, hj⟩ := S.spans j
      obtain ⟨p, ha, hb⟩ := S.choose_layer (S.edge_ne hj) (toggle j)
        (show Function.Involutive (toggle j) from toggle_twice j).injective
      exact ⟨(a, p), (b, toggle j p), Or.inl ⟨ha, hb, j, hj, Or.inl ⟨rfl, rfl⟩⟩⟩
  · intro j
    obtain ⟨a, b, hj⟩ := S.spans j
    obtain ⟨p, ha, hb⟩ := S.choose_layer (S.edge_ne hj) id Function.injective_id
    exact ⟨(a, p), (b, p), Or.inl ⟨ha, hb, j, hj, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- Doubling preserves the matching, connectivity, a leaf, and every edge label. -/
noncomputable def double : Seed (LiftDim n) (ι × Word n) where
  label := liftLabel S.label S.leaf
  inj := liftLabel_injective S.inj S.leaf
  matching := matching_lift S.inj S.matching S.leaf
  edge := S.upperEdge
  edge_flip := S.upper_flip
  edge_symm := S.upper_symm
  connected := S.upper_connected
  spans := S.upper_spans
  leaf := S.removed
  neighbor := S.bridgeEnd
  leafCoord := middleIndex n
  leafEdge := S.upper_bridge
  leaf_unique := by
    intro j b h
    rcases h with ⟨h, _⟩ | ⟨hj, ⟨_, hb⟩ | ⟨_, h⟩⟩
    · exact (h rfl).elim
    · exact ⟨hj, hb⟩
    · exact (S.bridgeEnd_ne h.symm).elim

end Seed
end BinaryUpcycle
