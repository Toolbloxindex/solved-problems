module

public import Bunkbed54v.Basic

@[expose] public section

/-! Local connectivity lemmas. They concern arbitrary symmetric relations, even
when paths between frontier vertices pass through forgotten vertices. -/
namespace Bunkbed
open Relation

abbrev Reln (α : Type) := α → α → Prop
def Sym {α : Type} (r : Reln α) : Prop := ∀ ⦃x y⦄, r x y → r y x
def Link {α : Type} (r : Reln α) (a b : α) : Reln α :=
  fun x y => r x y ∨ Inc (a,b) x y
def Join {α : Type} (p : Reln α) (a b x y : α) : Prop :=
  p x y ∨ (p x a ∧ p b y) ∨ (p x b ∧ p a y)
def Cut {α : Type} (p : Reln α) (a x y : α) : Prop :=
  (x = a ∧ y = a) ∨ (x ≠ a ∧ y ≠ a ∧ p x y)

variable {α : Type} {r : Reln α} {x y a b : α}

theorem rev (s : Sym r) (h : ReflTransGen r x y) : ReflTransGen r y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head (s e) ih

theorem reroute (s : Sym r) {x' y' : α} (p : ReflTransGen r x x') (q : ReflTransGen r y y') :
    ReflTransGen r x y ↔ ReflTransGen r x' y' :=
  ⟨fun h => (rev s p).trans (h.trans q), fun h => p.trans (h.trans (rev s q))⟩

theorem keep (h : ReflTransGen r x y) : ReflTransGen (Link r a b) x y :=
  ReflTransGen.mono (fun _ _ h => .inl h) _ _ h

theorem link_sym (s : Sym r) : Sym (Link r a b) :=
  fun _ _ h => h.elim (fun h => .inl (s h)) (fun h => .inr h.flip)

theorem link_iff (s : Sym r) :
    ReflTransGen (Link r a b) x y ↔ Join (ReflTransGen r) a b x y := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl .refl
    | @tail z w _ e ih =>
      rcases e with e | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · rcases ih with h | ⟨p,q⟩ | ⟨p,q⟩
        · exact .inl (h.tail e)
        · exact .inr (.inl ⟨p,q.tail e⟩)
        · exact .inr (.inr ⟨p,q.tail e⟩)
      · rcases ih with h | ⟨p,q⟩ | ⟨p,_⟩
        · exact .inr (.inl ⟨h,.refl⟩)
        · exact .inl (p.trans (rev s q))
        · exact .inl p
      · rcases ih with h | ⟨p,_⟩ | ⟨p,q⟩
        · exact .inr (.inr ⟨h,.refl⟩)
        · exact .inl p
        · exact .inl (p.trans (rev s q))
  · rintro (h | ⟨p,q⟩ | ⟨p,q⟩)
    · exact keep h
    · exact ((keep p).tail (.inr (.inl ⟨rfl,rfl⟩))).trans (keep q)
    · exact ((keep p).tail (.inr (.inr ⟨rfl,rfl⟩))).trans (keep q)

def Isolated (r : Reln α) (b : α) := ∀ x, ¬r b x

theorem iso_eq (s : Sym r) (iso : Isolated r b) (h : ReflTransGen r x b) : x = b := by
  cases h with
  | refl => rfl
  | tail _ e => exact (iso _ (s e)).elim

theorem leaf_keep (s : Sym r) (iso : Isolated r b) (hx : x ≠ b) (hy : y ≠ b) :
    ReflTransGen (Link r a b) x y ↔ ReflTransGen r x y := by
  rw [link_iff s]
  refine ⟨?_, .inl⟩
  rintro (h | ⟨_,q⟩ | ⟨p,_⟩)
  · exact h
  · exact (hy (iso_eq s iso (rev s q))).elim
  · exact (hx (iso_eq s iso p)).elim

variable {ι : Type} [DecidableEq ι] (f : ι → α) (i : ι)
def move (b : α) (j : ι) := if j = i then b else f j

theorem leaf_open (s : Sym r) (iso : Isolated r b) (fresh : ∀ j, f j ≠ b) (j k : ι) :
    ReflTransGen (Link r (f i) b) (move f i b j) (move f i b k) ↔
      ReflTransGen r (f j) (f k) := by
  have aux (l : ι) : ReflTransGen (Link r (f i) b) (move f i b l) (f l) := by
    unfold move
    split
    · subst l
      exact .single (.inr (.inr ⟨rfl,rfl⟩))
    · exact .refl
  exact (reroute (link_sym s) (aux j) (aux k)).trans (leaf_keep s iso (fresh j) (fresh k))

theorem leaf_closed (s : Sym r) (iso : Isolated r b) (fresh : ∀ j, f j ≠ b) (j k : ι) :
    ReflTransGen r (move f i b j) (move f i b k) ↔
      Cut (fun j k => ReflTransGen r (f j) (f k)) i j k := by
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [Cut, move, hj, hk]
  · exact .refl
  · exact fun h => fresh _ (iso_eq s iso (rev s h))
  · exact fun h => fresh _ (iso_eq s iso h)

end Bunkbed
