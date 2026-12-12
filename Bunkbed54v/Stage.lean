module

public import Bunkbed54v.Program

@[expose] public section

namespace Bunkbed
open Relation Slot

variable {n : ℕ} {r : Reln (Bed n)} {b : Bool}

theorem stack_sym (s : Sym r) {es : List (Edge n)} {f : Coins es} :
    Sym (Stack r (Layer b es f)) :=
  fun _ _ h => h.elim (fun h => .inl (s h)) (fun h => .inr (layer_symm h))

theorem stack_nil (f : Coins ([] : List (Edge n))) : Stack r (Layer b [] f) = r := by
  funext x y
  apply propext
  refine ⟨?_, .inl⟩
  rintro (h|⟨_,_,i,_⟩)
  · exact h
  · exact Fin.elim0 i

theorem stack_cons {es : List (Edge n)} {e : Edge n} (f : Coins (e :: es)) :
    Stack r (Layer b (e :: es) f) =
    if f 0 then Link (Stack r (Layer b es (rest f))) (e.1,b) (e.2,b)
    else Stack r (Layer b es (rest f)) := by
  funext x y
  have aux : Layer b (e :: es) f x y ↔
      (f 0 = true ∧ Inc ((e.1,b),(e.2,b)) x y) ∨ Layer b es (rest f) x y := by
    constructor
    · rintro ⟨p,q,i,k,h⟩
      cases i using Fin.cases with
      | zero =>
        refine .inl ⟨k,?_⟩
        rcases h with ⟨a,c⟩ | ⟨a,c⟩
        · exact .inl ⟨Prod.ext a p,Prod.ext c q⟩
        · exact .inr ⟨Prod.ext a p,Prod.ext c q⟩
      | succ j => exact .inr ⟨p,q,j,k,h⟩
    · rintro (⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨p,q,i,k,h⟩)
      · exact ⟨rfl,rfl,0,k,.inl ⟨rfl,rfl⟩⟩
      · exact ⟨rfl,rfl,0,k,.inr ⟨rfl,rfl⟩⟩
      · exact ⟨p,q,i.succ,k,h⟩
  apply propext
  split <;> rename_i h <;> simp [Stack, Link, aux, h, or_assoc, or_comm]

/-- Before a layer is processed the background contains all posts and no
edges incident to any path vertex of this layer. -/
structure Background (r : Reln (Bed n)) (b : Bool) : Prop where
  sym : Sym r
  posts : ∀ ⦃x y⦄, Vertical x y → r x y
  clear : ∀ i, Isolated r (pt n i,b)

theorem background_first (n : ℕ) : Background (Vertical (n := n)) true :=
  ⟨fun _ _ h => vertical_symm h, fun _ _ h => h, by
    rintro i y ⟨_,_,h,e⟩
    cases e⟩

theorem background_second {es : List (Edge n)} (f : Coins es) :
    Background (Stack Vertical (Layer true es f)) false :=
  ⟨stack_sym (fun _ _ h => vertical_symm h), fun _ _ h => .inl h, by
    rintro i y (⟨_,_,h,e⟩ | ⟨e,_⟩) <;> cases e⟩

theorem new_isolated (bg : Background r b) (t : Code) (ht : height t + 1 ≤ n)
    (f : Coins (wires n t)) :
    Isolated (Stack r (Layer b (wires n t) f)) (pt n (height t+1), b) := by
  rintro y (h|⟨_,_,i,_,h⟩)
  · exact bg.clear _ _ h
  have hw := wires_bound t (by omega : height t ≤ n) _ ((wires n t).get_mem i)
  have he := pt_rank _ ht
  rcases h with ⟨a,_⟩|⟨a,_⟩
  · have l := hw.1
    rw [← a] at l
    exact (Nat.not_succ_le_self _) (he ▸ l)
  · rcases hw.2 with l | ⟨h,e⟩
    · rw [← a] at l
      exact (Nat.not_succ_le_self _) (he ▸ l)
    · rw [← a] at e
      cases e

theorem pos_fresh (b : Bool) (other i : ℕ) (hi : i+1 ≤ n) :
    ∀ j, pos n b other i j ≠ (pt n (i+1), b) := by
  have neq (k : ℕ) (hk : k ≤ i) : pt n k ≠ pt n (i+1) := by
    intro h
    have e := congrArg rankV h
    rw [pt_rank _ (by omega : k ≤ n),pt_rank _ hi] at e
    omega
  rintro (h|_|c)
  · simp [pos,view,pt]
  · exact fun h => neq 0 (Nat.zero_le _) (congrArg Prod.fst h)
  · by_cases h : c = b
    · subst c
      simp [pos,view,neq i le_rfl]
    · exact fun e => h (congrArg Prod.snd e)

theorem pos_move (n : ℕ) (b : Bool) (other i : ℕ) :
    pos n b other (i+1) = move (pos n b other i) (tip b) (pt n (i+1), b) := by
  funext j
  cases j with
  | tip c => by_cases h : c = b <;> simp [pos,view,move,h]
  | _ => simp [pos,view,move]

theorem hub_reach (bg : Background r b) (h : Hub) :
    ReflTransGen r ((.inr h : V n), b) (.inr h,true) := by
  cases b
  · exact .single (bg.posts ⟨rfl,Bool.false_ne_true, h,rfl⟩)
  · exact .refl

end Bunkbed
