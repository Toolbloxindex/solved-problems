module

public import Bunkbed54v.Stage

@[expose] public section

namespace Bunkbed
open Relation Slot

variable {n : ℕ} {r : Reln (Bed n)} {b : Bool} {M : Machine} {s : State} {other : ℕ}

theorem spoke_step (sym : Sym r) {i : ℕ} (h : Hub)
    (hubEdge : ReflTransGen r (.inr h,b) (.inr h,true))
    (fit : Fits M s r (pos n b other i)) :
    Fits M (M.next b (some h) s) (Link r (pt n i,b) (.inr h,b)) (pos n b other i) := by
  intro j k
  rw [link_iff sym, M.correct]
  have eq : (pt n i,b) = pos n b other i (tip b) := by simp [pos,view]
  have right (x : Bed n) : ReflTransGen r x (.inr h,b) ↔
      ReflTransGen r x (pos n b other i (hub h)) := reroute sym .refl hubEdge
  have left (x : Bed n) : ReflTransGen r (.inr h,b) x ↔
      ReflTransGen r (pos n b other i (hub h)) x := reroute sym hubEdge .refl
  unfold Fits at fit
  simp only [change, Join, eq, right, left, fit]

theorem run_fits (bg : Background r b) (init : Fits M s r (pos n b other 0))
    (t : Code) (ht : height t ≤ n) (f : Coins (wires n t)) :
    Fits M (run M b n s t f) (Stack r (Layer b (wires n t) f)) (pos n b other (height t)) := by
  induction t with
  | nil =>
    change Fits M s (Stack r (Layer b [] f)) _
    erw [stack_nil]
    exact init
  | cons o t ih =>
    rw [run]
    change Coins ((pt n (height t), target n (height t) o) :: wires n t) at f
    have le : height t ≤ height (o :: t) := by cases o <;> simp [height]
    have prev := ih (le.trans ht) (rest f)
    have sym : Sym (Stack r (Layer b (wires n t) (rest f))) := stack_sym bg.sym
    change Fits M (branch M b o (run M b n s t (rest f)) (f 0)) (Stack r (Layer b (_ :: wires n t) f)) _
    rw [stack_cons]
    cases o with
    | some h =>
      split
      · rename_i e
        have post : ReflTransGen (Stack r (Layer b (wires n t) (rest f)))
            (.inr h,b) (.inr h,true) :=
          ReflTransGen.mono (fun _ _ h => .inl h) _ _ (hub_reach bg h)
        simp only [branch, Option.isSome_some, ite_eq_left e]
        exact spoke_step sym h post prev
      · rename_i e
        simp only [branch, Option.isSome_some, ite_eq_right e]
        exact prev
    | none =>
      have iso := new_isolated bg t ht (rest f)
      have fresh := pos_fresh b other (height t) ht
      rw [height, pos_move]
      split
      · rename_i e
        have eq : (pt n (height t),b) = pos n b other (height t) (tip b) := by simp [pos,view]
        intro j k
        simp only [branch, Option.isSome_none, e, Bool.true_eq_false, ↓reduceIte]
        rw [eq]
        exact (leaf_open _ _ sym iso fresh j k).trans (prev j k)
      · rename_i e
        have ef := Bool.eq_false_iff.mpr e
        intro j k
        simp only [branch, Option.isSome_none, ef, ↓reduceIte, M.correct, change]
        rw [leaf_closed _ _ sym iso fresh]
        unfold Fits at prev
        simp only [Cut, prev]

def collapse (x : Bed n) : Bed n :=
  match x.1 with
  | .inr h => (.inr h,true)
  | .inl _ => x

theorem vertical_eq {x y : Bed n} (h : ReflTransGen Vertical x y) : collapse x = collapse y := by
  induction h with
  | refl => rfl
  | tail _ e ih =>
    obtain ⟨eq,_,k,p⟩ := e
    rw [ih]
    simp only [collapse, ← eq, p]

theorem fits_start (M : Machine) (n : ℕ) :
    Fits M M.start Vertical (pos n true 0 0) := by
  let f := pos n true 0 0
  have fixed (i : Slot) : collapse (f i) = f i := by cases i <;> rfl
  have eq (i j : Slot) : f i = f j ↔ key i = key j := by
    rcases i with h|_|(_|_) <;> rcases j with k|_|(_|_) <;>
      simp [f,pos,view,key,pt,Fin.ext_iff] <;> omega
  intro i j
  rw [M.initial, ← eq]
  constructor
  · intro h
    exact (fixed i).symm.trans ((vertical_eq h).trans (fixed j))
  · intro h
    change ReflTransGen Vertical (f i) (f j)
    rw [h]

theorem both_fits (M : Machine) (t : Code) (ht : height t = n)
    (u d : Coins (wires n t)) :
    Fits M (run M false n (run M true n M.start t u) t d)
      (Stack (Stack Vertical (Layer true (wires n t) u)) (Layer false (wires n t) d))
      (view n (fun _ => n)) := by
  have first := run_fits (background_first n) (fits_start M n) t ht.le u
  have bridge : pos n true 0 (height t) = pos n false (height t) 0 := by
    unfold pos
    congr 1
    funext c
    cases c <;> rfl
  rw [bridge] at first
  have second := run_fits (background_second u) first t ht.le d
  simpa only [pos,ht,ite_self] using second

end Bunkbed
