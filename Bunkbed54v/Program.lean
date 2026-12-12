module

public import Bunkbed54v.Reach

@[expose] public section

/-! A program is stored in reverse time order. Each instruction consumes one coin.
A missing hub means that the next path vertex is introduced. -/
namespace Bunkbed

abbrev Op := Option Hub
abbrev Code := List Op

def height : Code → ℕ
  | [] => 0
  | none :: t => height t + 1
  | some _ :: t => height t

def target (n i : ℕ) : Op → V n
  | none => pt n (i+1)
  | some h => .inr h

def wires (n : ℕ) : Code → List (Edge n)
  | [] => []
  | o :: t => (pt n (height t), target n (height t) o) :: wires n t

variable {n : ℕ}

theorem pt_rank (i : ℕ) (h : i ≤ n) : rankV (pt n i) = i :=
  Nat.mod_eq_of_lt (by omega : i < n+1)

theorem wires_bound (t : Code) (ht : height t ≤ n) (e : Edge n) (he : e ∈ wires n t) :
    (rankV e.1 ≤ height t) ∧ (rankV e.2 ≤ height t ∨ Post e.2) := by
  induction t with
  | nil => simp [wires] at he
  | cons o t ih =>
    rw [wires, List.mem_cons] at he
    have le : height t ≤ height (o :: t) := by cases o <;> simp [height]
    rcases he with rfl | he
    · refine ⟨(pt_rank _ (le.trans ht)).le.trans le, ?_⟩
      cases o with
      | none => exact .inl (pt_rank _ ht).le
      | some h => exact .inr ⟨h,rfl⟩
    · obtain ⟨a,b⟩ := ih (le.trans ht) he
      exact ⟨a.trans le,b.imp_left (fun h => h.trans le)⟩

theorem ordered_wires (t : Code) (ht : height t ≤ n) :
    ∀ e ∈ wires n t, rankV e.1 < rankV e.2 := by
  induction t with
  | nil => simp [wires]
  | cons o t ih =>
    have le : height t ≤ height (o :: t) := by cases o <;> simp [height]
    intro e he
    rw [wires, List.mem_cons] at he
    rcases he with rfl | he
    · dsimp only
      rw [pt_rank _ (le.trans ht)]
      cases o with
      | none => simp only [target, pt_rank _ (show height t + 1 ≤ n from ht), Nat.lt_succ_self]
      | some h => simp only [target,rankV]; exact Nat.lt_of_le_of_lt (le.trans ht) (by omega)
    · exact ih (le.trans ht) _ he

inductive Slot where
  | hub (h : Hub)
  | src
  | tip (b : Bool)
  deriving DecidableEq

open Slot

def key : Slot → ℕ
  | hub h => h.val
  | src => 3
  | tip true => 3
  | tip false => 4

def change (p : Reln Slot) (b : Bool) : Op → Reln Slot
  | none => Cut p (tip b)
  | some h => Join p (tip b) (hub h)

abbrev State := Fin 203

/-- Only the interface laws below are used in proving the transfer theorem. -/
structure Machine where
  rel : State → Reln Slot
  start : State
  next : Bool → Op → State → State
  initial : ∀ i j, rel start i j ↔ key i = key j
  correct : ∀ b o s i j, rel (next b o s) i j ↔ change (rel s) b o i j

def branch (M : Machine) (b : Bool) (o : Op) (s : State) (bit : Bool) : State :=
  if bit = o.isSome then M.next b o s else s

def rest {α : Type} {a : α} {l : List α} (f : Coins (a :: l)) : Coins l :=
  fun i => f i.succ

def run (M : Machine) (b : Bool) (n : ℕ) (s : State) :
    (t : Code) → Coins (wires n t) → State
  | [], _ => s
  | o :: t, f => branch M b o (run M b n s t (rest f)) (f ⟨0,Nat.zero_lt_succ _⟩)

def view (n : ℕ) (z : Bool → ℕ) : Slot → Bed n
  | hub h => (.inr h, true)
  | src => (pt n 0, true)
  | tip b => (pt n (z b), b)

def pos (n : ℕ) (b : Bool) (other i : ℕ) :=
  view n (fun c => if c = b then i else other)

def Fits (M : Machine) (s : State) (r : Reln (Bed n)) (v : Slot → Bed n) :=
  ∀ i j, Relation.ReflTransGen r (v i) (v j) ↔ M.rel s i j

end Bunkbed
