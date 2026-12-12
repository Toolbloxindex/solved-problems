module

public import Bunkbed54v.Table

@[expose] public section

namespace Bunkbed.Table

theorem checks (b : Bool) (o : Op) : check b o = true := by
  cases o with
  | none => cases b; exact check7; exact check3
  | some h =>
    rcases three h with rfl|rfl|rfl <;> cases b
    · exact check4
    · exact check0
    · exact check5
    · exact check1
    · exact check6
    · exact check2

theorem transition (b : Bool) (o : Op) (s : State) (i j : Slot) :
    same (nextState b o s) i j ↔ change (same s) b o i j := by
  have p := slots_true (slots_true (every_true (checks b o) s.val s.isLt) i) j
  have e : Fin.ofNat 203 s.val = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
  rw [e, beq_iff_eq] at p
  unfold same
  rw [← beq_iff_eq]
  change eqb (nextState b o s) i j = true ↔ _
  rw [p]
  cases o <;> simp [modified,eqb,and_assoc,change,Cut,Join,or_assoc]

def machine : Machine := ⟨same,seed,nextState,seed_ok,transition⟩

end Bunkbed.Table
