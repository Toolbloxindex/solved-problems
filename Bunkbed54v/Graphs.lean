module

public import Bunkbed54v.Transfer

@[expose] public section

namespace Bunkbed

def A : Hub := 0
def B : Hub := 1
def C : Hub := 2

/-- Each row lists the hubs incident to that vertex, in order from 0 to n. -/
def pathCode (runs : List (ℕ × List Hub)) : Code :=
  let rows := runs.flatMap (fun p => List.replicate p.1 (p.2.map some))
  (rows.intersperse [none]).flatten.reverse

def hCode := pathCode [
  (10,[A,C]), (6,[C]), (4,[B,C]), (6,[B]), (10,[A,B]), (5,[B]), (5,[B,C]), (5,[C])]

def pCode := pathCode [
  (9,[A,C]), (9,[C]), (1,[B,C]), (8,[B]), (9,[A,B]), (7,[B]), (5,[B,C]), (6,[C])]

theorem hHeight : height hCode = 50 := by decide +kernel
theorem pHeight : height pCode = 53 := by decide +kernel

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem hUnique : (wires 50 hCode).Nodup := by decide +kernel
theorem pUnique : (wires 53 pCode).Nodup := by decide +kernel

def H54 := boardOf hCode hHeight hUnique
def P57 := boardOf pCode pHeight pUnique

theorem hSize : Fintype.card (V 50) = 54 ∧ Nat.card (base H54).edgeSet = 130 ∧
    Fintype.card (Sample H54) = 2^260 := by
  rw [edge_count,sample_size]
  refine ⟨by simp [V,Hub],?_,?_⟩ <;> decide +kernel

theorem pSize : Fintype.card (V 53) = 57 ∧ Nat.card (base P57).edgeSet = 131 ∧
    Fintype.card (Sample P57) = 2^262 := by
  rw [edge_count,sample_size]
  refine ⟨by simp [V,Hub],?_,?_⟩ <;> decide +kernel

end Bunkbed
