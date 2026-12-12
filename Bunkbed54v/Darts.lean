module

public import Bunkbed54v.Rotation
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

namespace Bunkbed.Planar
local instance : BEq Vertex := ⟨fun a b => decide (a = b)⟩
local instance : LawfulBEq Vertex where
  rfl := by intro a; exact decide_eq_true rfl
  eq_of_beq := by intro a b h; exact of_decide_eq_true h


theorem path_reachable (i : ℕ) (hi : i ≤ 53) : G.Reachable (pt 53 0) (pt 53 i) := by
  induction i with
  | zero => exact .rfl
  | succ i ih =>
    have h : (List.range 53).all (fun k => (rotation (pt 53 k)).contains (pt 53 (k+1))) =
        true := by decide +kernel
    have e := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    exact (ih (by omega)).trans ((rotation_exact _ _).mp (List.contains_iff_mem.mp e)).reachable

theorem connected : G.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
  refine ⟨pt 53 0, ?_⟩
  rintro (i|h)
  · have eq : pt 53 i.val = .inl i := congrArg Sum.inl (Fin.ext (Nat.mod_eq_of_lt i.isLt))
    rw [← eq]
    exact path_reachable _ (by omega)
  · have hh : h = A ∨ h = B ∨ h = C := by decide +revert
    rcases hh with rfl|rfl|rfl
    · exact ((rotation_exact _ _).mp (by decide +kernel)).reachable
    · exact (path_reachable 18 (by decide)).trans
        ((rotation_exact _ _).mp (by decide +kernel)).reachable
    · exact ((rotation_exact _ _).mp (by decide +kernel)).reachable

/-- Turn to the next outgoing dart at the same vertex. -/
def turn : Equiv.Perm G.Dart where
  toFun d := ⟨(d.fst,(rotation d.fst).formPerm d.snd),
    (rotation_exact _ _).mp (List.formPerm_apply_mem_of_mem
      ((rotation_exact _ _).mpr d.adj))⟩
  invFun d := ⟨(d.fst,(rotation d.fst).formPerm.symm d.snd), by
    apply (rotation_exact _ _).mp
    rw [← List.formPerm_mem_iff_mem, Equiv.apply_symm_apply]
    exact (rotation_exact _ _).mpr d.adj⟩
  left_inv d := by
    apply SimpleGraph.Dart.ext
    dsimp
    rw [Equiv.symm_apply_apply]
  right_inv d := by
    apply SimpleGraph.Dart.ext
    dsimp
    rw [Equiv.apply_symm_apply]

def reverseDart : Equiv.Perm G.Dart :=
  ⟨SimpleGraph.Dart.symm,SimpleGraph.Dart.symm,SimpleGraph.Dart.symm_symm,
    SimpleGraph.Dart.symm_symm⟩

/-- Reverse the dart, then take the cyclic successor at its new tail. -/
def faceMap : Equiv.Perm G.Dart := reverseDart.trans turn

def nextArc (d : Arc) : Arc :=
  let r := rotation d.2
  (d.2, r.getD ((r.idxOf d.1 + 1) % r.length) d.1)

theorem faceMap_spec (d : G.Dart) : (faceMap d).toProd = nextArc d.toProd := by
  change (d.snd,(rotation d.snd).formPerm d.fst) = (d.snd,_)
  have he := (rotation_exact _ _).mpr d.adj.symm
  have hi := List.idxOf_lt_length_of_mem he
  have hm := Nat.mod_lt ((rotation d.snd).idxOf d.fst + 1) (Nat.zero_lt_of_lt hi)
  have hs := successor _ _ hi
  rw [List.getElem_idxOf hi] at hs
  rw [hs,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hm]
  rfl

end Bunkbed.Planar
