import Heilbronn.GridColor

namespace Heilbronn

private def rectangleOf (raw : List ℤ) : Rectangle :=
  ⟨⟨raw[0]?.getD 0, raw[1]?.getD 0⟩, ⟨raw[2]?.getD 0, raw[3]?.getD 0⟩⟩

private def cutOf (raw : List ℤ) : SlabCut :=
  ⟨Fin.ofNat 11 (raw[0]?.getD 0).toNat, raw[1]?.getD 0 != 0, raw[2]?.getD 0 != 0,
    raw[3]?.getD 0, Fin.ofNat 11 (raw[4]?.getD 0).toNat, Fin.ofNat 11 (raw[5]?.getD 0).toNat,
    Fin.ofNat 11 (raw[6]?.getD 0).toNat⟩

private def terminalOf (raw : List ℤ) : Option LocalWitness :=
  match raw with
  | [1, i, axis] => some (.empty (Fin.ofNat 11 i.toNat) (axis != 0))
  | [2, i, j, k] => some (.triangle (Fin.ofNat 11 i.toNat) (Fin.ofNat 11 j.toNat) (Fin.ofNat 11 k.toNat))
  | _ => none

/-- The arithmetic checker verifies the decoded witness. The packed form
avoids elaborating thousands of separate proof-bearing `Fin` terms. -/
def decodeCellRows (x : Fin 32) (raw : List (Nat × List ℤ × List (List ℤ) × List (List ℤ))) :
    List CellRow := (List.finRange 32).zip raw |>.map fun (y, label, terminal, cuts, projection) =>
  let box : Option PlacementBox := if projection.length = 11 then
    let bounds := projection.toArray.map rectangleOf
    some (fun i => bounds[i.val]?.getD (rectangleOf []))
  else none
  ((x, y), label, ⟨cuts.map cutOf, terminalOf terminal, box⟩)

private def projectionKey (r : ColoredCell) : Cell × ℕ × List Rectangle :=
  (r.cell, r.label, (List.finRange 11).map r.bounds)

def sameColors (l r : List ColoredCell) : Bool :=
  decide (l.map projectionKey = r.map projectionKey)

theorem sameColors_sound {l r : List ColoredCell} (h : sameColors l r = true) : l = r := by
  refine (List.map_inj_right (f := projectionKey) ?_).mp (of_decide_eq_true h)
  intro x y he
  cases x with
  | mk xc xl xb =>
    cases y with
    | mk yc yl yb =>
      simp only [projectionKey, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl, hb⟩
      have hb' : xb = yb := by
        funext i
        exact List.map_inj_left.mp hb i (List.mem_finRange i)
      cases hb'
      rfl

end Heilbronn
