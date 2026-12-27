module

public import PosetNeighbors0311.PrefixCore

@[expose] public section

namespace PosetNeighbors0311

/-!
# Pure-Kernel Splitting Combinators for `checkRowCert`

Zero-Mathlib helper lemmas allowing large `OrderTree` / `PosTree` certificates to be
discharged as small independent `rfl` sub-theorems (each well within default heartbeats
and low RAM) and combined in O(1) kernel steps.
-/

theorem checkOrderTreeList_nil_true {p : List Nat} {w fMask : Nat} {ts : TransList}
    {r : Int} {fuel : Nat} {st' : StatePoly} :
    checkOrderTreeList p w fMask ts r fuel st' [] .nil = true := rfl

theorem checkOrderTreeList_cons_true {p : List Nat} {w fMask : Nat} {ts : TransList}
    {r : Int} {fuel : Nat} {st' : StatePoly} {a : Nat} {as : List Nat}
    {c : OrderTree} {cs : OrderList}
    (h1 : checkOrderTreeAux p w fMask (filterTrans w a ts) r fuel a (st'.map (svecFilter w a)) c = true)
    (h2 : checkOrderTreeList p w fMask ts r fuel st' as cs = true) :
    checkOrderTreeList p w fMask ts r fuel st' (a :: as) (.cons c cs) = true := by
  unfold checkOrderTreeList
  rw [h1, h2]

theorem checkOrderTreeAux_branch2_fixed {p : List Nat} {w fMask : Nat} {ts : TransList}
    {r : Int} {fuel mask : Nat} {st : StatePoly} {a1 a2 : Nat} {as : List Nat}
    {c1 c2 : OrderTree} {cs : OrderList}
    (hf : Nat.beq mask fMask = false)
    (hnexts : nextMasks p mask = a1 :: a2 :: as)
    (hlen : Nat.beq (OrderList.cons c1 (.cons c2 cs)).length (a1 :: a2 :: as).length = true)
    (hfree : intLtNat r mask = false)
    (hlist : checkOrderTreeList p w fMask ts r fuel st (a1 :: a2 :: as) (.cons c1 (.cons c2 cs)) = true) :
    checkOrderTreeAux p w fMask ts r fuel mask st (.branch (.cons c1 (.cons c2 cs))) = true := by
  unfold checkOrderTreeAux
  rw [hf, hnexts]; dsimp only
  rw [hlen, hfree]; dsimp only
  exact hlist

theorem checkOrderTreeAux_branch2_free {p : List Nat} {w fMask : Nat} {ts : TransList}
    {r : Int} {fuel mask : Nat} {st st' : StatePoly} {a1 a2 : Nat} {as : List Nat}
    {c1 c2 : OrderTree} {cs : OrderList}
    (hf : Nat.beq mask fMask = false)
    (hnexts : nextMasks p mask = a1 :: a2 :: as)
    (hlen : Nat.beq (OrderList.cons c1 (.cons c2 cs)).length (a1 :: a2 :: as).length = true)
    (hfree : intLtNat r mask = true)
    (hexp : expandCheckStatePoly ts fuel st = some st')
    (hlist : checkOrderTreeList p w fMask ts r fuel st' (a1 :: a2 :: as) (.cons c1 (.cons c2 cs)) = true) :
    checkOrderTreeAux p w fMask ts r fuel mask st (.branch (.cons c1 (.cons c2 cs))) = true := by
  unfold checkOrderTreeAux
  rw [hf, hnexts]; dsimp only
  rw [hlen, hfree]; dsimp only
  rw [hexp]; dsimp only
  exact hlist

theorem checkOrderTreeAux_branch1_fixed {p : List Nat} {w fMask : Nat} {ts : TransList}
    {r : Int} {fuel mask : Nat} {st : StatePoly} {a1 : Nat} {c1 : OrderList}
    (hf : Nat.beq mask fMask = false)
    (hnexts : nextMasks p mask = [a1])
    (hfree : intLtNat r mask = false)
    (hchild : checkOrderTreeAux p w fMask (filterTrans w a1 ts) r fuel a1 (st.map (svecFilter w a1)) (.branch c1) = true) :
    checkOrderTreeAux p w fMask ts r fuel mask st (.branch (.cons (.branch c1) .nil)) = true := by
  unfold checkOrderTreeAux
  rw [hf, hnexts]; dsimp only
  have hlen : Nat.beq (OrderList.cons (OrderTree.branch c1) .nil).length [a1].length = true := rfl
  rw [hlen, hfree]; dsimp only
  unfold checkOrderTreeList
  rw [hchild]; rfl

theorem checkOrderTreeAux_branch1_free {p : List Nat} {w fMask : Nat} {ts : TransList}
    {r : Int} {fuel mask : Nat} {st st' : StatePoly} {a1 : Nat} {c1 : OrderList}
    (hf : Nat.beq mask fMask = false)
    (hnexts : nextMasks p mask = [a1])
    (hfree : intLtNat r mask = true)
    (hexp : expandCheckStatePoly ts fuel st = some st')
    (hchild : checkOrderTreeAux p w fMask (filterTrans w a1 ts) r fuel a1 (st'.map (svecFilter w a1)) (.branch c1) = true) :
    checkOrderTreeAux p w fMask ts r fuel mask st (.branch (.cons (.branch c1) .nil)) = true := by
  unfold checkOrderTreeAux
  rw [hf, hnexts]; dsimp only
  have hlen : Nat.beq (OrderList.cons (OrderTree.branch c1) .nil).length [a1].length = true := rfl
  rw [hlen, hfree]; dsimp only
  rw [hexp]; dsimp only
  unfold checkOrderTreeList
  rw [hchild]; rfl

theorem checkOrderTreeAux_last_free {p : List Nat} {w fMask : Nat} {ts : TransList}
    {r : Int} {fuel mask : Nat} {st : StatePoly} {pt : PosTree} {rem wMove : Int}
    (hf : Nat.beq mask fMask = false)
    (hnexts : nextMasks p mask = [fMask])
    (hfree : intLtNat r mask = true)
    (hts : ts = .cons mask rem (.cons fMask wMove .nil) (.cons fMask 0 .nil .nil))
    (hpt : checkPosTree pt (expandLastStep mask fMask rem wMove st) = true) :
    checkOrderTreeAux p w fMask ts r fuel mask st (.branch (.cons (.done pt) .nil)) = true := by
  unfold checkOrderTreeAux
  rw [hf, hnexts]; dsimp only
  rw [Nat.beq_refl fMask]; dsimp only
  rw [hfree]; dsimp only
  rw [hts]
  change (match Nat.beq mask mask with
    | true => match Nat.beq fMask fMask with
      | true => match Nat.beq fMask fMask with
        | true => checkPosTree pt (expandLastStep mask fMask rem wMove st)
        | false => false
      | false => false
    | false => false) = true
  rw [Nat.beq_refl mask, Nat.beq_refl fMask]
  exact hpt

theorem checkPosTree_split_true {d : Nat} {lo hi : PosTree} {poly : Poly}
    (h1 : checkPosTree lo (pascalLow d poly) = true)
    (h2 : checkPosTree hi (pascalHigh d poly) = true) :
    checkPosTree (.split d lo hi) poly = true := by
  unfold checkPosTree
  rw [h1, h2]

end PosetNeighbors0311
