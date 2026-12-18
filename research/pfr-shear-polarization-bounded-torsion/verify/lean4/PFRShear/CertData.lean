module
/-!
# Exact Finite Certificate Data and Kernel Checkers

Pure Lean 4 core definitions and exact rational/integer certificate data for:
1. `CERT2` (`p = 2, n = 6, b = 131/20`, 216 rows),
2. `CERT3` (`p = 3, n = 6, b = 133/10`, 856 rows),
3. `FOUR` (`p = 2, n = 4, 1 < b <= 15/2`, 78 values, 67 subspaces, 240 flags),
4. `binary_data` (6-copy cyclic diagonal certificate, `b = 11/2`, 4 certs, 179 rows),
5. `four_diagonal` (4-copy cyclic diagonal obstruction at `b = 7`, 23 values).

All checkers are structurally recursive over balanced trees and verified in the
Lean 4 kernel by `rfl` (purely kernel-checked, completely self-contained).
-/

@[expose] public section

namespace PFRShear.CertData

/-! ## Balanced Row Tree and Depth-Indexed Binary Trie -/

inductive RowTree (α : Type) where
  | leaf (xs : List α) : RowTree α
  | branch (l r : RowTree α) : RowTree α
deriving Repr

def listFoldOption {α β : Type} (step : α → β → Option β) : List α → β → Option β
  | [], acc => some acc
  | x :: xs, acc =>
    match step x acc with
    | some acc' => listFoldOption step xs acc'
    | none => none

def RowTree.reduceMerge {α β : Type} (step : α → β → Option β) (empty : β) (merge : β → β → β) :
    RowTree α → Option β
  | .leaf xs => listFoldOption step xs empty
  | .branch l r =>
    match RowTree.reduceMerge step empty merge l, RowTree.reduceMerge step empty merge r with
    | some a, some b => some (merge a b)
    | _, _ => none

def RowTree.toList {α : Type} : RowTree α → List α
  | .leaf xs => xs
  | .branch l r => l.toList ++ r.toList

def RowTree.all {α : Type} (p : α → Bool) : RowTree α → Bool
  | .leaf xs => xs.all p
  | .branch l r => l.all p && r.all p

theorem RowTree.all_branch {α : Type} (p : α → Bool) (l r : RowTree α) :
    (RowTree.branch l r).all p = (l.all p && r.all p) := rfl

def listNodup : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNodup xs

inductive BitTrie (α : Type) where
  | empty : BitTrie α
  | node (val : Option α) (left right : BitTrie α) : BitTrie α
deriving DecidableEq, Repr

def BitTrie.get {α : Type} : Nat → Nat → BitTrie α → Option α
  | _, _, .empty => none
  | 0, _, .node v _ _ => v
  | d + 1, k, .node _ l r =>
    if k % 2 == 0 then BitTrie.get d (k / 2) l else BitTrie.get d (k / 2) r

def BitTrie.getD : Nat → Nat → Int → BitTrie Int → Int
  | d, k, defVal, t => (BitTrie.get d k t).getD defVal

def BitTrie.addAt : Nat → Nat → Int → BitTrie Int → BitTrie Int
  | 0, _, c, .empty => .node (some c) .empty .empty
  | 0, _, c, .node v l r => .node (some (v.getD 0 + c)) l r
  | d + 1, k, c, .empty =>
    if k % 2 == 0 then .node none (BitTrie.addAt d (k / 2) c .empty) .empty
    else .node none .empty (BitTrie.addAt d (k / 2) c .empty)
  | d + 1, k, c, .node v l r =>
    if k % 2 == 0 then .node v (BitTrie.addAt d (k / 2) c l) r
    else .node v l (BitTrie.addAt d (k / 2) c r)

def BitTrie.merge : Nat → BitTrie Int → BitTrie Int → BitTrie Int
  | _, .empty, t => t
  | _, t, .empty => t
  | 0, .node v1 _ _, .node v2 _ _ => .node (some (v1.getD 0 + v2.getD 0)) .empty .empty
  | d + 1, .node _ l1 r1, .node _ l2 r2 =>
    .node none (BitTrie.merge d l1 l2) (BitTrie.merge d r1 r2)

def BitTrie.allZero : Nat → BitTrie Int → Bool
  | _, .empty => true
  | 0, .node v _ _ => v.getD 0 == 0
  | d + 1, .node _ l r => BitTrie.allZero d l && BitTrie.allZero d r

def BitTrie.allZeroExceptAux : Nat → Nat → Nat → Nat → Nat → BitTrie Int → Bool
  | _, _, _, _, _, .empty => true
  | 0, base, _, s1, s2, .node v _ _ =>
    if base == s1 || base == s2 then true else v.getD 0 == 0
  | d + 1, base, shift, s1, s2, .node _ l r =>
    BitTrie.allZeroExceptAux d base (2 * shift) s1 s2 l &&
    BitTrie.allZeroExceptAux d (base + shift) (2 * shift) s1 s2 r

def BitTrie.allZeroExcept (d s1 s2 : Nat) (t : BitTrie Int) : Bool :=
  BitTrie.allZeroExceptAux d 0 1 s1 s2 t

/-! ## Exact `F_p^n` Linear Algebra (`p in {2, 3}`, `n in {4, 6}`) -/

def powNat (p : Nat) (i : Nat) : Nat := p ^ i

def vecDigit (p x i : Nat) : Nat :=
  if p == 2 then (x >>> i) &&& 1 else (x / (p ^ i)) % p

def vecAdd (p n x y : Nat) : Nat :=
  if p == 2 then Nat.xor x y
  else if p == 3 && n == 6 then
    let d0 := (x % 3 + y % 3) % 3
    let x1 := x / 3; let y1 := y / 3
    let d1 := (x1 % 3 + y1 % 3) % 3
    let x2 := x1 / 3; let y2 := y1 / 3
    let d2 := (x2 % 3 + y2 % 3) % 3
    let x3 := x2 / 3; let y3 := y2 / 3
    let d3 := (x3 % 3 + y3 % 3) % 3
    let x4 := x3 / 3; let y4 := y3 / 3
    let d4 := (x4 % 3 + y4 % 3) % 3
    let x5 := x4 / 3; let y5 := y4 / 3
    let d5 := (x5 % 3 + y5 % 3) % 3
    d0 + 3 * (d1 + 3 * (d2 + 3 * (d3 + 3 * (d4 + 3 * d5))))
  else
    let rec go : Nat → Nat → Nat
      | 0, acc => acc
      | k + 1, acc =>
        let d := (vecDigit p x k + vecDigit p y k) % p
        go k (acc * p + d)
    go n 0

def vecScale (p n x c : Nat) : Nat :=
  if c == 1 then x else vecAdd p n x x

def vecPiv (p n x : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, _ => n
    | k + 1, i, cur =>
      if cur % p != 0 then i else go k (i + 1) (cur / p)
  go n 0 x

def vecPerm (p : Nat) (perm : List Nat) (x : Nat) : Nat :=
  let rec go : List Nat → Nat → Nat → Nat
    | [], _, acc => acc
    | dest :: rest, cur, acc =>
      if cur == 0 then acc
      else
        let d := cur % p
        let acc' := if d == 0 then acc else acc + d * (p ^ dest)
        go rest (cur / p) acc'
  go perm x 0

def isValidPairPerm (n : Nat) (perm : List Nat) : Bool :=
  let m := n / 2
  perm.length == n &&
  listNodup perm &&
  perm.all (· < n) &&
  ((perm.take m |>.all (· < m)) && (perm.drop m |>.all (· ≥ m)) ||
   (perm.take m |>.all (· ≥ m)) && (perm.drop m |>.all (· < m)))

def reduceVec (p n : Nat) (x : Nat) : List (Nat × Nat) → Nat
  | [] => x
  | (k, y) :: rest =>
    let a := vecDigit p x k
    let x' := if a == 0 then x else vecAdd p n x (vecScale p n y (p - a))
    reduceVec p n x' rest

def elimCol (p n k x : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (i, y) :: rest =>
    let a := vecDigit p y k
    let y' := if a == 0 then y else vecAdd p n y (vecScale p n x (p - a))
    (i, y') :: elimCol p n k x rest

def insertPivot (k x : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(k, x)]
  | (i, y) :: rest =>
    if k < i then (k, x) :: (i, y) :: rest
    else (i, y) :: insertPivot k x rest

def rrefPivots (p n : Nat) (rows : List Nat) : Option (List (Nat × Nat)) :=
  let bound := powNat p n
  let rec go : List Nat → List (Nat × Nat) → Option (List (Nat × Nat))
    | [], pivs => some pivs
    | r :: rest, pivs =>
      if r == 0 || r ≥ bound then none
      else
        let x := reduceVec p n r pivs
        if x == 0 then go rest pivs
        else
          let k := vecPiv p n x
          let x := vecScale p n x (vecDigit p x k)
          let pivs' := insertPivot k x (elimCol p n k x pivs)
          go rest pivs'
  go rows []

def rref (p n : Nat) (rows : List Nat) : Option (List Nat) :=
  (rrefPivots p n rows).map (·.map Prod.snd)

def spaceCheck (p n : Nat) (rows : List Nat) : Option (List Nat) :=
  match rref p n rows with
  | some s => if s.length == rows.length then some s else none
  | none => none

def vecSupportMask (p n x : Nat) : Nat :=
  if p == 2 then x
  else
    let rec go : Nat → Nat → Nat → Nat → Nat
      | 0, _, _, acc => acc
      | k + 1, bit, cur, acc =>
        let acc' := if cur % p != 0 then acc ||| bit else acc
        go k (bit * 2) (cur / p) acc'
    go n 1 x 0

def spaceSupportMask (p n : Nat) (s : List Nat) : Nat :=
  s.foldl (fun acc x => acc ||| vecSupportMask p n x) 0

def isUnitVec (p n x : Nat) : Bool :=
  (List.range n).any (fun i => x == powNat p i)

/-! ## Pair Certificate Verifier (`CERT2`, `CERT3`) -/

inductive PairRow where
  | gap (sign : Int) (qWit : Nat × Nat)
  | zero (sign : Int) (eWit : Nat × Nat)
  | unit (sign : Int) (r : List Nat) (x : Nat) (eS eSub : Nat × Nat)
  | ind (sign : Int) (s t : List Nat) (eST eS eT : Nat × Nat)
  | sh (s : List Nat) (x y : Nat) (eT eR eS eU : Nat × Nat)
  | cond (s : List Nat) (x y : Nat) (sign : Int) (eT eR eS eU qST qRU : Nat × Nat)
  | dist (s : List Nat) (x : Nat) (r : List Nat) (y z : Nat)
         (eJ eS eT eR eU qST qRU : Nat × Nat)
  | move (s t v r : List Nat) (flag : Bool)
         (eV eR eS eU eT qVU qRU qSV qSR : Nat × Nat)
deriving Repr

def pairPerms6Trie : BitTrie (List Nat) :=
  (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [0, 1, 2, 3, 4, 5]) .empty .empty) (.node (some [2, 1, 0, 4, 3, 5]) .empty .empty)) (.node none (.node (some [1, 0, 2, 5, 3, 4]) .empty .empty) .empty)) (.node none (.node none (.node (some [0, 2, 1, 4, 3, 5]) .empty .empty) .empty) (.node none (.node (some [2, 0, 1, 3, 4, 5]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [0, 1, 2, 5, 3, 4]) .empty .empty) .empty) (.node none (.node (some [1, 2, 0, 4, 3, 5]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 0, 2, 3, 4, 5]) .empty .empty) .empty) (.node none (.node (some [2, 0, 1, 5, 3, 4]) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some [0, 1, 2, 4, 3, 5]) .empty .empty) (.node (some [2, 1, 0, 5, 3, 4]) .empty .empty)) (.node none (.node (some [1, 2, 0, 3, 4, 5]) .empty .empty) .empty)) (.node none (.node none (.node (some [0, 2, 1, 5, 3, 4]) .empty .empty) .empty) (.node none (.node (some [2, 0, 1, 4, 3, 5]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [0, 2, 1, 3, 4, 5]) .empty .empty) .empty) (.node none (.node (some [1, 2, 0, 5, 3, 4]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 0, 2, 4, 3, 5]) .empty .empty) .empty) (.node none (.node (some [2, 1, 0, 3, 4, 5]) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some [0, 1, 2, 3, 5, 4]) .empty .empty) (.node (some [2, 1, 0, 4, 5, 3]) .empty .empty)) (.node none (.node (some [1, 0, 2, 5, 4, 3]) .empty .empty) .empty)) (.node none (.node none (.node (some [0, 2, 1, 4, 5, 3]) .empty .empty) .empty) (.node none (.node (some [2, 0, 1, 3, 5, 4]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [0, 1, 2, 5, 4, 3]) .empty .empty) .empty) (.node none (.node (some [1, 2, 0, 4, 5, 3]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 0, 2, 3, 5, 4]) .empty .empty) .empty) (.node none (.node (some [2, 0, 1, 5, 4, 3]) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some [0, 1, 2, 4, 5, 3]) .empty .empty) (.node (some [2, 1, 0, 5, 4, 3]) .empty .empty)) (.node none (.node (some [1, 2, 0, 3, 5, 4]) .empty .empty) .empty)) (.node none (.node none (.node (some [0, 2, 1, 5, 4, 3]) .empty .empty) .empty) (.node none (.node (some [2, 0, 1, 4, 5, 3]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [0, 2, 1, 3, 5, 4]) .empty .empty) .empty) (.node none (.node (some [1, 2, 0, 5, 4, 3]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 0, 2, 4, 5, 3]) .empty .empty) .empty) (.node none (.node (some [2, 1, 0, 3, 5, 4]) .empty .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [3, 4, 5, 0, 1, 2]) .empty .empty) (.node (some [4, 3, 5, 2, 1, 0]) .empty .empty)) (.node none (.node (some [5, 3, 4, 1, 0, 2]) .empty .empty) .empty)) (.node none (.node none (.node (some [4, 3, 5, 0, 2, 1]) .empty .empty) .empty) (.node none (.node (some [3, 4, 5, 2, 0, 1]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [5, 3, 4, 0, 1, 2]) .empty .empty) .empty) (.node none (.node (some [4, 3, 5, 1, 2, 0]) .empty .empty) .empty)) (.node none (.node none (.node (some [3, 4, 5, 1, 0, 2]) .empty .empty) .empty) (.node none (.node (some [5, 3, 4, 2, 0, 1]) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some [4, 3, 5, 0, 1, 2]) .empty .empty) (.node (some [5, 3, 4, 2, 1, 0]) .empty .empty)) (.node none (.node (some [3, 4, 5, 1, 2, 0]) .empty .empty) .empty)) (.node none (.node none (.node (some [5, 3, 4, 0, 2, 1]) .empty .empty) .empty) (.node none (.node (some [4, 3, 5, 2, 0, 1]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [3, 4, 5, 0, 2, 1]) .empty .empty) .empty) (.node none (.node (some [5, 3, 4, 1, 2, 0]) .empty .empty) .empty)) (.node none (.node none (.node (some [4, 3, 5, 1, 0, 2]) .empty .empty) .empty) (.node none (.node (some [3, 4, 5, 2, 1, 0]) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some [3, 5, 4, 0, 1, 2]) .empty .empty) (.node (some [4, 5, 3, 2, 1, 0]) .empty .empty)) (.node none (.node (some [5, 4, 3, 1, 0, 2]) .empty .empty) .empty)) (.node none (.node none (.node (some [4, 5, 3, 0, 2, 1]) .empty .empty) .empty) (.node none (.node (some [3, 5, 4, 2, 0, 1]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [5, 4, 3, 0, 1, 2]) .empty .empty) .empty) (.node none (.node (some [4, 5, 3, 1, 2, 0]) .empty .empty) .empty)) (.node none (.node none (.node (some [3, 5, 4, 1, 0, 2]) .empty .empty) .empty) (.node none (.node (some [5, 4, 3, 2, 0, 1]) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some [4, 5, 3, 0, 1, 2]) .empty .empty) (.node (some [5, 4, 3, 2, 1, 0]) .empty .empty)) (.node none (.node (some [3, 5, 4, 1, 2, 0]) .empty .empty) .empty)) (.node none (.node none (.node (some [5, 4, 3, 0, 2, 1]) .empty .empty) .empty) (.node none (.node (some [4, 5, 3, 2, 0, 1]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [3, 5, 4, 0, 2, 1]) .empty .empty) .empty) (.node none (.node (some [5, 4, 3, 1, 2, 0]) .empty .empty) .empty)) (.node none (.node none (.node (some [4, 5, 3, 1, 0, 2]) .empty .empty) .empty) (.node none (.node (some [3, 5, 4, 2, 1, 0]) .empty .empty) .empty)))))))

def pairPerms6List : List (List Nat) := [
  [0, 1, 2, 3, 4, 5],
  [3, 4, 5, 0, 1, 2],
  [0, 1, 2, 3, 5, 4],
  [3, 5, 4, 0, 1, 2],
  [0, 1, 2, 4, 3, 5],
  [4, 3, 5, 0, 1, 2],
  [0, 1, 2, 4, 5, 3],
  [4, 5, 3, 0, 1, 2],
  [0, 1, 2, 5, 3, 4],
  [5, 3, 4, 0, 1, 2],
  [0, 1, 2, 5, 4, 3],
  [5, 4, 3, 0, 1, 2],
  [0, 2, 1, 3, 4, 5],
  [3, 4, 5, 0, 2, 1],
  [0, 2, 1, 3, 5, 4],
  [3, 5, 4, 0, 2, 1],
  [0, 2, 1, 4, 3, 5],
  [4, 3, 5, 0, 2, 1],
  [0, 2, 1, 4, 5, 3],
  [4, 5, 3, 0, 2, 1],
  [0, 2, 1, 5, 3, 4],
  [5, 3, 4, 0, 2, 1],
  [0, 2, 1, 5, 4, 3],
  [5, 4, 3, 0, 2, 1],
  [1, 0, 2, 3, 4, 5],
  [3, 4, 5, 1, 0, 2],
  [1, 0, 2, 3, 5, 4],
  [3, 5, 4, 1, 0, 2],
  [1, 0, 2, 4, 3, 5],
  [4, 3, 5, 1, 0, 2],
  [1, 0, 2, 4, 5, 3],
  [4, 5, 3, 1, 0, 2],
  [1, 0, 2, 5, 3, 4],
  [5, 3, 4, 1, 0, 2],
  [1, 0, 2, 5, 4, 3],
  [5, 4, 3, 1, 0, 2],
  [1, 2, 0, 3, 4, 5],
  [3, 4, 5, 1, 2, 0],
  [1, 2, 0, 3, 5, 4],
  [3, 5, 4, 1, 2, 0],
  [1, 2, 0, 4, 3, 5],
  [4, 3, 5, 1, 2, 0],
  [1, 2, 0, 4, 5, 3],
  [4, 5, 3, 1, 2, 0],
  [1, 2, 0, 5, 3, 4],
  [5, 3, 4, 1, 2, 0],
  [1, 2, 0, 5, 4, 3],
  [5, 4, 3, 1, 2, 0],
  [2, 0, 1, 3, 4, 5],
  [3, 4, 5, 2, 0, 1],
  [2, 0, 1, 3, 5, 4],
  [3, 5, 4, 2, 0, 1],
  [2, 0, 1, 4, 3, 5],
  [4, 3, 5, 2, 0, 1],
  [2, 0, 1, 4, 5, 3],
  [4, 5, 3, 2, 0, 1],
  [2, 0, 1, 5, 3, 4],
  [5, 3, 4, 2, 0, 1],
  [2, 0, 1, 5, 4, 3],
  [5, 4, 3, 2, 0, 1],
  [2, 1, 0, 3, 4, 5],
  [3, 4, 5, 2, 1, 0],
  [2, 1, 0, 3, 5, 4],
  [3, 5, 4, 2, 1, 0],
  [2, 1, 0, 4, 3, 5],
  [4, 3, 5, 2, 1, 0],
  [2, 1, 0, 4, 5, 3],
  [4, 5, 3, 2, 1, 0],
  [2, 1, 0, 5, 3, 4],
  [5, 3, 4, 2, 1, 0],
  [2, 1, 0, 5, 4, 3],
  [5, 4, 3, 2, 1, 0]
]

def pairPerms4List : List (List Nat) := [
  [0, 1, 2, 3],
  [2, 3, 0, 1],
  [0, 1, 3, 2],
  [3, 2, 0, 1],
  [1, 0, 2, 3],
  [2, 3, 1, 0],
  [1, 0, 3, 2],
  [3, 2, 1, 0]
]

theorem pairPerms6_valid : pairPerms6List.all (isValidPairPerm 6) = true := rfl
theorem pairPerms4_valid : pairPerms4List.all (isValidPairPerm 4) = true := rfl

def checkEWit (p n depth : Nat) (perms : BitTrie (List Nat)) (eReps : BitTrie (List Nat))
    (s : List Nat) (wit : Nat × Nat) : Bool :=
  let (oid, pidx) := wit
  match BitTrie.get 7 pidx perms with
  | some perm =>
    match rref p n (s.map (vecPerm p perm)), BitTrie.get depth oid eReps with
    | some ps, some rep => ps == rep && oid < powNat 2 depth
    | _, _ => false
  | none => false

def checkQWit (p n depth : Nat) (perms : BitTrie (List Nat))
    (qReps : BitTrie (List Nat × List Nat))
    (s t : List Nat) (wit : Nat × Nat) : Bool :=
  let (oid, pidx) := wit
  match BitTrie.get 7 pidx perms with
  | some perm =>
    match rref p n (s.map (vecPerm p perm)),
          rref p n (t.map (vecPerm p perm)),
          BitTrie.get depth oid qReps with
    | some ps, some pt, some (rs, rt) => ps == rs && pt == rt && oid < powNat 2 depth
    | _, _, _ => false
  | none => false

def stepPairRow (p n depth : Nat) (bNum bDen : Int)
    (perms : BitTrie (List Nat))
    (eReps : BitTrie (List Nat)) (qReps : BitTrie (List Nat × List Nat))
    (oidOne : Nat)
    (item : Int × PairRow)
    (acc : BitTrie Int × BitTrie Int) : Option (BitTrie Int × BitTrie Int) :=
  let (wt, row) := item
  if wt ≤ 0 then none
  else
  let (eAcc, qAcc) := acc
  let scale : Int := 2 * bNum * (bNum + bDen)
  let addE (t : BitTrie Int) (wit : Nat × Nat) (c : Int) : BitTrie Int :=
    BitTrie.addAt depth wit.1 (wt * c) t
  let addQ (t : BitTrie Int) (wit : Nat × Nat) (c : Int) : BitTrie Int :=
    BitTrie.addAt depth wit.1 (wt * c) t
  match row with
  | .gap sign qWit =>
    if (sign == 1 || sign == -1) && checkQWit p n depth perms qReps [] [1] qWit then
      some (eAcc, addQ qAcc qWit (sign * scale))
    else none
  | .zero sign eWit =>
    if (sign == 1 || sign == -1) && checkEWit p n depth perms eReps [1] eWit then
      some (addE eAcc eWit (sign * scale), qAcc)
    else none
  | .unit sign r x eS eSub =>
    match spaceCheck p n r with
    | some s =>
      let sub := s.filter (· != x)
      if (sign == 1 || sign == -1) && isUnitVec p n x && s.contains x &&
         checkEWit p n depth perms eReps s eS &&
         checkEWit p n depth perms eReps sub eSub then
        let eAcc := addE eAcc eS (sign * scale)
        let eAcc := addE eAcc eSub (-sign * scale)
        some (eAcc, qAcc)
      else none
    | none => none
  | .ind sign r1 r2 eST eS eT =>
    match spaceCheck p n r1, spaceCheck p n r2 with
    | some s, some t =>
      match spaceCheck p n (s ++ t) with
      | some st =>
        if (sign == 1 || sign == -1) &&
           (spaceSupportMask p n s &&& spaceSupportMask p n t == 0) &&
           checkEWit p n depth perms eReps st eST &&
           checkEWit p n depth perms eReps s eS &&
           checkEWit p n depth perms eReps t eT then
          let eAcc := addE eAcc eST (sign * scale)
          let eAcc := addE eAcc eS (-sign * scale)
          let eAcc := addE eAcc eT (-sign * scale)
          some (eAcc, qAcc)
        else none
      | none => none
    | _, _ => none
  | .sh r x y eT eR eS eU =>
    match spaceCheck p n r with
    | some s =>
      match spaceCheck p n (s ++ [x]), spaceCheck p n (s ++ [y]), spaceCheck p n (s ++ [x, y]) with
      | some t, some rr, some u =>
        if checkEWit p n depth perms eReps t eT &&
           checkEWit p n depth perms eReps rr eR &&
           checkEWit p n depth perms eReps s eS &&
           checkEWit p n depth perms eReps u eU then
          let eAcc := addE eAcc eT scale
          let eAcc := addE eAcc eR scale
          let eAcc := addE eAcc eS (-scale)
          let eAcc := addE eAcc eU (-scale)
          some (eAcc, qAcc)
        else none
      | _, _, _ => none
    | none => none
  | .cond r x y sign eT eR eS eU qST qRU =>
    match spaceCheck p n r with
    | some s =>
      match spaceCheck p n (s ++ [x]), spaceCheck p n (s ++ [y]), spaceCheck p n (s ++ [x, y]) with
      | some t, some rr, some u =>
        if (sign == 1 || sign == -1) &&
           checkEWit p n depth perms eReps t eT &&
           checkEWit p n depth perms eReps rr eR &&
           checkEWit p n depth perms eReps s eS &&
           checkEWit p n depth perms eReps u eU &&
           checkQWit p n depth perms qReps s t qST &&
           checkQWit p n depth perms qReps rr u qRU then
          let eAcc := addE eAcc eT scale
          let eAcc := addE eAcc eR scale
          let eAcc := addE eAcc eS (-scale)
          let eAcc := addE eAcc eU (-scale)
          let qAcc := addQ qAcc qST (sign * scale)
          let qAcc := addQ qAcc qRU (-sign * scale)
          some (eAcc, qAcc)
        else none
      | _, _, _ => none
    | none => none
  | .dist s0 x r0 y z eJ eS eT eR eU qST qRU =>
    if !(z == 1 || z == p - 1) then none
    else
    match spaceCheck p n s0, spaceCheck p n r0 with
    | some s, some rr =>
      match spaceCheck p n (s ++ [x]), spaceCheck p n (rr ++ [y]),
            spaceCheck p n (s ++ rr ++ [vecAdd p n x (vecScale p n y z)]) with
      | some t, some u, some j =>
        if (spaceSupportMask p n t &&& spaceSupportMask p n u == 0) &&
           checkEWit p n depth perms eReps j eJ &&
           checkEWit p n depth perms eReps s eS &&
           checkEWit p n depth perms eReps t eT &&
           checkEWit p n depth perms eReps rr eR &&
           checkEWit p n depth perms eReps u eU &&
           checkQWit p n depth perms qReps s t qST &&
           checkQWit p n depth perms qReps rr u qRU then
          let cW := 2 * bDen * (bNum + bDen)
          let eAcc := addE eAcc eJ (2 * scale)
          let eAcc := addE eAcc eS (-scale)
          let eAcc := addE eAcc eT (-scale)
          let eAcc := addE eAcc eR (-scale)
          let eAcc := addE eAcc eU (-scale)
          let eAcc := BitTrie.addAt depth oidOne (wt * (-2 * scale)) eAcc
          let qAcc := addQ qAcc qST cW
          let qAcc := addQ qAcc qRU cW
          some (eAcc, qAcc)
        else none
      | _, _, _ => none
    | _, _ => none
  | .move s0 t0 v0 r0 flag eV eR eS eU eT qVU qRU qSV qSR =>
    match spaceCheck p n s0, spaceCheck p n t0, spaceCheck p n v0, spaceCheck p n r0 with
    | some s, some t, some vv, some rr =>
      match rref p n (vv ++ rr) with
      | some u =>
        let okDims :=
          u.length == s.length + 2 &&
          t.length == s.length + 1 &&
          vv.length == s.length + 1 &&
          rr.length == s.length + 1 &&
          rref p n (t ++ vv) == some u &&
          rref p n (t ++ rr) == some u &&
          rref p n (s ++ t) == some t &&
          rref p n (s ++ vv) == some vv &&
          rref p n (s ++ rr) == some rr
        if okDims &&
           checkEWit p n depth perms eReps vv eV &&
           checkEWit p n depth perms eReps rr eR &&
           checkEWit p n depth perms eReps s eS &&
           checkEWit p n depth perms eReps u eU &&
           checkEWit p n depth perms eReps t eT &&
           checkQWit p n depth perms qReps vv u qVU &&
           checkQWit p n depth perms qReps rr u qRU &&
           checkQWit p n depth perms qReps s vv qSV &&
           checkQWit p n depth perms qReps s rr qSR then
          let zScale : Int := if flag then 2 * bNum * bNum else 0
          let cW2 : Int := bDen * (bNum + bDen)
          let cZW2 : Int := if flag then bDen * bNum else 0
          let eAcc := addE eAcc eV (2 * scale + 2 * zScale)
          let eAcc := addE eAcc eR (2 * scale + 2 * zScale)
          let eAcc := addE eAcc eS (-3 * scale - 4 * zScale)
          let eAcc := addE eAcc eU (-3 * scale - 4 * zScale)
          let eAcc := addE eAcc eT (2 * scale + 4 * zScale)
          let eAcc := BitTrie.addAt depth oidOne (wt * (-scale - zScale)) eAcc
          let qAcc := addQ qAcc qVU cW2
          let qAcc := addQ qAcc qRU cW2
          let qAcc := if flag then addQ qAcc qSV cZW2 else qAcc
          let qAcc := if flag then addQ qAcc qSR cZW2 else qAcc
          some (eAcc, qAcc)
        else none
      | none => none
    | _, _, _, _ => none

def pairAccMerge (depth : Nat) (a b : BitTrie Int × BitTrie Int) : BitTrie Int × BitTrie Int :=
  (BitTrie.merge depth a.1 b.1, BitTrie.merge depth a.2 b.2)

def verifyPairCert (p n depth : Nat) (bNum bDen : Int)
    (perms : BitTrie (List Nat))
    (eReps : BitTrie (List Nat)) (qReps : BitTrie (List Nat × List Nat))
    (oidEmpty oidOne : Nat) (rows : RowTree (Int × PairRow)) : Bool :=
  let initOk :=
    oidEmpty < powNat 2 depth &&
    oidOne < powNat 2 depth &&
    BitTrie.get depth oidEmpty eReps == some [] &&
    BitTrie.get depth oidOne eReps == some [1 + powNat p (n / 2)]
  if !initOk then false
  else
  match RowTree.reduceMerge
      (stepPairRow p n depth bNum bDen perms eReps qReps oidOne)
      (.empty, .empty) (pairAccMerge depth) rows with
  | some (eAcc, qAcc) =>
    BitTrie.allZero depth qAcc &&
    BitTrie.allZeroExcept depth oidEmpty oidOne eAcc &&
    BitTrie.getD depth oidOne 0 eAcc < 0
  | none => false

/-! ## `CERT2` (`p = 2, n = 6, b = 131/20`, 216 rows) -/

def cert2OidEmpty : Nat := 0
def cert2OidOne : Nat := 1
def cert2EReps : BitTrie (List Nat) :=
  (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some []) .empty .empty) (.node (some [1, 10, 16]) .empty .empty)) (.node none (.node (some [1, 46, 48]) .empty .empty) (.node (some [3, 40, 48]) .empty .empty))) (.node none (.node none (.node (some [9, 10, 60]) .empty .empty) (.node (some [1, 6]) .empty .empty)) (.node none (.node (some [1, 6, 8]) .empty .empty) (.node (some [33, 34, 36, 40, 48]) .empty .empty)))) (.node none (.node none (.node none (.node (some [7, 56]) .empty .empty) (.node (some [5, 6, 40, 48]) .empty .empty)) (.node none (.node (some [1, 10, 44, 48]) .empty .empty) (.node (some [3, 36, 40, 48]) .empty .empty))) (.node none (.node none (.node (some [5, 14]) .empty .empty) (.node (some [1, 10, 12]) .empty .empty)) (.node none (.node (some [1, 10, 52]) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some [1, 62]) .empty .empty) (.node (some [1, 18, 20, 24]) .empty .empty)) (.node none (.node (some [1, 6, 8, 48]) .empty .empty) (.node (some [17, 18, 52, 24]) .empty .empty))) (.node none (.node none (.node (some [17, 18, 56]) .empty .empty) (.node (some [1, 56]) .empty .empty)) (.node none (.node (some [1, 14, 16]) .empty .empty) (.node (some [1, 6, 40, 48]) .empty .empty)))) (.node none (.node none (.node none (.node (some [1, 2]) .empty .empty) (.node (some [1, 2, 36, 40, 48]) .empty .empty)) (.node none (.node (some [1, 26, 44]) .empty .empty) (.node (some [9, 18, 36]) .empty .empty))) (.node none (.node none (.node (some [9, 34, 44, 48]) .empty .empty) (.node (some [1, 30, 32]) .empty .empty)) (.node none (.node (some [5, 6]) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some [1]) .empty .empty) (.node (some [1, 2, 24]) .empty .empty)) (.node none (.node (some [5, 62]) .empty .empty) (.node (some [9, 34, 36, 48]) .empty .empty))) (.node none (.node none (.node (some [1, 2, 28, 32]) .empty .empty) (.node (some [27]) .empty .empty)) (.node none (.node (some [1, 6, 24]) .empty .empty) (.node (some [1, 2, 12, 48]) .empty .empty)))) (.node none (.node none (.node none (.node (some [11]) .empty .empty) (.node (some [1, 2, 4, 8, 16]) .empty .empty)) (.node none (.node (some [1, 42, 44, 48]) .empty .empty) (.node (some [9, 18, 44]) .empty .empty))) (.node none (.node none (.node (some [9, 26, 28]) .empty .empty) (.node (some [9, 26, 44]) .empty .empty)) (.node none (.node (some [3, 28]) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some [3, 12]) .empty .empty) (.node (some [1, 34, 40, 48]) .empty .empty)) (.node none (.node (some [13, 38, 48]) .empty .empty) (.node (some [3, 44, 48]) .empty .empty))) (.node none (.node none (.node (some [1, 2, 12]) .empty .empty) (.node (some [5, 30]) .empty .empty)) (.node none (.node (some [1, 18, 56]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [1, 26]) .empty .empty) (.node (some [1, 34, 36, 40, 48]) .empty .empty)) (.node none (.node (some [1, 2, 44, 48]) .empty .empty) (.node (some [1, 10, 36, 48]) .empty .empty))) (.node none (.node none (.node (some [5, 22, 24]) .empty .empty) (.node (some [3, 60]) .empty .empty)) (.node none (.node (some [1, 2, 8, 16]) .empty .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [9]) .empty .empty) (.node (some [1, 2, 8, 48]) .empty .empty)) (.node none (.node (some [1, 2, 60]) .empty .empty) (.node (some [9, 10, 20]) .empty .empty))) (.node none (.node none (.node (some [9, 10]) .empty .empty) (.node (some [1, 10]) .empty .empty)) (.node none (.node (some [1, 24]) .empty .empty) (.node (some [9, 10, 36, 48]) .empty .empty)))) (.node none (.node none (.node none (.node (some [9, 18]) .empty .empty) (.node (some [1, 2, 4, 8, 16, 32]) .empty .empty)) (.node none (.node (some [1, 42, 48]) .empty .empty) (.node (some [1, 18, 20, 56]) .empty .empty))) (.node none (.node none (.node (some [1, 2, 20, 56]) .empty .empty) (.node (some [9, 26]) .empty .empty)) (.node none (.node (some [9, 22]) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some [3]) .empty .empty) (.node (some [17, 18, 24]) .empty .empty)) (.node none (.node (some [1, 10, 28]) .empty .empty) (.node (some [1, 2, 40, 48]) .empty .empty))) (.node none (.node none (.node (some [17, 18, 20, 56]) .empty .empty) (.node (some [63]) .empty .empty)) (.node none (.node (some [1, 18, 24]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [1, 8]) .empty .empty) (.node (some [1, 18, 20, 24, 32]) .empty .empty)) (.node none (.node (some [13, 54]) .empty .empty) (.node (some [9, 26, 52]) .empty .empty))) (.node none (.node none (.node (some [25, 26, 28]) .empty .empty) (.node (some [9, 54]) .empty .empty)) (.node none (.node (some [1, 2, 4, 8]) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some [31]) .empty .empty) (.node (some [1, 2, 20, 24]) .empty .empty)) (.node none (.node (some [1, 6, 56]) .empty .empty) (.node (some [9, 10, 28]) .empty .empty))) (.node none (.node none (.node (some [9, 10, 12]) .empty .empty) (.node (some [1, 30]) .empty .empty)) (.node none (.node (some [3, 24]) .empty .empty) (.node (some [5, 46, 48]) .empty .empty)))) (.node none (.node none (.node none (.node (some [11, 52]) .empty .empty) (.node (some [1, 2, 20, 24, 32]) .empty .empty)) (.node none (.node (some [1, 14, 48]) .empty .empty) (.node (some [1, 18, 52, 24]) .empty .empty))) (.node none (.node none (.node (some [19, 24]) .empty .empty) (.node (some [19, 52, 24]) .empty .empty)) (.node none (.node (some [1, 40, 48]) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some [7]) .empty .empty) (.node (some [1, 2, 4, 40, 48]) .empty .empty)) (.node none (.node (some [13, 22]) .empty .empty) (.node (some [3, 12, 48]) .empty .empty))) (.node none (.node none (.node (some [5, 22, 56]) .empty .empty) (.node (some [17, 22, 56]) .empty .empty)) (.node none (.node (some [9, 14]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [1, 2, 8]) .empty .empty) (.node (some [17, 18, 20, 24]) .empty .empty)) (.node none (.node (some [1, 2, 4]) .empty .empty) (.node (some [1, 10, 20, 32]) .empty .empty))) (.node none (.node none (.node (some [5, 38, 40, 48]) .empty .empty) (.node (some [1, 10, 28, 32]) .empty .empty)) (.node none (.node (some [1, 2, 12, 16]) .empty .empty) .empty)))))))

def cert2QReps : BitTrie (List Nat × List Nat) :=
  (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some ([], [1])) .empty .empty) (.node (some ([9, 10, 60], [1, 2, 52, 8])) .empty .empty)) (.node none (.node (some ([1, 6], [1, 6, 8])) .empty .empty) (.node (some ([9, 26, 52], [9, 10, 36, 16])) .empty .empty))) (.node none (.node none (.node (some ([], [11])) .empty .empty) (.node (some ([19, 24], [19, 20, 24])) .empty .empty)) (.node none (.node (some ([9, 54], [9, 2, 52])) .empty .empty) (.node (some ([27], [9, 18])) .empty .empty)))) (.node none (.node none (.node none (.node (some ([3], [3, 8])) .empty .empty) (.node (some ([1, 42, 48], [1, 2, 40, 48])) .empty .empty)) (.node none (.node (some ([11, 52], [51, 52, 56])) .empty .empty) (.node (some ([1, 2, 8, 16], [1, 2, 4, 8, 16])) .empty .empty))) (.node none (.node none (.node (some ([5, 6], [1, 2, 4])) .empty .empty) (.node (some ([9, 14], [17, 22, 24])) .empty .empty)) (.node none (.node (some ([1, 2, 8], [1, 2, 8, 16])) .empty .empty) (.node (some ([1, 30, 32], [1, 10, 20, 32])) .empty .empty))))) (.node none (.node none (.node none (.node none (.node (some ([7], [1, 6])) .empty .empty) (.node (some ([9, 10], [17, 18, 24])) .empty .empty)) (.node none (.node (some ([9, 10], [9, 10, 4])) .empty .empty) (.node (some ([1, 2, 44, 48], [1, 2, 4, 40, 48])) .empty .empty))) (.node none (.node none (.node (some ([1, 8], [1, 2, 8])) .empty .empty) (.node (some ([3, 60], [9, 10, 60])) .empty .empty)) (.node none (.node (some ([63], [7, 56])) .empty .empty) (.node (some ([9, 54], [9, 6, 48])) .empty .empty)))) (.node none (.node none (.node none (.node (some ([7], [7, 8])) .empty .empty) (.node (some ([3, 24], [17, 18, 24])) .empty .empty)) (.node none (.node (some ([11, 52], [19, 52, 24])) .empty .empty) (.node (some ([5, 46, 48], [9, 34, 12, 48])) .empty .empty))) (.node none (.node none (.node (some ([9, 10], [9, 10, 16])) .empty .empty) (.node (some ([1, 30, 32], [1, 2, 28, 32])) .empty .empty)) (.node none (.node (some ([5, 6], [9, 10, 12])) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some ([3], [1, 2])) .empty .empty) (.node (some ([17, 18, 56], [17, 18, 20, 56])) .empty .empty)) (.node none (.node (some ([7], [9, 14])) .empty .empty) (.node (some ([1, 6, 8, 48], [1, 34, 36, 8, 48])) .empty .empty))) (.node none (.node none (.node (some ([1, 24], [1, 2, 24])) .empty .empty) (.node (some ([1, 46, 48], [1, 2, 44, 48])) .empty .empty)) (.node none (.node (some ([3, 60], [3, 4, 56])) .empty .empty) (.node (some ([63], [3, 60])) .empty .empty)))) (.node none (.node none (.node none (.node (some ([27], [1, 26])) .empty .empty) (.node (some ([3, 44, 48], [33, 34, 44, 48])) .empty .empty)) (.node none (.node (some ([11, 52], [17, 26, 52])) .empty .empty) (.node (some ([9, 10, 36, 48], [33, 34, 36, 40, 48])) .empty .empty))) (.node none (.node none (.node (some ([5, 6], [5, 6, 8])) .empty .empty) (.node (some ([9, 18, 44], [17, 18, 52, 24])) .empty .empty)) (.node none (.node (some ([1, 26, 44], [1, 10, 44, 16])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([9], [9, 2])) .empty .empty) (.node (some ([17, 18, 24], [17, 18, 20, 24])) .empty .empty)) (.node none (.node (some ([5, 14], [1, 10, 4])) .empty .empty) (.node (some ([5, 6, 40, 48], [33, 34, 36, 40, 48])) .empty .empty))) (.node none (.node none (.node (some ([1, 24], [1, 24, 32])) .empty .empty) (.node (some ([3, 12, 48], [3, 36, 40, 48])) .empty .empty)) (.node none (.node (some ([1, 2, 24], [1, 2, 24, 32])) .empty .empty) (.node (some ([1, 2, 60], [1, 2, 12, 48])) .empty .empty)))) (.node none (.node none (.node none (.node (some ([], [3])) .empty .empty) (.node (some ([19, 24], [35, 40, 48])) .empty .empty)) (.node none (.node (some ([31], [41, 54])) .empty .empty) (.node (some ([9, 34, 44, 48], [33, 34, 4, 40, 48])) .empty .empty))) (.node none (.node none (.node (some ([5, 30], [5, 14, 16])) .empty .empty) (.node (some ([1, 10, 52], [1, 18, 52, 24])) .empty .empty)) (.node none (.node (some ([1, 2, 8], [1, 2, 4, 8])) .empty .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some ([1], [1, 2])) .empty .empty) (.node (some ([9, 10], [9, 10, 12])) .empty .empty)) (.node none (.node (some ([9, 14], [1, 6, 8])) .empty .empty) (.node (some ([13, 54], [21, 54, 24])) .empty .empty))) (.node none (.node none (.node (some ([1, 2], [1, 2, 4])) .empty .empty) (.node (some ([13, 38, 48], [33, 10, 44, 48])) .empty .empty)) (.node none (.node (some ([3, 60], [3, 28, 32])) .empty .empty) (.node (some ([63], [9, 54])) .empty .empty)))) (.node none (.node none (.node none (.node (some ([11], [3, 8])) .empty .empty) (.node (some ([5, 14], [17, 26, 20])) .empty .empty)) (.node none (.node (some ([11], [17, 26])) .empty .empty) (.node (some ([9, 34, 36, 48], [33, 34, 36, 40, 48])) .empty .empty))) (.node none (.node none (.node (some ([3], [5, 6])) .empty .empty) (.node (some ([9, 18], [17, 18, 24])) .empty .empty)) (.node none (.node (some ([1, 6, 8], [1, 6, 8, 16])) .empty .empty) (.node (some ([9, 10, 60], [17, 18, 36, 24])) .empty .empty))))) (.node none (.node none (.node none (.node none (.node (some ([1], [1, 8])) .empty .empty) (.node (some ([9, 10, 20], [33, 34, 20, 40])) .empty .empty)) (.node none (.node (some ([9, 22], [9, 22, 32])) .empty .empty) (.node (some ([1, 2, 44, 48], [1, 2, 36, 8, 48])) .empty .empty))) (.node none (.node none (.node (some ([1, 10], [1, 10, 16])) .empty .empty) (.node (some ([3, 12, 48], [33, 34, 12, 48])) .empty .empty)) (.node none (.node (some ([1, 2, 12], [1, 2, 12, 16])) .empty .empty) (.node (some ([9, 54], [9, 18, 36])) .empty .empty)))) (.node none (.node none (.node none (.node (some ([63], [1, 62])) .empty .empty) (.node (some ([25, 26, 28], [9, 10, 12, 16])) .empty .empty)) (.node none (.node (some ([13, 54], [5, 54, 8])) .empty .empty) (.node (some ([5, 46, 48], [5, 6, 40, 48])) .empty .empty))) (.node none (.node none (.node (some ([19, 24], [1, 18, 24])) .empty .empty) (.node (some ([9, 54], [9, 10, 60])) .empty .empty)) (.node none (.node (some ([3, 40, 48], [33, 34, 40, 48])) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some ([3], [3, 4])) .empty .empty) (.node (some ([17, 18, 24], [17, 18, 4, 24])) .empty .empty)) (.node none (.node (some ([7, 56], [17, 22, 56])) .empty .empty) (.node (some ([1, 10, 20, 32], [1, 18, 20, 24, 32])) .empty .empty))) (.node none (.node none (.node (some ([1, 2], [1, 2, 8])) .empty .empty) (.node (some ([1, 2, 60], [1, 2, 28, 32])) .empty .empty)) (.node none (.node (some ([63], [11, 52])) .empty .empty) (.node (some ([3, 60], [3, 12, 48])) .empty .empty)))) (.node none (.node none (.node none (.node (some ([31], [1, 30])) .empty .empty) (.node (some ([5, 22, 56], [33, 50, 36, 56])) .empty .empty)) (.node none (.node (some ([11], [19, 24])) .empty .empty) (.node (some ([1, 2, 12, 48], [1, 2, 36, 40, 48])) .empty .empty))) (.node none (.node none (.node (some ([5, 14], [5, 6, 8])) .empty .empty) (.node (some ([9, 26], [9, 26, 12])) .empty .empty)) (.node none (.node (some ([1, 2, 4], [1, 2, 4, 8])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([11], [1, 10])) .empty .empty) (.node (some ([9, 10, 28], [33, 34, 52, 40])) .empty .empty)) (.node none (.node (some ([11], [11, 12])) .empty .empty) (.node (some ([5, 38, 40, 48], [33, 2, 36, 40, 48])) .empty .empty))) (.node none (.node none (.node (some ([1, 26], [1, 26, 32])) .empty .empty) (.node (some ([1, 6, 56], [1, 18, 20, 56])) .empty .empty)) (.node none (.node (some ([1, 10, 16], [1, 10, 4, 16])) .empty .empty) (.node (some ([1, 30, 32], [1, 6, 24, 32])) .empty .empty)))) (.node none (.node none (.node none (.node (some ([], [7])) .empty .empty) (.node (some ([13, 38, 48], [37, 38, 40, 48])) .empty .empty)) (.node none (.node (some ([1, 62], [1, 30, 32])) .empty .empty) (.node (some ([27], [3, 24])) .empty .empty))) (.node none (.node none (.node (some ([3], [13, 14])) .empty .empty) (.node (some ([9, 18, 36], [9, 34, 36, 48])) .empty .empty)) (.node none (.node (some ([9, 10], [1, 2, 8])) .empty .empty) .empty)))))))

def cert2Rows : RowTree (Int × PairRow) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.branch
        (RowTree.branch
          (RowTree.leaf [
            (8498505251789879990745035920885416241134661968862272002930357346744767634450, .unit (1) [1] 1 (2, 0) (0, 0)),
            (15524118133901083877315690418714521878432827057089266875067368164638028880, .sh [] 31 32 (3, 0) (2, 37) (0, 0) (4, 37)),
            (15460397756615683520011037471695967422545622032415939862629091296240983894795, .sh [] 24 36 (5, 1) (1, 42) (0, 0) (6, 7)),
            (21312301227109741282631189188095668270959947287170305233730872870763929487180, .sh [] 7 56 (7, 0) (7, 1) (0, 0) (8, 0)),
            (54206661350591997543626111504077630934653011624900025635701521019925321340500, .sh [] 20 34 (1, 31) (1, 30) (0, 0) (9, 58)),
            (21848737809567629772276476691868310514347918147714133813914371929831343836060, .sh [] 28 35 (10, 7) (10, 6) (0, 0) (11, 6)),
            (13723830222175198698725535640669550150609166554092553242767771316136645317570, .unit (1) [1, 2] 2 (12, 0) (2, 0)),
            (23515078961401734550088485315602908076125908235934293854542952717166884249040, .unit (1) [1, 8] 8 (13, 0) (2, 0)),
            (17125058148690561914066805030240836541434276388287992393102541758227044605800, .unit (1) [1, 26] 1 (14, 0) (10, 5)),
            (1825172175858001388331780891246128117874405878437604444499444234293744469640, .sh [9, 10] 8 60 (15, 0) (16, 0) (17, 0) (18, 8)),
            (937382088901049024139636901942842672853700758963776298645479944401210810080, .sh [9, 10] 12 56 (19, 0) (20, 4) (17, 0) (21, 4)),
            (12158216714479029021813419069990500890320176496834377774511944414181545440, .sh [13, 14] 12 56 (22, 0) (23, 16) (24, 12) (25, 4)),
            (15942916431761448938295139663469845540923422225786717728161152493608485440, .sh [25, 26] 20 56 (26, 40) (20, 2) (27, 1) (28, 55))
          ])
          (RowTree.leaf [
            (1573435993121864581135355376038922443800894677205702898948634207612559680, .sh [25, 26] 28 48 (29, 0) (30, 25) (27, 1) (31, 25)),
            (223530384213673417208632740547660297900602078171499004933185593064326541680, .sh [61, 62] 32 60 (32, 43) (33, 0) (34, 12) (18, 0)),
            (370309502182053758657809080781034637172156019659297820200379916978814595700, .sh [7, 56] 6 48 (35, 0) (35, 1) (8, 0) (36, 0)),
            (15942916431761448938295139663469845540923422225786717728161152493608485440, .sh [21, 30] 28 48 (37, 24) (38, 48) (39, 48) (40, 24)),
            (1573435993121864581135355376038922443800894677205702898948634207612559680, .sh [21, 30] 16 40 (41, 29) (38, 64) (39, 48) (42, 29)),
            (373087806041668510159446902269601743875137333082950179864766988540422444580, .sh [11, 52] 8 48 (43, 7) (43, 36) (11, 0) (36, 7)),
            (17516352424883313519430495039508767984724316902992420627109786701221045120, .sh [53, 62] 8 32 (32, 7) (44, 37) (45, 48) (46, 19)),
            (24436290778013872625967426173634168794251016316629588902323908261809061423290, .unit (1) [1, 2, 4] 4 (47, 0) (12, 0)),
            (25290683185431762034936012437050231253581982116641911906156135711659864096900, .unit (1) [1, 2, 8] 2 (15, 0) (13, 0)),
            (1904206358281493909882173265185124374098113433184425023078575328789680580640, .unit (1) [1, 6, 8] 1 (48, 0) (49, 9)),
            (20180252271603313461108564363946783682494785198183114603763885312600666524385, .unit (1) [1, 6, 24] 1 (50, 0) (51, 9)),
            (16869724192364712888691015361901543580138451219178227703020900942832486448920, .unit (1) [1, 22, 8] 1 (52, 4) (14, 9)),
            (689295271979423415025464473223239901884524919325412909088969665042858781880, .unit (1) [1, 18, 24] 1 (53, 0) (17, 5)),
            (12158216714479029021813419069990500890320176496834377774511944414181545440, .unit (1) [1, 50, 56] 1 (54, 4) (55, 5))
          ]))
        (RowTree.branch
          (RowTree.leaf [
            (622833225031136765388793998744815321100614927064764969912432022653481600, .unit (1) [1, 10, 52] 1 (56, 0) (57, 9)),
            (12861506096892974205278596074080436380727698243887396628691721267794395040, .unit (1) [1, 14, 48] 1 (43, 0) (58, 57)),
            (34126776215828002627272174129413785939023218041450229760791693597607105600, .unit (1) [1, 40, 48] 1 (59, 0) (60, 1)),
            (929993771683586469705867034546001160357200961873641026216604101894639273680, .unit (1) [1, 50, 24] 1 (41, 6) (24, 17)),
            (1159107182336693793112557592047580567568938719531530691100952658066704824980, .unit (1) [1, 2, 4, 8] 4 (61, 0) (15, 0)),
            (1694187754996005526666616131034862559477446081334844327137164677044347033480, .unit (1) [1, 2, 8, 16] 16 (62, 0) (15, 0)),
            (200510863346464923966221724928237599473495511915461194275040139214284514960, .unit (1) [1, 2, 20, 8] 2 (63, 4) (64, 7)),
            (343847843708600828411674937774628074603014531822348664920239504368422795200, .unit (1) [1, 2, 8, 48] 8 (65, 0) (66, 8)),
            (16869724192364712888691015361901543580138451219178227703020900942832486448920, .unit (1) [1, 2, 52, 8] 2 (18, 8) (52, 7)),
            (691593409432473256811360648697291892084216075437957052060240599564063423000, .unit (1) [1, 2, 20, 24] 2 (67, 0) (53, 12)),
            (12158216714479029021813419069990500890320176496834377774511944414181545440, .unit (1) [1, 2, 52, 56] 2 (25, 4) (54, 16)),
            (20180252271603313461108564363946783682494785198183114603763885312600666524385, .unit (1) [1, 6, 8, 48] 8 (36, 0) (50, 8)),
            (608368236918052112756092245958688123469049169452421365201566422278059577700, .unit (1) [1, 18, 20, 24] 1 (68, 0) (69, 9))
          ])
          (RowTree.leaf [
            (1573435993121864581135355376038922443800894677205702898948634207612559680, .unit (1) [1, 50, 52, 24] 1 (42, 6) (30, 21)),
            (3491775845346417643058395764556228330721562927704958790479486408651202766880, .unit (1) [1, 34, 40, 48] 1 (70, 0) (19, 5)),
            (15942916431761448938295139663469845540923422225786717728161152493608485440, .unit (1) [1, 10, 44, 48] 1 (40, 0) (26, 9)),
            (345796704716236628405680324348645946042108037718978526030120299782031711500, .sh [5, 6, 40, 48] 4 32 (71, 0) (71, 1) (72, 0) (73, 0)),
            (361284291658941451675482379202871724667551983675665044368059475760426948380, .unit (1) [1, 2, 4, 8, 16] 16 (74, 0) (61, 0)),
            (691593409432473256811360648697291892084216075437957052060240599564063423000, .unit (1) [1, 2, 36, 8, 48] 8 (75, 8) (67, 8)),
            (3491775845346417643058395764556228330721562927704958790479486408651202766880, .unit (1) [1, 2, 36, 40, 48] 2 (76, 0) (70, 12)),
            (608368236918052112756092245958688123469049169452421365201566422278059577700, .unit (1) [1, 34, 36, 8, 48] 8 (77, 8) (68, 8)),
            (15487586942704823269802054854225778625443945956686518337939175978395236880, .unit (1) [1, 34, 36, 40, 48] 1 (78, 0) (79, 9)),
            (345796704716236628405680324348645946042108037718978526030120299782031711500, .unit (1) [1, 2, 4, 8, 16, 32] 32 (73, 0) (74, 0)),
            (31165635499137981850635851319191107979985296435758944783039479015233717945200, .gap (-1) (0, 0)),
            (6070447264263456506656390687137118278374009191014125917136676352012328882580, .cond [] 1 4 (1) (2, 0) (2, 36) (0, 0) (12, 12) (0, 0) (1, 36)),
            (86333992610649874269915817090336052348746701382165826063074985957548303200, .cond [] 1 5 (1) (2, 0) (5, 12) (0, 0) (12, 12) (0, 0) (2, 12)),
            (4947348019996890894616011297383552455909716346546679248797405127634161330400, .cond [] 1 6 (1) (2, 0) (5, 48) (0, 0) (80, 0) (0, 0) (3, 48))
          ])))
      (RowTree.branch
        (RowTree.branch
          (RowTree.leaf [
            (4592189361064097679146141440147610626674596329401304979913307840675954068600, .cond [] 1 7 (1) (2, 0) (7, 0) (0, 0) (80, 0) (0, 0) (4, 0)),
            (873618392940212565711354899718839938436562816000647892716356616397287422680, .cond [] 1 32 (1) (2, 0) (2, 37) (0, 0) (13, 6) (0, 0) (5, 37)),
            (3912911649016583096383308287182873922989029497936178554448878982509366445600, .cond [] 1 36 (1) (2, 0) (1, 42) (0, 0) (81, 18) (0, 0) (6, 42)),
            (14729046802993259205505917268718330270080053500199984921258921005326730400, .cond [] 1 37 (1) (2, 0) (10, 18) (0, 0) (81, 18) (0, 0) (7, 18)),
            (892971397496319650036078028322577998912972245974486622384096276472936963440, .cond [] 1 48 (1) (2, 0) (5, 49) (0, 0) (49, 8) (0, 0) (8, 49)),
            (717900725892099824872046549599638491992366642621517516954408946180569330400, .cond [] 1 49 (1) (2, 0) (10, 49) (0, 0) (49, 8) (0, 0) (9, 49)),
            (33819067063026360976925783885999067721301346901955588090283551707888497600, .cond [] 1 53 (1) (2, 0) (82, 20) (0, 0) (14, 20) (0, 0) (10, 20)),
            (324952807785213917942142174988384357847772360576345010657137037219221600, .cond [] 1 55 (1) (2, 0) (3, 8) (0, 0) (83, 8) (0, 0) (11, 8)),
            (498450249849565909395166931866932456529014426267874015571261618111007862500, .cond [] 1 56 (1) (2, 0) (7, 1) (0, 0) (84, 0) (0, 0) (12, 1)),
            (8160338877418687797495196146141554181419378833148753825173628323890341956600, .cond [] 1 63 (1) (2, 0) (85, 0) (0, 0) (4, 0) (0, 0) (13, 0)),
            (17063388107914001313636087064706892969511609020725114880395846798803552800, .cond [] 3 1 (-1) (5, 0) (2, 0) (0, 0) (12, 0) (14, 0) (1, 0)),
            (2934101061663048983304464742212877134229763853944423690105224526028602038600, .cond [] 7 6 (-1) (7, 0) (5, 48) (0, 0) (80, 0) (15, 0) (3, 48)),
            (3912278881814441211398547497323326772140063026327658061807767513261593808000, .cond [] 11 10 (-1) (10, 0) (1, 5) (0, 0) (81, 0) (16, 0) (6, 24))
          ])
          (RowTree.leaf [
            (5016728216045932951899096054609964736045964702524224430309263697760237426600, .cond [1] 2 4 (1) (12, 0) (12, 12) (2, 0) (47, 0) (1, 0) (17, 12)),
            (1036655660109609553443658545462446649358532879469176371947016807453287903180, .cond [1] 2 48 (1) (12, 0) (49, 8) (2, 0) (66, 8) (1, 0) (18, 8)),
            (49550865811385097607140793717056300927293943691987199020657119654860305740, .cond [1] 8 4 (1) (13, 0) (12, 12) (2, 0) (15, 12) (5, 0) (19, 12)),
            (50732388349172422993232734309702353412355642242892842947023615019124622940, .cond [1] 8 32 (1) (13, 0) (13, 6) (2, 0) (15, 13) (5, 0) (20, 37)),
            (693130021509122374544015298120603604457413960881150289110028782484492800, .cond [1] 8 36 (1) (13, 0) (81, 18) (2, 0) (64, 18) (5, 0) (21, 18)),
            (426845304041909294330757032045314734450347778385908174429445553158786289700, .cond [1] 8 48 (1) (13, 0) (49, 8) (2, 0) (48, 1) (5, 0) (22, 8)),
            (345796704716236628405680324348645946042108037718978526030120299782031711500, .cond [1] 8 52 (1) (13, 0) (14, 20) (2, 0) (52, 7) (5, 0) (23, 20)),
            (2013246958333841911311546555170675321679952492602255558692180601605559291800, .cond [3] 4 6 (1) (80, 36) (60, 0) (5, 0) (47, 0) (3, 0) (24, 0)),
            (5016728216045932951899096054609964736045964702524224430309263697760237426600, .cond [3] 5 1 (-1) (60, 0) (12, 0) (5, 0) (47, 0) (25, 0) (17, 0)),
            (415653482857163855430107300626886571231788812803669828090687184715496594300, .cond [3] 8 6 (1) (49, 1) (60, 0) (5, 0) (59, 1) (8, 0) (26, 0)),
            (345796704716236628405680324348645946042108037718978526030120299782031711500, .cond [3] 8 14 (1) (49, 1) (24, 12) (5, 0) (59, 1) (8, 0) (27, 12)),
            (7743793471352411634901027427112889312721972978343259168969587989197618440, .cond [3] 8 34 (1) (49, 1) (17, 6) (5, 0) (53, 13) (8, 0) (28, 6)),
            (32070195313617184783683205790977443039513943126459308047789504528575200, .cond [3] 8 42 (1) (49, 1) (27, 13) (5, 0) (53, 13) (8, 0) (29, 13)),
            (123745346256253137380605692714141614883313908530368549786271414481682464000, .cond [3] 8 46 (1) (49, 1) (86, 14) (5, 0) (41, 19) (8, 0) (30, 18))
          ]))
        (RowTree.branch
          (RowTree.leaf [
            (17063388107914001313636087064706892969511609020725114880395846798803552800, .cond [3] 13 5 (-1) (24, 12) (60, 0) (5, 0) (59, 1) (31, 0) (26, 0)),
            (426845304041909294330757032045314734450347778385908174429445553158786289700, .cond [7] 8 6 (1) (84, 1) (80, 0) (7, 0) (48, 0) (12, 0) (32, 0)),
            (71604945807656615064409899821617722078666647881965841141816064952221572800, .cond [7] 8 14 (1) (84, 1) (55, 0) (7, 0) (48, 0) (12, 0) (33, 0)),
            (426845304041909294330757032045314734450347778385908174429445553158786289700, .cond [7] 13 5 (-1) (55, 24) (80, 24) (7, 0) (48, 24) (34, 24) (32, 24)),
            (426845304041909294330757032045314734450347778385908174429445553158786289700, .cond [7] 13 56 (1) (55, 24) (8, 0) (7, 0) (87, 1) (34, 24) (35, 1)),
            (321350589626316602066392860174743188416164144988110156155253236445896800, .cond [9] 2 12 (1) (81, 24) (17, 12) (1, 0) (88, 24) (6, 0) (36, 12)),
            (311416612515568382694396999372407660550307463532382484956216011326740800, .cond [9] 2 52 (1) (81, 24) (57, 3) (1, 0) (56, 24) (6, 0) (37, 3)),
            (14729046802993259205505917268718330270080053500199984921258921005326730400, .cond [11] 9 13 (1) (81, 24) (24, 24) (10, 0) (22, 48) (7, 24) (38, 24)),
            (426845304041909294330757032045314734450347778385908174429445553158786289700, .cond [11] 12 8 (-1) (55, 36) (49, 1) (10, 0) (48, 36) (39, 0) (22, 1)),
            (426845304041909294330757032045314734450347778385908174429445553158786289700, .cond [11] 12 52 (1) (55, 36) (11, 0) (10, 0) (87, 3) (39, 0) (40, 0)),
            (693130021509122374544015298120603604457413960881150289110028782484492800, .cond [11] 25 9 (-1) (89, 28) (81, 24) (10, 0) (64, 24) (41, 24) (21, 24)),
            (693130021509122374544015298120603604457413960881150289110028782484492800, .cond [11] 25 52 (1) (89, 28) (11, 0) (10, 0) (90, 28) (41, 24) (42, 24)),
            (9921889773279022886874649193228297608482429889386061579505793824548041600, .cond [11] 19 3 (-1) (27, 0) (49, 1) (10, 0) (66, 1) (43, 0) (18, 1))
          ])
          (RowTree.leaf [
            (9921889773279022886874649193228297608482429889386061579505793824548041600, .cond [11] 19 52 (1) (27, 0) (11, 0) (10, 0) (91, 0) (43, 0) (44, 0)),
            (324952807785213917942142174988384357847772360576345010657137037219221600, .cond [31] 29 45 (1) (83, 24) (45, 29) (3, 0) (32, 24) (11, 24) (45, 29)),
            (311416612515568382694396999372407660550307463532382484956216011326740800, .cond [31] 53 21 (-1) (45, 5) (57, 24) (3, 0) (56, 41) (46, 24) (37, 24)),
            (3881029533475270969328922604678630469608206764272316718766842041159507220, .cond [63] 61 32 (1) (4, 24) (4, 37) (85, 0) (92, 24) (13, 24) (47, 39)),
            (3881029533475270969328922604678630469608206764272316718766842041159507220, .cond [63] 61 32 (-1) (4, 24) (4, 37) (85, 0) (92, 24) (13, 24) (47, 39)),
            (1181136794222574340648715065243309265836066846385395624031672629790406591000, .cond [63] 61 9 (1) (4, 24) (93, 0) (85, 0) (56, 24) (13, 24) (48, 0)),
            (6608892581014059698188672000117210278411155967104060380941575777121120769900, .cond [63] 61 48 (1) (4, 24) (94, 49) (85, 0) (43, 24) (13, 24) (49, 51)),
            (370309502182053758657809080781034637172156019659297820200379916978814595700, .cond [63] 61 5 (1) (4, 24) (94, 12) (85, 0) (35, 24) (13, 24) (50, 12)),
            (379518559090114997262086200306641962065501182204893878179112849174319642100, .cond [63] 49 48 (-1) (11, 48) (94, 49) (85, 0) (43, 0) (51, 48) (49, 57)),
            (370309502182053758657809080781034637172156019659297820200379916978814595700, .cond [63] 7 48 (-1) (8, 0) (94, 49) (85, 0) (35, 1) (52, 0) (50, 49)),
            (49523043324060038989878128154416446324392113714837754190496454588017634540, .cond [1, 2] 8 36 (1) (15, 0) (22, 6) (12, 0) (63, 6) (19, 0) (53, 6)),
            (27822487325058617262665562639854602901829977149444830160665066842671200, .cond [1, 2] 8 48 (1) (15, 0) (66, 8) (12, 0) (65, 0) (19, 0) (54, 8)),
            (50732388349172422993232734309702353412355642242892842947023615019124622940, .cond [1, 8] 2 36 (1) (15, 0) (64, 18) (13, 0) (63, 6) (20, 0) (55, 18)),
            (854837670969355174968209092944544169051445013645765422737551926511371135180, .cond [1, 24] 2 16 (1) (66, 0) (15, 1) (49, 0) (62, 0) (18, 0) (56, 1))
          ]))))
    (RowTree.branch
      (RowTree.branch
        (RowTree.branch
          (RowTree.leaf [
            (171896099366975355588574803324674182698605435934024887629959087117368726400, .cond [1, 24] 2 32 (1) (66, 0) (48, 37) (49, 0) (65, 6) (18, 0) (57, 37)),
            (345796704716236628405680324348645946042108037718978526030120299782031711500, .cond [1, 26] 32 52 (1) (52, 41) (44, 4) (14, 0) (95, 16) (23, 0) (58, 20)),
            (398590094749249854116471213562179678262277203782944713210291337916693041500, .cond [5, 6] 8 4 (1) (59, 1) (47, 0) (60, 0) (61, 0) (26, 0) (59, 0)),
            (398590094749249854116471213562179678262277203782944713210291337916693041500, .cond [5, 6] 9 1 (-1) (19, 0) (47, 0) (60, 0) (61, 0) (60, 0) (59, 0)),
            (398590094749249854116471213562179678262277203782944713210291337916693041500, .cond [5, 6] 9 40 (1) (19, 0) (96, 13) (60, 0) (79, 2) (60, 0) (61, 13)),
            (321350589626316602066392860174743188416164144988110156155253236445896800, .cond [9, 10] 4 8 (1) (88, 36) (15, 0) (17, 0) (61, 0) (36, 0) (62, 0)),
            (4679797921995500375969219923751955688088238837800837549226103958619493832800, .cond [9, 10] 1 53 (-1) (15, 0) (16, 0) (17, 0) (18, 8) (63, 0) (64, 0)),
            (321350589626316602066392860174743188416164144988110156155253236445896800, .cond [9, 10] 12 8 (-1) (19, 0) (15, 0) (17, 0) (61, 0) (65, 0) (62, 0)),
            (321350589626316602066392860174743188416164144988110156155253236445896800, .cond [9, 10] 12 56 (1) (19, 0) (20, 4) (17, 0) (21, 4) (65, 0) (66, 4)),
            (7743793471352411634901027427112889312721972978343259168969587989197618440, .cond [9, 10] 16 40 (1) (53, 25) (69, 2) (17, 0) (68, 25) (28, 0) (67, 13)),
            (854837670969355174968209092944544169051445013645765422737551926511371135180, .cond [9, 10] 17 1 (-1) (69, 0) (15, 0) (17, 0) (62, 0) (68, 0) (56, 0)),
            (398590094749249854116471213562179678262277203782944713210291337916693041500, .cond [9, 10] 17 36 (1) (69, 0) (97, 2) (17, 0) (98, 42) (68, 0) (69, 2)),
            (440581907539900550990818600706357562461764396098178214792358639852749774760, .cond [9, 10] 17 33 (1) (69, 0) (69, 2) (17, 0) (79, 1) (68, 0) (70, 13))
          ])
          (RowTree.leaf [
            (15665668680204769860919278676006928327403413764642494734901948741928318920, .cond [9, 10] 17 37 (1) (69, 0) (99, 2) (17, 0) (100, 0) (68, 0) (71, 2)),
            (345796704716236628405680324348645946042108037718978526030120299782031711500, .cond [13, 14] 5 32 (1) (59, 1) (41, 43) (24, 12) (101, 13) (27, 12) (72, 43)),
            (49523043324060038989878128154416446324392113714837754190496454588017634540, .cond [13, 14] 17 1 (-1) (99, 4) (22, 0) (24, 12) (63, 0) (73, 12) (53, 0)),
            (16706786012246361066076330058946608532966284647184918924223878367813124140, .cond [13, 14] 17 48 (1) (99, 4) (102, 55) (24, 12) (100, 8) (73, 12) (74, 55)),
            (254090213468736238700384933542121230727694388648576338025327991936918400, .cond [13, 14] 17 56 (1) (99, 4) (23, 16) (24, 12) (28, 67) (73, 12) (75, 18)),
            (16706786012246361066076330058946608532966284647184918924223878367813124140, .cond [3, 24] 17 37 (-1) (69, 0) (102, 7) (51, 0) (100, 0) (76, 0) (74, 7)),
            (32070195313617184783683205790977443039513943126459308047789504528575200, .cond [25, 26] 17 5 (1) (53, 1) (29, 0) (27, 1) (70, 1) (29, 1) (77, 4)),
            (27822487325058617262665562639854602901829977149444830160665066842671200, .cond [25, 26] 28 44 (1) (29, 0) (38, 67) (27, 1) (31, 25) (78, 1) (79, 67)),
            (321350589626316602066392860174743188416164144988110156155253236445896800, .cond [25, 26] 28 56 (-1) (29, 0) (20, 2) (27, 1) (21, 2) (78, 1) (66, 2)),
            (27822487325058617262665562639854602901829977149444830160665066842671200, .cond [25, 26] 33 52 (1) (20, 2) (38, 43) (27, 1) (28, 19) (80, 1) (81, 43)),
            (27822487325058617262665562639854602901829977149444830160665066842671200, .cond [25, 26] 33 1 (-1) (20, 2) (66, 0) (27, 1) (65, 6) (80, 1) (54, 0)),
            (358961133510311647227892724467431730863331503766334009377012348933876800, .cond [29, 30] 21 32 (1) (41, 7) (32, 43) (86, 12) (46, 19) (30, 16) (82, 43)),
            (1549576099928444324957365876058612628257415947098328953536358969327307295000, .cond [3, 60] 52 2 (1) (43, 7) (33, 0) (94, 0) (18, 8) (49, 8) (83, 8)),
            (4679797921995500375969219923751955688088238837800837549226103958619493832800, .cond [3, 60] 52 54 (1) (43, 7) (16, 0) (94, 0) (18, 8) (49, 8) (64, 0))
          ]))
        (RowTree.branch
          (RowTree.leaf [
            (1549576099928444324957365876058612628257415947098328953536358969327307295000, .cond [3, 60] 9 1 (-1) (16, 0) (33, 0) (94, 0) (18, 8) (84, 0) (83, 8)),
            (976658294944173108962441840679389725198337036261775694250820763084548159800, .cond [3, 60] 9 40 (1) (16, 0) (103, 4) (94, 0) (98, 31) (84, 0) (85, 4)),
            (368439305705869984308650810815303362421349100712933329504686339536900704000, .cond [3, 60] 9 48 (1) (16, 0) (103, 0) (94, 0) (104, 49) (84, 0) (86, 55)),
            (14730465784940729122423541064375015096102885458896401094468920636272629000, .cond [3, 60] 9 56 (1) (16, 0) (35, 36) (94, 0) (105, 40) (84, 0) (87, 40)),
            (171896099366975355588574803324674182698605435934024887629959087117368726400, .cond [9, 14] 17 1 (-1) (20, 5) (48, 0) (55, 0) (65, 1) (88, 0) (57, 0)),
            (64102801867154716869068149375151526408654652014482487575120105475148641060, .cond [9, 18] 17 37 (-1) (69, 0) (106, 0) (9, 0) (100, 0) (89, 0) (90, 0)),
            (50732388349172422993232734309702353412355642242892842947023615019124622940, .cond [9, 26] 12 8 (-1) (99, 12) (64, 4) (89, 0) (63, 16) (91, 0) (55, 4)),
            (15665668680204769860919278676006928327403413764642494734901948741928318920, .cond [9, 26] 12 40 (-1) (99, 12) (99, 13) (89, 0) (100, 14) (91, 0) (71, 13)),
            (64102801867154716869068149375151526408654652014482487575120105475148641060, .cond [9, 26] 12 36 (1) (99, 12) (106, 14) (89, 0) (100, 14) (91, 0) (90, 14)),
            (1181136794222574340648715065243309265836066846385395624031672629790406591000, .cond [9, 54] 50 8 (1) (56, 36) (92, 8) (93, 0) (18, 20) (48, 12) (92, 20)),
            (1181136794222574340648715065243309265836066846385395624031672629790406591000, .cond [9, 54] 58 8 (-1) (16, 12) (92, 8) (93, 0) (18, 20) (93, 12) (92, 20)),
            (14730465784940729122423541064375015096102885458896401094468920636272629000, .cond [9, 54] 58 32 (1) (16, 12) (56, 37) (93, 0) (107, 39) (93, 12) (94, 39)),
            (976658294944173108962441840679389725198337036261775694250820763084548159800, .cond [9, 54] 58 18 (1) (16, 12) (108, 0) (93, 0) (98, 28) (93, 12) (95, 28))
          ])
          (RowTree.leaf [
            (324952807785213917942142174988384357847772360576345010657137037219221600, .cond [53, 62] 54 18 (1) (32, 7) (109, 28) (45, 48) (110, 19) (45, 48) (96, 28)),
            (358961133510311647227892724467431730863331503766334009377012348933876800, .cond [53, 62] 38 54 (-1) (38, 42) (32, 7) (45, 48) (46, 7) (97, 48) (82, 7)),
            (14730465784940729122423541064375015096102885458896401094468920636272629000, .cond [1, 6, 56] 18 48 (1) (105, 0) (36, 0) (35, 0) (77, 8) (87, 0) (98, 0)),
            (14730465784940729122423541064375015096102885458896401094468920636272629000, .cond [1, 10, 52] 18 32 (1) (107, 0) (111, 0) (56, 0) (77, 0) (94, 0) (99, 0)),
            (345796704716236628405680324348645946042108037718978526030120299782031711500, .cond [1, 50, 24] 2 4 (1) (101, 0) (46, 18) (41, 6) (71, 0) (72, 6) (100, 18)),
            (345796704716236628405680324348645946042108037718978526030120299782031711500, .cond [1, 26, 44] 10 40 (1) (95, 2) (46, 16) (44, 0) (75, 14) (58, 0) (101, 16)),
            (398590094749249854116471213562179678262277203782944713210291337916693041500, .cond [5, 6, 24] 17 48 (1) (79, 0) (72, 0) (96, 1) (112, 0) (61, 1) (102, 0)),
            (32070195313617184783683205790977443039513943126459308047789504528575200, .cond [25, 26, 28] 17 48 (1) (70, 1) (31, 25) (29, 0) (78, 1) (77, 4) (103, 25)),
            (7743793471352411634901027427112889312721972978343259168969587989197618440, .cond [17, 18, 24] 4 16 (1) (68, 36) (62, 0) (69, 0) (74, 0) (67, 0) (104, 0)),
            (7743793471352411634901027427112889312721972978343259168969587989197618440, .cond [17, 18, 24] 20 16 (-1) (79, 0) (62, 0) (69, 0) (74, 0) (70, 0) (104, 0)),
            (448325701011252962625719628133470451774486369076521473961328227841947393200, .cond [17, 18, 24] 20 36 (1) (79, 0) (98, 42) (69, 0) (112, 0) (70, 0) (105, 42)),
            (398590094749249854116471213562179678262277203782944713210291337916693041500, .cond [9, 10, 20] 33 48 (1) (98, 31) (113, 0) (97, 0) (112, 0) (69, 0) (106, 0)),
            (169093261275855575935031271891342776306128955336801878473582876932261635200, .cond [3, 12, 48] 9 32 (1) (104, 49) (114, 55) (103, 0) (76, 49) (86, 55) (107, 55)),
            (345796704716236628405680324348645946042108037718978526030120299782031711500, .cond [53, 54, 24] 33 1 (-1) (113, 6) (46, 6) (115, 18) (75, 0) (108, 18) (101, 6))
          ])))
      (RowTree.branch
        (RowTree.branch
          (RowTree.leaf [
            (345796704716236628405680324348645946042108037718978526030120299782031711500, .cond [53, 54, 24] 5 37 (-1) (72, 0) (46, 7) (115, 18) (71, 1) (109, 18) (100, 7)),
            (324952807785213917942142174988384357847772360576345010657137037219221600, .cond [9, 26, 60] 17 33 (1) (110, 54) (28, 40) (109, 1) (78, 24) (96, 1) (110, 40)),
            (241764658905577354022519021036103929347053058082024093579049404463415340400, .ind (-1) [1] [54, 24] (32, 6) (2, 0) (86, 21)),
            (15942916431761448938295139663469845540923422225786717728161152493608485440, .ind (-1) [1] [50, 36] (37, 22) (2, 0) (89, 70)),
            (17516352424883313519430495039508767984724316902992420627109786701221045120, .ind (-1) [1] [26, 44] (44, 0) (2, 0) (39, 57)),
            (221514889262822664398863884453293893574523822207809101991357263686669659280, .dist [] 1 [54] 2 1 (86, 20) (0, 0) (2, 0) (82, 56) (14, 56) (0, 0) (10, 56)),
            (213282194494159368037414256210626543472572782147477895980019475895152727600, .dist [] 1 [44, 48] 34 1 (91, 8) (0, 0) (2, 0) (24, 31) (99, 57) (0, 0) (73, 35)),
            (1922609070073239800464413798853520235118888799343257885264552510901127680, .dist [] 1 [38, 48] 40 1 (91, 56) (0, 0) (2, 0) (27, 56) (29, 9) (0, 0) (78, 56)),
            (808180822553965508553624589932365899648551279524244513338658333969503246160, .dist [] 1 [46, 48] 42 1 (115, 0) (0, 0) (2, 0) (86, 33) (41, 60) (0, 0) (30, 33)),
            (1125919450853688579105164961776615896675865605367863013976232020618765157920, .dist [] 1 [36, 56] 34 1 (87, 38) (0, 0) (2, 0) (55, 43) (20, 50) (0, 0) (88, 47)),
            (15033921312557217702299306649153297418733846154496168199575751772673170240, .dist [] 1 [50, 36] 40 1 (90, 42) (0, 0) (2, 0) (89, 70) (99, 23) (0, 0) (91, 71)),
            (15460397756615683520011037471695967422545622032415939862629091296240983894795, .ind (-1) [3] [12, 48] (103, 0) (5, 0) (6, 55)),
            (33413572024492722132152660117893217065932569294369837848447756735626248280, .ind (-1) [3] [44, 48] (102, 0) (5, 0) (24, 31))
          ])
          (RowTree.leaf [
            (111765192106836708604316370273830148950301039085749502466592796532163270840, .dist [] 3 [48] 44 1 (34, 25) (0, 0) (5, 0) (5, 49) (24, 31) (14, 0) (31, 55)),
            (1756570865767616277481683649768676814966475432885316845101113281943714080200, .ind (-1) [3] [36, 40, 48] (104, 0) (5, 0) (19, 7)),
            (9609180976946485420322122030747172614602476621667987585094610322743671676415, .dist [] 7 [] 56 1 (85, 0) (0, 0) (7, 0) (0, 0) (7, 1) (15, 0) (15, 1)),
            (19138353456395405701224248013419044723292517212562456497546703002625680524405, .ind (-1) [9] [6, 48] (103, 48) (1, 0) (51, 56)),
            (52153552950018844018594394292279411325591197736378822072993828748714871733320, .ind (-1) [9] [34, 20] (108, 2) (1, 0) (9, 58)),
            (128205603734309433738136298750303052817309304028964975150240210950297282120, .ind (-1) [9] [50, 36] (106, 42) (1, 0) (89, 70)),
            (363635978280508756950898905035804960614175731646821898418929761883833536000, .ind (-1) [9] [6, 16, 32] (114, 49) (1, 0) (66, 57)),
            (100432346691138322728844286905074099857699055351437808959212966741004254680, .ind (-1) [9] [18, 4, 32] (111, 36) (1, 0) (64, 68)),
            (2298137453049841785896175474051990199691156112544142971270934521204641120, .ind (-1) [9] [18, 20, 32] (110, 37) (1, 0) (53, 69)),
            (421279295872876689579920656369755780652833556857674169277167043904949465200, .ind (-1) [9] [34, 36, 48] (98, 0) (1, 0) (69, 56)),
            (12812713337942294967330243053733895178758706411223080152420438605931719721200, .dist [] 11 [] 52 1 (85, 0) (0, 0) (10, 0) (0, 0) (10, 55) (16, 0) (16, 55)),
            (1364952544173042576808835016906140152721981170965389015474617387729038047280, .ind (-1) [1, 2] [52, 24] (46, 6) (12, 0) (24, 19)),
            (19837523632729979024421228697847147712061490329922848713468293048388044992905, .ind (-1) [1, 6] [24, 32] (36, 6) (80, 0) (80, 37)),
            (10493925816258806658325897755289606829053778251186202760446046066994729920, .ind (-1) [5, 6] [24, 32] (116, 37) (60, 0) (80, 37))
          ]))
        (RowTree.branch
          (RowTree.leaf [
            (1775604224030027484847527121447323177456073880707618051613182994492979847860, .ind (-1) [1, 8] [54] (92, 8) (13, 0) (82, 56)),
            (686174526224696612408572805932551706274195028153630009485427395235954133920, .ind (-1) [1, 10] [20, 32] (111, 0) (81, 0) (81, 67)),
            (6450822451136470953230861352185308924522821168426293804066460178486310362560, .ind (-1) [1, 24] [34, 4] (114, 18) (49, 0) (81, 66)),
            (96475256559605847796063758110105063269024350426309901234245932584890084120, .dist [3] 1 [44, 48] 12 1 (100, 8) (5, 0) (12, 0) (24, 31) (22, 55) (2, 0) (38, 31)),
            (469012395040150828671884843831596079615266543626876259478895225437051301840, .dist [3] 1 [36, 56] 4 1 (21, 2) (5, 0) (12, 0) (55, 43) (48, 43) (2, 0) (33, 43)),
            (19901524240744995696196841506825811035037170531133333581309076245623281570100, .ind (-1) [5, 6] [40, 48] (72, 0) (60, 0) (60, 1)),
            (16429784907550430417469539578847634510550534400766835009262838610164777572115, .dist [3] 5 [48] 40 1 (115, 12) (5, 0) (60, 0) (5, 49) (60, 1) (25, 0) (25, 49)),
            (20247320945461232324602521831174456981079278568852312107339196545405313281600, .ind (-1) [9, 10] [36, 48] (113, 0) (17, 0) (17, 55)),
            (15039420157484919899203613216483424802359302978789273809216083178213749574665, .dist [7] 5 [56] 24 1 (87, 26) (7, 0) (80, 24) (7, 1) (80, 37) (4, 24) (4, 37)),
            (2351124877296626926455952449938816061275000754585469868025689298741364557060, .dist [11] 3 [52] 4 1 (87, 3) (10, 0) (49, 1) (10, 55) (49, 44) (9, 0) (9, 55)),
            (6593383788543332259545314968183961678501844413272386954716891470258206680645, .dist [5, 6] 1 [40, 48] 8 1 (112, 0) (60, 0) (47, 0) (60, 1) (47, 1) (24, 0) (24, 1)),
            (15326338194535263731299195250287654878488982193797742973715490464478842302420, .dist [9, 10] 1 [36, 48] 4 1 (112, 0) (17, 0) (15, 0) (17, 55) (15, 55) (63, 0) (63, 55)),
            (218858896760427329965599923772200571781858328878122437907332806618351926234, .move [27] [17, 10] [3, 24] [9, 18] false (51, 0) (9, 0) (82, 0) (69, 0) (9, 4) (76, 0) (89, 0) (111, 0) (112, 0))
          ])
          (RowTree.leaf [
            (310443903849649730509596416521142212085758806255799074663370287553047635826, .move [27] [3, 24] [9, 18] [17, 10] false (9, 0) (9, 4) (82, 0) (69, 0) (51, 0) (89, 0) (89, 4) (112, 0) (112, 4)),
            (2351195424492541289342697345261677837154821349669487761419430885516893040, .move [31] [25, 6] [43, 52] [45, 50] true (45, 31) (45, 29) (3, 0) (38, 13) (58, 48) (97, 35) (97, 33) (46, 40) (46, 28)),
            (64988378014977599909028952215645349335559915775478703345762949550789672480, .move [63] [57, 6] [11, 52] [13, 50] true (11, 0) (11, 12) (85, 0) (91, 57) (94, 48) (44, 59) (44, 57) (51, 0) (51, 12)),
            (2485699238764332583586430853844033284595312713107878225791616593511574008820, .move [63] [53, 10] [51, 12] [57, 6] false (93, 7) (94, 48) (85, 0) (16, 48) (93, 5) (93, 60) (84, 48) (113, 7) (114, 48)),
            (4540001640884751553263300202689953609196061443771534393670688525273427840, .move [63] [53, 10] [19, 44] [25, 38] true (11, 4) (11, 1) (85, 0) (90, 5) (93, 5) (42, 23) (42, 1) (51, 4) (51, 1)),
            (5591673482949011755732917119793623021299555896855397085025736746380100395070, .move [63] [53, 10] [7, 56] [13, 50] true (8, 0) (11, 12) (85, 0) (87, 1) (93, 5) (35, 1) (40, 12) (52, 0) (51, 12)),
            (1305716591016594374847207979951941839054691952213661004253727680060385900640, .move [3, 60] [3, 36, 24] [3, 12, 48] [3, 20, 40] false (103, 0) (103, 4) (94, 0) (104, 0) (103, 6) (86, 0) (86, 4) (115, 0) (115, 4)),
            (12794223663768667727407988112900005400098215175029261594685751996407580893380, .move [9, 54] [9, 34, 20] [9, 6, 48] [9, 18, 36] false (103, 48) (108, 0) (93, 0) (98, 0) (108, 2) (85, 48) (95, 0) (116, 0) (117, 0)),
            (1107560861356854022374454830888295184805144657456052304001967843906313710560, .move [1, 2, 60] [1, 2, 36, 24] [1, 2, 12, 48] [1, 2, 20, 40] false (114, 0) (114, 4) (33, 0) (76, 0) (114, 6) (107, 0) (107, 4) (118, 0) (118, 4)),
            (192969101782723551503748387943312697758947799511542854337542860335171439900, .move [1, 54, 8] [1, 34, 20, 8] [1, 6, 8, 48] [1, 18, 36, 8] false (36, 0) (111, 8) (92, 8) (77, 8) (111, 10) (98, 0) (99, 8) (119, 8) (120, 8)),
            (2936533341623706905198463564274231459122885717451215654446699892364755425460, .move [9, 10, 60] [9, 10, 12, 48] [33, 34, 20, 40] [17, 18, 36, 24] false (98, 31) (98, 42) (16, 0) (112, 0) (104, 49) (105, 31) (105, 42) (121, 2) (121, 0)),
            (1918381111688958602187906248243015291994092634296751352091226339123733920, .move [53, 54, 56] [5, 6, 8, 48] [17, 18, 36, 56] [33, 34, 20, 56] true (28, 67) (28, 55) (23, 16) (78, 1) (116, 1) (110, 67) (110, 55) (75, 18) (75, 16)),
            (5221530241215173088925772897664553785235831369556575743054816526708678843650, .move [53, 54, 24] [17, 18, 36, 24] [5, 6, 40, 48] [33, 34, 20, 24] true (72, 0) (113, 6) (115, 18) (112, 0) (98, 42) (102, 0) (106, 6) (109, 18) (108, 18)),
            (420119558608385120666249995861804503817632654956616935426042509324335120, .move [25, 26, 44] [17, 18, 36, 8] [41, 42, 44, 48] [33, 34, 20, 56] true (31, 25) (28, 55) (38, 67) (78, 1) (110, 19) (103, 25) (110, 55) (79, 67) (81, 67))
          ]))))

theorem cert2_verified :
    verifyPairCert 2 6 7 131 20 pairPerms6Trie cert2EReps cert2QReps
      cert2OidEmpty cert2OidOne cert2Rows = true := rfl

/-! ## `CERT3` (`p = 3, n = 6, b = 133/10`, 856 rows) -/

def cert3OidEmpty : Nat := 0
def cert3OidOne : Nat := 1
def cert3ERepsP0 : BitTrie (List Nat) :=
  (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some []) .empty .empty) .empty) (.node none (.node (some [163, 165, 171, 189]) .empty .empty) .empty)) (.node none (.node none (.node (some [82, 165, 171, 351]) .empty .empty) .empty) (.node none (.node (some [28, 543, 549, 567]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [28, 66]) .empty .empty) .empty) (.node none (.node (some [7, 171, 432]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 252, 513, 567]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [7, 468]) .empty .empty) .empty) (.node none (.node (some [19, 39]) .empty .empty) .empty)) (.node none (.node none (.node (some [424, 588, 351]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [367]) .empty .empty) .empty) (.node none (.node (some [1, 3, 90, 432]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 9, 513, 567]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [1, 714]) .empty .empty) .empty) (.node none (.node (some [28, 363]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 174, 189]) .empty .empty) .empty) (.node none (.node (some [19, 21, 513, 567]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [55, 363]) .empty .empty) .empty) (.node none (.node (some [55, 309, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [163, 165, 576, 189]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [1, 27]) .empty .empty) .empty) (.node none (.node (some [1, 156, 243]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 120, 243]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [4, 549, 567]) .empty .empty) .empty) (.node none (.node (some [7, 414, 189]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 57, 63, 567]) .empty .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [1, 189]) .empty .empty) .empty) (.node none (.node (some [1, 372]) .empty .empty) .empty)) (.node none (.node none (.node (some [19, 120]) .empty .empty) .empty) (.node none (.node (some [28, 84, 603]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [31, 495, 567]) .empty .empty) .empty) (.node none (.node (some [19, 291, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 9, 27, 324]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [55, 165]) .empty .empty) .empty) (.node none (.node (some [268, 513, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 12, 189]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [28, 30, 63]) .empty .empty) .empty) (.node none (.node (some [82, 84, 90, 594]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 30, 36, 324]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [13]) .empty .empty) .empty) (.node none (.node (some [259, 270, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 705, 711]) .empty .empty) .empty) (.node none (.node (some [217, 381, 441]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [94, 189]) .empty .empty) .empty) (.node none (.node (some [1, 3, 63, 324]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 12, 27, 324]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [55, 255, 567]) .empty .empty) .empty) (.node none (.node (some [19, 93, 351]) .empty .empty) .empty)) (.node none (.node none (.node (some [112, 225]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [217, 219, 225]) .empty .empty) .empty) (.node none (.node (some [1, 21, 27, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 489, 513, 567]) .empty .empty) .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [1, 39]) .empty .empty) .empty) (.node none (.node (some [1, 84, 171, 108]) .empty .empty) .empty)) (.node none (.node none (.node (some [55, 489, 495, 567]) .empty .empty) .empty) (.node none (.node (some [1, 12, 27, 567]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [28, 30]) .empty .empty) .empty) (.node none (.node (some [19, 183, 351]) .empty .empty) .empty)) (.node none (.node none (.node (some [82, 165, 171, 189]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [28, 84]) .empty .empty) .empty) (.node none (.node (some [19, 102, 351]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 351]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [4, 270, 324]) .empty .empty) .empty) (.node none (.node (some [163, 165, 171, 594]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 12, 513, 567]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [4, 117]) .empty .empty) .empty) (.node none (.node (some [4, 360]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 360]) .empty .empty) .empty) (.node none (.node (some [28, 489, 495, 567]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [28, 84, 252]) .empty .empty) .empty) (.node none (.node (some [28, 336]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 246, 252, 513, 567]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [4, 63, 324]) .empty .empty) .empty) (.node none (.node (some [7, 36]) .empty .empty) .empty)) (.node none (.node none (.node (some [85, 351]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [28, 30, 36]) .empty .empty) .empty) (.node none (.node (some [55, 57, 549, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 21, 513, 567]) .empty .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [1, 390]) .empty .empty) .empty) (.node none (.node (some [1, 12]) .empty .empty) .empty)) (.node none (.node none (.node (some [28, 30, 684]) .empty .empty) .empty) (.node none (.node (some [1, 3, 9, 27, 567]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [28, 30, 657]) .empty .empty) .empty) (.node none (.node (some [28, 525, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 255, 513, 567]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [1, 3]) .empty .empty) .empty) (.node none (.node (some [28, 39]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 21, 432]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [4, 171, 189]) .empty .empty) .empty) (.node none (.node (some [4, 495, 513, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 165, 171, 189]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [7, 351]) .empty .empty) .empty) (.node none (.node (some [256, 513, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 468]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [55, 282, 567]) .empty .empty) .empty) (.node none (.node (some [1, 3, 27, 324]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 432]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [19, 66]) .empty .empty) .empty) (.node none (.node (some [55, 66]) .empty .empty) .empty)) (.node none (.node none (.node (some [19, 228]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [82, 84, 90, 189]) .empty .empty) .empty) (.node none (.node (some [499, 513, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [82, 84, 171, 189]) .empty .empty) .empty) .empty)))))))

def cert3ERepsP1 : BitTrie (List Nat) :=
  (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [28]) .empty .empty) .empty) (.node none (.node (some [1, 3, 171, 189, 243]) .empty .empty) .empty)) (.node none (.node none (.node (some [109, 111, 117]) .empty .empty) .empty) (.node none (.node (some [163, 165, 171, 351]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [7, 90, 351]) .empty .empty) .empty) (.node none (.node (some [163, 174, 432]) .empty .empty) .empty)) (.node none (.node none (.node (some [82, 84, 90, 351]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [13, 351]) .empty .empty) .empty) (.node none (.node (some [85, 333, 189]) .empty .empty) .empty)) (.node none (.node none (.node (some [82, 246, 657, 351]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [85, 171, 432]) .empty .empty) .empty) (.node none (.node (some [1, 264, 513, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 9, 27, 81]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [55]) .empty .empty) .empty) (.node none (.node (some [1, 3, 387]) .empty .empty) .empty)) (.node none (.node none (.node (some [256, 270, 324]) .empty .empty) .empty) (.node none (.node (some [28, 30, 387]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [55, 525, 567]) .empty .empty) .empty) (.node none (.node (some [55, 390]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 498, 513, 567]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [1, 12, 27]) .empty .empty) .empty) (.node none (.node (some [28, 687]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 228, 243]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [1, 3, 549, 567]) .empty .empty) .empty) (.node none (.node (some [1, 3, 36, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [7, 171, 189]) .empty .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [121]) .empty .empty) .empty) (.node none (.node (some [394]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 165, 171, 351]) .empty .empty) .empty) (.node none (.node (some [1, 30, 90, 243]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [97, 351]) .empty .empty) .empty) (.node none (.node (some [4, 90, 351]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 90, 189]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [55, 336]) .empty .empty) .empty) (.node none (.node (some [94, 594]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 12, 351]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [82, 84, 171, 351]) .empty .empty) .empty) (.node none (.node (some [28, 30, 333]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 84, 90, 351]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [4, 351]) .empty .empty) .empty) (.node none (.node (some [4, 711]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 711]) .empty .empty) .empty) (.node none (.node (some [1, 57, 171, 243]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [28, 714]) .empty .empty) .empty) (.node none (.node (some [1, 3, 27, 81]) .empty .empty) .empty)) (.node none (.node none (.node (some [82, 174, 351]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [166, 189]) .empty .empty) .empty) (.node none (.node (some [94, 432]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 174, 432]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [163, 165, 171, 432]) .empty .empty) .empty) (.node none (.node (some [19, 318, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 255, 270, 567]) .empty .empty) .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [112]) .empty .empty) .empty) (.node none (.node (some [67]) .empty .empty) .empty)) (.node none (.node none (.node (some [55, 246, 252, 567]) .empty .empty) .empty) (.node none (.node (some [19, 264, 270, 324]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [4, 36]) .empty .empty) .empty) (.node none (.node (some [58, 711]) .empty .empty) .empty)) (.node none (.node none (.node (some [244, 246, 495, 270, 324]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [220]) .empty .empty) .empty) (.node none (.node (some [175, 351]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 351]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [10, 12]) .empty .empty) .empty) (.node none (.node (some [10, 255, 513, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 174, 189, 243]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [4, 189]) .empty .empty) .empty) (.node none (.node (some [256, 270, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [19, 363]) .empty .empty) .empty) (.node none (.node (some [1, 246, 252, 270, 324]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [154, 318]) .empty .empty) .empty) (.node none (.node (some [19, 399]) .empty .empty) .empty)) (.node none (.node none (.node (some [10, 12, 513, 567]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [19, 21]) .empty .empty) .empty) (.node none (.node (some [82, 93, 351]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 39, 567]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [4, 252, 513, 567]) .empty .empty) .empty) (.node none (.node (some [28, 516, 522, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 408, 414, 189]) .empty .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [133]) .empty .empty) .empty) (.node none (.node (some [148]) .empty .empty) .empty)) (.node none (.node none (.node (some [19, 237]) .empty .empty) .empty) (.node none (.node (some [1, 3, 63, 81, 243]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [82, 84, 189]) .empty .empty) .empty) (.node none (.node (some [19, 471]) .empty .empty) .empty)) (.node none (.node none (.node (some [163, 165, 414, 189]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [1, 108]) .empty .empty) .empty) (.node none (.node (some [4, 432]) .empty .empty) .empty)) (.node none (.node none (.node (some [7, 432]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [1, 3, 171, 189]) .empty .empty) .empty) (.node none (.node (some [1, 57, 63]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 57, 63, 324]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [40]) .empty .empty) .empty) (.node none (.node (some [7, 387]) .empty .empty) .empty)) (.node none (.node none (.node (some [19, 480]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [19, 372]) .empty .empty) .empty) (.node none (.node (some [10, 12, 351]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 225, 243]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [7, 549, 567]) .empty .empty) .empty) (.node none (.node (some [4, 468]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 309, 567]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [28, 57, 63]) .empty .empty) .empty) (.node none (.node (some [82, 84, 333, 189]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 9, 270, 324]) .empty .empty) .empty) .empty)))))))

def cert3ERepsP2 : BitTrie (List Nat) :=
  (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [1]) .empty .empty) .empty) (.node none (.node (some [1, 3, 90, 189, 243]) .empty .empty) .empty)) (.node none (.node none (.node (some [19, 93, 189]) .empty .empty) .empty) (.node none (.node (some [19, 507, 513, 567]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [31, 63]) .empty .empty) .empty) (.node none (.node (some [19, 174, 351]) .empty .empty) .empty)) (.node none (.node none (.node (some [82, 84, 351]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [16]) .empty .empty) .empty) (.node none (.node (some [1, 3, 63]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 36]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [1, 228]) .empty .empty) .empty) (.node none (.node (some [82, 84, 90, 432]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 9, 27, 81, 243]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [4]) .empty .empty) .empty) (.node none (.node (some [1, 12, 108]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 255, 270, 324]) .empty .empty) .empty) (.node none (.node (some [244, 246, 252, 270, 324]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [28, 426]) .empty .empty) .empty) (.node none (.node (some [55, 165, 468]) .empty .empty) .empty)) (.node none (.node none (.node (some [82, 84, 576, 189]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [1, 3, 27]) .empty .empty) .empty) (.node none (.node (some [82, 84, 432]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 93, 189]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [7, 513, 567]) .empty .empty) .empty) (.node none (.node (some [19, 498, 513, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 543, 549, 567]) .empty .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [1, 363]) .empty .empty) .empty) (.node none (.node (some [403]) .empty .empty) .empty)) (.node none (.node none (.node (some [19, 129]) .empty .empty) .empty) (.node none (.node (some [28, 219, 549]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [43]) .empty .empty) .empty) (.node none (.node (some [352, 471]) .empty .empty) .empty)) (.node none (.node none (.node (some [19, 264, 270, 567]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [55, 660]) .empty .empty) .empty) (.node none (.node (some [1, 354, 711]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 21, 351]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [82, 165, 108]) .empty .empty) .empty) (.node none (.node (some [82, 84, 657, 189]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 30, 36, 567]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [7, 63]) .empty .empty) .empty) (.node none (.node (some [1, 21]) .empty .empty) .empty)) (.node none (.node none (.node (some [19, 714]) .empty .empty) .empty) (.node none (.node (some [55, 165, 495]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [28, 309, 567]) .empty .empty) .empty) (.node none (.node (some [1, 3, 270, 324]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 84, 171, 108, 243]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [55, 498, 567]) .empty .empty) .empty) (.node none (.node (some [19, 102, 432]) .empty .empty) .empty)) (.node none (.node none (.node (some [166, 432]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [1, 30, 36]) .empty .empty) .empty) (.node none (.node (some [4, 252, 270, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [109, 111, 225]) .empty .empty) .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [1, 120]) .empty .empty) .empty) (.node none (.node (some [1, 66]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 111, 117]) .empty .empty) .empty) (.node none (.node (some [28, 282, 567]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [4, 90, 189]) .empty .empty) .empty) (.node none (.node (some [28, 30, 360]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 165, 171, 432]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [28, 660]) .empty .empty) .empty) (.node none (.node (some [1, 513, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 354]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [1, 3, 9, 108]) .empty .empty) .empty) (.node none (.node (some [10, 498, 513, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 219, 225]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [58]) .empty .empty) .empty) (.node none (.node (some [94, 108]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 117, 243]) .empty .empty) .empty) (.node none (.node (some [19, 264, 513, 567]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [19, 426, 189]) .empty .empty) .empty) (.node none (.node (some [7, 711]) .empty .empty) .empty)) (.node none (.node none (.node (some [19, 309, 567]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [4, 513, 567]) .empty .empty) .empty) (.node none (.node (some [85, 171, 351]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 66, 324]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [55, 57, 63]) .empty .empty) .empty) (.node none (.node (some [1, 3, 171, 432]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 246, 513, 567]) .empty .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [1, 471]) .empty .empty) .empty) (.node none (.node (some [94, 351]) .empty .empty) .empty)) (.node none (.node none (.node (some [19, 102, 189]) .empty .empty) .empty) (.node none (.node (some [1, 3, 36, 81, 243]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [1, 3, 117]) .empty .empty) .empty) (.node none (.node (some [28, 165, 495]) .empty .empty) .empty)) (.node none (.node none (.node (some [85, 414, 189]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [1, 3, 108]) .empty .empty) .empty) (.node none (.node (some [4, 90, 432]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 462, 468]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [4, 279, 567]) .empty .empty) .empty) (.node none (.node (some [163, 165, 333, 189]) .empty .empty) .empty)) (.node none (.node none (.node (some [85, 171, 189]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [7, 360]) .empty .empty) .empty) (.node none (.node (some [259, 513, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [28, 246, 252, 567]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [364]) .empty .empty) .empty) (.node none (.node (some [82, 84, 171, 432]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 225]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [19, 48]) .empty .empty) .empty) (.node none (.node (some [7, 225]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 513, 567]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [85, 576, 189]) .empty .empty) .empty) (.node none (.node (some [1, 300, 306, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 246, 495, 513, 567]) .empty .empty) .empty) .empty)))))))

def cert3ERepsP3 : BitTrie (List Nat) :=
  (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [31]) .empty .empty) .empty) (.node none (.node (some [28, 30, 495, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [19, 255, 513, 567]) .empty .empty) .empty) (.node none (.node (some [4, 171, 432]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [4, 171, 351]) .empty .empty) .empty) (.node none (.node (some [4, 306, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [244, 246, 252, 513, 567]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [13, 432]) .empty .empty) .empty) (.node none (.node (some [166, 657, 189]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 30]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [1, 3, 9]) .empty .empty) .empty) (.node none (.node (some [136, 138, 144]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 12, 270, 324]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [4, 63]) .empty .empty) .empty) (.node none (.node (some [1, 270, 324]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 282, 567]) .empty .empty) .empty) (.node none (.node (some [1, 165, 171, 189, 243]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [142]) .empty .empty) .empty) (.node none (.node (some [55, 111, 279]) .empty .empty) .empty)) (.node none (.node none (.node (some [166, 576, 189]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [4, 108]) .empty .empty) .empty) (.node none (.node (some [28, 30, 711]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 39, 324]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [1, 3, 9, 189]) .empty .empty) .empty) (.node none (.node (some [19, 183, 189]) .empty .empty) .empty)) (.node none (.node none (.node (some [19, 174, 189]) .empty .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [124]) .empty .empty) .empty) (.node none (.node (some [715]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 171, 351]) .empty .empty) .empty) (.node none (.node (some [28, 246, 495, 324]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [1, 93, 351]) .empty .empty) .empty) (.node none (.node (some [31, 306, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 252, 270, 567]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [58, 657]) .empty .empty) .empty) (.node none (.node (some [106, 432]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 354, 360]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [55, 246, 495, 324]) .empty .empty) .empty) (.node none (.node (some [55, 57, 657]) .empty .empty) .empty)) (.node none (.node none (.node (some [7, 90, 189]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [7, 117]) .empty .empty) .empty) (.node none (.node (some [1, 21, 27]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 9, 351]) .empty .empty) .empty) (.node none (.node (some [4, 36, 324]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [55, 687]) .empty .empty) .empty) (.node none (.node (some [1, 3, 27, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 9, 432]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [7, 189]) .empty .empty) .empty) (.node none (.node (some [58, 360]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 552, 567]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [1, 3, 9, 27]) .empty .empty) .empty) (.node none (.node (some [271, 516, 522, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 246, 252, 270, 567]) .empty .empty) .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [7]) .empty .empty) .empty) (.node none (.node (some [376]) .empty .empty) .empty)) (.node none (.node none (.node (some [55, 57, 360]) .empty .empty) .empty) (.node none (.node (some [1, 93, 189, 243]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [55, 57]) .empty .empty) .empty) (.node none (.node (some [352, 354, 468]) .empty .empty) .empty)) (.node none (.node none (.node (some [55, 57, 387]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [31, 333]) .empty .empty) .empty) (.node none (.node (some [106, 351]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 705]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [109, 219, 225]) .empty .empty) .empty) (.node none (.node (some [16, 513, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 84, 90, 189]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [4, 225]) .empty .empty) .empty) (.node none (.node (some [4, 387]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 414, 189]) .empty .empty) .empty) (.node none (.node (some [28, 30, 252, 567]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [163, 165, 189]) .empty .empty) .empty) (.node none (.node (some [1, 12, 432]) .empty .empty) .empty)) (.node none (.node none (.node (some [244, 246, 252, 270, 567]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [85, 189]) .empty .empty) .empty) (.node none (.node (some [7, 171, 351]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 174, 351]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [7, 495, 513, 567]) .empty .empty) .empty) (.node none (.node (some [1, 21, 189]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3, 495, 513, 567]) .empty .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [229]) .empty .empty) .empty) (.node none (.node (some [1, 432]) .empty .empty) .empty)) (.node none (.node none (.node (some [28, 30, 279, 567]) .empty .empty) .empty) (.node none (.node (some [487, 489, 495, 513, 567]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [175, 189]) .empty .empty) .empty) (.node none (.node (some [19, 552, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 489, 495, 513, 567]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [1, 3, 189]) .empty .empty) .empty) (.node none (.node (some [7, 90, 432]) .empty .empty) .empty)) (.node none (.node none (.node (some [106, 189]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [1, 3, 279, 567]) .empty .empty) .empty) (.node none (.node (some [1, 3, 90, 351]) .empty .empty) .empty)) (.node none (.node none (.node (some [163, 165, 432]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [52]) .empty .empty) .empty) (.node none (.node (some [19, 723]) .empty .empty) .empty)) (.node none (.node none (.node (some [31, 360]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [1, 417, 189]) .empty .empty) .empty) (.node none (.node (some [1, 3, 306, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 84, 189]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [4, 414, 189]) .empty .empty) .empty) (.node none (.node (some [19, 174, 432]) .empty .empty) .empty)) (.node none (.node none (.node (some [7, 252, 513, 567]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [19, 75]) .empty .empty) .empty) (.node none (.node (some [7, 36, 567]) .empty .empty) .empty)) (.node none (.node none (.node (some [82, 84, 90, 108]) .empty .empty) .empty) .empty)))))))

def cert3EReps : BitTrie (List Nat) := (.node none (.node none cert3ERepsP0 cert3ERepsP2) (.node none cert3ERepsP1 cert3ERepsP3))

def cert3QRepsP0 : BitTrie (List Nat × List Nat) :=
  (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some ([], [1])) .empty .empty) (.node (some ([19, 102, 189], [163, 3, 171, 189])) .empty .empty)) (.node none (.node (some ([19, 21], [19, 21, 108])) .empty .empty) .empty)) (.node none (.node none (.node (some ([58], [4, 27])) .empty .empty) .empty) (.node none (.node (some ([85, 171, 351], [163, 165, 171, 351])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([7], [37, 39])) .empty .empty) .empty) (.node none (.node (some ([166, 189], [166, 171, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([403], [55, 660])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 270, 324], [1, 3, 27, 81, 243])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([229], [463, 495])) .empty .empty) .empty) (.node none (.node (some ([163, 165, 432], [163, 165, 171, 432])) .empty .empty) .empty)) (.node none (.node none (.node (some ([352, 471], [352, 111, 360])) .empty .empty) .empty) (.node none (.node (some ([28, 714], [28, 30, 684])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([28], [28, 66])) .empty .empty) .empty) (.node none (.node (some ([94, 189], [19, 102, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([28, 30, 63], [325, 327, 657, 675])) .empty .empty) .empty) (.node none (.node (some ([163, 165, 171, 432], [163, 165, 171, 189, 243])) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some ([1], [1, 189])) .empty .empty) (.node (some ([55, 246, 252, 567], [244, 246, 252, 270, 567])) .empty .empty)) (.node none (.node (some ([82, 84, 432], [82, 84, 90, 432])) .empty .empty) .empty)) (.node none (.node none (.node (some ([121], [1, 120])) .empty .empty) .empty) (.node none (.node (some ([28, 39], [1, 12, 27])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([106, 351], [268, 513, 567])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 225], [1, 3, 495, 594])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 351], [1, 3, 513, 567])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 171, 432], [1, 3, 9, 270, 81])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([4, 387], [379, 678, 387])) .empty .empty) .empty) (.node none (.node (some ([19, 75], [649, 705, 657])) .empty .empty) .empty)) (.node none (.node none (.node (some ([19, 714], [703, 3, 711])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 9, 27], [1, 3, 9, 27, 324])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([58, 360], [328, 9, 351])) .empty .empty) .empty) (.node none (.node (some ([7, 387], [649, 651, 387])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 711], [1, 3, 306, 567])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 90, 189], [1, 3, 252, 513, 567])) .empty .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some ([394], [340, 27])) .empty .empty) (.node (some ([28, 543, 549, 567], [244, 246, 252, 513, 567])) .empty .empty)) (.node none (.node (some ([4, 513, 567], [262, 498, 513, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([175, 189], [1, 174, 189])) .empty .empty) .empty) (.node none (.node (some ([1, 174, 351], [1, 12, 270, 81])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([7], [7, 351])) .empty .empty) .empty) (.node none (.node (some ([19, 102, 432], [163, 3, 171, 432])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 108], [1, 3, 27, 81])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 9, 108], [1, 3, 9, 108, 243])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([1, 3], [1, 3, 351])) .empty .empty) .empty) (.node none (.node (some ([19, 39], [19, 12, 27])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 228], [1, 552, 567])) .empty .empty) .empty) (.node none (.node (some ([55, 309, 567], [1, 255, 27, 567])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([19, 39], [19, 660, 351])) .empty .empty) .empty) (.node none (.node (some ([19, 723], [19, 318, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([4, 189], [4, 27, 81])) .empty .empty) .empty) (.node none (.node (some ([82, 84, 657, 189], [244, 246, 252, 513, 567])) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some ([1], [1, 432])) .empty .empty) (.node (some ([55, 165, 495], [1, 165, 495, 27])) .empty .empty)) (.node none (.node (some ([28, 30, 657], [82, 84, 657, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([121], [40, 81])) .empty .empty) .empty) (.node none (.node (some ([166, 432], [166, 189, 243])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([4, 432], [4, 90, 432])) .empty .empty) .empty) (.node none (.node (some ([7, 189], [7, 90, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 270, 324], [1, 27, 81, 243])) .empty .empty) .empty) (.node none (.node (some ([28, 30, 36], [82, 84, 90, 189])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([1, 189], [1, 189, 243])) .empty .empty) .empty) (.node none (.node (some ([4, 549, 567], [4, 63, 81, 243])) .empty .empty) .empty)) (.node none (.node none (.node (some ([28, 336], [649, 336, 351])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 171, 189], [1, 3, 495, 513, 567])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([55, 687], [1, 660, 27])) .empty .empty) .empty) (.node none (.node (some ([82, 174, 351], [82, 84, 90, 351])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 513, 567], [1, 3, 513, 567])) .empty .empty) .empty) (.node none (.node (some ([82, 165, 171, 351], [244, 489, 495, 513, 567])) .empty .empty) .empty))))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some ([67], [1, 66])) .empty .empty) (.node (some ([1, 408, 414, 189], [1, 246, 252, 27, 81])) .empty .empty)) (.node none (.node (some ([1, 513, 567], [1, 255, 513, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([58], [58, 63])) .empty .empty) .empty) (.node none (.node (some ([85, 351], [247, 513, 567])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([19, 129], [487, 597, 495])) .empty .empty) .empty) (.node none (.node (some ([1, 39, 567], [1, 255, 513, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 9], [1, 3, 9, 189])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 513, 567], [1, 3, 495, 513, 567])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([1, 108], [1, 12, 108])) .empty .empty) .empty) (.node none (.node (some ([31, 495, 567], [271, 489, 495, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([19, 471], [19, 228, 243])) .empty .empty) .empty) (.node none (.node (some ([55, 57, 360], [325, 327, 9, 351])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([31, 333], [652, 333, 351])) .empty .empty) .empty) (.node none (.node (some ([28, 30, 333], [82, 84, 333, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([4, 117], [4, 9, 108])) .empty .empty) .empty) (.node none (.node (some ([19, 21, 513, 567], [244, 246, 252, 513, 567])) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some ([31], [652, 351])) .empty .empty) (.node (some ([1, 30, 90, 243], [1, 3, 90, 27, 243])) .empty .empty)) (.node none (.node (some ([28, 30], [82, 84, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 363], [1, 417, 189])) .empty .empty) .empty) (.node none (.node (some ([163, 174, 432], [163, 3, 171, 432])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([16], [1, 21])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 225], [1, 3, 549, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 432], [1, 3, 27, 567])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 306, 567], [1, 3, 252, 27, 567])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([7], [1, 3])) .empty .empty) .empty) (.node none (.node (some ([19, 66], [28, 30, 36])) .empty .empty) .empty)) (.node none (.node none (.node (some ([55, 390], [55, 165, 468])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 9, 108], [1, 3, 9, 27, 81])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([4, 468], [4, 225, 243])) .empty .empty) .empty) (.node none (.node (some ([19, 480], [19, 21, 594])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 468], [1, 3, 9, 594])) .empty .empty) .empty) (.node none (.node (some ([163, 165, 189], [163, 165, 171, 189])) .empty .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some ([], [4])) .empty .empty) (.node (some ([1, 3, 414, 189], [1, 3, 171, 189, 243])) .empty .empty)) (.node none (.node (some ([1, 30, 36], [1, 3, 9, 27])) .empty .empty) .empty)) (.node none (.node none (.node (some ([58, 711], [166, 576, 189])) .empty .empty) .empty) (.node none (.node (some ([19, 174, 351], [19, 498, 513, 567])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([175, 351], [13, 270, 81])) .empty .empty) .empty) (.node none (.node (some ([19, 183, 189], [487, 651, 495, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 21, 27], [1, 21, 27, 81])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 90, 351], [1, 3, 252, 513, 567])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([4], [10, 21])) .empty .empty) .empty) (.node none (.node (some ([19, 102, 432], [1, 84, 9, 432])) .empty .empty) .empty)) (.node none (.node none (.node (some ([19, 714], [19, 309, 567])) .empty .empty) .empty) (.node none (.node (some ([154, 318], [82, 246, 36])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([94, 432], [19, 102, 432])) .empty .empty) .empty) (.node none (.node (some ([106, 189], [1, 174, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([4, 414, 189], [406, 570, 414, 189])) .empty .empty) .empty) (.node none (.node (some ([28, 30, 387], [82, 84, 252, 189])) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some ([], [31])) .empty .empty) (.node (some ([1, 3, 9, 270, 324], [1, 3, 9, 27, 81, 243])) .empty .empty)) (.node none (.node (some ([55, 57], [1, 3, 27])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 363], [1, 12, 351])) .empty .empty) .empty) (.node none (.node (some ([28, 84, 252], [649, 84, 252, 351])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([28, 687], [1, 660, 27])) .empty .empty) .empty) (.node none (.node (some ([1, 21, 351], [1, 3, 9, 351])) .empty .empty) .empty)) (.node none (.node none (.node (some ([10, 12], [55, 57, 36])) .empty .empty) .empty) (.node none (.node (some ([163, 165, 171, 189], [487, 489, 495, 513, 567])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([7], [19, 21])) .empty .empty) .empty) (.node none (.node (some ([163, 165, 189], [163, 165, 333, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([7, 711], [7, 9, 351])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 9, 351], [1, 3, 9, 513, 567])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([58], [19, 66])) .empty .empty) .empty) (.node none (.node (some ([31, 63], [4, 9, 27])) .empty .empty) .empty)) (.node none (.node none (.node (some ([109, 111, 117], [244, 246, 252, 594])) .empty .empty) .empty) (.node none (.node (some ([28, 30, 495, 567], [28, 30, 9, 81, 243])) .empty .empty) .empty))))))))

def cert3QRepsP1 : BitTrie (List Nat × List Nat) :=
  (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some ([1], [1, 3])) .empty .empty) (.node (some ([1, 408, 414, 189], [1, 165, 171, 189, 243])) .empty .empty)) (.node none (.node (some ([1, 513, 567], [1, 12, 513, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([4, 225], [4, 9, 108])) .empty .empty) .empty) (.node none (.node (some ([85, 171, 432], [163, 165, 171, 432])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([85, 189], [85, 333, 189])) .empty .empty) .empty) (.node none (.node (some ([1, 219, 225], [1, 489, 495, 594])) .empty .empty) .empty)) (.node none (.node none (.node (some ([715], [19, 723])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 117, 243], [1, 3, 36, 81, 243])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([], [58])) .empty .empty) .empty) (.node none (.node (some ([55, 57], [163, 165, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([106, 189], [244, 417, 189])) .empty .empty) .empty) (.node none (.node (some ([28, 309, 567], [28, 30, 279, 567])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([7, 36], [7, 657, 351])) .empty .empty) .empty) (.node none (.node (some ([31, 306, 567], [298, 543, 306, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([4, 63, 324], [4, 9, 27, 324])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 9, 189], [1, 3, 9, 270, 324])) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some ([148], [580, 513])) .empty .empty) (.node (some ([19, 309, 567], [55, 246, 63, 567])) .empty .empty)) (.node none (.node (some ([28, 30], [28, 30, 63])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 120], [1, 3, 117])) .empty .empty) .empty) (.node none (.node (some ([4, 90, 432], [4, 9, 270, 81])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([16], [10, 3])) .empty .empty) .empty) (.node none (.node (some ([19, 228], [1, 219, 9])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 360], [1, 3, 9, 351])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 549, 567], [1, 3, 495, 27, 567])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([4, 711], [352, 705, 711])) .empty .empty) .empty) (.node none (.node (some ([19, 66], [55, 3, 63])) .empty .empty) .empty)) (.node none (.node none (.node (some ([19, 237], [595, 489, 603])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 9, 27], [1, 3, 9, 27, 567])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([55, 66], [325, 336, 351])) .empty .empty) .empty) (.node none (.node (some ([7, 36, 567], [541, 543, 36, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 432], [1, 3, 90, 432])) .empty .empty) .empty) (.node none (.node (some ([163, 165, 189], [163, 165, 90, 189])) .empty .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some ([403], [1, 687])) .empty .empty) (.node (some ([19, 498, 513, 567], [487, 3, 495, 513, 567])) .empty .empty)) (.node none (.node (some ([19, 21], [19, 21, 432])) .empty .empty) .empty)) (.node none (.node none (.node (some ([67], [19, 75])) .empty .empty) .empty) (.node none (.node (some ([19, 174, 351], [19, 12, 270, 81])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([19, 237], [19, 264, 351])) .empty .empty) .empty) (.node none (.node (some ([19, 129], [1, 111, 9])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 108], [1, 3, 270, 567])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 27, 81], [1, 3, 252, 27, 81])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([1, 3], [1, 3, 432])) .empty .empty) .empty) (.node none (.node (some ([85, 333, 189], [490, 9, 270, 324])) .empty .empty) .empty)) (.node none (.node none (.node (some ([19, 228], [19, 552, 567])) .empty .empty) .empty) (.node none (.node (some ([55, 687], [163, 498, 189])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([40], [19, 48])) .empty .empty) .empty) (.node none (.node (some ([19, 309, 567], [298, 3, 306, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 12, 189], [1, 12, 27, 81])) .empty .empty) .empty) (.node none (.node (some ([1, 84, 90, 189], [1, 489, 495, 270, 324])) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some ([], [28])) .empty .empty) (.node (some ([1, 57, 171, 243], [1, 3, 171, 27, 243])) .empty .empty)) (.node none (.node (some ([28, 30], [649, 651, 351])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 363], [1, 3, 360])) .empty .empty) .empty) (.node none (.node (some ([1, 174, 432], [1, 174, 189, 243])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([7, 432], [7, 90, 432])) .empty .empty) .empty) (.node none (.node (some ([1, 21, 189], [1, 246, 252, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([10, 12], [28, 30, 63])) .empty .empty) .empty) (.node none (.node (some ([1, 246, 513, 567], [1, 246, 252, 513, 567])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([7, 360], [7, 9, 351])) .empty .empty) .empty) (.node none (.node (some ([85, 189], [247, 513, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([367], [7, 360])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 225, 243], [1, 3, 9, 108, 243])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([55], [55, 57])) .empty .empty) .empty) (.node none (.node (some ([82, 93, 351], [244, 255, 513, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([259, 513, 567], [1, 507, 513, 567])) .empty .empty) .empty) (.node none (.node (some ([163, 165, 432], [163, 165, 189, 243])) .empty .empty) .empty))))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some ([7], [7, 27])) .empty .empty) (.node (some ([1, 3, 414, 189], [1, 3, 252, 27, 81])) .empty .empty)) (.node none (.node (some ([7, 513, 567], [253, 255, 513, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([7, 225], [7, 495, 594])) .empty .empty) .empty) (.node none (.node (some ([1, 93, 351], [1, 255, 513, 567])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([1, 3], [1, 3, 63])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 117], [1, 3, 495, 351])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 9], [1, 3, 9, 432])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 225, 243], [1, 3, 63, 81, 243])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([1, 27], [1, 3, 27])) .empty .empty) .empty) (.node none (.node (some ([55, 57, 360], [163, 165, 414, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([55, 165], [55, 165, 252])) .empty .empty) .empty) (.node none (.node (some ([82, 165, 108], [82, 165, 252, 108])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([7, 117], [7, 495, 351])) .empty .empty) .empty) (.node none (.node (some ([19, 426, 189], [19, 183, 189, 243])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 117], [1, 3, 9, 108])) .empty .empty) .empty) (.node none (.node (some ([7, 513, 567], [10, 12, 513, 567])) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some ([58], [328, 351])) .empty .empty) (.node (some ([82, 246, 657, 351], [244, 246, 252, 513, 567])) .empty .empty)) (.node none (.node (some ([1, 30, 36], [1, 84, 90, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([28, 363], [82, 417, 189])) .empty .empty) .empty) (.node none (.node (some ([55, 66], [1, 12, 27])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([1, 432], [1, 27, 567])) .empty .empty) .empty) (.node none (.node (some ([7, 189], [7, 9, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 432], [1, 3, 270, 81])) .empty .empty) .empty) (.node none (.node (some ([28, 30, 36], [163, 165, 171, 108])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([1, 189], [1, 27, 81])) .empty .empty) .empty) (.node none (.node (some ([4, 549, 567], [4, 252, 513, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([364], [154, 318])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 9, 108], [1, 3, 9, 270, 567])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([106, 432], [1, 174, 432])) .empty .empty) .empty) (.node none (.node (some ([55, 57, 657], [649, 651, 657, 675])) .empty .empty) .empty)) (.node none (.node none (.node (some ([19, 21], [1, 3, 9])) .empty .empty) .empty) (.node none (.node (some ([1, 165, 171, 189], [1, 489, 495, 513, 567])) .empty .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some ([1], [1, 12])) .empty .empty) (.node (some ([10, 12, 513, 567], [244, 246, 495, 513, 567])) .empty .empty)) (.node none (.node (some ([28, 30], [28, 30, 36])) .empty .empty) .empty)) (.node none (.node none (.node (some ([67], [13, 27])) .empty .empty) .empty) (.node none (.node (some ([499, 513, 567], [19, 507, 513, 567])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([13], [19, 21])) .empty .empty) .empty) (.node none (.node (some ([19, 237], [352, 246, 360])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 282, 567], [1, 3, 279, 567])) .empty .empty) .empty) (.node none (.node (some ([55, 246, 495, 324], [1, 246, 495, 27, 324])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([1, 108], [1, 270, 567])) .empty .empty) .empty) (.node none (.node (some ([19, 48], [19, 48, 324])) .empty .empty) .empty)) (.node none (.node none (.node (some ([229], [67, 81])) .empty .empty) .empty) (.node none (.node (some ([19, 426, 189], [82, 246, 90, 189])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([40], [13, 27])) .empty .empty) .empty) (.node none (.node (some ([1, 462, 468], [1, 219, 225, 243])) .empty .empty) .empty)) (.node none (.node none (.node (some ([4, 711], [4, 225, 243])) .empty .empty) .empty) (.node none (.node (some ([28, 30, 360], [82, 84, 414, 189])) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some ([4], [4, 117])) .empty .empty) (.node (some ([1, 3, 9, 513, 567], [1, 3, 9, 27, 81, 243])) .empty .empty)) (.node none (.node (some ([55, 57, 657], [1, 3, 657, 27])) .empty .empty) .empty)) (.node none (.node none (.node (some ([28, 363], [649, 12, 351])) .empty .empty) .empty) (.node none (.node (some ([28, 282, 567], [1, 255, 27, 567])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([28], [28, 30])) .empty .empty) .empty) (.node none (.node (some ([94, 189], [4, 90, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([109, 111, 225], [487, 489, 252, 351])) .empty .empty) .empty) (.node none (.node (some ([163, 165, 171, 351], [487, 489, 495, 513, 567])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([94, 189], [256, 513, 567])) .empty .empty) .empty) (.node none (.node (some ([166, 189], [19, 174, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([376], [430, 189])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 9, 432], [1, 3, 9, 27, 567])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([7, 225], [7, 549, 567])) .empty .empty) .empty) (.node none (.node (some ([4, 171, 351], [4, 9, 270, 81])) .empty .empty) .empty)) (.node none (.node none (.node (some ([19, 21], [55, 57, 63])) .empty .empty) .empty) (.node none (.node (some ([7, 171, 189], [7, 9, 27, 81])) .empty .empty) .empty))))))))

def cert3QRepsP2 : BitTrie (List Nat × List Nat) :=
  (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some ([1], [1, 27])) .empty .empty) (.node (some ([19, 264, 513, 567], [487, 3, 495, 513, 567])) .empty .empty)) (.node none (.node (some ([136, 138, 144], [325, 327, 333, 270])) .empty .empty) .empty)) (.node none (.node none (.node (some ([58], [28, 30])) .empty .empty) .empty) (.node none (.node (some ([31, 63], [85, 171, 189])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([7], [55, 57])) .empty .empty) .empty) (.node none (.node (some ([82, 84, 189], [82, 84, 171, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 108], [1, 3, 495, 108])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 513, 567], [1, 3, 27, 81, 243])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([4], [4, 225])) .empty .empty) .empty) (.node none (.node (some ([1, 57, 63], [1, 165, 171, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([133], [1, 228])) .empty .empty) .empty) (.node none (.node (some ([28, 84, 252], [1, 84, 252, 27])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([28, 39], [649, 660, 351])) .empty .empty) .empty) (.node none (.node (some ([499, 513, 567], [1, 498, 513, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([4, 63], [4, 333, 351])) .empty .empty) .empty) (.node none (.node (some ([7, 513, 567], [244, 246, 513, 567])) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some ([], [13])) .empty .empty) (.node (some ([1, 3, 306, 567], [1, 3, 9, 513, 567])) .empty .empty)) (.node none (.node (some ([28, 30, 333], [649, 651, 333, 351])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 363], [1, 120, 243])) .empty .empty) .empty) (.node none (.node (some ([55, 66], [55, 3, 63])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([1, 432], [1, 270, 81])) .empty .empty) .empty) (.node none (.node (some ([1, 552, 567], [1, 66, 81, 243])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 711], [1, 3, 9, 351])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 549, 567], [1, 3, 63, 81, 243])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([4, 189], [4, 333, 189])) .empty .empty) .empty) (.node none (.node (some ([4, 549, 567], [4, 495, 27, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([229], [553, 567])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 9, 27], [1, 3, 9, 27, 81])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([52], [25, 27])) .empty .empty) .empty) (.node none (.node (some ([19, 399], [28, 327, 36])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 39, 324], [1, 255, 513, 324])) .empty .empty) .empty) (.node none (.node (some ([82, 165, 171, 189], [487, 246, 252, 270, 324])) .empty .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some ([715], [1, 714])) .empty .empty) (.node (some ([1, 3, 171, 432], [1, 3, 171, 189, 243])) .empty .empty)) (.node none (.node (some ([28, 30, 36], [406, 408, 414, 594])) .empty .empty) .empty)) (.node none (.node none (.node (some ([4, 711], [4, 306, 567])) .empty .empty) .empty) (.node none (.node (some ([112, 225], [217, 219, 225])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([13], [1, 12])) .empty .empty) .empty) (.node none (.node (some ([1, 417, 189], [1, 255, 27, 81])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 120, 243], [1, 3, 117, 243])) .empty .empty) .empty) (.node none (.node (some ([1, 30, 36, 324], [1, 246, 252, 513, 324])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([4], [1, 3])) .empty .empty) .empty) (.node none (.node (some ([19, 48], [1, 30, 9])) .empty .empty) .empty)) (.node none (.node none (.node (some ([229], [19, 237])) .empty .empty) .empty) (.node none (.node (some ([55, 390], [55, 57, 333])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([4, 360], [4, 414, 189])) .empty .empty) .empty) (.node none (.node (some ([55, 57, 657], [163, 165, 657, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 351], [1, 3, 9, 351])) .empty .empty) .empty) (.node none (.node (some ([82, 84, 351], [244, 246, 513, 567])) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some ([124], [361, 246])) .empty .empty) (.node (some ([1, 3, 9, 27, 324], [1, 3, 9, 27, 81, 243])) .empty .empty)) (.node none (.node (some ([1, 30, 36], [1, 651, 657, 351])) .empty .empty) .empty)) (.node none (.node none (.node (some ([19, 363], [352, 3, 360])) .empty .empty) .empty) (.node none (.node (some ([19, 174, 432], [19, 174, 189, 243])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([28], [1, 27])) .empty .empty) .empty) (.node none (.node (some ([19, 102, 189], [244, 327, 252, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([28, 30, 63], [82, 84, 171, 189])) .empty .empty) .empty) (.node none (.node (some ([82, 84, 90, 351], [244, 246, 252, 513, 567])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([7, 468], [7, 9, 594])) .empty .empty) .empty) (.node none (.node (some ([1, 93, 189], [1, 255, 513, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([19, 714], [19, 228, 243])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 27, 324], [1, 3, 9, 27, 324])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([55, 336], [55, 57, 360])) .empty .empty) .empty) (.node none (.node (some ([28, 66], [82, 174, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([19, 21], [28, 30, 36])) .empty .empty) .empty) (.node none (.node (some ([1, 165, 171, 432], [1, 165, 171, 189, 243])) .empty .empty) .empty))))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some ([376], [358, 9])) .empty .empty) (.node (some ([19, 174, 189], [82, 84, 90, 189])) .empty .empty)) (.node none (.node (some ([19, 21], [217, 219, 225])) .empty .empty) .empty)) (.node none (.node none (.node (some ([166, 432], [166, 171, 432])) .empty .empty) .empty) (.node none (.node (some ([19, 93, 351], [19, 255, 513, 567])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([7], [64, 66])) .empty .empty) .empty) (.node none (.node (some ([19, 129], [217, 3, 225])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 27], [1, 3, 9, 27])) .empty .empty) .empty) (.node none (.node (some ([82, 84, 171, 189], [244, 246, 495, 513, 567])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([1, 3], [1, 3, 108])) .empty .empty) .empty) (.node none (.node (some ([1, 57, 63], [1, 57, 63, 324])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 705], [1, 705, 711])) .empty .empty) .empty) (.node none (.node (some ([55, 363], [55, 57, 387])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([31], [31, 324])) .empty .empty) .empty) (.node none (.node (some ([19, 372], [19, 426, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([4, 279, 567], [4, 9, 270, 567])) .empty .empty) .empty) (.node none (.node (some ([268, 513, 567], [7, 495, 513, 567])) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some ([40], [661, 351])) .empty .empty) (.node (some ([28, 219, 549], [82, 84, 657, 189])) .empty .empty)) (.node none (.node (some ([82, 84, 189], [82, 84, 90, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([58, 360], [352, 678, 360])) .empty .empty) .empty) (.node none (.node (some ([4, 171, 432], [4, 9, 270, 81])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([106, 432], [106, 189, 243])) .empty .empty) .empty) (.node none (.node (some ([1, 21, 189], [1, 21, 189, 243])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 387], [1, 3, 333, 27])) .empty .empty) .empty) (.node none (.node (some ([1, 246, 513, 567], [1, 246, 495, 513, 567])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([19, 372], [1, 354, 9])) .empty .empty) .empty) (.node none (.node (some ([7, 549, 567], [7, 252, 513, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([55, 390], [55, 111, 279])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 27, 81], [1, 3, 495, 27, 81])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([55], [1, 27])) .empty .empty) .empty) (.node none (.node (some ([28, 66], [28, 30, 36])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 513, 567], [1, 27, 81, 243])) .empty .empty) .empty) (.node none (.node (some ([85, 171, 189], [163, 165, 171, 189])) .empty .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some ([1], [1, 108])) .empty .empty) (.node (some ([19, 291, 567], [244, 516, 252, 567])) .empty .empty)) (.node none (.node (some ([28, 30, 657], [649, 651, 657, 351])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 705], [1, 3, 351])) .empty .empty) .empty) (.node none (.node (some ([97, 351], [7, 90, 351])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([1, 351], [1, 513, 567])) .empty .empty) .empty) (.node none (.node (some ([19, 102, 189], [406, 246, 414, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 189], [1, 3, 27, 81])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 171, 351], [1, 3, 9, 270, 81])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([4, 360], [352, 705, 360])) .empty .empty) .empty) (.node none (.node (some ([19, 48], [325, 354, 333])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 714], [1, 3, 711])) .empty .empty) .empty) (.node none (.node (some ([424, 588, 351], [82, 246, 657, 351])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([1, 354], [1, 3, 351])) .empty .empty) .empty) (.node none (.node (some ([268, 513, 567], [1, 498, 513, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 711], [1, 3, 225, 243])) .empty .empty) .empty) (.node none (.node (some ([28, 30, 684], [82, 84, 495, 189])) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some ([], [55])) .empty .empty) (.node (some ([1, 3, 63, 81, 243], [1, 3, 9, 27, 81, 243])) .empty .empty)) (.node none (.node (some ([55, 57], [55, 57, 63])) .empty .empty) .empty)) (.node none (.node none (.node (some ([124], [7, 117])) .empty .empty) .empty) (.node none (.node (some ([28, 687], [28, 30, 657])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([28, 39], [82, 93, 189])) .empty .empty) .empty) (.node none (.node (some ([4, 90, 189], [82, 165, 90, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([10, 12], [109, 111, 225])) .empty .empty) .empty) (.node none (.node (some ([217, 219, 225], [55, 57, 63, 81])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([7, 387], [379, 381, 387])) .empty .empty) .empty) (.node none (.node (some ([1, 219, 225], [1, 543, 549, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 390], [1, 336, 27])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 9, 432], [1, 3, 9, 270, 81])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([58, 657], [166, 657, 189])) .empty .empty) .empty) (.node none (.node (some ([31, 63], [55, 57, 63])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 513, 567], [1, 489, 513, 567])) .empty .empty) .empty) (.node none (.node (some ([1, 57, 63, 567], [1, 3, 9, 27, 567])) .empty .empty) .empty))))))))

def cert3QRepsP3 : BitTrie (List Nat × List Nat) :=
  (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some ([43], [37, 3])) .empty .empty) (.node (some ([19, 102, 189], [1, 84, 9, 189])) .empty .empty)) (.node none (.node (some ([19, 21], [109, 111, 117])) .empty .empty) .empty)) (.node none (.node none (.node (some ([7, 225], [7, 90, 189])) .empty .empty) .empty) (.node none (.node (some ([85, 171, 189], [247, 495, 513, 567])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([7, 387], [55, 57, 387])) .empty .empty) .empty) (.node none (.node (some ([82, 84, 189], [82, 84, 657, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 9], [1, 3, 9, 108])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 513, 567], [1, 3, 252, 513, 567])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([1, 390], [1, 3, 387])) .empty .empty) .empty) (.node none (.node (some ([55, 57, 63], [163, 165, 171, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 471], [1, 228, 243])) .empty .empty) .empty) (.node none (.node (some ([28, 426], [28, 219, 549])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([31], [31, 63])) .empty .empty) .empty) (.node none (.node (some ([19, 363], [28, 327, 36])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 63], [1, 3, 333, 351])) .empty .empty) .empty) (.node none (.node (some ([1, 21, 513, 567], [1, 246, 252, 513, 567])) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some ([1], [1, 351])) .empty .empty) (.node (some ([19, 318, 567], [28, 246, 36, 567])) .empty .empty)) (.node none (.node (some ([82, 84, 432], [82, 84, 171, 432])) .empty .empty) .empty)) (.node none (.node none (.node (some ([121], [19, 129])) .empty .empty) .empty) (.node none (.node (some ([7, 171, 432], [7, 171, 189, 243])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([94, 594], [94, 108, 243])) .empty .empty) .empty) (.node none (.node (some ([19, 552, 567], [1, 543, 9, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 228, 243], [1, 3, 225, 243])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 549, 567], [1, 3, 252, 513, 567])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([4, 189], [4, 657, 189])) .empty .empty) .empty) (.node none (.node (some ([19, 174, 351], [163, 3, 171, 351])) .empty .empty) .empty)) (.node none (.node none (.node (some ([364], [55, 390])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 27, 81], [1, 3, 9, 27, 81])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([52], [1, 66])) .empty .empty) .empty) (.node none (.node (some ([7, 414, 189], [82, 84, 414, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 468], [1, 3, 225, 243])) .empty .empty) .empty) (.node none (.node (some ([55, 489, 495, 567], [244, 489, 495, 270, 567])) .empty .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some ([376], [1, 714])) .empty .empty) (.node (some ([19, 291, 567], [55, 246, 63, 567])) .empty .empty)) (.node none (.node (some ([28, 30], [1, 3, 27])) .empty .empty) .empty)) (.node none (.node none (.node (some ([175, 351], [19, 183, 351])) .empty .empty) .empty) (.node none (.node (some ([1, 174, 351], [1, 498, 513, 567])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([1, 351], [1, 27, 324])) .empty .empty) .empty) (.node none (.node (some ([19, 291, 567], [1, 273, 9, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 189], [1, 3, 189])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 90, 432], [1, 3, 9, 270, 81])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([1, 108], [1, 27, 81])) .empty .empty) .empty) (.node none (.node (some ([7, 414, 189], [7, 252, 27, 81])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 714], [1, 309, 567])) .empty .empty) .empty) (.node none (.node (some ([28, 30, 711], [649, 651, 9, 351])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([31, 360], [85, 414, 189])) .empty .empty) .empty) (.node none (.node (some ([19, 714], [55, 651, 63])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 360], [1, 3, 414, 189])) .empty .empty) .empty) (.node none (.node (some ([1, 84, 90, 351], [1, 246, 252, 513, 567])) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some ([142], [142, 252])) .empty .empty) (.node (some ([1, 3, 9, 27, 81], [1, 3, 9, 27, 81, 243])) .empty .empty)) (.node none (.node (some ([28, 30, 36], [649, 651, 657, 351])) .empty .empty) .empty)) (.node none (.node none (.node (some ([121], [13, 108])) .empty .empty) .empty) (.node none (.node (some ([256, 270, 324], [19, 264, 270, 324])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([28, 426], [1, 426, 27])) .empty .empty) .empty) (.node none (.node (some ([7, 351], [1, 3, 351])) .empty .empty) .empty)) (.node none (.node none (.node (some ([10, 12, 351], [82, 84, 171, 351])) .empty .empty) .empty) (.node none (.node (some ([82, 84, 90, 189], [244, 246, 252, 513, 567])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([19, 372], [703, 3, 711])) .empty .empty) .empty) (.node none (.node (some ([19, 93, 189], [19, 255, 513, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([367], [421, 189])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 9, 351], [1, 3, 9, 27, 324])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([55, 66], [163, 174, 189])) .empty .empty) .empty) (.node none (.node (some ([82, 84, 351], [82, 84, 90, 351])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 513, 567], [1, 246, 513, 567])) .empty .empty) .empty) (.node none (.node (some ([55, 57, 387], [163, 165, 252, 189])) .empty .empty) .empty))))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some ([367], [124, 243])) .empty .empty) (.node (some ([1, 543, 549, 567], [1, 246, 252, 513, 567])) .empty .empty)) (.node none (.node (some ([1, 513, 567], [1, 498, 513, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([19, 66], [19, 336, 351])) .empty .empty) .empty) (.node none (.node (some ([112, 225], [4, 9, 108])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([166, 189], [166, 657, 189])) .empty .empty) .empty) (.node none (.node (some ([28, 30, 360], [649, 651, 9, 351])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 27], [1, 3, 27, 81])) .empty .empty) .empty) (.node none (.node (some ([82, 84, 171, 351], [244, 246, 495, 513, 567])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([1, 3], [1, 3, 189])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 36], [1, 3, 657, 351])) .empty .empty) .empty)) (.node none (.node none (.node (some ([220], [19, 228])) .empty .empty) .empty) (.node none (.node (some ([55, 525, 567], [55, 57, 549, 567])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([55, 57], [55, 57, 324])) .empty .empty) .empty) (.node none (.node (some ([1, 309, 567], [1, 3, 306, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 225], [1, 3, 9, 108])) .empty .empty) .empty) (.node none (.node (some ([1, 84, 90, 189], [1, 246, 252, 513, 567])) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some ([], [16])) .empty .empty) (.node (some ([217, 381, 441], [82, 246, 252, 189])) .empty .empty)) (.node none (.node (some ([28, 30, 711], [82, 84, 576, 189])) .empty .empty) .empty)) (.node none (.node none (.node (some ([19, 363], [19, 417, 189])) .empty .empty) .empty) (.node none (.node (some ([7, 171, 432], [7, 9, 270, 81])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([16], [37, 30])) .empty .empty) .empty) (.node none (.node (some ([19, 318, 567], [19, 264, 27, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([10, 12], [1, 3, 9])) .empty .empty) .empty) (.node none (.node (some ([82, 84, 90, 189], [487, 489, 495, 270, 324])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([7], [7, 9])) .empty .empty) .empty) (.node none (.node (some ([19, 66], [1, 57, 9])) .empty .empty) .empty)) (.node none (.node none (.node (some ([364], [13, 351])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 117, 243], [1, 3, 9, 108, 243])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([4, 63], [4, 9, 27])) .empty .empty) .empty) (.node none (.node (some ([4, 90, 351], [4, 252, 513, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([19, 21], [19, 21, 27])) .empty .empty) .empty) (.node none (.node (some ([1, 165, 171, 351], [1, 489, 495, 513, 567])) .empty .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some ([], [7])) .empty .empty) (.node (some ([19, 309, 567], [28, 273, 36, 567])) .empty .empty)) (.node none (.node (some ([7, 90, 189], [7, 252, 513, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([58, 711], [328, 9, 351])) .empty .empty) .empty) (.node none (.node (some ([259, 513, 567], [7, 252, 513, 567])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([97, 351], [259, 513, 567])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 225], [1, 3, 252, 351])) .empty .empty) .empty)) (.node none (.node none (.node (some ([1, 3, 351], [1, 3, 27, 324])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 171, 351], [1, 3, 495, 513, 567])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([94, 108], [256, 270, 567])) .empty .empty) .empty) (.node none (.node (some ([1, 57, 63], [1, 327, 333, 351])) .empty .empty) .empty)) (.node none (.node none (.node (some ([19, 714], [1, 705, 9])) .empty .empty) .empty) (.node none (.node (some ([154, 318], [424, 588, 351])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([31, 360], [652, 9, 351])) .empty .empty) .empty) (.node none (.node (some ([1, 21, 432], [1, 165, 171, 432])) .empty .empty) .empty)) (.node none (.node none (.node (some ([4, 306, 567], [4, 252, 27, 567])) .empty .empty) .empty) (.node none (.node (some ([4, 252, 513, 567], [244, 489, 252, 513, 567])) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some ([7], [7, 63])) .empty .empty) (.node (some ([1, 3, 36, 81, 243], [1, 3, 9, 27, 81, 243])) .empty .empty)) (.node none (.node (some ([4, 171, 189], [4, 495, 513, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([7, 117], [109, 111, 117])) .empty .empty) .empty) (.node none (.node (some ([28, 84, 603], [82, 84, 657, 189])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([28, 660], [28, 30, 711])) .empty .empty) .empty) (.node none (.node (some ([256, 270, 567], [4, 252, 270, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([28, 57, 63], [649, 327, 333, 351])) .empty .empty) .empty) (.node none (.node (some ([82, 84, 90, 351], [82, 84, 90, 108, 243])) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([19, 723], [19, 237, 243])) .empty .empty) .empty) (.node none (.node (some ([217, 219, 225], [541, 543, 549, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([4, 468], [4, 9, 594])) .empty .empty) .empty) (.node none (.node (some ([1, 3, 27, 567], [1, 3, 9, 27, 567])) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([166, 432], [19, 174, 432])) .empty .empty) .empty) (.node none (.node (some ([4, 171, 351], [4, 495, 513, 567])) .empty .empty) .empty)) (.node none (.node none (.node (some ([136, 138, 144], [487, 489, 495, 675])) .empty .empty) .empty) (.node none (.node (some ([163, 165, 333, 189], [163, 165, 90, 189, 243])) .empty .empty) .empty))))))))

def cert3QReps : BitTrie (List Nat × List Nat) := (.node none (.node none cert3QRepsP0 cert3QRepsP2) (.node none cert3QRepsP1 cert3QRepsP3))

def cert3Chunk0 : RowTree (Int × PairRow) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          (1512593700258955855980173338059821345286678370551017856348945643994882, .unit (1) [1] 1 (2, 0) (0, 0)),
          (187144511811107780981829503853802723695175864851266419242701865906, .sh [] 117 243 (3, 7) (2, 37) (0, 0) (4, 43)),
          (8160640601187586048899547571193939432479706320100653549850813262872, .sh [] 120 243 (5, 9) (2, 37) (0, 0) (6, 45)),
          (117139267916886239664772505704273983898564166090300289253866709422082, .sh [] 21 243 (7, 48) (2, 37) (0, 0) (8, 45)),
          (18933509601255537541050615076107071292897838706992948951712081895030, .sh [] 121 243 (9, 0) (2, 37) (0, 0) (10, 37)),
          (1146904856395394722559279294533823103361793466362205139582533230838, .sh [] 241 243 (11, 24) (2, 37) (0, 0) (12, 37)),
          (61462558157645345812078289339065548645700304224632837247509993924924, .sh [] 238 243 (13, 36) (2, 37) (0, 0) (14, 37)),
          (7898438961238343084385372077845095409729557698206262387547841761588, .sh [] 229 243 (15, 0) (2, 37) (0, 0) (16, 37)),
          (1384891093753419079824436985548210860448260195570767414086918216008, .sh [] 171 270 (17, 31) (18, 13) (0, 0) (19, 19)),
          (51292664001914968175636363339932648964374497430761268391475100616994, .sh [] 108 255 (18, 1) (3, 54) (0, 0) (20, 9)),
          (3557103681193861710603458282603748226483891648397215415376883301992, .sh [] 21 324 (7, 48) (18, 49) (0, 0) (21, 57)),
          (2656729490531726928627910260236433141657688503223977170912949732990, .sh [] 174 270 (22, 52) (18, 13) (0, 0) (23, 21)),
          (328982264174639166193919391489096929982293828298209141124274457952, .sh [] 13 324 (24, 0) (18, 49) (0, 0) (25, 49))
        ])
        (RowTree.leaf [
          (4452743231010589404146042107758263750283274480292768071665936648642, .sh [] 189 495 (7, 1) (17, 42) (0, 0) (26, 7)),
          (2293809712790789445118558589067646206723586932724410279165066461676, .sh [] 189 255 (7, 1) (3, 54) (0, 0) (27, 9)),
          (1868849501560199898400496913675197303272567931143627134861593328654, .sh [] 21 351 (7, 48) (24, 1) (0, 0) (28, 48)),
          (10428834120719068185398963804853528982429833164647454133226000020, .sh [] 189 256 (7, 1) (29, 6) (0, 0) (30, 1)),
          (177351259133382820179644912760573190594495511767447902845666074800, .sh [] 189 508 (7, 1) (31, 42) (0, 0) (32, 1)),
          (331281622552831058555570482267151021104891918478691946328596201413510, .sh [] 13 351 (24, 0) (24, 1) (0, 0) (33, 0)),
          (545355121835152172052408106738762561078073698684902301250423180010, .sh [] 25 351 (34, 24) (24, 1) (0, 0) (35, 5)),
          (477378199667399297072219687510324113511123369199564193754217424862776, .sh [] 90 246 (1, 31) (1, 30) (0, 0) (36, 58)),
          (1090710243670304344104816213477525122156147397369804602500846360020, .sh [] 228 244 (37, 9) (1, 6) (0, 0) (38, 6)),
          (18225824134296802039300580731879991817174000716305396588544567230386, .sh [] 117 247 (3, 7) (3, 6) (0, 0) (39, 6)),
          (2839972520504504645548783414287149660657093721636292375304324702376, .sh [] 171 489 (17, 31) (17, 30) (0, 0) (40, 58)),
          (2563611902458730813838901903744976971207588004079205287199542911358, .sh [] 171 274 (17, 31) (5, 2) (0, 0) (41, 31)),
          (3842994239221210105129438257721684979499683382097343796223570922922, .sh [] 228 487 (37, 9) (17, 6) (0, 0) (42, 6))
        ]))
      (RowTree.branch
        (RowTree.leaf [
          (15633893200637310343425409095155909054201767242054868321693956493752, .sh [] 225 490 (22, 7) (22, 6) (0, 0) (43, 6)),
          (56994686806355646258960324535372857978477095089348933484420801713722, .sh [1] 9 324 (44, 12) (45, 8) (2, 0) (46, 20)),
          (117545303398166440682897600152639166118220547370986816005543684277406, .sh [1] 9 567 (44, 12) (8, 8) (2, 0) (47, 20)),
          (3897057684158704008560651398403450356045258431507153500658485917066, .sh [1] 108 243 (45, 0) (48, 6) (2, 0) (49, 37)),
          (40475513868683223274755760145702461850263462102002829140088193019142, .sh [4] 3 243 (44, 0) (45, 37) (18, 0) (50, 6)),
          (1713873357928058246018356377037307790430554023868976555211192673960, .sh [4] 171 270 (19, 4) (51, 2) (18, 0) (52, 4)),
          (149559308653153109374607315292398741674854219847497130437346480392, .sh [7] 21 324 (53, 0) (21, 49) (7, 0) (54, 49)),
          (1947978443343476658290538388224318584029843754654763998053084516164, .sh [7] 171 273 (26, 4) (55, 13) (7, 0) (56, 31)),
          (2504764787667112745855503719533945166253430725638004073612852132478, .sh [7] 219 495 (57, 1) (26, 6) (7, 0) (58, 43)),
          (2405394211461073397799225410089233729403557738475966862751120120, .sh [7] 189 498 (59, 0) (60, 18) (7, 0) (61, 7)),
          (54371226110281037610671294915754901519201241031012777535290362980642, .sh [7] 183 270 (62, 16) (21, 13) (7, 0) (63, 13)),
          (1157333690516113790744678258338676632344223299526852593715759230858, .sh [13] 189 498 (28, 1) (64, 6) (24, 0) (65, 5)),
          (328982264174639166193919391489096929982293828298209141124274457952, .sh [13] 171 270 (66, 4) (25, 13) (24, 0) (67, 15))
        ])
        (RowTree.leaf [
          (541640211398598861401846442004050694059252009597120177559948647936, .sh [28] 36 324 (68, 12) (69, 49) (1, 0) (70, 51)),
          (11545941393748961312230416267279879361639949820584353749365988960312, .sh [31] 57 333 (71, 0) (39, 0) (3, 0) (72, 55)),
          (1157333690516113790744678258338676632344223299526852593715759230858, .sh [43] 3 351 (4, 24) (73, 4) (74, 0) (75, 28)),
          (14620500525172511312796479309604736756910013062949045926495762929794, .sh [58] 30 657 (68, 0) (43, 0) (22, 0) (76, 0)),
          (14668818554574880895233387171430782495513964878726014491930353003970, .sh [112] 30 84 (36, 4) (36, 0) (5, 0) (77, 0)),
          (887248495631413306123062898746610703004758682011760016012904782560, .sh [121] 9 120 (6, 36) (6, 0) (9, 0) (78, 12)),
          (1092162183498505836639937797831015899851510864963715299366345632078, .sh [121] 189 495 (79, 0) (80, 42) (9, 0) (81, 42)),
          (15995871506216138095364848977093404300533658960865179637294948798, .sh [142] 30 252 (36, 4) (82, 42) (83, 0) (84, 4)),
          (4174034396845003460458007460583825808333054752125604690649183183652, .sh [142] 189 534 (59, 0) (85, 10) (83, 0) (86, 12)),
          (1419986260252252322774391707143574830328546860818146187652162351188, .sh [220] 57 165 (40, 4) (40, 0) (37, 0) (87, 0)),
          (561956502390932998281211340044121929253490411769277410708487617404, .sh [229] 189 714 (88, 0) (89, 6) (15, 0) (90, 6)),
          (545355121835152172052408106738762561078073698684902301250423180010, .sh [229] 189 495 (88, 0) (91, 42) (15, 0) (92, 42)),
          (861565488634043365042024372386120049168301223729931551797438797758, .sh [364] 363 567 (10, 0) (93, 25) (94, 0) (95, 8)),
          (545355121835152172052408106738762561078073698684902301250423180010, .sh [367] 351 489 (35, 1) (41, 30) (96, 0) (97, 1))
        ])))
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          (2879835451597453582330338814486992736259460551368927444451137833954, .unit (1) [1, 228] 1 (98, 0) (37, 9)),
          (2984759563976794987755521205606836162375153646165185098859464897120, .sh [10, 21] 9 324 (99, 0) (100, 57) (101, 48) (102, 8)),
          (47878688795169537199319331559897691903891217680480251981360384224, .sh [10, 21] 225 252 (103, 0) (104, 54) (101, 48) (105, 50)),
          (1713873357928058246018356377037307790430554023868976555211192673960, .sh [4, 108] 165 495 (106, 0) (52, 6) (51, 0) (107, 42)),
          (53948441301717123997197965154050388196767357248628244349210291056162, .sh [4, 189] 3 171 (47, 0) (108, 0) (21, 0) (109, 0)),
          (568742587568324532138123639229842081270963566637479251115348674280, .sh [4, 189] 3 333 (47, 0) (110, 6) (21, 0) (111, 6)),
          (1053431794757506545439089827720137492338390479967571230617668496280, .sh [4, 189] 3 657 (47, 0) (112, 6) (21, 0) (113, 6)),
          (50847422573040960135542695025925278238187286479229356404611967826546, .sh [19, 21] 9 567 (99, 0) (114, 49) (53, 0) (115, 8)),
          (149559308653153109374607315292398741674854219847497130437346480392, .sh [19, 21] 108 252 (54, 1) (116, 6) (53, 0) (117, 1)),
          (3103424122887624935053069353535199192309474327137363911461074349736, .sh [19, 21] 189 495 (114, 1) (118, 6) (53, 0) (119, 1)),
          (125191584564751264890626272988520848580897639136891185222386266620, .sh [19, 21] 225 495 (120, 0) (118, 6) (53, 0) (121, 2)),
          (818746772739945491361189440768251206395493859895849956918669590304, .sh [28, 30] 9 27 (122, 36) (50, 0) (68, 0) (123, 0)),
          (950590856593064188770265407366120633605662493451421584642582450990, .sh [28, 30] 189 513 (77, 0) (77, 2) (68, 0) (124, 1))
        ])
        (RowTree.leaf [
          (285981766287929871517463755866285325576502460494754747349172730348, .sh [46, 48] 36 387 (125, 36) (126, 49) (127, 12) (128, 40)),
          (501687926802621756550313608870460179070177465013598815849782354286, .sh [109, 111] 117 567 (129, 0) (130, 25) (55, 1) (131, 25)),
          (1947978443343476658290538388224318584029843754654763998053084516164, .sh [109, 111] 189 495 (87, 0) (56, 43) (55, 1) (132, 42)),
          (2504764787667112745855503719533945166253430725638004073612852132478, .sh [217, 219] 189 495 (77, 0) (58, 43) (57, 1) (133, 42)),
          (501687926802621756550313608870460179070177465013598815849782354286, .sh [118, 120] 9 360 (134, 36) (135, 6) (136, 12) (137, 38)),
          (1092162183498505836639937797831015899851510864963715299366345632078, .sh [235, 237] 117 495 (78, 0) (81, 43) (138, 12) (139, 2)),
          (472319962127476556405690954538547556794614726293725552686639787158, .sh [127, 129] 117 468 (103, 36) (140, 6) (141, 12) (105, 2)),
          (1186911951072234393048936894495079588358226684818722329731303117688, .sh [127, 129] 189 468 (142, 12) (140, 6) (141, 12) (143, 6)),
          (520198650922646093605010286098445248698505943974205804668000171382, .sh [703, 705] 243 360 (144, 37) (145, 1) (79, 1) (146, 37)),
          (501687926802621756550313608870460179070177465013598815849782354286, .sh [361, 363] 243 360 (147, 43) (148, 0) (149, 12) (150, 0)),
          (438780680070129751568694610681606726734417441345398365717366873278, .sh [721, 723] 360 567 (148, 0) (86, 20) (93, 12) (151, 8)),
          (61919238465948801094596437836071883914818446290565271922771637104, .sh [712, 714] 9 711 (152, 36) (153, 0) (154, 12) (155, 0)),
          (545355121835152172052408106738762561078073698684902301250423180010, .sh [397, 399] 63 684 (92, 7) (156, 8) (157, 20) (139, 4)),
          (4349041005799054173355348999933464709507411038650758622068832199864, .sh [28, 84] 189 252 (77, 0) (84, 0) (36, 0) (158, 42))
        ]))
      (RowTree.branch
        (RowTree.leaf [
          (10428834120719068185398963804853528982429833164647454133226000020, .sh [31, 360] 57 351 (135, 0) (75, 40) (159, 0) (137, 40)),
          (431794984390720308634242145966954663327602914345022802823649916127796, .sh [586, 534] 252 351 (84, 4) (160, 2) (85, 10) (161, 10)),
          (48276959037253278577113702310993685119182659508538223659561658626588, .unit (-1) [1, 3, 36] 3 (162, 0) (163, 12)),
          (4407314453855046110144729909769988960631321137004914656742028177758, .unit (1) [1, 3, 351] 3 (164, 0) (165, 0)),
          (565671412827486308931773004778833796272312100857059534398962149478, .unit (1) [1, 3, 360] 3 (148, 0) (166, 12)),
          (1095709159466749983028487769123934071554313932503536904122050355000, .unit (1) [1, 3, 711] 3 (153, 0) (167, 12)),
          (56994686806355646258960324535372857978477095089348933484420801713722, .unit (-1) [1, 12, 189] 1 (168, 0) (21, 48)),
          (1790258818701711899266415110734743622461530345936852087526468296848, .unit (1) [1, 12, 351] 1 (169, 0) (25, 48)),
          (501687926802621756550313608870460179070177465013598815849782354286, .unit (-1) [1, 111, 117] 1 (134, 0) (55, 9)),
          (56994686806355646258960324535372857978477095089348933484420801713722, .unit (-1) [1, 21, 351] 1 (170, 0) (28, 48)),
          (565671412827486308931773004778833796272312100857059534398962149478, .unit (1) [1, 354, 360] 1 (171, 0) (88, 9)),
          (571963532575859743034927511732570651153004920989509494698345460696, .unit (1) [1, 705, 711] 1 (152, 0) (79, 9)),
          (161355387627166682084280063783479786293961852806582723208371126002, .unit (1) [1, 21, 675] 1 (172, 4) (173, 52))
        ])
        (RowTree.leaf [
          (56994686806355646258960324535372857978477095089348933484420801713722, .unit (-1) [1, 678, 684] 1 (174, 8) (175, 9)),
          (3087568734134641117498303343385735907008314070900055794382890995514, .unit (1) [1, 336, 27] 27 (176, 8) (6, 8)),
          (56665410789773698280290749041706808270304695625900591899269485722554, .unit (1) [1, 660, 27] 27 (177, 8) (98, 8)),
          (1146904856395394722559279294533823103361793466362205139582533230838, .unit (-1) [1, 93, 189] 1 (178, 0) (55, 48)),
          (328982264174639166193919391489096929982293828298209141124274457952, .unit (-1) [1, 39, 324] 1 (179, 0) (20, 57)),
          (11708346935435933355893263691694301974759573524779069977681054014172, .unit (-1) [1, 660, 351] 1 (75, 4) (180, 52)),
          (1146904856395394722559279294533823103361793466362205139582533230838, .unit (-1) [1, 39, 567] 1 (181, 0) (27, 57)),
          (3866981503294663509575117541458486348017847991857933342198887531218, .unit (-1) [1, 174, 189] 1 (144, 0) (57, 48)),
          (2656729490531726928627910260236433141657688503223977170912949732990, .unit (-1) [1, 66, 324] 1 (182, 0) (23, 57)),
          (15086551287397547020711207302468191675867783291123974564202895668988, .unit (-1) [1, 336, 351] 1 (183, 4) (184, 57)),
          (1215901828235055608995442486466045970737045036506695787723232626640, .unit (-1) [1, 660, 675] 1 (185, 4) (186, 52)),
          (501687926802621756550313608870460179070177465013598815849782354286, .unit (-1) [1, 282, 567] 1 (147, 0) (136, 33)),
          (468321232198276645361307976174926963563667059217835038340841357280, .unit (1) [1, 552, 567] 1 (187, 0) (188, 33)),
          (52065292596630139903298305120371525523442228516164702011526793061278, .unit (-1) [1, 417, 189] 1 (95, 0) (138, 21))
        ])))

def cert3Chunk1 : RowTree (Int × PairRow) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          (3324670453301710873912818357568129031762493612519323347903103606532, .unit (1) [1, 579, 189] 1 (189, 6) (141, 21)),
          (2405394211461073397799225410089233729403557738475966862751120120, .sh [19, 21, 189] 81 252 (190, 1) (191, 1) (114, 1) (192, 1)),
          (66623446845809446639862044861151510188075902157047991214912870838, .sh [649, 651, 351] 567 657 (124, 1) (193, 4) (194, 4) (195, 0)),
          (6186934866680645483569939773068178802145396506499843626993020960, .sh [163, 165, 189] 90 324 (196, 36) (196, 37) (87, 0) (197, 0)),
          (477198153035936798928554650475633644292714576170751410892898443778, .sh [55, 57, 387] 27 675 (150, 8) (198, 40) (199, 0) (200, 0)),
          (501687926802621756550313608870460179070177465013598815849782354286, .sh [91, 93, 189] 90 567 (201, 0) (131, 12) (130, 12) (192, 0)),
          (1034947248207620210276530353792591612953968907232749232431205517176, .sh [181, 183, 189] 81 333 (190, 1) (143, 6) (142, 12) (192, 1)),
          (422784808563913613473329761704513322433883782384533186080071924480, .sh [181, 183, 189] 90 324 (201, 0) (202, 18) (142, 12) (203, 6)),
          (1506140019700237817050781224330900702076907007216056715966111377042, .sh [325, 327, 360] 27 567 (204, 1) (205, 8) (206, 49) (207, 1)),
          (285981766287929871517463755866285325576502460494754747349172730348, .sh [325, 327, 387] 27 567 (204, 1) (208, 49) (126, 49) (207, 1)),
          (1090710243670304344104816213477525122156147397369804602500846360020, .sh [649, 651, 711] 27 567 (209, 1) (210, 8) (211, 49) (212, 1)),
          (281170977865007724721865305046106858117695345017802813623670490108, .sh [289, 291, 567] 63 270 (133, 7) (213, 49) (214, 31) (215, 0)),
          (11668284853206260227043418153664648234493411581048153302762552868452, .sh [649, 336, 351] 252 324 (161, 6) (216, 0) (217, 4) (218, 10))
        ])
        (RowTree.leaf [
          (42377741045721442580476236421765699441660812558314187542934677401222, .unit (1) [1, 3, 9, 351] 9 (155, 0) (164, 0)),
          (3553502151545119519893644844836678243646117212802664349974813571400, .unit (1) [1, 3, 9, 675] 9 (219, 4) (220, 4)),
          (3194471655288620253669847249562011640159555149496054232121508685396, .unit (1) [1, 3, 657, 27] 27 (221, 8) (222, 8)),
          (58152968479924367657083626285601626161985262392246831376235046330806, .unit (-1) [1, 3, 90, 189] 3 (201, 0) (223, 12)),
          (63143821738093479285710905446535577585529253930299216178402454119946, .sh [1, 3, 513, 567] 9 243 (224, 0) (225, 1) (190, 0) (226, 0)),
          (2984759563976794987755521205606836162375153646165185098859464897120, .unit (1) [1, 12, 270, 567] 1 (227, 8) (100, 56)),
          (53948441301717123997197965154050388196767357248628244349210291056162, .unit (1) [1, 12, 513, 567] 1 (228, 0) (54, 48)),
          (53647903953983628842990217280012816879157753041465205946889914353886, .unit (1) [1, 651, 657, 27] 1 (229, 9) (144, 9)),
          (4562684680607073024965549741826087070056387084390423325254119986476, .unit (1) [1, 651, 657, 27] 27 (229, 9) (230, 8)),
          (6113432926578314584328978500369219853598028646868828087677088339624, .unit (-1) [1, 84, 90, 189] 1 (231, 0) (77, 9)),
          (270820105699299430700923221002025347029626004798560088779974323968, .unit (-1) [1, 30, 36, 324] 1 (232, 0) (70, 57)),
          (45159534660736038929761199275786132934978115426432565531390175131968, .unit (1) [1, 651, 657, 351] 1 (233, 4) (194, 52)),
          (3553502151545119519893644844836678243646117212802664349974813571400, .unit (1) [1, 30, 36, 567] 1 (234, 0) (235, 57))
        ]))
      (RowTree.branch
        (RowTree.leaf [
          (1501169999848515091691644805741732936689706163583105095226286898762, .unit (-1) [1, 165, 171, 189] 1 (236, 0) (87, 9)),
          (53948441301717123997197965154050388196767357248628244349210291056162, .unit (1) [1, 57, 63, 324] 1 (237, 0) (108, 57)),
          (4697726152829119560356247206742745507146780981588884610890692540698, .unit (-1) [1, 327, 333, 351] 1 (137, 4) (238, 57)),
          (6407424594417433287656383298546651930004888820383177095445627660, .unit (1) [1, 651, 657, 675] 1 (198, 4) (239, 52)),
          (1175145884929089760721555532125211169514454461721814703421259455720, .unit (-1) [1, 57, 63, 567] 1 (240, 0) (241, 57)),
          (1631279575000391436663088886142721428059043887425031982182015712960, .unit (1) [1, 543, 549, 567] 1 (242, 0) (243, 33)),
          (3154732802898254296160374127735183984508877938591860671398426962166, .unit (-1) [1, 21, 513, 567] 1 (244, 0) (114, 48)),
          (56097586759668653702596068469469922961419941337447359414359953770000, .unit (-1) [1, 408, 414, 189] 1 (245, 0) (142, 21)),
          (6351687213693487945429561784670632059387880545070906968775866786536, .unit (-1) [1, 246, 513, 567] 1 (246, 0) (116, 5)),
          (1215901828235055608995442486466045970737045036506695787723232626640, .sh [1, 489, 513, 567] 9 243 (247, 12) (225, 1) (248, 0) (226, 0)),
          (14873508572454906720239036783234339488250881296535578103212706976358, .unit (1) [1, 255, 513, 567] 1 (204, 0) (129, 9)),
          (328982264174639166193919391489096929982293828298209141124274457952, .unit (1) [1, 498, 270, 324] 1 (249, 6) (250, 9)),
          (520198650922646093605010286098445248698505943974205804668000171382, .unit (1) [1, 498, 270, 567] 1 (146, 8) (103, 9))
        ])
        (RowTree.leaf [
          (15043811813454916006090650336723704362722360579517495490768385354228, .unit (1) [1, 498, 513, 567] 1 (209, 0) (120, 9)),
          (2252383694522328511834364536215190018841234252256708017594633243616, .sh [163, 84, 90, 189] 81 243 (225, 0) (251, 37) (252, 48) (226, 0)),
          (54245608151088347860015195308073588459185586252606912342471256495068, .sh [10, 21, 513, 567] 9 243 (224, 0) (253, 9) (213, 48) (226, 0)),
          (570100397283325432643918096361678913754081860270763907555881740278, .sh [244, 489, 513, 567] 9 243 (254, 36) (225, 1) (255, 5) (226, 0)),
          (23947769059270146805194640796812763999684707770611748525223530551898, .sh [82, 84, 90, 189] 81 243 (225, 0) (212, 37) (124, 0) (226, 0)),
          (12571323883123271189832553641095472920683547137989041344966562353248, .sh [163, 165, 171, 189] 81 243 (225, 0) (207, 37) (256, 0) (226, 0)),
          (1193547150646766972214719606512393807544391678421155849921305524638, .sh [28, 30, 495, 567] 27 243 (257, 8) (258, 49) (259, 0) (226, 0)),
          (51111552800390493375257238947171960720732989735004545306255283709010, .unit (-1) [1, 3, 495, 27, 567] 27 (257, 8) (109, 8)),
          (13382158211134318473061774530701956024923965604917129857973745542412, .unit (1) [1, 489, 252, 27, 324] 27 (218, 10) (260, 10)),
          (105571585941251165017869077758243966766744153327597071887134257415800, .gap (-1) (0, 0)),
          (573452428197697361279639647266911551680896733181102569791266615419, .cond [] 1 9 (1) (2, 0) (2, 36) (0, 0) (44, 12) (0, 0) (1, 36)),
          (56865873136391742439452591485039447109993202633223720121145601475712, .cond [] 1 243 (1) (2, 0) (2, 37) (0, 0) (48, 6) (0, 0) (2, 37)),
          (67845397112238182500898514299641532073359960466824208005108906640, .cond [] 1 257 (1) (2, 0) (74, 30) (0, 0) (4, 6) (0, 0) (3, 30)),
          (156779789820965222660740093373256330087524358202519581107242319364, .cond [] 1 499 (1) (2, 0) (261, 6) (0, 0) (262, 6) (0, 0) (4, 6))
        ])))
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          (2295968069917220502423142846723948445243758932805473858345103762446, .cond [] 1 567 (1) (2, 0) (7, 49) (0, 0) (8, 8) (0, 0) (5, 49)),
          (703279509186017492146921927593029696977816915939432189122634165920, .cond [] 1 724 (1) (2, 0) (263, 36) (0, 0) (264, 12) (0, 0) (6, 60)),
          (8034831873920592390363587740676871051996660081226518279625935150798, .cond [] 1 607 (1) (2, 0) (96, 13) (0, 0) (12, 6) (0, 0) (7, 21)),
          (1850043962366703234106391117236973272793475818638381486324425071088, .cond [] 1 608 (1) (2, 0) (265, 13) (0, 0) (12, 6) (0, 0) (8, 13)),
          (30731279078822672906039144669532774322850152112316418623754996962462, .cond [] 1 689 (1) (2, 0) (266, 0) (0, 0) (14, 8) (0, 0) (9, 0)),
          (3500084075782241342574823756632779468640743320844980982160734677392, .cond [] 1 715 (1) (2, 0) (267, 0) (0, 0) (16, 0) (0, 0) (10, 0)),
          (282835706413743154465886502389416898136156050428529767199481074739, .cond [] 1 716 (1) (2, 0) (263, 0) (0, 0) (16, 0) (0, 0) (11, 0)),
          (26974220650858561998598982577025194098383678624314122174605145528081, .cond [] 4 9 (-1) (18, 0) (2, 36) (0, 0) (268, 36) (12, 0) (13, 36)),
          (26531987276546888640251513062250519688823255246254347569740004867881, .cond [] 4 243 (1) (18, 0) (2, 37) (0, 0) (45, 37) (12, 0) (14, 37)),
          (288946935279790233468378816370051502218021306924612315505531648340, .cond [] 7 243 (1) (7, 0) (2, 37) (0, 0) (8, 37) (15, 0) (16, 37)),
          (316941385520904272064761974784321267533911683640037383310558548900, .cond [] 7 721 (-1) (7, 0) (269, 3) (0, 0) (93, 12) (15, 0) (17, 3)),
          (355757905522043053827909327668260335464172315808387270572917048898, .cond [] 13 243 (-1) (24, 0) (2, 37) (0, 0) (165, 37) (18, 0) (19, 37)),
          (26912851266294721229206961473244733784910182030790145300428290818915, .cond [] 13 650 (-1) (24, 0) (3, 49) (0, 0) (180, 53) (18, 0) (20, 49))
        ])
        (RowTree.leaf [
          (164491132087319583096959695744548464991146914149104570562137228976, .cond [] 13 657 (-1) (24, 0) (22, 55) (0, 0) (184, 8) (18, 0) (21, 55)),
          (758284426910478442618090094067877115529668420190352085049668688531, .cond [] 13 704 (-1) (24, 0) (29, 1) (0, 0) (270, 5) (18, 0) (22, 1)),
          (288946935279790233468378816370051502218021306924612315505531648340, .cond [] 16 243 (-1) (34, 0) (2, 37) (0, 0) (271, 37) (23, 0) (24, 37)),
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [] 28 390 (-1) (1, 0) (11, 33) (0, 0) (272, 1) (25, 0) (26, 33)),
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [] 28 588 (1) (1, 0) (83, 58) (0, 0) (82, 2) (25, 0) (27, 58)),
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [] 31 324 (-1) (3, 0) (18, 49) (0, 0) (20, 49) (28, 0) (29, 49)),
          (526715897378753272719544913860068746169195239983785615308834248140, .cond [] 55 567 (1) (17, 0) (7, 49) (0, 0) (26, 49) (30, 0) (31, 49)),
          (841755767179596851558144335631566431329615421268482598037140874640, .cond [] 55 714 (-1) (17, 0) (15, 9) (0, 0) (91, 1) (30, 0) (32, 57)),
          (526715897378753272719544913860068746169195239983785615308834248140, .cond [] 58 324 (-1) (22, 0) (18, 49) (0, 0) (23, 49) (33, 0) (34, 49)),
          (573452428197697361279639647266911551680896733181102569791266615419, .cond [1] 3 606 (1) (44, 0) (12, 6) (2, 0) (273, 6) (1, 0) (35, 6)),
          (26974220650858561998598982577025194098383678624314122174605145528081, .cond [1] 12 324 (-1) (268, 0) (45, 8) (2, 0) (274, 8) (13, 0) (36, 8)),
          (56865873136391742439452591485039447109993202633223720121145601475712, .cond [1] 27 243 (1) (48, 0) (48, 6) (2, 0) (50, 13) (2, 0) (37, 37)),
          (26531987276546888640251513062250519688823255246254347569740004867881, .cond [1] 108 9 (1) (45, 0) (44, 12) (2, 0) (46, 12) (14, 0) (38, 12)),
          (288946935279790233468378816370051502218021306924612315505531648340, .cond [1] 189 9 (1) (8, 0) (44, 12) (2, 0) (47, 12) (16, 0) (39, 12))
        ]))
      (RowTree.branch
        (RowTree.leaf [
          (355757905522043053827909327668260335464172315808387270572917048898, .cond [1] 351 9 (-1) (165, 0) (44, 12) (2, 0) (164, 12) (19, 0) (40, 12)),
          (288946935279790233468378816370051502218021306924612315505531648340, .cond [1] 432 9 (-1) (271, 0) (44, 12) (2, 0) (220, 12) (24, 0) (41, 12)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [4] 1 243 (-1) (44, 0) (45, 37) (18, 0) (50, 6) (42, 0) (43, 37)),
          (545355121835152172052408106738762561078073698684902301250423180010, .cond [4] 19 243 (1) (101, 12) (45, 37) (18, 0) (275, 39) (44, 24) (45, 41)),
          (211392404281956806736664880852256661216941891192266593040035962240, .cond [4] 19 360 (1) (101, 12) (276, 0) (18, 0) (277, 5) (44, 24) (46, 0)),
          (1846299089775683982799220416614593888784357804545605612446502766217, .cond [4] 19 352 (-1) (101, 12) (278, 5) (18, 0) (277, 5) (44, 24) (47, 5)),
          (164491132087319583096959695744548464991146914149104570562137228976, .cond [4] 19 603 (1) (101, 12) (279, 6) (18, 0) (280, 17) (44, 24) (48, 6)),
          (925060431571255420913187733279026201498195300519332147593906394991, .cond [4] 19 711 (1) (101, 12) (281, 0) (18, 0) (145, 3) (44, 24) (49, 24)),
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [4] 117 567 (-1) (20, 0) (21, 8) (18, 0) (110, 0) (29, 0) (50, 8)),
          (526715897378753272719544913860068746169195239983785615308834248140, .cond [4] 225 567 (-1) (23, 0) (21, 8) (18, 0) (112, 0) (34, 0) (51, 8)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [7] 1 243 (-1) (44, 0) (8, 37) (7, 0) (50, 6) (52, 0) (53, 37)),
          (28040795444081218782250351810246414778559703839243247117361329410601, .cond [7] 1 362 (1) (44, 0) (93, 12) (7, 0) (148, 0) (52, 0) (54, 12)),
          (1597051283061305042062947908160798080785358237927181680489860434758, .cond [7] 9 243 (-1) (282, 36) (8, 37) (7, 0) (283, 42) (55, 0) (56, 37))
        ])
        (RowTree.leaf [
          (1500377717741505562925443027291964783337843652563025139248379922959, .cond [7] 9 360 (1) (282, 36) (30, 0) (7, 0) (170, 36) (55, 0) (57, 0)),
          (88675629566691410089822456380286595297247755883723951422833037400, .cond [7] 9 684 (1) (282, 36) (32, 8) (7, 0) (172, 40) (55, 0) (58, 8)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [7] 9 723 (1) (282, 36) (93, 12) (7, 0) (152, 36) (55, 0) (59, 12)),
          (573452428197697361279639647266911551680896733181102569791266615419, .cond [7] 19 352 (-1) (53, 0) (88, 1) (7, 0) (284, 1) (60, 0) (61, 1)),
          (573452428197697361279639647266911551680896733181102569791266615419, .cond [7] 19 603 (1) (53, 0) (285, 6) (7, 0) (286, 13) (60, 0) (62, 6)),
          (2295968069917220502423142846723948445243758932805473858345103762446, .cond [7] 27 372 (1) (8, 1) (287, 12) (7, 0) (189, 7) (5, 0) (63, 20)),
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [7] 37 324 (1) (288, 12) (21, 49) (7, 0) (110, 55) (64, 0) (50, 49)),
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [7] 37 650 (-1) (288, 12) (55, 49) (7, 0) (289, 49) (64, 0) (65, 49)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [7] 55 387 (1) (71, 0) (285, 0) (7, 0) (199, 0) (66, 0) (67, 0)),
          (257055748400548677725575889766569691561150553419956885972913969579, .cond [7] 55 335 (-1) (71, 0) (138, 20) (7, 0) (199, 0) (66, 0) (68, 20)),
          (526715897378753272719544913860068746169195239983785615308834248140, .cond [7] 63 3 (1) (26, 0) (44, 0) (7, 0) (290, 0) (31, 0) (69, 0)),
          (526715897378753272719544913860068746169195239983785615308834248140, .cond [7] 64 324 (1) (60, 12) (21, 49) (7, 0) (112, 55) (70, 0) (51, 49)),
          (526715897378753272719544913860068746169195239983785615308834248140, .cond [7] 64 326 (-1) (60, 12) (57, 49) (7, 0) (291, 49) (70, 0) (71, 49)),
          (355757905522043053827909327668260335464172315808387270572917048898, .cond [7] 351 3 (1) (28, 0) (44, 0) (7, 0) (164, 0) (72, 0) (40, 0))
        ])))

def cert3Chunk2 : RowTree (Int × PairRow) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          (355757905522043053827909327668260335464172315808387270572917048898, .cond [7] 351 129 (-1) (28, 0) (141, 12) (7, 0) (292, 14) (72, 0) (73, 12)),
          (21369736971315507310278482872243656572711355803239536717255157380, .cond [13] 10 243 (-1) (268, 24) (165, 37) (24, 0) (49, 30) (74, 24) (75, 41)),
          (21369736971315507310278482872243656572711355803239536717255157380, .cond [13] 10 361 (1) (268, 24) (293, 1) (24, 0) (169, 24) (74, 24) (76, 1)),
          (9521719989506283787551428747734366034108499701361873398358206906301, .cond [13] 19 243 (-1) (53, 0) (165, 37) (24, 0) (294, 37) (77, 0) (78, 37)),
          (6427625895915664039226271493114062539060683495570637558631793622505, .cond [13] 19 614 (-1) (53, 0) (73, 13) (24, 0) (286, 13) (77, 0) (79, 13)),
          (7521905906727458003045325168361852181361180289758747745384192677114, .cond [13] 19 695 (-1) (53, 0) (295, 1) (24, 0) (296, 1) (77, 0) (80, 1)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [16] 10 243 (-1) (268, 24) (271, 37) (34, 0) (49, 30) (81, 0) (82, 37)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [16] 10 704 (1) (268, 24) (297, 7) (34, 0) (298, 24) (81, 0) (83, 7)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [16] 7 243 (-1) (282, 36) (271, 37) (34, 0) (283, 42) (84, 60) (85, 47)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [16] 7 678 (1) (282, 36) (299, 1) (34, 0) (174, 44) (84, 60) (86, 1)),
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [16] 37 324 (1) (300, 24) (301, 49) (34, 0) (302, 49) (87, 0) (88, 49)),
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [16] 37 567 (-1) (300, 24) (173, 49) (34, 0) (303, 49) (87, 0) (89, 49)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [28] 1 588 (-1) (48, 0) (82, 2) (1, 0) (304, 10) (90, 0) (91, 2))
        ])
        (RowTree.leaf [
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [28] 1 662 (1) (48, 0) (305, 0) (1, 0) (177, 8) (90, 0) (92, 0)),
          (545355121835152172052408106738762561078073698684902301250423180010, .cond [28] 30 675 (-1) (68, 0) (300, 1) (1, 0) (306, 4) (93, 0) (94, 1)),
          (545355121835152172052408106738762561078073698684902301250423180010, .cond [28] 30 660 (1) (68, 0) (38, 0) (1, 0) (307, 0) (93, 0) (95, 0)),
          (26912851266294721229206961473244733784910182030790145300428290818915, .cond [28] 66 567 (1) (64, 0) (308, 49) (1, 0) (65, 53) (96, 0) (97, 49)),
          (26912851266294721229206961473244733784910182030790145300428290818915, .cond [28] 66 675 (-1) (64, 0) (300, 1) (1, 0) (309, 5) (96, 0) (98, 1)),
          (1418444250663315310970363103439213738017183756811849521477503673576, .cond [31] 63 333 (1) (66, 0) (39, 0) (3, 0) (310, 4) (99, 0) (100, 0)),
          (1418444250663315310970363103439213738017183756811849521477503673576, .cond [31] 63 567 (-1) (66, 0) (27, 49) (3, 0) (311, 51) (99, 0) (101, 49)),
          (26974220650858561998598982577025194098383678624314122174605145528081, .cond [31] 324 27 (1) (20, 49) (45, 1) (3, 0) (274, 1) (102, 0) (36, 1)),
          (26974220650858561998598982577025194098383678624314122174605145528081, .cond [31] 324 57 (-1) (20, 49) (71, 0) (3, 0) (108, 49) (102, 0) (103, 0)),
          (26912851266294721229206961473244733784910182030790145300428290818915, .cond [31] 652 11 (-1) (180, 4) (288, 0) (3, 0) (312, 4) (20, 0) (104, 0)),
          (2789616449056682762800880303294056734432087393276318123777084081438, .cond [40] 46 324 (-1) (62, 24) (276, 49) (29, 0) (63, 57) (105, 24) (106, 57)),
          (758284426910478442618090094067877115529668420190352085049668688531, .cond [40] 46 398 (-1) (62, 24) (159, 53) (29, 0) (206, 57) (105, 24) (107, 57)),
          (3547900875967161205418970397361933849961755813466670208826752769969, .cond [40] 46 675 (1) (62, 24) (313, 4) (29, 0) (314, 28) (105, 24) (108, 28))
        ]))
      (RowTree.branch
        (RowTree.leaf [
          (1500377717741505562925443027291964783337843652563025139248379922959, .cond [40] 13 243 (-1) (165, 1) (166, 37) (29, 0) (164, 13) (109, 0) (110, 37)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [40] 13 650 (1) (165, 1) (159, 49) (29, 0) (75, 5) (109, 0) (111, 49)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [40] 13 657 (1) (165, 1) (315, 55) (29, 0) (183, 3) (109, 0) (112, 55)),
          (758284426910478442618090094067877115529668420190352085049668688531, .cond [40] 661 25 (-1) (270, 4) (316, 0) (29, 0) (97, 53) (22, 0) (113, 0)),
          (88675629566691410089822456380286595297247755883723951422833037400, .cond [52] 25 567 (-1) (271, 5) (32, 57) (31, 0) (172, 5) (114, 0) (58, 57)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [52] 1 324 (-1) (262, 0) (317, 57) (31, 0) (182, 0) (115, 0) (116, 57)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [52] 1 675 (1) (262, 0) (299, 4) (31, 0) (185, 4) (115, 0) (117, 4)),
          (856936678964029123009178188518653895215277011934488277605596336980, .cond [55] 1 324 (-1) (48, 0) (19, 49) (17, 0) (49, 1) (118, 0) (119, 49)),
          (587572942464544880360777766062605584757227230860907351710629727860, .cond [55] 1 662 (1) (48, 0) (91, 1) (17, 0) (177, 8) (118, 0) (120, 1)),
          (1009128390311789320893246898503107205064757152697151492974559865674, .cond [55] 57 336 (1) (71, 0) (41, 0) (17, 0) (135, 0) (121, 0) (122, 0)),
          (1283808100609693638669944368289916957191120022754077457544624011914, .cond [55] 57 675 (-1) (71, 0) (316, 1) (17, 0) (239, 4) (121, 0) (123, 1)),
          (316941385520904272064761974784321267533911683640037383310558548900, .cond [58] 64 567 (1) (60, 24) (318, 49) (22, 0) (61, 49) (124, 24) (125, 49)),
          (506696337732399515314464892775586148645877089552911197599096781979, .cond [58] 64 657 (1) (60, 24) (43, 0) (22, 0) (291, 57) (124, 24) (126, 59))
        ])
        (RowTree.leaf [
          (823637723253303787379226867559907416179788773192948580909655330879, .cond [58] 64 675 (-1) (60, 24) (186, 4) (22, 0) (319, 28) (124, 24) (127, 28)),
          (703279509186017492146921927593029696977816915939432189122634165920, .cond [58] 4 324 (-1) (45, 1) (23, 49) (22, 0) (274, 1) (128, 0) (129, 49)),
          (1202697105730536698899612705044616864701778869237983431375560060, .cond [58] 28 567 (-1) (68, 0) (318, 49) (22, 0) (235, 49) (130, 0) (131, 49)),
          (841755767179596851558144335631566431329615421268482598037140874640, .cond [58] 63 567 (1) (316, 36) (318, 49) (22, 0) (320, 51) (132, 0) (133, 49)),
          (841755767179596851558144335631566431329615421268482598037140874640, .cond [58] 63 675 (-1) (316, 36) (186, 4) (22, 0) (321, 3) (132, 0) (134, 4)),
          (164491132087319583096959695744548464991146914149104570562137228976, .cond [58] 328 11 (-1) (184, 49) (60, 0) (22, 0) (322, 4) (21, 0) (135, 0)),
          (156779789820965222660740093373256330087524358202519581107242319364, .cond [67] 64 513 (1) (262, 24) (79, 2) (261, 0) (144, 26) (4, 24) (136, 26)),
          (5293053938854320694729588633132656949553857186811020843891043794338, .cond [67] 73 324 (-1) (127, 24) (281, 49) (261, 0) (323, 49) (137, 24) (138, 49)),
          (5838409060689472866781996739871419510631930885495923145141466974348, .cond [67] 73 351 (1) (127, 24) (293, 4) (261, 0) (324, 28) (137, 24) (139, 28)),
          (545355121835152172052408106738762561078073698684902301250423180010, .cond [67] 73 695 (-1) (127, 24) (325, 53) (261, 0) (211, 57) (137, 24) (140, 57)),
          (703279509186017492146921927593029696977816915939432189122634165920, .cond [67] 13 243 (-1) (165, 1) (167, 37) (261, 0) (164, 13) (141, 0) (142, 37)),
          (703279509186017492146921927593029696977816915939432189122634165920, .cond [67] 13 657 (1) (165, 1) (325, 55) (261, 0) (183, 3) (141, 0) (143, 55)),
          (4736856172029700277075862558543226966739251513488594656103947346633, .cond [121] 118 2 (1) (6, 24) (6, 0) (9, 0) (78, 0) (144, 24) (145, 0)),
          (4736856172029700277075862558543226966739251513488594656103947346633, .cond [121] 118 243 (-1) (6, 24) (10, 37) (9, 0) (176, 24) (144, 24) (146, 39))
        ])))
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          (1577366401449127148080187063867591992254438969295930335699213481083, .cond [121] 127 243 (-1) (138, 24) (10, 37) (9, 0) (95, 45) (147, 24) (148, 45)),
          (820370639732063086791703813852566211669025959678151444838402460341, .cond [121] 127 479 (-1) (138, 24) (272, 41) (9, 0) (326, 54) (147, 24) (149, 45)),
          (164491132087319583096959695744548464991146914149104570562137228976, .cond [121] 127 263 (-1) (138, 24) (315, 18) (9, 0) (327, 48) (147, 24) (150, 42)),
          (2562228173268509817968850573464706668914611843123186351099753170400, .cond [121] 127 567 (1) (138, 24) (149, 25) (9, 0) (328, 24) (147, 24) (151, 33)),
          (282835706413743154465886502389416898136156050428529767199481074739, .cond [121] 94 243 (1) (166, 1) (10, 37) (9, 0) (148, 13) (152, 4) (153, 37)),
          (282835706413743154465886502389416898136156050428529767199481074739, .cond [121] 94 567 (-1) (166, 1) (149, 25) (9, 0) (171, 1) (152, 4) (154, 25)),
          (895129409350855949633207555367371811230765172968426043763234148424, .cond [121] 13 243 (1) (25, 1) (10, 37) (9, 0) (169, 37) (155, 0) (156, 37)),
          (895129409350855949633207555367371811230765172968426043763234148424, .cond [121] 13 488 (-1) (25, 1) (272, 37) (9, 0) (329, 5) (155, 0) (157, 37)),
          (573452428197697361279639647266911551680896733181102569791266615419, .cond [124] 109 117 (-1) (27, 48) (27, 0) (11, 0) (129, 0) (158, 60) (159, 0)),
          (573452428197697361279639647266911551680896733181102569791266615419, .cond [124] 109 469 (1) (27, 48) (330, 24) (11, 0) (331, 1) (158, 60) (160, 24)),
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [124] 361 189 (-1) (272, 30) (175, 24) (11, 0) (332, 30) (26, 0) (161, 24)),
          (28809781959212067853474425540671931833100310421267746725643211501001, .cond [133] 1 243 (-1) (98, 0) (14, 45) (13, 0) (177, 0) (162, 0) (163, 45)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [133] 1 567 (1) (98, 0) (333, 33) (13, 0) (187, 0) (162, 0) (164, 33))
        ])
        (RowTree.leaf [
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [142] 252 165 (1) (82, 42) (40, 0) (83, 0) (334, 42) (27, 0) (165, 0)),
          (316941385520904272064761974784321267533911683640037383310558548900, .cond [148] 580 81 (-1) (93, 1) (167, 25) (269, 0) (152, 25) (17, 0) (166, 25)),
          (316941385520904272064761974784321267533911683640037383310558548900, .cond [220] 226 243 (1) (188, 24) (98, 37) (37, 0) (187, 37) (167, 24) (168, 37)),
          (316941385520904272064761974784321267533911683640037383310558548900, .cond [220] 226 567 (-1) (188, 24) (188, 25) (37, 0) (335, 24) (167, 24) (169, 25)),
          (2847709088772753965511632430969138423921839827624272885733440304587, .cond [229] 235 243 (-1) (141, 24) (16, 37) (15, 0) (189, 37) (170, 24) (171, 37)),
          (2847709088772753965511632430969138423921839827624272885733440304587, .cond [229] 235 567 (1) (141, 24) (154, 25) (15, 0) (214, 25) (170, 24) (172, 25)),
          (230913194212470719449481909777645768243245282611731068750466628600, .cond [229] 175 243 (-1) (167, 1) (16, 37) (15, 0) (153, 13) (173, 4) (174, 37)),
          (82780769421765949384107986696857785752078154031119864140137870260, .cond [229] 175 350 (1) (167, 1) (154, 1) (15, 0) (153, 13) (173, 4) (175, 1)),
          (148132424790704770065373923080787982491167128580611204610328758340, .cond [229] 175 567 (1) (167, 1) (154, 25) (15, 0) (152, 1) (173, 4) (176, 25)),
          (841755767179596851558144335631566431329615421268482598037140874640, .cond [229] 487 119 (-1) (91, 6) (141, 24) (15, 0) (336, 37) (32, 48) (177, 24)),
          (316941385520904272064761974784321267533911683640037383310558548900, .cond [229] 661 2 (-1) (154, 1) (98, 0) (15, 0) (187, 4) (178, 4) (168, 4)),
          (316941385520904272064761974784321267533911683640037383310558548900, .cond [229] 661 81 (1) (154, 1) (167, 25) (15, 0) (152, 25) (178, 4) (166, 25)),
          (1826620073481063713215038174082284851640313085878557664390926572496, .cond [364] 388 722 (-1) (337, 5) (10, 24) (94, 0) (176, 3) (179, 5) (146, 32)),
          (1826620073481063713215038174082284851640313085878557664390926572496, .cond [364] 388 245 (1) (337, 5) (337, 6) (94, 0) (338, 6) (179, 5) (180, 6))
        ]))
      (RowTree.branch
        (RowTree.leaf [
          (2119730549912353229685131785475369977539348738535061545901141335164, .cond [364] 316 487 (-1) (85, 2) (337, 6) (94, 0) (339, 10) (181, 2) (182, 10)),
          (1826620073481063713215038174082284851640313085878557664390926572496, .cond [364] 316 479 (-1) (85, 2) (337, 30) (94, 0) (338, 8) (181, 2) (180, 34)),
          (895129409350855949633207555367371811230765172968426043763234148424, .cond [364] 13 337 (-1) (33, 0) (10, 1) (94, 0) (169, 1) (183, 0) (156, 1)),
          (4235070779624776313168289787667428038997790620828947463352523283461, .cond [364] 13 656 (1) (33, 0) (340, 7) (94, 0) (217, 3) (183, 0) (184, 7)),
          (3339941370273920363535082232300056227767025447860521419589289135037, .cond [364] 13 650 (-1) (33, 0) (39, 48) (94, 0) (310, 52) (183, 0) (100, 48)),
          (5214417060359534092699481902426764491214916582323727066613000010, .cond [367] 352 118 (-1) (30, 48) (41, 30) (96, 0) (135, 54) (185, 60) (122, 54)),
          (5214417060359534092699481902426764491214916582323727066613000010, .cond [367] 352 685 (1) (30, 48) (159, 53) (96, 0) (206, 57) (185, 60) (107, 57)),
          (6563476245510763990290900732625511818379564599367152320494873919129, .cond [367] 340 3 (1) (12, 5) (10, 24) (96, 0) (176, 3) (7, 8) (146, 32)),
          (1471355628409828400072687008051359233617095481859365959131061231669, .cond [367] 340 19 (1) (12, 5) (154, 0) (96, 0) (187, 5) (7, 8) (186, 8)),
          (1577366401449127148080187063867591992254438969295930335699213481083, .cond [367] 421 3 (1) (341, 17) (10, 24) (96, 0) (95, 24) (187, 0) (148, 24)),
          (573452428197697361279639647266911551680896733181102569791266615419, .cond [367] 421 671 (-1) (341, 17) (12, 5) (96, 0) (273, 5) (187, 0) (35, 5)),
          (1003913973251429786800547416600680440573542236114827765907946865664, .cond [367] 421 334 (-1) (341, 17) (41, 5) (96, 0) (135, 5) (187, 0) (122, 5)),
          (703279509186017492146921927593029696977816915939432189122634165920, .cond [376] 370 11 (1) (264, 24) (342, 12) (263, 0) (170, 24) (6, 12) (188, 12))
        ])
        (RowTree.leaf [
          (545355121835152172052408106738762561078073698684902301250423180010, .cond [376] 430 1 (1) (157, 21) (16, 0) (263, 0) (189, 6) (189, 0) (171, 6)),
          (545355121835152172052408106738762561078073698684902301250423180010, .cond [376] 430 82 (-1) (157, 21) (38, 4) (263, 0) (307, 1) (189, 0) (95, 25)),
          (282835706413743154465886502389416898136156050428529767199481074739, .cond [376] 1 361 (1) (16, 0) (149, 24) (263, 0) (171, 0) (11, 0) (154, 24)),
          (1577366401449127148080187063867591992254438969295930335699213481083, .cond [394] 388 27 (1) (12, 24) (12, 5) (265, 0) (176, 3) (8, 29) (190, 5)),
          (272677560917576086026204053369381280539036849342451150625211590005, .cond [394] 388 10 (1) (12, 24) (317, 20) (265, 0) (343, 28) (8, 29) (191, 20)),
          (30731279078822672906039144669532774322850152112316418623754996962462, .cond [403] 349 1 (1) (14, 9) (14, 8) (266, 0) (177, 8) (9, 1) (163, 8)),
          (1921497119610605052564719128860842489749841691048671898111785461461, .cond [403] 55 1 (-1) (42, 0) (14, 8) (266, 0) (177, 8) (192, 0) (163, 8)),
          (1921497119610605052564719128860842489749841691048671898111785461461, .cond [403] 55 325 (1) (42, 0) (39, 48) (266, 0) (310, 52) (192, 0) (100, 48)),
          (3500084075782241342574823756632779468640743320844980982160734677392, .cond [715] 712 2 (1) (16, 24) (16, 0) (267, 0) (153, 0) (10, 24) (174, 0)),
          (870597197633946857231571698175763512699693738867127239290013947607, .cond [715] 721 371 (-1) (287, 24) (16, 24) (267, 0) (153, 48) (193, 24) (174, 48)),
          (2302353966937601793459224324230375862843766128939370584483017124577, .cond [715] 721 243 (1) (287, 24) (16, 37) (267, 0) (189, 37) (193, 24) (171, 37)),
          (506696337732399515314464892775586148645877089552911197599096781979, .cond [715] 721 47 (-1) (287, 24) (43, 12) (267, 0) (291, 57) (193, 24) (126, 57)),
          (925060431571255420913187733279026201498195300519332147593906394991, .cond [715] 721 20 (-1) (287, 24) (281, 12) (267, 0) (145, 9) (193, 24) (49, 12)),
          (526715897378753272719544913860068746169195239983785615308834248140, .cond [1, 3] 63 324 (1) (290, 0) (46, 8) (44, 0) (344, 0) (69, 0) (194, 8))
        ])))

def cert3Chunk3 : RowTree (Int × PairRow) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          (26531987276546888640251513062250519688823255246254347569740004867881, .cond [1, 3] 108 9 (1) (46, 0) (99, 0) (44, 0) (102, 0) (38, 0) (195, 0)),
          (288946935279790233468378816370051502218021306924612315505531648340, .cond [1, 3] 189 9 (1) (47, 0) (99, 0) (44, 0) (115, 0) (39, 0) (196, 0)),
          (288946935279790233468378816370051502218021306924612315505531648340, .cond [1, 3] 432 9 (-1) (220, 0) (99, 0) (44, 0) (219, 0) (41, 0) (197, 0)),
          (1597051283061305042062947908160798080785358237927181680489860434758, .cond [1, 27] 3 9 (1) (50, 0) (50, 12) (48, 0) (123, 0) (37, 0) (198, 12)),
          (55268821853330437397389643576878649029207844395296538440655741040954, .cond [1, 27] 3 243 (1) (50, 0) (50, 13) (48, 0) (345, 2) (37, 0) (199, 13)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [1, 108] 27 9 (-1) (50, 1) (46, 12) (45, 0) (345, 3) (43, 0) (200, 12)),
          (545355121835152172052408106738762561078073698684902301250423180010, .cond [1, 108] 513 9 (1) (275, 2) (46, 12) (45, 0) (346, 14) (45, 4) (201, 16)),
          (4736856172029700277075862558543226966739251513488594656103947346633, .cond [1, 120] 111 243 (1) (78, 12) (176, 0) (6, 0) (150, 12) (145, 12) (202, 12)),
          (2490000453883919674581048498132970184683370493202293845089787168481, .cond [1, 189] 3 243 (-1) (47, 0) (283, 37) (8, 0) (347, 6) (203, 0) (204, 37)),
          (2490000453883919674581048498132970184683370493202293845089787168481, .cond [1, 189] 3 336 (1) (47, 0) (147, 6) (8, 0) (111, 6) (203, 0) (205, 6)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [1, 189] 27 9 (-1) (50, 1) (47, 12) (8, 0) (345, 3) (53, 0) (206, 12)),
          (1597051283061305042062947908160798080785358237927181680489860434758, .cond [1, 189] 243 81 (-1) (283, 37) (50, 1) (8, 0) (123, 1) (56, 0) (198, 1)),
          (21369736971315507310278482872243656572711355803239536717255157380, .cond [1, 351] 270 9 (-1) (49, 25) (164, 12) (165, 0) (348, 16) (75, 4) (207, 16))
        ])
        (RowTree.leaf [
          (9521719989506283787551428747734366034108499701361873398358206906301, .cond [1, 351] 513 9 (-1) (294, 0) (164, 12) (165, 0) (190, 12) (78, 0) (208, 12)),
          (1500377717741505562925443027291964783337843652563025139248379922959, .cond [1, 354] 3 9 (-1) (164, 0) (148, 12) (166, 0) (155, 0) (110, 0) (209, 12)),
          (703279509186017492146921927593029696977816915939432189122634165920, .cond [1, 705] 3 9 (-1) (164, 0) (153, 12) (167, 0) (155, 0) (142, 0) (210, 12)),
          (282835706413743154465886502389416898136156050428529767199481074739, .cond [1, 363] 354 243 (1) (148, 12) (176, 0) (10, 0) (150, 12) (153, 12) (202, 12)),
          (2398573683935823765893770148679370187697804299366122674120254101185, .cond [1, 714] 705 243 (1) (153, 12) (177, 0) (16, 0) (221, 12) (174, 12) (211, 12)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [1, 675] 513 9 (-1) (283, 25) (220, 16) (271, 4) (347, 16) (85, 4) (212, 16)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [1, 675] 27 9 (-1) (49, 1) (220, 16) (271, 4) (348, 12) (82, 4) (213, 16)),
          (1577366401449127148080187063867591992254438969295930335699213481083, .cond [1, 390] 336 6 (1) (176, 8) (273, 0) (12, 0) (150, 8) (190, 0) (214, 0)),
          (146929727684974233366474310375743365626465349711373221178953198280, .cond [10, 21] 1 243 (-1) (99, 0) (275, 45) (101, 48) (123, 6) (215, 48) (216, 45)),
          (15995871506216138095364848977093404300533658960865179637294948798, .cond [10, 21] 55 487 (-1) (104, 48) (104, 54) (101, 48) (252, 50) (217, 48) (218, 54)),
          (15995871506216138095364848977093404300533658960865179637294948798, .cond [10, 21] 55 351 (1) (104, 48) (349, 48) (101, 48) (105, 52) (217, 48) (219, 52)),
          (49997075647363336399299442874421321590146039739265356786459121000, .cond [10, 21] 28 326 (-1) (125, 0) (250, 56) (101, 48) (128, 4) (220, 48) (221, 56)),
          (164491132087319583096959695744548464991146914149104570562137228976, .cond [10, 21] 217 244 (1) (250, 48) (125, 6) (101, 48) (128, 2) (222, 48) (223, 6))
        ]))
      (RowTree.branch
        (RowTree.leaf [
          (164491132087319583096959695744548464991146914149104570562137228976, .cond [10, 21] 217 487 (-1) (250, 48) (104, 54) (101, 48) (350, 50) (222, 48) (224, 54)),
          (856936678964029123009178188518653895215277011934488277605596336980, .cond [4, 63] 9 324 (-1) (49, 36) (52, 0) (19, 0) (216, 7) (119, 0) (225, 0)),
          (164491132087319583096959695744548464991146914149104570562137228976, .cond [4, 63] 333 3 (1) (67, 4) (290, 0) (19, 0) (139, 4) (226, 0) (227, 0)),
          (164491132087319583096959695744548464991146914149104570562137228976, .cond [4, 63] 333 12 (-1) (67, 4) (125, 24) (19, 0) (128, 28) (226, 0) (223, 24)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [4, 117] 9 3 (-1) (274, 36) (78, 0) (20, 0) (102, 0) (228, 0) (229, 0)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [4, 117] 9 567 (1) (274, 36) (110, 0) (20, 0) (227, 44) (228, 0) (230, 0)),
          (703279509186017492146921927593029696977816915939432189122634165920, .cond [4, 225] 9 3 (-1) (274, 36) (222, 0) (23, 0) (102, 0) (129, 0) (231, 0)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [4, 189] 27 3 (1) (46, 1) (47, 0) (21, 0) (345, 0) (232, 0) (206, 0)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [4, 189] 27 9 (-1) (46, 1) (168, 36) (21, 0) (348, 7) (232, 0) (233, 36)),
          (1846299089775683982799220416614593888784357804545605612446502766217, .cond [352, 705] 360 351 (-1) (277, 5) (164, 0) (278, 5) (155, 0) (47, 5) (234, 0)),
          (2789616449056682762800880303294056734432087393276318123777084081438, .cond [4, 360] 414 3 (-1) (63, 0) (148, 0) (276, 0) (151, 0) (106, 0) (235, 0)),
          (211392404281956806736664880852256661216941891192266593040035962240, .cond [4, 360] 703 567 (1) (277, 1) (63, 8) (276, 0) (202, 25) (46, 24) (236, 32)),
          (1328364745265863464313955130118216570828844251611988585456474866495, .cond [4, 711] 657 3 (-1) (182, 7) (153, 0) (281, 0) (221, 8) (237, 8) (238, 8))
        ])
        (RowTree.leaf [
          (1328364745265863464313955130118216570828844251611988585456474866495, .cond [4, 711] 657 567 (1) (182, 7) (323, 0) (281, 0) (232, 7) (237, 8) (239, 0)),
          (5293053938854320694729588633132656949553857186811020843891043794338, .cond [4, 711] 576 3 (-1) (323, 6) (153, 0) (281, 0) (351, 6) (138, 6) (240, 6)),
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [4, 675] 333 3 (1) (302, 4) (220, 4) (301, 4) (352, 4) (88, 4) (241, 4)),
          (164491132087319583096959695744548464991146914149104570562137228976, .cond [4, 387] 676 27 (1) (280, 25) (179, 7) (279, 0) (249, 1) (48, 24) (242, 7)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [4, 684] 657 3 (-1) (182, 7) (156, 8) (317, 8) (221, 8) (116, 8) (243, 8)),
          (272677560917576086026204053369381280539036849342451150625211590005, .cond [4, 684] 9 3 (1) (343, 40) (156, 8) (317, 8) (219, 4) (191, 8) (244, 8)),
          (28048793379834326851298034234734961480709970668723679707179976885000, .cond [19, 21] 1 243 (-1) (99, 0) (294, 37) (53, 0) (123, 6) (245, 0) (246, 37)),
          (2738329820819397167396595049169960897695371331585456146450033103617, .cond [19, 21] 27 243 (-1) (294, 1) (294, 37) (53, 0) (190, 13) (247, 0) (248, 37)),
          (2738329820819397167396595049169960897695371331585456146450033103617, .cond [19, 21] 27 603 (1) (294, 1) (286, 13) (53, 0) (353, 1) (247, 0) (249, 13)),
          (2890793408205081256392821844154476572816899342400071530609992523129, .cond [19, 21] 28 243 (1) (116, 0) (294, 37) (53, 0) (246, 37) (250, 0) (251, 37)),
          (2890793408205081256392821844154476572816899342400071530609992523129, .cond [19, 21] 28 650 (-1) (116, 0) (129, 8) (53, 0) (354, 4) (250, 0) (252, 8)),
          (257055748400548677725575889766569691561150553419956885972913969579, .cond [19, 21] 55 243 (1) (118, 0) (294, 37) (53, 0) (248, 37) (253, 0) (254, 37)),
          (285050198641662716321959048180839456877040930135381953777940870139, .cond [19, 21] 55 568 (-1) (118, 0) (355, 10) (53, 0) (356, 4) (253, 0) (255, 10)),
          (26974220650858561998598982577025194098383678624314122174605145528081, .cond [19, 21] 108 243 (1) (54, 1) (294, 37) (53, 0) (228, 37) (256, 0) (257, 37))
        ])))
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          (26974220650858561998598982577025194098383678624314122174605145528081, .cond [19, 21] 108 414 (-1) (54, 1) (355, 8) (53, 0) (357, 49) (256, 0) (258, 8)),
          (758284426910478442618090094067877115529668420190352085049668688531, .cond [19, 21] 109 243 (1) (129, 0) (294, 37) (53, 0) (204, 37) (259, 0) (260, 37)),
          (758284426910478442618090094067877115529668420190352085049668688531, .cond [19, 21] 109 567 (-1) (129, 0) (114, 49) (53, 0) (131, 25) (259, 0) (261, 49)),
          (545355121835152172052408106738762561078073698684902301250423180010, .cond [19, 21] 217 243 (1) (120, 0) (294, 37) (53, 0) (209, 37) (262, 0) (263, 37)),
          (545355121835152172052408106738762561078073698684902301250423180010, .cond [19, 21] 217 324 (-1) (120, 0) (54, 49) (53, 0) (358, 37) (262, 0) (264, 61)),
          (288946935279790233468378816370051502218021306924612315505531648340, .cond [19, 21] 432 9 (1) (359, 1) (99, 0) (53, 0) (219, 0) (265, 0) (197, 0)),
          (288946935279790233468378816370051502218021306924612315505531648340, .cond [19, 21] 432 36 (-1) (359, 1) (116, 0) (53, 0) (360, 6) (265, 0) (266, 2)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [28, 30] 1 9 (-1) (50, 0) (122, 36) (68, 0) (123, 0) (267, 0) (268, 36)),
          (2037837362515097562370537052049878600290387165209139810890371274579, .cond [28, 30] 36 342 (1) (116, 0) (76, 0) (68, 0) (193, 4) (269, 0) (270, 0)),
          (573452428197697361279639647266911551680896733181102569791266615419, .cond [28, 30] 36 567 (1) (116, 0) (235, 49) (68, 0) (191, 49) (269, 0) (271, 49)),
          (2611289790712794923650176699316790151971283898390242380681637889998, .cond [28, 30] 36 675 (-1) (116, 0) (306, 4) (68, 0) (354, 4) (269, 0) (272, 4)),
          (895129409350855949633207555367371811230765172968426043763234148424, .cond [28, 30] 63 333 (1) (104, 0) (361, 0) (68, 0) (105, 4) (273, 0) (274, 0)),
          (990781794411514540566720657606582335905804123729073964407329459824, .cond [28, 30] 63 675 (-1) (104, 0) (306, 4) (68, 0) (350, 4) (273, 0) (275, 4))
        ])
        (RowTree.leaf [
          (545355121835152172052408106738762561078073698684902301250423180010, .cond [28, 30] 82 9 (1) (77, 0) (122, 36) (68, 0) (231, 36) (276, 0) (277, 36)),
          (2207690348486007609008817285522827076959320504944563975201974983276, .cond [28, 30] 82 488 (-1) (77, 0) (77, 2) (68, 0) (124, 1) (276, 0) (278, 13)),
          (545355121835152172052408106738762561078073698684902301250423180010, .cond [28, 30] 82 658 (1) (77, 0) (307, 0) (68, 0) (210, 0) (276, 0) (279, 0)),
          (1116980104815703264904001072045301954803173107574759372701128623256, .cond [28, 30] 82 657 (1) (77, 0) (76, 0) (68, 0) (362, 0) (276, 0) (280, 0)),
          (26367496144459569057154553366505971223832108332105242999177867638905, .cond [28, 30] 649 9 (1) (194, 4) (122, 36) (68, 0) (233, 40) (281, 0) (282, 36)),
          (26367496144459569057154553366505971223832108332105242999177867638905, .cond [28, 30] 649 11 (-1) (194, 4) (116, 0) (68, 0) (193, 4) (281, 0) (283, 0)),
          (587572942464544880360777766062605584757227230860907351710629727860, .cond [55, 57] 1 657 (-1) (50, 0) (363, 0) (71, 0) (221, 8) (284, 0) (285, 0)),
          (1418444250663315310970363103439213738017183756811849521477503673576, .cond [55, 57] 63 324 (1) (118, 0) (108, 49) (71, 0) (364, 49) (286, 0) (287, 49)),
          (1418444250663315310970363103439213738017183756811849521477503673576, .cond [55, 57] 63 675 (-1) (118, 0) (239, 4) (71, 0) (121, 4) (286, 0) (288, 4)),
          (1283808100609693638669944368289916957191120022754077457544624011914, .cond [55, 57] 163 9 (1) (87, 0) (365, 36) (71, 0) (236, 36) (289, 0) (290, 36)),
          (2828967076311809858999526269660689840699349471721098232195084159960, .cond [55, 57] 163 11 (-1) (87, 0) (118, 0) (71, 0) (256, 0) (289, 0) (291, 0)),
          (792088965851997311804191289205322532469775945358992416667404459525, .cond [55, 57] 163 333 (1) (87, 0) (72, 55) (71, 0) (366, 0) (289, 0) (292, 67)),
          (753070009850118908525390612165450351038453503608028357983055688521, .cond [55, 57] 163 334 (1) (87, 0) (135, 0) (71, 0) (205, 0) (289, 0) (293, 0)),
          (26974220650858561998598982577025194098383678624314122174605145528081, .cond [55, 57] 324 9 (-1) (108, 49) (365, 36) (71, 0) (237, 36) (103, 0) (294, 36))
        ]))
      (RowTree.branch
        (RowTree.leaf [
          (26912851266294721229206961473244733784910182030790145300428290818915, .cond [7, 36] 657 3 (1) (65, 4) (162, 0) (308, 0) (367, 4) (97, 0) (295, 0)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [37, 39] 10 324 (-1) (275, 1) (110, 55) (288, 12) (227, 1) (296, 12) (230, 55)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [37, 39] 10 650 (1) (275, 1) (289, 49) (288, 12) (249, 7) (296, 12) (297, 49)),
          (26912851266294721229206961473244733784910182030790145300428290818915, .cond [37, 39] 658 2 (-1) (312, 16) (162, 0) (288, 12) (367, 4) (104, 12) (295, 0)),
          (28040795444081218782250351810246414778559703839243247117361329410601, .cond [73, 75] 1 567 (-1) (162, 0) (368, 49) (62, 12) (369, 0) (298, 12) (299, 49)),
          (28040795444081218782250351810246414778559703839243247117361329410601, .cond [73, 75] 1 675 (1) (162, 0) (314, 16) (62, 12) (352, 4) (298, 12) (300, 16)),
          (26974220650858561998598982577025194098383678624314122174605145528081, .cond [73, 75] 324 9 (1) (63, 49) (365, 36) (62, 12) (237, 36) (301, 12) (294, 36)),
          (26974220650858561998598982577025194098383678624314122174605145528081, .cond [73, 75] 324 27 (-1) (63, 49) (294, 1) (62, 12) (228, 1) (301, 12) (257, 1)),
          (758284426910478442618090094067877115529668420190352085049668688531, .cond [73, 75] 325 27 (-1) (206, 49) (294, 1) (62, 12) (204, 1) (302, 12) (260, 1)),
          (758284426910478442618090094067877115529668420190352085049668688531, .cond [73, 75] 325 29 (1) (206, 49) (365, 36) (62, 12) (137, 40) (302, 12) (303, 36)),
          (545355121835152172052408106738762561078073698684902301250423180010, .cond [46, 48] 649 27 (-1) (211, 49) (294, 1) (127, 12) (209, 1) (304, 12) (263, 1)),
          (545355121835152172052408106738762561078073698684902301250423180010, .cond [46, 48] 649 28 (1) (211, 49) (122, 36) (127, 12) (233, 40) (304, 12) (282, 36)),
          (146929727684974233366474310375743365626465349711373221178953198280, .cond [64, 66] 55 324 (-1) (365, 36) (112, 55) (60, 12) (237, 36) (305, 12) (306, 55))
        ])
        (RowTree.leaf [
          (146929727684974233366474310375743365626465349711373221178953198280, .cond [64, 66] 55 351 (1) (365, 36) (322, 16) (60, 12) (137, 40) (305, 12) (307, 16)),
          (1202697105730536698899612705044616864701778869237983431375560060, .cond [64, 66] 28 324 (-1) (116, 0) (112, 55) (60, 12) (117, 49) (308, 12) (309, 55)),
          (1202697105730536698899612705044616864701778869237983431375560060, .cond [64, 66] 28 567 (1) (116, 0) (61, 55) (60, 12) (191, 49) (308, 12) (310, 55)),
          (82780769421765949384107986696857785752078154031119864140137870260, .cond [64, 66] 1 324 (-1) (290, 0) (112, 55) (60, 12) (344, 0) (311, 12) (312, 55)),
          (164491132087319583096959695744548464991146914149104570562137228976, .cond [64, 66] 334 2 (-1) (322, 16) (290, 0) (60, 12) (139, 4) (135, 12) (227, 0)),
          (573452428197697361279639647266911551680896733181102569791266615419, .cond [109, 111] 117 243 (1) (129, 0) (178, 37) (55, 1) (204, 37) (313, 1) (314, 37)),
          (573452428197697361279639647266911551680896733181102569791266615419, .cond [109, 111] 117 567 (-1) (129, 0) (130, 25) (55, 1) (131, 25) (313, 1) (315, 25)),
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [109, 111] 468 189 (-1) (289, 1) (87, 0) (55, 1) (366, 0) (65, 1) (316, 0)),
          (823637723253303787379226867559907416179788773192948580909655330879, .cond [217, 219] 649 9 (1) (243, 1) (230, 36) (57, 1) (242, 40) (317, 1) (318, 40)),
          (823637723253303787379226867559907416179788773192948580909655330879, .cond [217, 219] 649 11 (-1) (243, 1) (120, 0) (57, 1) (370, 1) (317, 1) (319, 4)),
          (841755767179596851558144335631566431329615421268482598037140874640, .cond [217, 219] 487 9 (1) (239, 2) (230, 36) (57, 1) (198, 38) (320, 1) (321, 36)),
          (879251887629167636991737002420065637833044764131074974561986687240, .cond [217, 219] 487 82 (-1) (239, 2) (77, 0) (57, 1) (252, 1) (320, 1) (322, 1)),
          (526715897378753272719544913860068746169195239983785615308834248140, .cond [217, 219] 603 189 (-1) (291, 1) (77, 0) (57, 1) (362, 0) (71, 1) (323, 0)),
          (573452428197697361279639647266911551680896733181102569791266615419, .cond [7, 117] 109 243 (-1) (129, 0) (181, 43) (27, 0) (204, 37) (159, 0) (324, 43))
        ])))

def cert3Chunk4 : RowTree (Int × PairRow) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          (1418444250663315310970363103439213738017183756811849521477503673576, .cond [7, 117] 495 3 (-1) (311, 2) (78, 0) (27, 0) (139, 2) (101, 0) (325, 0)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [235, 237] 217 244 (-1) (230, 36) (326, 6) (138, 12) (233, 38) (326, 12) (327, 6)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [235, 237] 217 594 (1) (230, 36) (314, 14) (138, 12) (198, 38) (326, 12) (328, 14)),
          (28040795444081218782250351810246414778559703839243247117361329410601, .cond [235, 237] 1 243 (-1) (78, 0) (95, 37) (138, 12) (150, 0) (329, 12) (330, 37)),
          (28040795444081218782250351810246414778559703839243247117361329410601, .cond [235, 237] 1 567 (1) (78, 0) (328, 12) (138, 12) (111, 0) (329, 12) (331, 12)),
          (257055748400548677725575889766569691561150553419956885972913969579, .cond [235, 237] 487 189 (-1) (199, 6) (371, 12) (138, 12) (372, 6) (68, 12) (332, 12)),
          (355757905522043053827909327668260335464172315808387270572917048898, .cond [127, 129] 352 189 (-1) (90, 43) (142, 12) (141, 12) (373, 42) (333, 12) (334, 12)),
          (355757905522043053827909327668260335464172315808387270572917048898, .cond [127, 129] 352 2 (1) (90, 43) (222, 0) (141, 12) (367, 2) (333, 12) (335, 0)),
          (355757905522043053827909327668260335464172315808387270572917048898, .cond [127, 129] 505 1 (-1) (292, 14) (222, 0) (141, 12) (367, 2) (73, 12) (335, 0)),
          (841755767179596851558144335631566431329615421268482598037140874640, .cond [127, 129] 595 2 (-1) (336, 43) (222, 0) (141, 12) (374, 2) (177, 12) (336, 0)),
          (82780769421765949384107986696857785752078154031119864140137870260, .cond [226, 228] 1 243 (-1) (222, 0) (187, 43) (188, 12) (221, 0) (337, 12) (338, 43)),
          (82780769421765949384107986696857785752078154031119864140137870260, .cond [226, 228] 1 567 (1) (222, 0) (335, 12) (188, 12) (113, 0) (337, 12) (339, 12)),
          (316941385520904272064761974784321267533911683640037383310558548900, .cond [226, 228] 658 2 (-1) (335, 7) (222, 0) (188, 12) (113, 4) (169, 16) (340, 4))
        ])
        (RowTree.leaf [
          (1202697105730536698899612705044616864701778869237983431375560060, .cond [7, 225] 90 657 (-1) (235, 0) (61, 4) (318, 0) (191, 0) (131, 0) (310, 4)),
          (316941385520904272064761974784321267533911683640037383310558548900, .cond [7, 225] 657 3 (1) (61, 4) (222, 0) (318, 0) (113, 4) (125, 4) (340, 4)),
          (841755767179596851558144335631566431329615421268482598037140874640, .cond [7, 225] 495 3 (1) (320, 2) (222, 0) (318, 0) (374, 2) (133, 0) (336, 0)),
          (856936678964029123009178188518653895215277011934488277605596336980, .cond [7, 189] 9 243 (-1) (375, 36) (375, 37) (59, 0) (376, 42) (341, 0) (342, 37)),
          (856936678964029123009178188518653895215277011934488277605596336980, .cond [7, 189] 9 426 (1) (375, 36) (377, 18) (59, 0) (245, 36) (341, 0) (343, 19)),
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [7, 189] 90 243 (1) (235, 0) (375, 37) (59, 0) (234, 43) (344, 0) (345, 37)),
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [7, 189] 90 408 (-1) (235, 0) (142, 13) (59, 0) (143, 7) (344, 0) (346, 13)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [7, 351] 1 9 (-1) (164, 0) (170, 36) (28, 0) (155, 0) (347, 0) (348, 36)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [7, 351] 1 324 (1) (164, 0) (168, 1) (28, 0) (348, 0) (347, 0) (233, 1)),
          (135410052849649715350461610501012673514813002399280044389987161984, .cond [352, 354] 244 82 (1) (70, 1) (70, 13) (88, 1) (252, 49) (349, 1) (350, 37)),
          (135410052849649715350461610501012673514813002399280044389987161984, .cond [352, 354] 244 10 (-1) (70, 1) (277, 7) (88, 1) (378, 7) (349, 1) (351, 7)),
          (135410052849649715350461610501012673514813002399280044389987161984, .cond [352, 354] 406 173 (-1) (142, 13) (331, 19) (88, 1) (379, 42) (352, 13) (353, 19)),
          (135410052849649715350461610501012673514813002399280044389987161984, .cond [352, 354] 406 1 (1) (142, 13) (164, 0) (88, 1) (190, 0) (352, 13) (208, 0))
        ]))
      (RowTree.branch
        (RowTree.leaf [
          (573452428197697361279639647266911551680896733181102569791266615419, .cond [352, 354] 360 243 (-1) (284, 1) (178, 37) (88, 1) (204, 37) (61, 1) (314, 37)),
          (156779789820965222660740093373256330087524358202519581107242319364, .cond [703, 705] 649 11 (1) (144, 1) (380, 1) (79, 1) (209, 1) (136, 1) (354, 1)),
          (1500377717741505562925443027291964783337843652563025139248379922959, .cond [7, 360] 9 3 (1) (170, 36) (148, 0) (30, 0) (155, 0) (57, 0) (209, 0)),
          (15995871506216138095364848977093404300533658960865179637294948798, .cond [361, 363] 244 351 (-1) (361, 6) (349, 0) (149, 12) (105, 2) (355, 18) (219, 2)),
          (15995871506216138095364848977093404300533658960865179637294948798, .cond [361, 363] 244 82 (1) (361, 6) (361, 4) (149, 12) (381, 8) (355, 18) (356, 8)),
          (15995871506216138095364848977093404300533658960865179637294948798, .cond [361, 363] 415 164 (-1) (328, 19) (361, 4) (149, 12) (381, 0) (151, 12) (356, 4)),
          (2578224044774725956064215422441800073215145502084051530737048119198, .cond [361, 363] 415 2 (1) (328, 19) (148, 0) (149, 12) (151, 0) (151, 12) (235, 0)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [721, 723] 703 567 (1) (152, 36) (86, 20) (93, 12) (382, 36) (59, 12) (357, 25)),
          (211392404281956806736664880852256661216941891192266593040035962240, .cond [721, 723] 586 181 (-1) (86, 12) (63, 13) (93, 12) (202, 18) (358, 12) (236, 13)),
          (211392404281956806736664880852256661216941891192266593040035962240, .cond [721, 723] 586 1 (1) (86, 12) (148, 0) (93, 12) (151, 0) (358, 12) (235, 0)),
          (28040795444081218782250351810246414778559703839243247117361329410601, .cond [721, 723] 1 243 (1) (148, 0) (95, 37) (93, 12) (150, 0) (54, 12) (330, 37)),
          (2295968069917220502423142846723948445243758932805473858345103762446, .cond [370, 372] 343 243 (1) (189, 7) (189, 43) (287, 12) (351, 19) (63, 20) (359, 43)),
          (1185373862121898528555223252185073908040593021364611211781888501321, .cond [370, 372] 424 659 (-1) (377, 18) (189, 7) (287, 12) (351, 7) (360, 18) (359, 7))
        ])
        (RowTree.leaf [
          (2302353966937601793459224324230375862843766128939370584483017124577, .cond [370, 372] 424 1 (1) (377, 18) (153, 0) (287, 12) (351, 6) (360, 18) (240, 6)),
          (1116980104815703264904001072045301954803173107574759372701128623256, .cond [370, 372] 424 82 (-1) (377, 18) (76, 4) (287, 12) (362, 0) (360, 18) (280, 4)),
          (148132424790704770065373923080787982491167128580611204610328758340, .cond [712, 714] 703 567 (1) (152, 36) (214, 12) (154, 12) (382, 36) (176, 12) (361, 12)),
          (1471355628409828400072687008051359233617095481859365959131061231669, .cond [712, 714] 658 2 (1) (187, 7) (153, 0) (154, 12) (221, 8) (186, 20) (238, 8)),
          (2990699971916718901270364308902281086710091057871650259408026669761, .cond [712, 714] 577 2 (1) (214, 18) (153, 0) (154, 12) (351, 6) (172, 18) (240, 6)),
          (142990883143964935758731877933142662788251230247377373674586365174, .cond [712, 714] 577 83 (-1) (214, 18) (363, 4) (154, 12) (208, 1) (172, 18) (362, 4)),
          (142990883143964935758731877933142662788251230247377373674586365174, .cond [712, 714] 487 1 (-1) (363, 6) (153, 0) (154, 12) (221, 0) (363, 18) (238, 0)),
          (142990883143964935758731877933142662788251230247377373674586365174, .cond [712, 714] 487 83 (1) (363, 6) (363, 4) (154, 12) (208, 49) (363, 18) (362, 8)),
          (82780769421765949384107986696857785752078154031119864140137870260, .cond [712, 714] 1 243 (1) (153, 0) (187, 43) (154, 12) (221, 0) (175, 12) (338, 43)),
          (703279509186017492146921927593029696977816915939432189122634165920, .cond [7, 711] 9 3 (1) (170, 36) (153, 0) (342, 0) (155, 0) (188, 0) (210, 0)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [676, 678] 649 9 (-1) (144, 1) (174, 44) (175, 1) (229, 1) (364, 1) (365, 44)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [676, 678] 649 11 (1) (144, 1) (296, 1) (175, 1) (209, 1) (364, 1) (366, 1)),
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [676, 678] 36 675 (-1) (332, 7) (220, 4) (175, 1) (352, 4) (161, 1) (241, 4)),
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [7, 675] 333 243 (-1) (303, 4) (375, 37) (173, 4) (234, 43) (89, 4) (345, 37))
        ])))
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [7, 387] 55 675 (1) (199, 0) (172, 40) (285, 0) (198, 40) (67, 0) (367, 40)),
          (573452428197697361279639647266911551680896733181102569791266615419, .cond [7, 387] 379 27 (1) (286, 25) (181, 7) (285, 0) (204, 1) (62, 0) (324, 7)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [7, 387] 649 513 (1) (291, 49) (383, 4) (285, 0) (384, 31) (368, 0) (369, 4)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [7, 387] 649 675 (-1) (291, 49) (172, 40) (285, 0) (198, 40) (368, 0) (367, 40)),
          (1577366401449127148080187063867591992254438969295930335699213481083, .cond [694, 696] 28 2 (-1) (361, 0) (273, 0) (341, 12) (150, 8) (370, 12) (214, 0)),
          (1577366401449127148080187063867591992254438969295930335699213481083, .cond [694, 696] 28 513 (1) (361, 0) (368, 13) (341, 12) (381, 2) (370, 12) (371, 13)),
          (272677560917576086026204053369381280539036849342451150625211590005, .cond [397, 399] 19 1 (-1) (359, 25) (156, 8) (157, 20) (219, 4) (372, 20) (244, 8)),
          (272677560917576086026204053369381280539036849342451150625211590005, .cond [397, 399] 19 657 (1) (359, 25) (363, 0) (157, 20) (121, 4) (372, 20) (373, 0)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [685, 687] 658 2 (1) (187, 7) (156, 8) (333, 20) (221, 8) (164, 20) (243, 8)),
          (5498415562195923624118722518178890651915614446581147718267609958188, .cond [28, 66] 30 324 (1) (116, 0) (329, 53) (64, 0) (117, 49) (374, 0) (375, 53)),
          (1157333690516113790744678258338676632344223299526852593715759230858, .cond [28, 66] 30 351 (-1) (116, 0) (217, 4) (64, 0) (193, 4) (374, 0) (376, 4)),
          (4341081871679809833374044259840214019571391147054295124551850727330, .cond [28, 66] 30 675 (-1) (116, 0) (309, 5) (64, 0) (354, 4) (374, 0) (377, 5)),
          (578666845258056895372339129169338316172111649763426296857879615429, .cond [28, 66] 82 649 (1) (194, 5) (217, 4) (64, 0) (193, 5) (378, 0) (376, 5))
        ])
        (RowTree.leaf [
          (578666845258056895372339129169338316172111649763426296857879615429, .cond [28, 66] 82 488 (-1) (194, 5) (194, 17) (64, 0) (193, 5) (378, 0) (379, 17)),
          (21369736971315507310278482872243656572711355803239536717255157380, .cond [31, 63] 4 324 (-1) (49, 36) (67, 51) (66, 0) (216, 7) (380, 0) (381, 51)),
          (6975824814978205084725356269446344231435424857276890095701019861075, .cond [31, 63] 55 324 (1) (118, 0) (67, 51) (66, 0) (364, 49) (382, 0) (383, 51)),
          (3339941370273920363535082232300056227767025447860521419589289135037, .cond [31, 63] 55 351 (-1) (118, 0) (310, 4) (66, 0) (385, 4) (382, 0) (384, 4)),
          (3635883444704284721190274037146288003668399409416368676111730726038, .cond [31, 63] 55 675 (-1) (118, 0) (97, 4) (66, 0) (121, 4) (382, 0) (385, 4)),
          (1014342807372148854985946380405533969555972069279475220041172865684, .cond [31, 63] 85 652 (1) (238, 0) (310, 4) (66, 0) (385, 3) (386, 0) (384, 51)),
          (1014342807372148854985946380405533969555972069279475220041172865684, .cond [31, 63] 85 494 (-1) (238, 0) (238, 2) (66, 0) (385, 3) (386, 0) (387, 2)),
          (5854173467717966677946631845847150987379786762389534988840527007086, .cond [109, 228] 111 243 (1) (129, 0) (75, 41) (180, 5) (204, 37) (388, 5) (389, 41)),
          (5854173467717966677946631845847150987379786762389534988840527007086, .cond [109, 228] 111 567 (-1) (129, 0) (312, 29) (180, 5) (131, 25) (388, 5) (390, 29)),
          (21369736971315507310278482872243656572711355803239536717255157380, .cond [112, 225] 4 243 (-1) (274, 36) (183, 39) (184, 0) (216, 42) (391, 0) (392, 39)),
          (21369736971315507310278482872243656572711355803239536717255157380, .cond [112, 225] 4 567 (1) (274, 36) (322, 27) (184, 0) (227, 44) (391, 0) (393, 27)),
          (7521905906727458003045325168361852181361180289758747745384192677114, .cond [112, 225] 217 243 (1) (120, 0) (183, 39) (184, 0) (209, 37) (394, 0) (395, 39)),
          (7521905906727458003045325168361852181361180289758747745384192677114, .cond [112, 225] 217 567 (-1) (120, 0) (322, 27) (184, 0) (370, 25) (394, 0) (396, 27)),
          (5838409060689472866781996739871419510631930885495923145141466974348, .cond [355, 711] 409 7 (1) (324, 15) (380, 1) (293, 3) (386, 13) (139, 15) (397, 13))
        ]))
      (RowTree.branch
        (RowTree.leaf [
          (21369736971315507310278482872243656572711355803239536717255157380, .cond [355, 711] 4 328 (1) (169, 36) (183, 3) (293, 3) (216, 7) (76, 3) (392, 3)),
          (578666845258056895372339129169338316172111649763426296857879615429, .cond [379, 687] 244 11 (-1) (65, 5) (286, 25) (73, 29) (191, 1) (398, 29) (399, 25)),
          (578666845258056895372339129169338316172111649763426296857879615429, .cond [379, 687] 244 326 (1) (65, 5) (217, 4) (73, 29) (193, 5) (398, 29) (376, 5)),
          (6427625895915664039226271493114062539060683495570637558631793622505, .cond [379, 687] 381 27 (-1) (286, 25) (75, 5) (73, 29) (204, 1) (79, 29) (389, 5)),
          (7521905906727458003045325168361852181361180289758747745384192677114, .cond [382, 684] 676 27 (-1) (296, 1) (183, 3) (295, 3) (209, 1) (80, 3) (395, 3)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [37, 30] 10 2 (1) (49, 24) (122, 0) (300, 24) (123, 0) (400, 24) (268, 0)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [37, 30] 10 324 (-1) (49, 24) (302, 49) (300, 24) (216, 5) (400, 24) (401, 49)),
          (545355121835152172052408106738762561078073698684902301250423180010, .cond [37, 30] 91 2 (-1) (306, 1) (122, 0) (300, 24) (231, 0) (94, 24) (277, 0)),
          (26912851266294721229206961473244733784910182030790145300428290818915, .cond [37, 30] 658 2 (-1) (309, 28) (122, 0) (300, 24) (233, 4) (98, 24) (282, 0)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [64, 57] 55 567 (-1) (365, 36) (320, 49) (316, 24) (240, 36) (402, 48) (403, 49)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [64, 57] 55 675 (1) (365, 36) (321, 1) (316, 24) (198, 40) (402, 48) (404, 52)),
          (587572942464544880360777766062605584757227230860907351710629727860, .cond [64, 57] 10 324 (-1) (49, 24) (387, 49) (316, 24) (216, 5) (405, 24) (406, 49)),
          (587572942464544880360777766062605584757227230860907351710629727860, .cond [64, 57] 10 567 (1) (49, 24) (320, 49) (316, 24) (388, 24) (405, 24) (407, 49))
        ])
        (RowTree.leaf [
          (1283808100609693638669944368289916957191120022754077457544624011914, .cond [64, 57] 172 2 (-1) (239, 1) (365, 0) (316, 24) (236, 0) (123, 24) (290, 0)),
          (758284426910478442618090094067877115529668420190352085049668688531, .cond [64, 57] 334 2 (-1) (97, 49) (365, 0) (316, 24) (137, 4) (113, 24) (303, 0)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [226, 219] 217 243 (-1) (230, 36) (185, 37) (186, 1) (229, 37) (408, 1) (409, 37)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [226, 219] 217 567 (1) (230, 36) (319, 25) (186, 1) (242, 36) (408, 1) (410, 25)),
          (823637723253303787379226867559907416179788773192948580909655330879, .cond [226, 219] 658 2 (-1) (319, 1) (230, 0) (186, 1) (242, 4) (127, 1) (318, 4)),
          (841755767179596851558144335631566431329615421268482598037140874640, .cond [226, 219] 496 2 (-1) (321, 26) (230, 0) (186, 1) (198, 2) (134, 1) (321, 0)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [352, 372] 3 351 (1) (298, 24) (170, 0) (297, 7) (155, 0) (83, 7) (348, 0)),
          (3547900875967161205418970397361933849961755813466670208826752769969, .cond [361, 354] 415 19 (1) (314, 13) (145, 3) (313, 1) (389, 15) (108, 13) (411, 15)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [685, 678] 676 27 (1) (174, 44) (185, 1) (299, 1) (229, 1) (86, 1) (409, 1)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [685, 678] 658 2 (1) (185, 1) (174, 8) (299, 1) (229, 9) (117, 1) (365, 8)),
          (4235070779624776313168289787667428038997790620828947463352523283461, .cond [28, 336] 649 252 (1) (217, 4) (84, 0) (340, 0) (161, 6) (184, 0) (412, 0)),
          (820370639732063086791703813852566211669025959678151444838402460341, .cond [28, 390] 354 27 (-1) (326, 12) (176, 8) (272, 1) (150, 20) (149, 3) (202, 20)),
          (895129409350855949633207555367371811230765172968426043763234148424, .cond [28, 390] 66 513 (-1) (329, 53) (361, 13) (272, 1) (105, 17) (157, 1) (274, 13)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [28, 687] 1 567 (1) (177, 8) (390, 0) (305, 0) (391, 8) (92, 0) (413, 0))
        ])))

def cert3Chunk5 : RowTree (Int × PairRow) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          (2117595432740357266753164478657309223071059093481483968766010292483, .cond [28, 687] 651 27 (-1) (76, 12) (177, 8) (305, 0) (221, 20) (414, 12) (211, 20)),
          (4155432795255454829123701530707187823361446258690623779656381567062, .cond [28, 687] 651 435 (1) (76, 12) (392, 14) (305, 0) (362, 14) (414, 12) (415, 14)),
          (2037837362515097562370537052049878600290387165209139810890371274579, .cond [28, 687] 651 30 (-1) (76, 12) (76, 0) (305, 0) (193, 4) (414, 12) (270, 0)),
          (280978251195466499140605670022060964626745205884638705354243808702, .cond [28, 714] 678 27 (-1) (140, 12) (177, 8) (89, 0) (221, 20) (416, 12) (211, 20)),
          (280978251195466499140605670022060964626745205884638705354243808702, .cond [28, 714] 678 567 (1) (140, 12) (90, 0) (89, 0) (143, 12) (416, 12) (417, 12)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [28, 426] 1 90 (-1) (304, 8) (84, 2) (82, 0) (393, 10) (91, 0) (418, 2)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [28, 426] 219 246 (1) (394, 0) (84, 2) (82, 0) (161, 4) (419, 0) (412, 2)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [28, 426] 219 567 (-1) (394, 0) (383, 48) (82, 0) (384, 0) (419, 0) (369, 48)),
          (753070009850118908525390612165450351038453503608028357983055688521, .cond [31, 360] 85 7 (-1) (206, 0) (135, 0) (159, 0) (205, 0) (107, 0) (293, 0)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [31, 360] 652 7 (1) (75, 40) (135, 0) (159, 0) (137, 40) (111, 0) (420, 0)),
          (573452428197697361279639647266911551680896733181102569791266615419, .cond [703, 390] 568 2 (1) (331, 54) (75, 4) (330, 9) (204, 0) (160, 21) (389, 4)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [355, 657] 328 567 (1) (183, 3) (326, 55) (315, 55) (233, 3) (112, 55) (327, 55)),
          (164491132087319583096959695744548464991146914149104570562137228976, .cond [355, 657] 409 324 (-1) (327, 1) (179, 36) (315, 55) (249, 42) (150, 55) (242, 38))
        ])
        (RowTree.leaf [
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [55, 165] 252 108 (1) (334, 42) (106, 0) (40, 0) (395, 42) (165, 0) (421, 0)),
          (546081091749252918319968898915507949925755432481857649683172816039, .cond [55, 363] 381 27 (-1) (199, 12) (176, 8) (80, 0) (150, 20) (422, 12) (202, 20)),
          (546081091749252918319968898915507949925755432481857649683172816039, .cond [55, 363] 381 567 (1) (199, 12) (81, 0) (80, 0) (372, 12) (422, 12) (423, 12)),
          (587572942464544880360777766062605584757227230860907351710629727860, .cond [55, 714] 1 567 (1) (177, 8) (336, 0) (91, 1) (391, 8) (120, 1) (424, 0)),
          (272677560917576086026204053369381280539036849342451150625211590005, .cond [55, 714] 651 675 (1) (363, 12) (97, 52) (91, 1) (121, 4) (425, 3) (385, 52)),
          (272677560917576086026204053369381280539036849342451150625211590005, .cond [55, 714] 651 33 (-1) (363, 12) (363, 0) (91, 1) (121, 4) (425, 3) (373, 0)),
          (3653240146962127426430076348164569703280626171757115328781853144992, .cond [55, 390] 327 27 (-1) (72, 53) (176, 8) (337, 0) (150, 20) (426, 12) (202, 20)),
          (1327641584060355917880940496270047445069572793176069129233736875639, .cond [55, 390] 327 513 (1) (72, 53) (72, 52) (337, 0) (366, 14) (426, 12) (292, 52)),
          (2325598562901771508549135851894522258211053378581046199548116269353, .cond [55, 390] 327 351 (1) (72, 53) (310, 52) (337, 0) (385, 4) (426, 12) (384, 52)),
          (2119730549912353229685131785475369977539348738535061545901141335164, .cond [55, 390] 273 57 (-1) (339, 2) (72, 55) (337, 0) (366, 2) (182, 2) (292, 55)),
          (545355121835152172052408106738762561078073698684902301250423180010, .cond [58, 711] 166 7 (-1) (211, 0) (307, 0) (325, 0) (210, 0) (140, 0) (279, 0)),
          (703279509186017492146921927593029696977816915939432189122634165920, .cond [58, 711] 328 7 (1) (183, 40) (307, 0) (325, 0) (233, 40) (143, 0) (427, 0)),
          (3879720368386728941539411388097967855098205098235300920182230605660, .cond [586, 534] 82 567 (-1) (84, 4) (86, 8) (85, 10) (158, 5) (428, 10) (429, 8))
        ]))
      (RowTree.branch
        (RowTree.leaf [
          (3879720368386728941539411388097967855098205098235300920182230605660, .cond [586, 534] 82 351 (1) (84, 4) (160, 2) (85, 10) (161, 10) (428, 10) (430, 10)),
          (4243068715377884382215972212155974741148057450309380053171170757860, .cond [586, 534] 426 252 (-1) (160, 2) (84, 4) (85, 10) (161, 10) (431, 10) (412, 4)),
          (26531987276546888640251513062250519688823255246254347569740004867881, .cond [1, 3, 9] 108 243 (1) (102, 0) (123, 6) (99, 0) (200, 6) (195, 0) (432, 6)),
          (288946935279790233468378816370051502218021306924612315505531648340, .cond [1, 3, 9] 189 243 (1) (115, 0) (123, 6) (99, 0) (396, 6) (196, 0) (433, 6)),
          (2738329820819397167396595049169960897695371331585456146450033103617, .cond [1, 3, 27] 81 9 (1) (345, 0) (123, 0) (50, 0) (225, 0) (199, 0) (434, 0)),
          (52530492032511040229993048527708688131512473063711082294205707937337, .cond [1, 3, 27] 81 243 (1) (345, 0) (345, 2) (50, 0) (225, 1) (199, 0) (435, 13)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [1, 3, 108] 27 9 (-1) (345, 0) (102, 0) (46, 0) (225, 0) (200, 0) (436, 0)),
          (545355121835152172052408106738762561078073698684902301250423180010, .cond [1, 3, 108] 513 9 (1) (346, 2) (102, 0) (46, 0) (253, 2) (201, 4) (437, 4)),
          (526715897378753272719544913860068746169195239983785615308834248140, .cond [1, 3, 108] 495 81 (1) (344, 6) (345, 0) (46, 0) (397, 6) (194, 0) (438, 0)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [1, 3, 117] 9 243 (-1) (102, 0) (150, 0) (78, 0) (200, 6) (229, 0) (439, 0)),
          (1418444250663315310970363103439213738017183756811849521477503673576, .cond [1, 3, 117] 495 99 (-1) (139, 2) (109, 0) (78, 0) (247, 0) (325, 0) (440, 0)),
          (703279509186017492146921927593029696977816915939432189122634165920, .cond [1, 3, 225] 9 243 (-1) (102, 0) (221, 0) (222, 0) (200, 6) (231, 0) (441, 0)),
          (1846299089775683982799220416614593888784357804545605612446502766217, .cond [1, 3, 351] 9 324 (-1) (155, 0) (348, 0) (164, 0) (200, 0) (234, 0) (442, 0))
        ])
        (RowTree.leaf [
          (21369736971315507310278482872243656572711355803239536717255157380, .cond [1, 3, 351] 270 9 (-1) (348, 4) (155, 0) (164, 0) (200, 4) (207, 4) (443, 4)),
          (9386309936656634072200967137233353360593686698962593353968219744317, .cond [1, 3, 351] 513 9 (-1) (190, 0) (155, 0) (164, 0) (224, 0) (208, 0) (444, 0)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [1, 3, 675] 513 9 (-1) (347, 4) (219, 4) (220, 4) (396, 4) (212, 4) (445, 4)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [1, 3, 675] 27 9 (-1) (348, 0) (219, 4) (220, 4) (200, 0) (213, 4) (446, 4)),
          (2490000453883919674581048498132970184683370493202293845089787168481, .cond [1, 21, 27] 81 243 (-1) (347, 1) (347, 13) (283, 0) (396, 1) (204, 0) (447, 13)),
          (856936678964029123009178188518653895215277011934488277605596336980, .cond [1, 21, 189] 243 81 (-1) (376, 6) (347, 1) (375, 0) (396, 1) (342, 0) (447, 1)),
          (146929727684974233366474310375743365626465349711373221178953198280, .cond [1, 270, 567] 27 9 (-1) (123, 1) (346, 20) (275, 8) (225, 3) (216, 8) (448, 20)),
          (2490000453883919674581048498132970184683370493202293845089787168481, .cond [1, 282, 567] 273 243 (1) (111, 12) (150, 57) (147, 0) (398, 12) (205, 12) (449, 57)),
          (2738329820819397167396595049169960897695371331585456146450033103617, .cond [1, 513, 567] 3 243 (-1) (190, 0) (123, 1) (294, 0) (225, 1) (248, 0) (434, 1)),
          (28048793379834326851298034234734961480709970668723679707179976885000, .cond [1, 513, 567] 27 9 (-1) (123, 1) (190, 12) (294, 0) (225, 3) (246, 0) (450, 12)),
          (2890793408205081256392821844154476572816899342400071530609992523129, .cond [1, 513, 567] 246 9 (1) (246, 0) (190, 12) (294, 0) (192, 12) (251, 0) (451, 12)),
          (257055748400548677725575889766569691561150553419956885972913969579, .cond [1, 513, 567] 489 9 (1) (248, 0) (190, 12) (294, 0) (247, 12) (254, 0) (452, 12)),
          (1110594207795321973867919594538874537203165911440862646563215261125, .cond [1, 579, 189] 570 81 (1) (351, 18) (221, 9) (189, 6) (397, 5) (359, 18) (453, 9)),
          (151405924355865853445826459478106077815346661360145224027282110782, .cond [55, 30, 36] 163 487 (-1) (252, 48) (252, 50) (104, 48) (215, 1) (218, 48) (454, 50))
        ])))
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          (135410052849649715350461610501012673514813002399280044389987161984, .cond [55, 30, 36] 163 650 (1) (252, 48) (105, 52) (104, 48) (215, 1) (218, 48) (455, 52)),
          (164491132087319583096959695744548464991146914149104570562137228976, .cond [55, 30, 36] 649 1 (-1) (350, 52) (123, 0) (104, 48) (200, 0) (224, 48) (432, 0)),
          (49997075647363336399299442874421321590146039739265356786459121000, .cond [217, 111, 117] 244 2 (-1) (128, 2) (102, 0) (250, 48) (200, 6) (221, 48) (456, 0)),
          (3547900875967161205418970397361933849961755813466670208826752769969, .cond [352, 705, 711] 406 1 (1) (389, 21) (155, 0) (145, 9) (224, 0) (411, 21) (444, 0)),
          (135410052849649715350461610501012673514813002399280044389987161984, .cond [703, 354, 360] 487 1 (-1) (378, 1) (155, 0) (277, 1) (200, 6) (351, 1) (443, 6)),
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [163, 84, 108] 252 81 (1) (395, 46) (345, 0) (106, 4) (398, 6) (421, 4) (457, 0)),
          (135410052849649715350461610501012673514813002399280044389987161984, .cond [4, 90, 189] 163 243 (1) (252, 48) (232, 43) (70, 0) (251, 37) (350, 24) (458, 43)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [4, 333, 675] 9 3 (-1) (216, 7) (352, 4) (302, 4) (200, 0) (401, 4) (459, 4)),
          (5498415562195923624118722518178890651915614446581147718267609958188, .cond [4, 657, 351] 252 3 (1) (117, 0) (367, 4) (329, 4) (192, 0) (375, 4) (460, 4)),
          (1418444250663315310970363103439213738017183756811849521477503673576, .cond [4, 171, 189] 495 3 (1) (364, 0) (109, 0) (108, 0) (247, 0) (287, 0) (440, 0)),
          (856936678964029123009178188518653895215277011934488277605596336980, .cond [4, 63, 324] 9 489 (-1) (216, 7) (107, 7) (52, 0) (218, 1) (225, 0) (461, 7)),
          (21369736971315507310278482872243656572711355803239536717255157380, .cond [4, 333, 351] 9 3 (-1) (216, 7) (139, 4) (67, 4) (200, 0) (381, 4) (462, 4)),
          (6975824814978205084725356269446344231435424857276890095701019861075, .cond [4, 333, 351] 495 3 (1) (364, 0) (139, 4) (67, 4) (247, 0) (383, 4) (463, 4))
        ])
        (RowTree.leaf [
          (587572942464544880360777766062605584757227230860907351710629727860, .cond [4, 657, 675] 9 3 (-1) (216, 7) (374, 4) (387, 4) (200, 0) (406, 4) (464, 4)),
          (146929727684974233366474310375743365626465349711373221178953198280, .cond [4, 549, 567] 495 3 (-1) (237, 7) (113, 0) (112, 0) (257, 8) (306, 0) (465, 0)),
          (82780769421765949384107986696857785752078154031119864140137870260, .cond [4, 549, 567] 63 3 (-1) (344, 55) (113, 0) (112, 0) (397, 0) (312, 0) (466, 0)),
          (1202697105730536698899612705044616864701778869237983431375560060, .cond [4, 549, 567] 252 3 (-1) (117, 0) (113, 0) (112, 0) (192, 0) (309, 0) (467, 0)),
          (545355121835152172052408106738762561078073698684902301250423180010, .cond [4, 513, 567] 496 243 (-1) (358, 48) (102, 1) (54, 0) (253, 9) (264, 24) (437, 1)),
          (1328364745265863464313955130118216570828844251611988585456474866495, .cond [4, 576, 189] 90 3 (1) (232, 43) (351, 6) (323, 6) (258, 0) (239, 6) (468, 6)),
          (285050198641662716321959048180839456877040930135381953777940870139, .cond [28, 30, 36] 163 243 (1) (255, 4) (246, 37) (116, 0) (254, 37) (469, 0) (470, 37)),
          (285050198641662716321959048180839456877040930135381953777940870139, .cond [28, 30, 36] 163 244 (-1) (255, 4) (124, 2) (116, 0) (215, 4) (469, 0) (471, 2)),
          (2890793408205081256392821844154476572816899342400071530609992523129, .cond [28, 30, 36] 82 243 (1) (124, 0) (246, 37) (116, 0) (212, 37) (472, 0) (473, 37)),
          (987338826708779543117609787991247122786866994332089097964257970086, .cond [28, 30, 36] 82 649 (1) (124, 0) (193, 4) (116, 0) (195, 0) (472, 0) (474, 4)),
          (3878132234913860799510431632145723695603766336732160628574250493215, .cond [28, 30, 36] 82 488 (-1) (124, 0) (124, 2) (116, 0) (195, 0) (472, 0) (475, 2)),
          (26367496144459569057154553366505971223832108332105242999177867638905, .cond [28, 30, 36] 649 1 (-1) (193, 4) (123, 0) (116, 0) (200, 0) (283, 0) (432, 0)),
          (288946935279790233468378816370051502218021306924612315505531648340, .cond [28, 30, 36] 568 2 (-1) (360, 6) (123, 0) (116, 0) (396, 0) (266, 2) (433, 0)),
          (4332978883423421507781370002992305839894576723829851857714342526975, .cond [55, 57, 63] 163 487 (-1) (256, 0) (256, 2) (118, 0) (399, 0) (291, 0) (476, 2))
        ]))
      (RowTree.branch
        (RowTree.leaf [
          (1504011807111611648781843733331615999195227252108753625519258367015, .cond [55, 57, 63] 163 650 (1) (256, 0) (385, 4) (118, 0) (399, 0) (291, 0) (477, 4)),
          (2890793408205081256392821844154476572816899342400071530609992523129, .cond [109, 111, 117] 244 82 (-1) (354, 2) (246, 1) (129, 0) (212, 1) (252, 0) (473, 1)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [217, 219, 225] 163 244 (1) (248, 1) (193, 2) (120, 0) (254, 13) (478, 4) (479, 8)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [217, 219, 225] 163 487 (-1) (248, 1) (121, 2) (120, 0) (207, 1) (478, 4) (480, 8)),
          (823637723253303787379226867559907416179788773192948580909655330879, .cond [217, 219, 225] 649 164 (-1) (370, 1) (124, 0) (120, 0) (195, 0) (319, 4) (475, 0)),
          (26974220650858561998598982577025194098383678624314122174605145528081, .cond [136, 138, 144] 325 2 (-1) (357, 1) (115, 0) (355, 0) (253, 0) (258, 0) (481, 0)),
          (285050198641662716321959048180839456877040930135381953777940870139, .cond [136, 138, 144] 487 82 (-1) (356, 8) (246, 1) (355, 0) (254, 1) (255, 0) (470, 1)),
          (1577366401449127148080187063867591992254438969295930335699213481083, .cond [19, 21, 189] 82 243 (-1) (124, 0) (244, 37) (114, 1) (212, 37) (482, 1) (483, 37)),
          (1577366401449127148080187063867591992254438969295930335699213481083, .cond [19, 21, 189] 82 567 (1) (124, 0) (400, 0) (114, 1) (195, 0) (482, 1) (484, 0)),
          (26974220650858561998598982577025194098383678624314122174605145528081, .cond [19, 21, 189] 270 9 (1) (213, 1) (115, 0) (114, 1) (253, 0) (485, 1) (481, 0)),
          (26974220650858561998598982577025194098383678624314122174605145528081, .cond [19, 21, 189] 270 36 (-1) (213, 1) (124, 0) (114, 1) (215, 6) (485, 1) (471, 0)),
          (758284426910478442618090094067877115529668420190352085049668688531, .cond [19, 21, 189] 325 81 (-1) (131, 13) (190, 1) (114, 1) (192, 1) (261, 1) (451, 1)),
          (156779789820965222660740093373256330087524358202519581107242319364, .cond [703, 705, 711] 649 1 (1) (209, 1) (155, 0) (380, 1) (200, 0) (354, 1) (443, 0))
        ])
        (RowTree.leaf [
          (5838409060689472866781996739871419510631930885495923145141466974348, .cond [703, 705, 711] 568 2 (1) (386, 13) (155, 0) (380, 1) (224, 0) (397, 13) (444, 0)),
          (2738329820819397167396595049169960897695371331585456146450033103617, .cond [379, 381, 387] 298 1 (1) (353, 49) (219, 4) (286, 25) (396, 4) (249, 25) (445, 4)),
          (578666845258056895372339129169338316172111649763426296857879615429, .cond [379, 381, 387] 244 2 (-1) (191, 1) (219, 4) (286, 25) (396, 6) (399, 25) (445, 6)),
          (28497343403177823129480162267686428989238547544674466742210400856861, .cond [676, 678, 684] 649 1 (1) (209, 1) (219, 4) (296, 1) (200, 0) (366, 1) (446, 4)),
          (1551712061443812467526534676767599596154737163568681955730537174868, .cond [676, 678, 684] 487 1 (-1) (119, 1) (219, 4) (296, 1) (396, 6) (486, 1) (445, 6)),
          (1551712061443812467526534676767599596154737163568681955730537174868, .cond [676, 678, 684] 487 325 (1) (119, 1) (385, 4) (296, 1) (399, 0) (486, 1) (477, 4)),
          (2611289790712794923650176699316790151971283898390242380681637889998, .cond [82, 84, 189] 90 243 (1) (124, 0) (231, 37) (77, 0) (212, 37) (278, 0) (487, 37)),
          (4826978074951910601706676409328163931080871232815238945702260347673, .cond [82, 84, 189] 90 567 (-1) (124, 0) (124, 1) (77, 0) (195, 0) (278, 0) (475, 1)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [82, 84, 189] 90 657 (1) (124, 0) (362, 0) (77, 0) (195, 0) (278, 0) (488, 0)),
          (990781794411514540566720657606582335905804123729073964407329459824, .cond [82, 84, 189] 171 243 (1) (252, 0) (231, 37) (77, 0) (251, 43) (322, 0) (489, 37)),
          (1870033682040682177558457660026647973738848887860148938969316147064, .cond [82, 84, 189] 171 567 (-1) (252, 0) (124, 1) (77, 0) (215, 7) (322, 0) (471, 1)),
          (526715897378753272719544913860068746169195239983785615308834248140, .cond [82, 84, 189] 657 81 (-1) (362, 0) (345, 0) (77, 0) (397, 6) (323, 0) (438, 0)),
          (2611289790712794923650176699316790151971283898390242380681637889998, .cond [325, 327, 675] 333 243 (-1) (354, 4) (231, 37) (306, 4) (212, 37) (272, 4) (487, 37)),
          (990781794411514540566720657606582335905804123729073964407329459824, .cond [325, 327, 675] 657 243 (-1) (350, 4) (231, 37) (306, 4) (251, 43) (275, 4) (489, 37))
        ])))

def cert3Chunk6 : RowTree (Int × PairRow) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          (4333083935926701764326361835351667317421124317573862534733203252931, .cond [649, 651, 351] 244 9 (1) (124, 1) (233, 40) (194, 4) (212, 36) (490, 4) (491, 40)),
          (3161859329608306629795284287957979477540572513657468408998674070018, .cond [649, 651, 351] 244 11 (-1) (124, 1) (193, 4) (194, 4) (195, 0) (490, 4) (474, 4)),
          (1171224606318395134531077547393687839880551803916394125734529182913, .cond [649, 651, 351] 244 10 (-1) (124, 1) (105, 4) (194, 4) (215, 7) (490, 4) (455, 4)),
          (578666845258056895372339129169338316172111649763426296857879615429, .cond [649, 651, 351] 657 567 (-1) (193, 4) (124, 1) (194, 4) (195, 0) (379, 4) (475, 1)),
          (2174520502899527086677674499966732354753705519325379311034416099932, .cond [28, 30, 387] 82 2 (-1) (158, 42) (150, 8) (401, 0) (398, 6) (492, 0) (449, 10)),
          (2174520502899527086677674499966732354753705519325379311034416099932, .cond [28, 30, 387] 82 649 (1) (158, 42) (193, 4) (401, 0) (195, 0) (492, 0) (474, 4)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [28, 30, 360] 82 2 (-1) (381, 1) (150, 8) (326, 0) (398, 6) (493, 0) (449, 10)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [28, 30, 360] 82 649 (1) (381, 1) (233, 40) (326, 0) (212, 36) (493, 0) (491, 40)),
          (1110594207795321973867919594538874537203165911440862646563215261125, .cond [28, 30, 684] 82 2 (-1) (133, 42) (221, 8) (140, 0) (397, 6) (494, 0) (453, 10)),
          (74779654326576554687303657646199370837427109923748565218673240196, .cond [28, 30, 684] 82 324 (1) (133, 42) (117, 49) (140, 0) (215, 6) (494, 0) (495, 49)),
          (1035814553468745419180615936892675166365738801517114081344542020929, .cond [28, 30, 684] 82 649 (1) (133, 42) (105, 4) (140, 0) (215, 7) (494, 0) (455, 4)),
          (703279509186017492146921927593029696977816915939432189122634165920, .cond [28, 30, 711] 649 1 (1) (233, 40) (221, 8) (307, 0) (200, 0) (427, 0) (441, 8)),
          (573452428197697361279639647266911551680896733181102569791266615419, .cond [28, 30, 567] 36 243 (1) (191, 49) (201, 49) (235, 49) (192, 49) (271, 49) (496, 49))
        ])
        (RowTree.leaf [
          (1133367458507253609572722711817074327920136068194679859620613035162, .cond [163, 165, 189] 90 324 (-1) (196, 36) (196, 37) (87, 0) (197, 0) (497, 0) (498, 37)),
          (973989221671738329145269194112159292014921877327381999026542258082, .cond [163, 165, 189] 90 261 (1) (196, 36) (132, 42) (87, 0) (197, 0) (497, 0) (499, 42)),
          (1418444250663315310970363103439213738017183756811849521477503673576, .cond [163, 165, 189] 171 243 (1) (256, 0) (236, 37) (87, 0) (207, 37) (500, 0) (501, 37)),
          (1418444250663315310970363103439213738017183756811849521477503673576, .cond [163, 165, 189] 171 567 (-1) (256, 0) (256, 1) (87, 0) (399, 0) (500, 0) (476, 1)),
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [163, 165, 189] 333 81 (-1) (366, 0) (345, 0) (87, 0) (398, 6) (316, 0) (457, 0)),
          (1014342807372148854985946380405533969555972069279475220041172865684, .cond [325, 327, 351] 333 324 (-1) (385, 4) (348, 0) (238, 49) (200, 0) (387, 49) (442, 0)),
          (3363205883786708635164069983776906723129362560073917525486519136033, .cond [325, 327, 351] 487 9 (1) (256, 1) (137, 40) (238, 49) (207, 36) (502, 49) (503, 40)),
          (307482015231284518855691573677691127779398144396481944236723594150, .cond [325, 327, 351] 487 10 (-1) (256, 1) (128, 40) (238, 49) (402, 1) (502, 49) (504, 40)),
          (3055723868555424116308378410099215595349964415677435581249795541883, .cond [325, 327, 351] 487 11 (-1) (256, 1) (385, 4) (238, 49) (399, 0) (502, 49) (477, 4)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [649, 651, 675] 487 9 (-1) (236, 25) (198, 40) (239, 4) (403, 25) (505, 6) (506, 42)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [649, 651, 675] 487 11 (1) (236, 25) (121, 4) (239, 4) (207, 25) (505, 6) (480, 6)),
          (1418444250663315310970363103439213738017183756811849521477503673576, .cond [649, 651, 675] 657 243 (-1) (121, 4) (236, 37) (239, 4) (207, 37) (288, 4) (501, 37)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [55, 57, 360] 325 2 (1) (137, 40) (150, 8) (135, 0) (200, 0) (420, 0) (439, 8))
        ]))
      (RowTree.branch
        (RowTree.leaf [
          (307482015231284518855691573677691127779398144396481944236723594150, .cond [55, 57, 387] 163 1 (-1) (404, 42) (150, 8) (199, 0) (398, 6) (507, 0) (449, 10)),
          (307482015231284518855691573677691127779398144396481944236723594150, .cond [55, 57, 387] 163 650 (1) (404, 42) (128, 40) (199, 0) (402, 1) (507, 0) (504, 40)),
          (587572942464544880360777766062605584757227230860907351710629727860, .cond [55, 57, 657] 1 567 (-1) (221, 8) (259, 55) (363, 0) (258, 8) (285, 0) (508, 55)),
          (587572942464544880360777766062605584757227230860907351710629727860, .cond [55, 57, 567] 1 9 (-1) (347, 0) (240, 36) (241, 49) (396, 0) (509, 49) (510, 36)),
          (587572942464544880360777766062605584757227230860907351710629727860, .cond [55, 57, 567] 1 252 (1) (347, 0) (259, 55) (241, 49) (258, 8) (509, 49) (508, 55)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [379, 381, 36] 325 2 (1) (391, 1) (352, 4) (390, 7) (200, 0) (413, 7) (459, 4)),
          (74779654326576554687303657646199370837427109923748565218673240196, .cond [352, 354, 36] 406 324 (-1) (143, 7) (117, 49) (90, 7) (215, 6) (417, 7) (495, 49)),
          (355757905522043053827909327668260335464172315808387270572917048898, .cond [352, 354, 36] 406 1 (1) (143, 7) (367, 4) (90, 7) (192, 0) (417, 7) (460, 4)),
          (573452428197697361279639647266911551680896733181102569791266615419, .cond [91, 93, 189] 253 2 (-1) (131, 12) (201, 0) (130, 12) (192, 0) (315, 12) (496, 0)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [325, 327, 684] 657 567 (1) (249, 7) (366, 8) (289, 49) (405, 1) (297, 49) (511, 8)),
          (5854173467717966677946631845847150987379786762389534988840527007086, .cond [658, 660, 351] 253 2 (-1) (131, 12) (367, 4) (312, 16) (192, 0) (390, 16) (460, 4)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [181, 183, 189] 163 243 (-1) (236, 36) (245, 37) (142, 12) (403, 36) (512, 12) (513, 37)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [181, 183, 189] 163 567 (1) (236, 36) (406, 12) (142, 12) (207, 36) (512, 12) (514, 12))
        ])
        (RowTree.leaf [
          (28040795444081218782250351810246414778559703839243247117361329410601, .cond [181, 183, 189] 1 81 (1) (201, 0) (190, 1) (142, 12) (225, 0) (515, 12) (450, 1)),
          (28040795444081218782250351810246414778559703839243247117361329410601, .cond [181, 183, 189] 1 243 (-1) (201, 0) (245, 37) (142, 12) (258, 0) (515, 12) (516, 37)),
          (355757905522043053827909327668260335464172315808387270572917048898, .cond [181, 183, 189] 406 81 (-1) (373, 42) (190, 1) (142, 12) (192, 1) (334, 12) (451, 1)),
          (1776751075772559759946822422418339121823058606401332174987406785700, .cond [181, 183, 189] 244 81 (-1) (143, 6) (190, 1) (142, 12) (192, 1) (346, 12) (451, 1)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [667, 669, 675] 649 243 (1) (198, 40) (245, 37) (314, 16) (403, 36) (328, 16) (513, 37)),
          (28040795444081218782250351810246414778559703839243247117361329410601, .cond [667, 669, 675] 1 243 (1) (352, 4) (245, 37) (314, 16) (258, 0) (300, 16) (516, 37)),
          (28040795444081218782250351810246414778559703839243247117361329410601, .cond [73, 75, 567] 1 243 (-1) (369, 0) (151, 49) (368, 49) (398, 0) (299, 49) (517, 49)),
          (1577366401449127148080187063867591992254438969295930335699213481083, .cond [73, 75, 567] 244 27 (1) (381, 8) (244, 1) (368, 49) (212, 1) (371, 49) (483, 1)),
          (257055748400548677725575889766569691561150553419956885972913969579, .cond [100, 102, 189] 487 81 (-1) (372, 6) (190, 1) (371, 12) (247, 1) (332, 12) (452, 1)),
          (135410052849649715350461610501012673514813002399280044389987161984, .cond [352, 354, 333] 406 324 (-1) (379, 42) (232, 36) (331, 55) (251, 42) (353, 55) (458, 38)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [172, 174, 189] 82 243 (-1) (124, 0) (242, 43) (243, 12) (212, 37) (518, 12) (519, 43)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [172, 174, 189] 82 649 (1) (124, 0) (384, 42) (243, 12) (195, 0) (518, 12) (520, 42)),
          (146929727684974233366474310375743365626465349711373221178953198280, .cond [334, 336, 351] 325 567 (1) (137, 40) (370, 12) (322, 16) (207, 36) (307, 16) (521, 12)),
          (21369736971315507310278482872243656572711355803239536717255157380, .cond [334, 336, 351] 10 2 (1) (227, 1) (139, 4) (322, 16) (200, 0) (393, 16) (462, 4))
        ])))
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          (7521905906727458003045325168361852181361180289758747745384192677114, .cond [334, 336, 351] 496 2 (-1) (370, 12) (139, 4) (322, 16) (247, 0) (396, 16) (463, 4)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [658, 660, 675] 496 2 (1) (242, 31) (374, 4) (319, 16) (257, 2) (410, 18) (522, 6)),
          (546081091749252918319968898915507949925755432481857649683172816039, .cond [703, 705, 63] 568 2 (1) (372, 7) (139, 4) (81, 7) (247, 0) (423, 7) (463, 4)),
          (587572942464544880360777766062605584757227230860907351710629727860, .cond [379, 381, 63] 325 2 (1) (391, 1) (374, 4) (336, 7) (200, 0) (424, 7) (464, 4)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [7, 657, 675] 495 3 (-1) (240, 31) (374, 4) (320, 4) (257, 2) (403, 6) (522, 6)),
          (587572942464544880360777766062605584757227230860907351710629727860, .cond [7, 657, 675] 9 261 (1) (388, 7) (240, 31) (320, 4) (396, 7) (407, 4) (510, 31)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [559, 561, 567] 55 243 (-1) (259, 55) (151, 49) (328, 12) (257, 49) (523, 12) (524, 49)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [559, 561, 567] 55 270 (1) (259, 55) (213, 49) (328, 12) (215, 0) (523, 12) (525, 49)),
          (28040795444081218782250351810246414778559703839243247117361329410601, .cond [559, 561, 567] 1 243 (1) (111, 0) (151, 49) (328, 12) (398, 0) (331, 12) (517, 49)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [559, 561, 567] 244 270 (-1) (381, 49) (213, 49) (328, 12) (215, 0) (526, 12) (525, 49)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [559, 561, 567] 244 272 (1) (381, 49) (242, 36) (328, 12) (212, 36) (526, 12) (519, 36)),
          (148132424790704770065373923080787982491167128580611204610328758340, .cond [289, 291, 567] 262 1 (1) (382, 7) (113, 0) (214, 31) (257, 8) (361, 31) (465, 0)),
          (1202697105730536698899612705044616864701778869237983431375560060, .cond [289, 291, 567] 514 488 (-1) (143, 55) (133, 7) (214, 31) (215, 0) (527, 31) (528, 36))
        ])
        (RowTree.leaf [
          (1202697105730536698899612705044616864701778869237983431375560060, .cond [289, 291, 567] 514 2 (1) (143, 55) (113, 0) (214, 31) (192, 0) (527, 31) (467, 0)),
          (1202697105730536698899612705044616864701778869237983431375560060, .cond [289, 291, 567] 28 2 (-1) (259, 0) (113, 0) (214, 31) (257, 8) (529, 31) (465, 0)),
          (1202697105730536698899612705044616864701778869237983431375560060, .cond [289, 291, 567] 28 488 (1) (259, 0) (133, 7) (214, 31) (215, 7) (529, 31) (528, 7)),
          (82780769421765949384107986696857785752078154031119864140137870260, .cond [550, 552, 567] 64 2 (1) (113, 55) (113, 0) (335, 12) (397, 0) (339, 31) (466, 0)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [586, 588, 189] 568 81 (1) (382, 42) (151, 1) (86, 12) (257, 1) (357, 13) (524, 1)),
          (3879720368386728941539411388097967855098205098235300920182230605660, .cond [586, 588, 189] 82 567 (-1) (158, 42) (400, 0) (86, 12) (195, 0) (429, 12) (484, 0)),
          (856936678964029123009178188518653895215277011934488277605596336980, .cond [424, 426, 189] 406 1 (1) (245, 36) (351, 6) (377, 18) (224, 0) (343, 19) (530, 6)),
          (1328364745265863464313955130118216570828844251611988585456474866495, .cond [424, 426, 189] 244 2 (-1) (407, 6) (351, 6) (377, 18) (258, 0) (531, 18) (468, 6)),
          (973989221671738329145269194112159292014921877327381999026542258082, .cond [424, 426, 189] 244 83 (-1) (407, 6) (132, 42) (377, 18) (197, 0) (531, 18) (499, 42)),
          (2302353966937601793459224324230375862843766128939370584483017124577, .cond [424, 426, 189] 244 567 (1) (407, 6) (400, 0) (377, 18) (195, 0) (531, 18) (484, 0)),
          (4341081871679809833374044259840214019571391147054295124551850727330, .cond [325, 660, 675] 327 243 (-1) (354, 4) (233, 41) (309, 5) (212, 37) (377, 5) (491, 41)),
          (3363205883786708635164069983776906723129362560073917525486519136033, .cond [328, 657, 675] 649 243 (-1) (121, 4) (137, 39) (97, 4) (207, 37) (385, 4) (503, 39)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [658, 651, 675] 649 243 (1) (198, 40) (198, 37) (321, 1) (403, 36) (404, 52) (506, 37)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [28, 84, 252] 1 243 (-1) (393, 8) (393, 36) (84, 0) (398, 16) (418, 0) (532, 36))
        ]))
      (RowTree.branch
        (RowTree.leaf [
          (4155432795255454829123701530707187823361446258690623779656381567062, .cond [28, 84, 603] 82 649 (1) (362, 0) (161, 6) (392, 0) (195, 0) (415, 0) (533, 6)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [28, 219, 549] 82 649 (1) (362, 0) (161, 4) (394, 0) (195, 0) (534, 0) (533, 4)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [28, 219, 549] 82 488 (-1) (362, 0) (362, 14) (394, 0) (195, 0) (534, 0) (488, 14)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [217, 381, 441] 82 649 (-1) (407, 1) (384, 28) (408, 0) (195, 0) (535, 0) (520, 28)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [217, 381, 441] 82 488 (1) (407, 1) (161, 1) (408, 0) (195, 0) (535, 0) (533, 1)),
          (856936678964029123009178188518653895215277011934488277605596336980, .cond [55, 165, 495] 1 243 (-1) (409, 8) (409, 36) (410, 0) (397, 16) (536, 0) (537, 36)),
          (856936678964029123009178188518653895215277011934488277605596336980, .cond [55, 165, 495] 1 324 (1) (409, 8) (107, 0) (410, 0) (218, 8) (536, 0) (461, 0)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [1, 3, 9, 108] 27 243 (-1) (225, 0) (200, 6) (102, 0) (226, 0) (436, 0) (538, 6)),
          (49997075647363336399299442874421321590146039739265356786459121000, .cond [1, 3, 9, 108] 243 81 (-1) (200, 6) (225, 0) (102, 0) (226, 0) (456, 0) (539, 0)),
          (52530492032511040229993048527708688131512473063711082294205707937337, .cond [1, 3, 27, 81] 9 243 (1) (225, 0) (225, 1) (345, 0) (226, 0) (435, 0) (539, 1)),
          (2860641897147832837785166797020127858340329873825080832487675631901, .cond [1, 3, 27, 324] 9 243 (-1) (200, 0) (225, 1) (348, 0) (226, 0) (442, 0) (539, 1)),
          (3346937132847948797590226686651624079898647505136782122695383505461, .cond [1, 3, 27, 567] 9 243 (-1) (396, 0) (225, 1) (347, 0) (226, 0) (447, 0) (539, 1)),
          (146929727684974233366474310375743365626465349711373221178953198280, .cond [1, 3, 270, 567] 27 9 (-1) (225, 1) (253, 8) (346, 8) (226, 0) (448, 8) (540, 8))
        ])
        (RowTree.leaf [
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [1, 3, 513, 567] 27 9 (-1) (225, 1) (224, 0) (190, 0) (226, 0) (450, 0) (541, 0)),
          (856936678964029123009178188518653895215277011934488277605596336980, .cond [1, 3, 576, 189] 9 261 (1) (224, 0) (397, 6) (351, 6) (226, 0) (530, 6) (542, 6)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [1, 84, 252, 27] 3 243 (-1) (398, 6) (398, 16) (393, 8) (226, 0) (532, 8) (543, 16)),
          (856936678964029123009178188518653895215277011934488277605596336980, .cond [1, 165, 495, 27] 3 243 (-1) (397, 6) (397, 16) (409, 8) (226, 0) (537, 8) (542, 16)),
          (1133367458507253609572722711817074327920136068194679859620613035162, .cond [82, 165, 171, 189] 487 1 (-1) (197, 9) (225, 0) (196, 0) (226, 0) (498, 0) (539, 0)),
          (151405924355865853445826459478106077815346661360145224027282110782, .cond [163, 84, 90, 189] 487 1 (-1) (215, 1) (225, 0) (252, 48) (226, 0) (454, 48) (539, 0)),
          (29129304531540906892479399285232681528999568442309653067352402545284, .cond [82, 84, 90, 189] 487 1 (-1) (215, 6) (225, 0) (124, 0) (226, 0) (471, 0) (539, 0)),
          (10107414878377132083968674038203133359036537992503774452044045787196, .cond [82, 84, 90, 189] 244 2 (-1) (195, 0) (225, 0) (124, 0) (226, 0) (475, 0) (539, 0)),
          (607950914117527804497721243233022985368522518253347893861616313320, .cond [649, 651, 657, 351] 487 1 (1) (254, 25) (200, 0) (193, 4) (226, 0) (479, 6) (538, 0)),
          (5751423134086736818751733106431519577911760480641701379191846200551, .cond [163, 165, 171, 189] 487 1 (-1) (399, 0) (225, 0) (256, 0) (226, 0) (476, 0) (539, 0)),
          (146929727684974233366474310375743365626465349711373221178953198280, .cond [541, 543, 549, 567] 487 1 (1) (207, 1) (253, 8) (370, 25) (226, 0) (521, 25) (540, 8)),
          (7997935753108069047682424488546702150266829480432589818647474399, .cond [568, 570, 576, 513] 487 1 (1) (207, 25) (224, 0) (406, 1) (226, 0) (514, 1) (541, 0)),
          (1492379781988397493877760602803418081187576823082592549429732448560, .cond [163, 165, 333, 189] 90 81 (1) (405, 37) (398, 6) (366, 0) (226, 0) (511, 0) (543, 6)),
          (60265620318384287591324524320170450895446117476758346949155244313840, .ind (-1) [1] [9] (44, 12) (2, 0) (2, 36))
        ])))

def cert3Chunk7 : RowTree (Int × PairRow) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          (850447361724053889790272569659108053074650771758554209681353865495074, .ind (1) [1] [243] (48, 6) (2, 0) (2, 37)),
          (48276959037253278577113702310993685119182659508538223659561658626588, .ind (-1) [28] [9] (163, 36) (1, 0) (2, 36)),
          (81230031218497349684425071008049153504764408145532071387364353825846, .ind (1) [1, 3] [9] (99, 0) (44, 0) (2, 36)),
          (226031817669434583481138773776614939486256259051040214189196254130634, .ind (1) [1, 27] [9] (50, 12) (48, 0) (2, 36)),
          (58152968479924367657083626285601626161985262392246831376235046330806, .ind (-1) [28, 30] [243] (223, 37) (68, 0) (2, 37)),
          (4155432795255454829123701530707187823361446258690623779656381567062, .dist [] 1 [471] 228 2 (305, 6) (0, 0) (2, 0) (13, 45) (98, 45) (0, 0) (162, 45)),
          (13382158211134318473061774530701956024923965604917129857973745542412, .ind (1) [1] [246, 495, 324] (260, 8) (2, 0) (106, 56)),
          (498698401979291446266782468287039446495610260072478607780449307580, .dist [] 1 [651, 657] 675 2 (291, 57) (0, 0) (2, 0) (57, 57) (239, 52) (0, 0) (320, 57)),
          (147204034135748455394904028340071354319744665773698931822254985481864, .ind (-1) [1] [3, 9, 81, 243] (225, 8) (2, 0) (345, 56)),
          (2119730549912353229685131785475369977539348738535061545901141335164, .dist [] 1 [489, 495, 567] 270 1 (366, 56) (0, 0) (2, 0) (87, 56) (196, 9) (0, 0) (497, 57)),
          (1972283025464282016247468848245933045913335277273077827439998414870, .dist [] 4 [] 324 1 (5, 8) (0, 0) (18, 0) (0, 0) (18, 49) (12, 0) (12, 49)),
          (806608627389216086801534793678380738661297902185312875725136943008, .ind (1) [4] [711] (281, 0) (18, 0) (261, 7)),
          (50920942263797697994821886982699064721246780890856580176916315844282, .ind (1) [1, 12] [324] (274, 8) (268, 0) (18, 49))
        ])
        (RowTree.leaf [
          (541640211398598861401846442004050694059252009597120177559948647936, .ind (1) [4] [36, 324] (411, 0) (18, 0) (69, 55)),
          (664961106109932374110682590229803577148942328532229245259906309300, .dist [] 4 [270, 324] 252 1 (145, 0) (0, 0) (18, 0) (101, 1) (125, 43) (12, 0) (220, 7)),
          (1272176721306759259415724259781499978178018045116617344566467641620, .dist [] 4 [252, 567] 270 1 (401, 55) (0, 0) (18, 0) (68, 55) (104, 55) (12, 0) (273, 55)),
          (161355387627166682084280063783479786293961852806582723208371126002, .ind (1) [16] [567] (173, 49) (34, 0) (7, 49)),
          (15995871506216138095364848977093404300533658960865179637294948798, .ind (1) [7] [603] (285, 6) (7, 0) (74, 19)),
          (5267375509473177765912001221873986034076671236671640905186006245360, .ind (-1) [1, 21] [567] (375, 8) (282, 0) (7, 49)),
          (372326188206816713331896006909787878701342010315153401806857777448, .dist [] 7 [513, 567] 495 2 (296, 0) (0, 0) (7, 0) (53, 1) (118, 7) (15, 0) (253, 7)),
          (187472708459916839353186971928324041010952878378237628356976541672378, .dist [] 13 [] 351 1 (94, 0) (0, 0) (24, 0) (0, 0) (24, 1) (18, 0) (18, 1)),
          (18583564509144463111673922589042652173548885041221446145862292716430, .ind (-1) [1, 3] [351] (164, 0) (44, 0) (24, 1)),
          (31991743012432276190729697954186808601067317921730359274589897596, .ind (-1) [10, 21] [351] (349, 48) (101, 48) (24, 1)),
          (1921497119610605052564719128860842489749841691048671898111785461461, .dist [] 16 [] 594 2 (266, 30) (0, 0) (34, 0) (0, 0) (34, 13) (23, 0) (23, 13)),
          (1123248992394732638989165739478865565514116312534126932261486476690, .ind (-1) [19, 21] [594] (359, 13) (53, 0) (34, 13)),
          (63810889363474523130553177525593067329843691255418578592533348655646, .ind (-1) [1, 3, 9] [594] (219, 2) (99, 0) (34, 13))
        ]))
      (RowTree.branch
        (RowTree.leaf [
          (541640211398598861401846442004050694059252009597120177559948647936, .ind (-1) [28] [12, 324] (411, 48) (1, 0) (51, 56)),
          (15995871506216138095364848977093404300533658960865179637294948798, .ind (-1) [28] [21, 567] (383, 48) (1, 0) (59, 56)),
          (452373607692542373317012897318418919825302316821802058212788256105902, .ind (-1) [28] [246, 90] (84, 2) (1, 0) (36, 58)),
          (614964030462569037711383147355382255558796288792963888473447188300, .ind (-1) [28] [489, 495, 567] (404, 0) (1, 0) (87, 56)),
          (10615087903256414933520619756142873860941957515616055206345524499351, .dist [] 31 [] 333 1 (94, 0) (0, 0) (3, 0) (0, 0) (3, 55) (28, 0) (28, 55)),
          (545355121835152172052408106738762561078073698684902301250423180010, .dist [] 31 [] 657 1 (263, 1) (0, 0) (3, 0) (0, 0) (22, 55) (28, 0) (33, 55)),
          (1855258379427062768199090599139400037284690735220705213391038071098, .dist [] 31 [] 657 2 (96, 12) (0, 0) (3, 0) (0, 0) (22, 55) (28, 0) (33, 55)),
          (56286504576029530095017578519577234753966159861438449518076099670720, .ind (-1) [1, 3] [333] (78, 8) (44, 0) (3, 55)),
          (5008975107624830747808248634378301224172542920372173477474075054206, .ind (-1) [28, 30] [333] (361, 0) (68, 0) (3, 55)),
          (61335436749969629344448716626615351274414669001185678368645787302538, .ind (1) [1, 3, 27] [333] (150, 8) (50, 0) (3, 55)),
          (2095015134175609799276686154780459606316794205543234935143239066225, .dist [] 55 [] 495 2 (83, 14) (0, 0) (17, 0) (0, 0) (17, 42) (30, 0) (30, 42)),
          (1713873357928058246018356377037307790430554023868976555211192673960, .ind (1) [55] [489, 171] (410, 2) (17, 0) (40, 58)),
          (2415529590976706157155397458036548182586592053327124884612603431336, .ind (1) [55] [3, 9, 81, 243] (397, 48) (17, 0) (345, 56))
        ])
        (RowTree.leaf [
          (2302353966937601793459224324230375862843766128939370584483017124577, .dist [] 58 [] 657 1 (267, 0) (0, 0) (22, 0) (0, 0) (22, 55) (33, 0) (33, 55)),
          (1662673776246164087139743725210095773309152318359314097199191820716, .ind (-1) [55, 57] [657] (363, 0) (71, 0) (22, 55)),
          (1083201074283537045001599993029354305612435066256573091289698866742, .ind (1) [1, 3, 27] [657] (221, 8) (50, 0) (22, 55)),
          (10086128353296614468503427885502943737616769098894743242017039385836, .ind (-1) [1, 3] [360] (148, 0) (44, 0) (29, 7)),
          (2007827946502859573601094833201360881147084472229655531815893731328, .ind (-1) [1, 3] [603] (273, 6) (44, 0) (74, 19)),
          (58085397050025950603065140748850383100633242486718738086921648073742, .ind (-1) [1, 3] [468] (156, 0) (44, 0) (31, 43)),
          (13889985767140196804659372128607279153880793505056023544253339223544, .ind (-1) [1, 3] [711] (153, 0) (44, 0) (261, 7)),
          (52120919162452801518990367392884380647131931787613433646633283882736, .ind (-1) [1, 27] [81, 243] (123, 1) (48, 0) (44, 49)),
          (56994686806355646258960324535372857978477095089348933484420801713722, .ind (1) [1, 3] [225, 243] (221, 0) (44, 0) (262, 43)),
          (1894049320306490643650704992129311040219006248795380496358618537100, .ind (1) [1, 108] [3, 9] (102, 0) (45, 0) (44, 48)),
          (3101018728676163861655270128125109958580070769398887944598323229616, .ind (-1) [1, 189] [3, 9] (115, 0) (8, 0) (44, 48)),
          (1090710243670304344104816213477525122156147397369804602500846360020, .ind (-1) [1, 3] [9, 594] (219, 2) (44, 0) (271, 38)),
          (568742587568324532138123639229842081270963566637479251115348674280, .ind (1) [1, 3] [333, 189] (111, 6) (44, 0) (288, 19)),
          (10300126111420711517941713510399028573531211913127286940432914858328, .ind (1) [1, 3] [576, 189] (351, 6) (44, 0) (127, 19))
        ])))
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          (1223082783162912577271850732323399257190319724285707892875101216760, .ind (1) [1, 3] [657, 189] (113, 6) (44, 0) (60, 19)),
          (50079573181485158425425613252200202765821349109549324801088418733846, .ind (-1) [1, 3] [414, 189] (151, 0) (44, 0) (62, 19)),
          (42828871408197595210176477910131686265989135168417995164321361721454, .ind (1) [1, 3] [657, 351] (367, 4) (44, 0) (64, 7)),
          (13120051717889249845824942006409316284955904899177147822461852398948, .ind (-1) [1, 3] [495, 351] (139, 2) (44, 0) (66, 7)),
          (568742587568324532138123639229842081270963566637479251115348674280, .ind (1) [1, 3] [252, 594] (352, 2) (44, 0) (300, 43)),
          (707536178804951666600709347328124277592268655691545295070210333080, .ind (-1) [1, 3] [657, 675] (374, 4) (44, 0) (316, 7)),
          (61630334383498601445800924255988612007757112231528561176017581832444, .ind (1) [1, 3] [36, 81, 243] (398, 0) (44, 0) (162, 55)),
          (689221199713082011230608844882253834768267466284565187799421346246, .ind (-1) [1, 3] [63, 81, 243] (397, 0) (44, 0) (290, 55)),
          (58719919112976487281635449806342080060747158965011130259135562485274, .ind (1) [1, 3] [252, 27, 567] (258, 8) (44, 0) (122, 7)),
          (59542387640362472235502425185983509044198909870446545664480015480252, .ind (1) [1, 3] [495, 27, 567] (257, 8) (44, 0) (365, 7)),
          (2984759563976794987755521205606836162375153646165185098859464897120, .ind (1) [1, 3] [9, 270, 567] (253, 8) (44, 0) (275, 44)),
          (62032380040847179561332151654003589345373584149549665414710541000478, .ind (1) [1, 3] [9, 513, 567] (224, 0) (44, 0) (294, 36)),
          (422784808563913613473329761704513322433883782384533186080071924480, .ind (1) [1, 3] [495, 270, 324] (203, 6) (44, 0) (104, 7))
        ])
        (RowTree.leaf [
          (20178284571674654704860629088020308483238119163664718160490062402970, .ind (1) [1, 3] [252, 513, 567] (192, 0) (44, 0) (116, 7)),
          (17178909983347588374487085836669225251141984163474412517945988013898, .ind (1) [1, 3] [495, 513, 567] (247, 0) (44, 0) (118, 7)),
          (6116484016500579278758994518418280570375736910098832380938996184200, .ind (1) [1, 3, 9] [108, 243] (200, 6) (99, 0) (268, 37)),
          (9677379903830843459033339524661628166384432749032700053888959741516, .ind (1) [1, 3, 9] [27, 567] (396, 0) (99, 0) (282, 1)),
          (178025078359582146529904429493110094103415524787515766572245301668598, .ind (1) [1, 27] [9, 243] (345, 14) (48, 0) (48, 42)),
          (56994686806355646258960324535372857978477095089348933484420801713722, .ind (1) [1, 108] [9, 243] (348, 18) (45, 0) (48, 42)),
          (1175145884929089760721555532125211169514454461721814703421259455720, .ind (-1) [1, 189] [9, 243] (347, 18) (8, 0) (48, 42)),
          (541640211398598861401846442004050694059252009597120177559948647936, .ind (1) [1, 27] [12, 324] (216, 0) (48, 0) (51, 56)),
          (1074939846910497093960829686902977587713679267846695068036776992790, .ind (-1) [1, 27] [21, 567] (376, 0) (48, 0) (59, 56)),
          (1713873357928058246018356377037307790430554023868976555211192673960, .ind (-1) [1, 27] [165, 495] (409, 8) (48, 0) (40, 56)),
          (1231897699741271747090807335443139375037578695467560967360527575438, .ind (1) [1, 27] [489, 495, 567] (403, 8) (48, 0) (87, 56)),
          (270425830044300875574025470512328857998081011111308875606059364073084, .ind (1) [1, 27] [3, 9, 81, 243] (226, 0) (48, 0) (345, 56)),
          (12167185590662228073824707629924211615407240879038794406887991201628, .ind (-1) [1, 108] [12, 243] (216, 6) (45, 0) (45, 45)),
          (112110996752589001631105947256481147320844405225365419381165933617710, .ind (1) [1, 3, 27] [9, 324] (200, 0) (50, 0) (45, 44))
        ]))
      (RowTree.branch
        (RowTree.leaf [
          (1074939846910497093960829686902977587713679267846695068036776992790, .ind (1) [1, 189] [21, 243] (376, 6) (8, 0) (8, 45)),
          (2447680506703378896581836261456392197043193010290748426556570781882, .ind (-1) [1, 3, 27] [9, 567] (396, 0) (50, 0) (8, 44)),
          (4042873578881559899909846267499602852700674746384763494179748483578, .dist [4] 1 [324] 81 2 (106, 8) (18, 0) (44, 0) (18, 49) (44, 49) (42, 0) (42, 49)),
          (2485075625047662973200883766903998033890165952196794931977490372566, .ind (-1) [1, 3, 9] [270, 324] (253, 0) (99, 0) (101, 1)),
          (1302578233063545431332275064320047862539919086987975229348847555957, .dist [7] 1 [567] 81 1 (77, 8) (7, 0) (44, 0) (7, 49) (44, 49) (52, 0) (52, 49)),
          (902343781592767827261950240185232376575687474208761966467948458312, .dist [7] 1 [603] 117 1 (401, 6) (7, 0) (44, 0) (74, 19) (4, 43) (52, 0) (3, 19)),
          (1179385873236995754194638669857811717453395153253528553923679397420, .dist [7] 1 [468] 9 2 (296, 37) (7, 0) (44, 0) (31, 43) (271, 38) (52, 0) (114, 43)),
          (1100984233309487126808636223068208550502639448613894193063833674458, .dist [7] 1 [549, 567] 63 1 (362, 8) (7, 0) (44, 0) (60, 31) (290, 55) (52, 0) (311, 31)),
          (284217501718496247226703822200840632417061032183085838339493593154, .dist [7] 1 [333, 351] 9 2 (385, 4) (7, 0) (44, 0) (66, 55) (49, 7) (52, 0) (380, 55)),
          (325120566870807885301002674322609706257229587232118217111270924754308, .ind (-1) [19, 21] [513, 567] (400, 0) (53, 0) (53, 1)),
          (160665185928221954700751682983123142073201584593491472407285107075656, .ind (-1) [1, 3, 9] [513, 567] (224, 0) (99, 0) (53, 1)),
          (4620703805381419725013813497437845129988065916839606348603329197952, .ind (-1) [28, 30] [252, 567] (407, 0) (68, 0) (68, 55)),
          (1656234454105480047707991544098852879582376764197836569425872192947, .dist [7] 55 [567] 495 2 (86, 20) (7, 0) (71, 0) (7, 49) (71, 55) (66, 0) (66, 55))
        ])
        (RowTree.leaf [
          (8096219441296064545238350663719226790990398861234372831564852203762, .ind (-1) [1, 3, 27] [495, 567] (257, 8) (50, 0) (71, 55)),
          (156083824417793548768323118971248367017626917186496870370788384819368, .dist [13] 19 [351] 513 2 (160, 2) (24, 0) (53, 0) (24, 1) (53, 1) (77, 0) (77, 1)),
          (1791268847721570213611862809332721264546031044139313157201527950648, .dist [55] 1 [495] 9 1 (106, 14) (17, 0) (48, 0) (17, 42) (48, 42) (118, 0) (118, 42)),
          (1826620073481063713215038174082284851640313085878557664390926572496, .dist [55] 57 [495] 567 1 (338, 14) (17, 0) (71, 0) (17, 42) (71, 55) (121, 0) (121, 67)),
          (4676808736087016322777030818493647484902482490997224057665517203368, .dist [58] 4 [657] 9 1 (217, 3) (22, 0) (45, 1) (22, 55) (45, 44) (128, 0) (128, 55)),
          (7997935753108069047682424488546702150266829480432589818647474399, .dist [58] 28 [657] 252 2 (408, 1) (22, 0) (68, 0) (22, 55) (68, 55) (130, 0) (130, 55)),
          (977082689105078651887054163998693381415994575580631920840038768562, .dist [10, 21] 1 [270, 324] 27 1 (197, 9) (101, 48) (99, 0) (101, 1) (99, 1) (215, 48) (215, 1)),
          (186524475975898273561131927660987493846721304947012470052746846285250, .dist [19, 21] 1 [513, 567] 27 1 (195, 0) (53, 0) (99, 0) (53, 1) (99, 1) (245, 0) (245, 1)),
          (9072689351389043996196314274425618696611789203951642146081828634538, .dist [28, 30] 1 [252, 567] 9 2 (195, 0) (68, 0) (50, 0) (68, 55) (50, 55) (267, 0) (267, 55)),
          (1395790382436314157325895894756531958791795194698714671015060702622, .dist [28, 30] 1 [495, 567] 9 1 (215, 7) (68, 0) (50, 0) (71, 55) (50, 55) (267, 0) (284, 55)),
          (307482015231284518855691573677691127779398144396481944236723594150, .dist [28, 30] 1 [495, 567] 9 2 (402, 8) (68, 0) (50, 0) (71, 55) (50, 55) (267, 0) (284, 55)),
          (3055723868555424116308378410099215595349964415677435581249795541883, .dist [55, 57] 1 [495, 567] 9 2 (399, 0) (71, 0) (50, 0) (71, 55) (50, 55) (284, 0) (284, 55)),
          (56432813914525862283472430421674464057269164089114754707176571079538, .move [364] [13, 351] [154, 318] [424, 210] true (85, 0) (85, 1) (94, 0) (160, 0) (33, 0) (431, 0) (431, 1) (181, 0) (181, 1)),
          (55480001267930223864013582849800940327904332904764803158605897660938, .move [586, 426, 351] [19, 21, 513, 567] [244, 84, 657, 351] [649, 246, 90, 351] true (161, 2) (161, 4) (160, 2) (195, 0) (400, 0) (533, 2) (533, 4) (430, 2) (430, 4))
        ])))

def cert3Rows : RowTree (Int × PairRow) :=
  .branch
    (.branch (.branch cert3Chunk0 cert3Chunk1) (.branch cert3Chunk2 cert3Chunk3))
    (.branch (.branch cert3Chunk4 cert3Chunk5) (.branch cert3Chunk6 cert3Chunk7))

set_option maxHeartbeats 2000000 in
theorem cert3_verified :
    verifyPairCert 3 6 10 133 10 pairPerms6Trie cert3EReps cert3QReps
      cert3OidEmpty cert3OidOne cert3Rows = true := rfl

/-! ## Binary 6-Copy Cyclic Diagonal Engine (`binary_data`, `b = 11/2`) -/

def binRem (v : Nat) : List Nat → Nat
  | [] => v
  | u :: rest =>
    let x := Nat.xor v u
    binRem (if x < v then x else v) rest

def insertDesc (v : Nat) : List Nat → List Nat
  | [] => [v]
  | x :: rest => if x ≥ v then x :: insertDesc v rest else v :: x :: rest

def binRref (rows : List Nat) : List Nat :=
  let rec go : List Nat → List Nat → List Nat
    | [], a => a
    | r :: rest, a =>
      let v := binRem r a
      if v == 0 then go rest a
      else
        let a' := a.map (fun x => let y := Nat.xor x v; if y < x then y else x)
        go rest (insertDesc v a')
  go rows []

def binSupport (w : List Nat) : Nat :=
  w.foldl (fun acc x => acc ||| x) 0

def binPopcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => (m % 2) + binPopcountAux k (m / 2)

def binPopcount (m : Nat) : Nat := binPopcountAux 12 m

def binBitLenAux : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => if m == 0 then 0 else 1 + binBitLenAux k (m / 2)

def binBitLen (m : Nat) : Nat := binBitLenAux 12 m

def binBlocks (w : List Nat) : List Nat :=
  let rec go : List Nat → List Nat → List Nat
    | [], ans => ans
    | x :: rest, ans =>
      let (x', keep) := ans.foldl (fun (cur, ks) b =>
        if (cur &&& b) != 0 then (cur ||| b, ks) else (cur, ks ++ [b])) (x, [])
      go rest (keep ++ [x'])
  go w []

def binRelabel (order : List Nat) (x : Nat) : Nat :=
  let rec go : List Nat → Nat → Nat → Nat
    | [], _, acc => acc
    | i :: rest, j, acc =>
      let acc' := if ((x >>> i) &&& 1) != 0 then acc ||| (1 <<< j) else acc
      go rest (j + 1) acc'
  go order 0 0

def binPosterior (w : List Nat) (v : Nat) : Option (List Nat × Nat) :=
  let w := binRref w
  let v := binRem v w
  if v == 0 then none
  else
    let use := (binBlocks w).foldl (fun acc b => if (b &&& v) != 0 then acc ||| b else acc) v
    some (w.filter (fun x => (x &&& use) != 0), v)

def binInSpan (w : List Nat) (x : Nat) : Bool := binRem x w == 0

def binSubset (a b : List Nat) : Bool := a.all (binInSpan b)

abbrev HWits := List (Nat × List Nat)

inductive UWit where
  | inW (hWits : HWits)
  | empty
  | unit
  | orb (oid : Nat) (order : List Nat)
deriving Repr

abbrev RWit := Option (Nat × List Nat)

structure BinAcc where
  xvar : Int
  svar : Int
  goal : Int
  hAcc : BitTrie Int
  uAcc : BitTrie Int
  rAcc : BitTrie Int

def checkHWitList (hReps : BitTrie (List Nat)) (w : List Nat) (wits : HWits) : Bool :=
  let w := binRref w
  let blks := (binBlocks w).filter (fun b => binPopcount b > 1)
  if blks.length != wits.length then false
  else
    (blks.zip wits).all (fun (b, (oid, order)) =>
      let sub := w.filter (fun x => (x &&& b) != 0)
      let sup := binSupport sub
      listNodup order &&
      order.length == binPopcount sup &&
      order.all (fun i => ((sup >>> i) &&& 1) != 0) &&
      oid < 32 &&
      match BitTrie.get 5 oid hReps with
      | some rep => binRref (sub.map (binRelabel order)) == rep
      | none => false)

def addHWits (wt c : Int) (wits : HWits) (acc : BinAcc) : BinAcc :=
  { acc with hAcc := wits.foldl (fun t (oid, _) => BitTrie.addAt 5 oid (wt * c) t) acc.hAcc }

def checkAndAddH (hReps : BitTrie (List Nat)) (w : List Nat) (wits : HWits)
    (wt c : Int) (acc : BinAcc) : Option BinAcc :=
  if checkHWitList hReps w wits then some (addHWits wt c wits acc) else none

def checkAndAddU (hReps uReps : BitTrie (List Nat)) (w : List Nat) (uw : UWit)
    (wt c : Int) (acc : BinAcc) : Option BinAcc :=
  let w := binRref w
  let p := binRref (w.map (· >>> 1))
  if w.contains 1 then
    if w.length != p.length + 1 then none
    else
      match uw with
      | .inW hw =>
        if checkHWitList hReps p hw then
          let acc := { acc with svar := acc.svar + wt * c, xvar := acc.xvar - wt * c }
          some (addHWits wt c hw acc)
        else none
      | _ => none
  else
    if w.length != p.length then none
    else if w.isEmpty then
      match uw with | .empty => some acc | _ => none
    else if binPopcount (binSupport p) == 1 then
      match uw with
      | .unit =>
        if c % 2 == 0 then some { acc with svar := acc.svar + wt * (c / 2) } else none
      | _ => none
    else
      match uw with
      | .orb oid order =>
        let sup := binSupport p
        if listNodup order &&
           order.length == binPopcount sup &&
           order.all (fun i => ((sup >>> i) &&& 1) != 0) &&
           oid < 32 then
          match BitTrie.get 5 oid uReps with
          | some rep =>
            if binRref (p.map (binRelabel order)) == rep then
              some { acc with uAcc := BitTrie.addAt 5 oid (wt * c) acc.uAcc }
            else none
          | none => none
        else none
      | _ => none

def checkAndAddR (rReps : BitTrie (List Nat × Nat)) (w : List Nat) (v : Nat) (rw : RWit)
    (wt c : Int) (acc : BinAcc) : Option BinAcc :=
  match binPosterior w v with
  | none => none
  | some (pw, pv) =>
    if pw.isEmpty && binPopcount pv == 1 then
      match rw with | none => some acc | _ => none
    else
      match rw with
      | some (oid, order) =>
        let sup := binSupport pw ||| pv
        if listNodup order &&
           order.length == binPopcount sup &&
           order.all (fun i => ((sup >>> i) &&& 1) != 0) &&
           oid < 32 then
          match BitTrie.get 5 oid rReps with
          | some (rwRep, rvRep) =>
            let z := binRref (pw.map (binRelabel order))
            let v' := binRem (binRelabel order pv) z
            if z == rwRep && v' == rvRep then
              some { acc with rAcc := BitTrie.addAt 5 oid (wt * c) acc.rAcc }
            else none
          | none => none
        else none
      | none => none

def binCurve80 (idx : Nat) : Option (Int × Int) :=
  match idx with
  | 0 => some (240, 480)
  | 1 => some (368, 368)
  | 2 => some (495, 330)
  | _ => none

inductive BinRow where
  | sub (w z k : List Nat) (hw hz hk hwz : HWits)
  | usub (w z k : List Nat) (uw uz uk uwz : UWit)
  | uminfo (w : List Nat) (hp : HWits) (uw : UWit)
  | cond (w : List Nat) (v : Nat) (z : List Nat) (t : Nat) (rHigh rLow : RWit)
  | revcond (w : List Nat) (v : Nat) (z : List Nat) (t : Nat)
            (hHigh1 hHigh0 hLow1 hLow0 : HWits) (rHigh rLow : RWit)
  | conv (w : List Nat) (v : Nat) (z : List Nat) (u : Nat)
         (hHigh1 hHigh0 hLow1 hLow0 : HWits) (rHigh rLow : RWit)
  | revconv (w : List Nat) (v : Nat) (z : List Nat) (u : Nat) (rHigh rLow : RWit)
  | mix (w : List Nat) (v : Nat)
        (hF1 hF0 : HWits) (rF : RWit) (hQ1 hQ0 : HWits)
  | cyc (w : List Nat) (v : Nat) (k : List Nat) (idx : Nat)
        (hKv hKvt hWv hW hK : HWits) (rF : RWit)
  | ucyc (w : List Nat) (v : Nat) (k : List Nat) (idx : Nat)
         (uKv uKvt uWv uW uK : UWit) (hF1 hF0 : HWits) (rF : RWit)
deriving Repr

def stepBinRow (inner : Bool)
    (hReps uReps : BitTrie (List Nat)) (rReps : BitTrie (List Nat × Nat))
    (item : Int × BinRow) (acc : BinAcc) : Option BinAcc :=
  let (wt, row) := item
  if wt ≤ 0 then none
  else
  let S : Int := 80
  match row with
  | .sub w0 z0 k0 hw hz hk hwz =>
    let w := binRref w0
    let z := binRref z0
    let k := binRref k0
    let wz := binRref (w ++ z)
    if binSubset k w && binSubset k z && w.length + z.length == k.length + wz.length then
      do
        let acc ← checkAndAddH hReps w hw wt S acc
        let acc ← checkAndAddH hReps z hz wt S acc
        let acc ← checkAndAddH hReps k hk wt (-S) acc
        checkAndAddH hReps wz hwz wt (-S) acc
    else none
  | .usub w0 z0 k0 uw uz uk uwz =>
    if !inner then none
    else
    let w := binRref w0
    let z := binRref z0
    let k := binRref k0
    let wz := binRref (w ++ z)
    if binSubset k w && binSubset k z && w.length + z.length == k.length + wz.length then
      do
        let acc ← checkAndAddU hReps uReps w uw wt S acc
        let acc ← checkAndAddU hReps uReps z uz wt S acc
        let acc ← checkAndAddU hReps uReps k uk wt (-S) acc
        checkAndAddU hReps uReps wz uwz wt (-S) acc
    else none
  | .uminfo w0 hp uw =>
    if !inner then none
    else
    let w := binRref w0
    if w.contains 1 then none
    else
      let p := binRref (w.map (· >>> 1))
      let m : Int := (binPopcount (binSupport p) : Int)
      let acc := { acc with svar := acc.svar + wt * (m * 40) }
      do
        let acc ← checkAndAddH hReps p hp wt S acc
        checkAndAddU hReps uReps w uw wt (-S) acc
  | .cond w0 v z0 t rH rL =>
    let w := binRref w0
    let z := binRref z0
    if binRref (w ++ z ++ [t]) == w && binRem v w != 0 then
      do
        let acc ← checkAndAddR rReps z (Nat.xor v t) rH wt S acc
        checkAndAddR rReps w v rL wt (-S) acc
    else none
  | .revcond w0 v z0 t hH1 hH0 hL1 hL0 rH rL =>
    let w := binRref w0
    let z := binRref z0
    if binRref (w ++ z ++ [t]) == w && binRem v w != 0 then
      do
        let acc ← checkAndAddH hReps (z ++ [Nat.xor v t]) hH1 wt (2 * S) acc
        let acc ← checkAndAddH hReps z hH0 wt (-2 * S) acc
        let acc ← checkAndAddH hReps (w ++ [v]) hL1 wt (-2 * S) acc
        let acc ← checkAndAddH hReps w hL0 wt (2 * S) acc
        let acc ← checkAndAddR rReps z (Nat.xor v t) rH wt (-S) acc
        checkAndAddR rReps w v rL wt S acc
    else none
  | .conv w0 v z0 u hH1 hH0 hL1 hL0 rH rL =>
    let w := binRref w0
    let z := binRref z0
    if (binSupport (w ++ [v]) &&& binSupport (z ++ [u]) == 0) &&
       (binPosterior z u).isSome && (binPosterior w v).isSome then
      let wz := w ++ z
      let vu := Nat.xor v u
      do
        let acc ← checkAndAddH hReps (wz ++ [vu]) hH1 wt (2 * S) acc
        let acc ← checkAndAddH hReps wz hH0 wt (-2 * S) acc
        let acc ← checkAndAddH hReps (w ++ [v]) hL1 wt (-2 * S) acc
        let acc ← checkAndAddH hReps w hL0 wt (2 * S) acc
        let acc ← checkAndAddR rReps wz vu rH wt (-S) acc
        checkAndAddR rReps w v rL wt S acc
    else none
  | .revconv w0 v z0 u rH rL =>
    let w := binRref w0
    let z := binRref z0
    if (binSupport (w ++ [v]) &&& binSupport (z ++ [u]) == 0) &&
       (binPosterior z u).isSome && (binPosterior w v).isSome then
      let wz := w ++ z
      let vu := Nat.xor v u
      do
        let acc ← checkAndAddR rReps wz vu rH wt S acc
        checkAndAddR rReps w v rL wt (-S) acc
    else none
  | .mix w0 v hF1 hF0 rF hQ1 hQ0 =>
    match binPosterior w0 v with
    | none => none
    | some (pw, pv) =>
      let n := binBitLen (binSupport pw ||| pv)
      let q := pw ++ pw.map (· <<< n)
      let qv := Nat.xor pv (pv <<< n)
      let acc := { acc with goal := acc.goal - wt * S }
      do
        let acc ← checkAndAddR rReps w0 v rF wt S acc
        let acc ← checkAndAddH hReps (w0 ++ [v]) hF1 wt (-520) acc
        let acc ← checkAndAddH hReps w0 hF0 wt 520 acc
        let acc ← checkAndAddH hReps (q ++ [qv]) hQ1 wt 440 acc
        checkAndAddH hReps q hQ0 wt (-440) acc
  | .cyc w0 v k0 idx hKv hKvt hWv hW hK rF =>
    let w := binRref w0
    let k := binRref k0
    if w.length != k.length + 1 || binRref (w ++ k) != w || binRem v w == 0 then none
    else
      match binCurve80 idx, w.find? (fun x => binRem x k != 0) with
      | some (a80, b80), some t =>
        let acc := { acc with goal := acc.goal - wt * S }
        do
          let acc ← checkAndAddH hReps (k ++ [v]) hKv wt (a80 + b80) acc
          let acc ← checkAndAddH hReps (k ++ [Nat.xor v t]) hKvt wt (a80 + b80) acc
          let acc ← checkAndAddH hReps (w ++ [v]) hWv wt (-a80 - 2 * b80 - S) acc
          let acc ← checkAndAddH hReps w hW wt (2 * b80 + S) acc
          let acc ← checkAndAddH hReps k hK wt (-a80 - 2 * b80) acc
          checkAndAddR rReps w v rF wt S acc
      | _, _ => none
  | .ucyc w0 v k0 idx uKv uKvt uWv uW uK hF1 hF0 rF =>
    if !inner then none
    else
    let w := binRref w0
    let k := binRref k0
    if w.length != k.length + 1 || binRref (w ++ k) != w || binRem v w == 0 ||
       !w.contains 1 || k.contains 1 then none
    else
      match binCurve80 idx, w.find? (fun x => binRem x k != 0) with
      | some (a80, b80), some t =>
        let fw := binRref (w.map (· >>> 1))
        let fv := v >>> 1
        let acc := { acc with goal := acc.goal - wt * S }
        do
          let acc ← checkAndAddU hReps uReps (k ++ [v]) uKv wt (a80 + b80) acc
          let acc ← checkAndAddU hReps uReps (k ++ [Nat.xor v t]) uKvt wt (a80 + b80) acc
          let acc ← checkAndAddU hReps uReps (w ++ [v]) uWv wt (-a80 - 2 * b80) acc
          let acc ← checkAndAddU hReps uReps w uW wt (2 * b80) acc
          let acc ← checkAndAddU hReps uReps k uK wt (-a80 - 2 * b80) acc
          let acc ← checkAndAddR rReps fw fv rF wt S acc
          let acc ← checkAndAddH hReps (fw ++ [fv]) hF1 wt (-S) acc
          checkAndAddH hReps fw hF0 wt S acc
      | _, _ => none

def BinAcc.empty : BinAcc := ⟨0, 0, 0, .empty, .empty, .empty⟩

def BinAcc.merge (a b : BinAcc) : BinAcc :=
  ⟨a.xvar + b.xvar, a.svar + b.svar, a.goal + b.goal,
   BitTrie.merge 5 a.hAcc b.hAcc,
   BitTrie.merge 5 a.uAcc b.uAcc,
   BitTrie.merge 5 a.rAcc b.rAcc⟩

def verifyBinCert (inner : Bool)
    (hReps uReps : BitTrie (List Nat)) (rReps : BitTrie (List Nat × Nat))
    (h3Oid : Nat) (denom lastW a80 d80 capNum capDen : Int)
    (rows : RowTree (Int × BinRow)) : Bool :=
  if denom ≤ 0 || lastW ≤ 0 || lastW * capDen ≥ capNum * denom then false
  else if !inner && BitTrie.get 5 h3Oid hReps != some [3] then false
  else
  let init : BinAcc :=
    if inner then
      ⟨-lastW * a80, -lastW * d80, 80 * denom, .empty, .empty, .empty⟩
    else
      ⟨0, 0, 80 * denom, BitTrie.addAt 5 h3Oid (-80 * lastW) .empty, .empty, .empty⟩
  match RowTree.reduceMerge (stepBinRow inner hReps uReps rReps) BinAcc.empty BinAcc.merge rows with
  | some rowsAcc =>
    let acc := BinAcc.merge init rowsAcc
    acc.xvar == 0 && acc.svar == 0 && acc.goal == 0 &&
    BitTrie.allZero 5 acc.hAcc &&
    BitTrie.allZero 5 acc.uAcc &&
    BitTrie.allZero 5 acc.rAcc
  | none => false

def binH3Oid : Nat := 0
def binHReps : BitTrie (List Nat) :=
  (.node none (.node none (.node none (.node none (.node none (.node (some [3]) .empty .empty) (.node (some [33, 17, 9, 5, 3]) .empty .empty)) (.node none (.node (some [9, 7]) .empty .empty) .empty)) (.node none (.node none (.node (some [33, 17, 15]) .empty .empty) .empty) (.node none (.node (some [9, 5, 3]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [63]) .empty .empty) (.node (some [17, 9, 7]) .empty .empty)) (.node none (.node (some [19, 13]) .empty .empty) .empty)) (.node none (.node none (.node (some [7]) .empty .empty) .empty) (.node none (.node (some [33, 19, 13]) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some [31]) .empty .empty) (.node (some [33, 17, 9, 7]) .empty .empty)) (.node none (.node (some [17, 15]) .empty .empty) .empty)) (.node none (.node none (.node (some [5, 3]) .empty .empty) .empty) (.node none (.node (some [17, 9, 5, 3]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [15]) .empty .empty) .empty) (.node none (.node (some [35, 29]) .empty .empty) .empty)) (.node none (.node none (.node (some [33, 19, 14]) .empty .empty) .empty) (.node none (.node (some [33, 18, 15]) .empty .empty) .empty)))))

def binUReps : BitTrie (List Nat) :=
  (.node none (.node none (.node none (.node none (.node none (.node (some [63]) .empty .empty) (.node (some [32, 17, 14]) .empty .empty)) (.node none (.node (some [31]) .empty .empty) .empty)) (.node none (.node none (.node (some [7]) .empty .empty) .empty) (.node none (.node (some [8, 4, 3]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [3]) .empty .empty) .empty) (.node none (.node (some [4, 2, 1]) .empty .empty) .empty)) (.node none (.node none (.node (some [15]) .empty .empty) .empty) (.node none (.node (some [9, 6]) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some [2, 1]) .empty .empty) (.node (some [35, 29]) .empty .empty)) (.node none (.node (some [32, 31]) .empty .empty) .empty)) (.node none (.node none (.node (some [8, 7]) .empty .empty) .empty) (.node none (.node (some [9, 7]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [4, 3]) .empty .empty) .empty) (.node none (.node (some [5, 3]) .empty .empty) .empty)) (.node none (.node none (.node (some [16, 15]) .empty .empty) .empty) (.node none (.node (some [17, 14]) .empty .empty) .empty)))))

def binRReps : BitTrie (List Nat × Nat) :=
  (.node none (.node none (.node none (.node none (.node none (.node (some ([], 3)) .empty .empty) (.node (some ([3], 1)) .empty .empty)) (.node none (.node (some ([5, 3], 9)) .empty .empty) (.node (some ([33, 18, 13], 3)) .empty .empty))) (.node none (.node none (.node (some ([3], 5)) .empty .empty) (.node (some ([35, 29], 4)) .empty .empty)) (.node none (.node (some ([17, 14], 35)) .empty .empty) (.node (some ([15], 3)) .empty .empty)))) (.node none (.node none (.node none (.node (some ([7], 1)) .empty .empty) (.node (some ([63], 1)) .empty .empty)) (.node none (.node (some ([33, 30], 3)) .empty .empty) (.node (some ([31], 35)) .empty .empty))) (.node none (.node none (.node (some ([15], 19)) .empty .empty) (.node (some ([5, 3], 57)) .empty .empty)) (.node none (.node (some ([17, 9, 6], 3)) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some ([], 7)) .empty .empty) (.node (some ([31], 1)) .empty .empty)) (.node none (.node (some ([9, 6], 3)) .empty .empty) (.node (some ([19, 13], 33)) .empty .empty))) (.node none (.node none (.node (some ([7], 9)) .empty .empty) (.node (some ([9, 7], 17)) .empty .empty)) (.node none (.node (some ([9, 5, 3], 17)) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some ([15], 1)) .empty .empty) (.node (some ([7], 25)) .empty .empty)) (.node none (.node (some ([35, 28], 5)) .empty .empty) (.node (some ([33, 17, 15], 3)) .empty .empty))) (.node none (.node none (.node (some ([5, 3], 1)) .empty .empty) (.node (some ([19, 13], 34)) .empty .empty)) (.node none (.node (some ([33, 17, 9, 6], 3)) .empty .empty) .empty)))))

def binCert0Denom : Int := 1891687362118224
def binCert0LastW : Int := 10383967950659454
def binCert0Rows : RowTree (Int × BinRow) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          (36433417432500, .sub [62, 1] [61, 2] [63] [(1, [1, 2, 3, 4, 5])] [(1, [0, 2, 3, 4, 5])] [(2, [0, 1, 2, 3, 4, 5])] [(3, [2, 3, 4, 5])]),
          (1053215216885535, .sub [4, 2, 1] [57, 5, 3] [5, 3] [] [(4, [0, 3, 4, 5, 1, 2])] [(5, [0, 1, 2])] [(6, [3, 4, 5])]),
          (68009045874000, .sub [12, 2, 1] [52, 13, 3] [13, 3] [(0, [2, 3])] [(7, [0, 2, 4, 5, 3, 1])] [(8, [0, 2, 3, 1])] [(8, [2, 4, 5, 3])]),
          (87440201838000, .sub [54, 12, 1] [52, 13, 2] [54, 13] [(9, [2, 1, 4, 5, 3])] [(10, [2, 0, 4, 5, 3])] [(11, [2, 0, 1, 4, 5, 3])] [(8, [2, 4, 5, 3])])
        ])
        (RowTree.leaf [
          (400570713997470, .conv [] 1 [] 2 [(0, [0, 1])] [] [] [] (some (0, [0, 1])) none),
          (400570713997470, .conv [] 3 [] 4 [(6, [0, 1, 2])] [] [(0, [0, 1])] [] (some (1, [0, 1, 2])) (some (0, [0, 1]))),
          (300652976824800, .cond [7] 1 [] 0 none (some (2, [0, 1, 2]))),
          (45278498826825, .cond [15] 1 [] 0 none (some (3, [0, 1, 2, 3])))
        ]))
      (RowTree.branch
        (RowTree.leaf [
          (369058093683837, .conv [] 4 [3] 1 [(5, [0, 1, 2])] [(0, [0, 1])] [] [] (some (4, [0, 1, 2])) none),
          (111729146793000, .conv [] 2 [13] 1 [(8, [0, 2, 3, 1])] [(6, [0, 2, 3])] [] [] (some (5, [0, 2, 3, 1])) none),
          (6507177811200, .conv [] 1 [30] 6 [(10, [0, 1, 3, 4, 2])] [(3, [1, 2, 3, 4])] [] [] (some (6, [1, 2, 3, 4, 0])) none),
          (407962411018836, .cond [5, 3] 1 [3] 5 none (some (7, [0, 1, 2])))
        ])
        (RowTree.leaf [
          (102259288253628, .conv [] 8 [5, 3] 1 [(12, [0, 1, 2, 3])] [(5, [0, 1, 2])] [] [] (some (8, [0, 1, 2, 3])) none),
          (73179627723147, .cond [12, 3] 5 [3] 0 (some (4, [0, 1, 2])) (some (9, [0, 2, 3, 1]))),
          (45278498826825, .conv [60] 4 [3] 1 [(4, [0, 3, 4, 5, 1, 2])] [(3, [2, 3, 4, 5]), (0, [0, 1])] [(6, [3, 4, 5])] [(3, [2, 3, 4, 5])] (some (10, [0, 2, 3, 4, 5, 1])) (some (3, [2, 3, 4, 5]))),
          (111729146793000, .cond [50, 13] 3 [13] 0 (some (5, [0, 2, 3, 1])) (some (11, [0, 2, 1, 4, 5, 3])))
        ])))
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          (4857788991000, .conv [] 8 [52, 3] 5 [(7, [0, 2, 4, 5, 3, 1])] [(6, [2, 4, 5]), (0, [0, 1])] [] [] (some (12, [0, 2, 4, 5, 1, 3])) none),
          (142811265917628, .conv [] 16 [9, 5, 3] 1 [(13, [0, 1, 2, 3, 4])] [(12, [0, 1, 2, 3])] [] [] (some (13, [0, 1, 2, 3, 4])) none),
          (102259288253628, .cond [24, 5, 3] 9 [5, 3] 0 (some (8, [0, 1, 2, 3])) (some (14, [0, 3, 4, 1, 2]))),
          (95923041743628, .revcond [24, 5, 3] 9 [24, 3] 0 [(12, [0, 1, 3, 4])] [(0, [3, 4]), (0, [0, 1])] [(13, [0, 1, 2, 3, 4])] [(0, [3, 4]), (5, [0, 1, 2])] (some (9, [0, 3, 4, 1])) (some (14, [0, 3, 4, 1, 2])))
        ])
        (RowTree.leaf [
          (142811265917628, .cond [48, 9, 5, 3] 17 [9, 5, 3] 0 (some (13, [0, 1, 2, 3, 4])) (some (15, [0, 4, 5, 1, 2, 3]))),
          (400570713997470, .mix [] 7 [(6, [0, 1, 2])] [] (some (1, [0, 1, 2])) [(2, [0, 1, 2, 3, 4, 5])] []),
          (300652976824800, .mix [7] 1 [(0, [1, 2])] [(6, [0, 1, 2])] (some (2, [0, 1, 2])) [(14, [0, 1, 4, 5, 2, 3])] [(6, [3, 4, 5]), (6, [0, 1, 2])]),
          (295878465960690, .mix [3] 5 [(5, [0, 1, 2])] [(0, [0, 1])] (some (4, [0, 1, 2])) [(15, [0, 3, 2, 5, 4, 1])] [(0, [3, 4]), (0, [0, 1])])
        ]))
      (RowTree.branch
        (RowTree.leaf [
          (407962411018836, .mix [5, 3] 1 [] [(5, [0, 1, 2])] (some (7, [0, 1, 2])) [(16, [0, 1, 2, 3, 4, 5])] [(5, [3, 4, 5]), (5, [0, 1, 2])]),
          (6507177811200, .cyc [30] 25 [] 2 [(6, [0, 3, 4])] [(6, [0, 1, 2])] [(10, [0, 1, 3, 4, 2])] [(3, [1, 2, 3, 4])] [] (some (6, [1, 2, 3, 4, 0]))),
          (169102669466775, .cyc [12, 3] 9 [15] 1 [(0, [0, 3]), (0, [1, 2])] [(0, [1, 3]), (0, [0, 2])] [(12, [0, 1, 2, 3])] [(0, [2, 3]), (0, [0, 1])] [(3, [0, 1, 2, 3])] (some (9, [0, 2, 3, 1]))),
          (45278498826825, .cyc [60, 3] 57 [63] 1 [(3, [0, 3, 4, 5]), (0, [1, 2])] [(3, [1, 3, 4, 5]), (0, [0, 2])] [(4, [0, 3, 4, 5, 1, 2])] [(3, [2, 3, 4, 5]), (0, [0, 1])] [(2, [0, 1, 2, 3, 4, 5])] (some (10, [0, 2, 3, 4, 5, 1])))
        ])
        (RowTree.branch
          (RowTree.leaf [
            (111729146793000, .cyc [50, 13] 49 [63] 1 [(6, [0, 4, 5]), (6, [1, 2, 3])] [(3, [2, 3, 4, 5]), (0, [0, 1])] [(14, [0, 2, 4, 5, 3, 1])] [(6, [1, 4, 5]), (6, [0, 2, 3])] [(2, [0, 1, 2, 3, 4, 5])] (some (11, [0, 2, 1, 4, 5, 3]))),
            (4857788991000, .cyc [52, 3] 13 [55] 0 [(11, [3, 0, 1, 4, 5, 2])] [(11, [3, 1, 0, 4, 5, 2])] [(7, [0, 2, 4, 5, 3, 1])] [(6, [2, 4, 5]), (0, [0, 1])] [(1, [0, 1, 2, 4, 5])] (some (12, [0, 2, 4, 5, 1, 3])))
          ])
          (RowTree.leaf [
            (6336246510000, .cyc [24, 5, 3] 17 [29, 3] 1 [(0, [2, 3]), (5, [0, 1, 4])] [(0, [2, 4]), (5, [0, 1, 3])] [(13, [0, 1, 2, 3, 4])] [(0, [3, 4]), (5, [0, 1, 2])] [(9, [0, 2, 3, 4, 1])] (some (14, [0, 3, 4, 1, 2]))),
            (34322495065375, .cyc [48, 9, 5, 3] 33 [57, 5, 3] 1 [(0, [3, 4]), (12, [0, 1, 2, 5])] [(0, [3, 5]), (12, [0, 1, 2, 4])] [(16, [0, 1, 2, 3, 4, 5])] [(0, [4, 5]), (12, [0, 1, 2, 3])] [(4, [0, 3, 4, 5, 1, 2])] (some (15, [0, 4, 5, 1, 2, 3]))),
            (108488770852253, .cyc [48, 9, 5, 3] 33 [53, 12, 3] 0 [(5, [2, 3, 4]), (5, [0, 1, 5])] [(5, [2, 3, 5]), (5, [0, 1, 4])] [(16, [0, 1, 2, 3, 4, 5])] [(0, [4, 5]), (12, [0, 1, 2, 3])] [(15, [0, 2, 4, 5, 3, 1])] (some (15, [0, 4, 5, 1, 2, 3])))
          ]))))

theorem binCert0_verified :
    verifyBinCert false binHReps binUReps binRReps binH3Oid
      binCert0Denom binCert0LastW 0 0 11 2 binCert0Rows = true := rfl

def binCert1Denom : Int := 110619178910413122
def binCert1LastW : Int := 661915045727321364
def binCert1Rows : RowTree (Int × BinRow) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.branch
        (RowTree.branch
          (RowTree.leaf [
            (154286247325394250, .usub [1] [126] [] (.inW []) (.orb 0 [0, 1, 2, 3, 4, 5]) .empty (.inW [(2, [0, 1, 2, 3, 4, 5])])),
            (485243770189054932, .usub [2] [4] [] .unit .unit .empty (.orb 1 [0, 1]))
          ])
          (RowTree.leaf [
            (341335268486532144, .usub [2] [12] [] .unit (.orb 2 [1, 2]) .empty (.orb 3 [1, 2, 0])),
            (266606635378281264, .usub [2] [28] [] .unit (.orb 4 [1, 2, 3]) .empty (.orb 5 [1, 2, 3, 0])),
            (222172196148567720, .usub [2] [60] [] .unit (.orb 6 [1, 2, 3, 4]) .empty (.orb 7 [1, 2, 3, 4, 0]))
          ]))
        (RowTree.branch
          (RowTree.leaf [
            (185143496790473100, .usub [2] [124] [] .unit (.orb 8 [1, 2, 3, 4, 5]) .empty (.orb 9 [1, 2, 3, 4, 5, 0])),
            (2057149964338590, .sub [62, 1] [61, 2] [63] [(1, [1, 2, 3, 4, 5])] [(1, [0, 2, 3, 4, 5])] [(2, [0, 1, 2, 3, 4, 5])] [(3, [2, 3, 4, 5])]),
            (3266132971585440, .sub [52, 2, 1] [53, 12, 3] [53, 3] [(6, [2, 4, 5])] [(15, [0, 2, 4, 5, 3, 1])] [(9, [0, 2, 4, 5, 1])] [(8, [2, 4, 5, 3])])
          ])
          (RowTree.leaf [
            (3266132971585440, .sub [54, 12, 1] [52, 13, 2] [54, 13] [(9, [2, 1, 4, 5, 3])] [(10, [2, 0, 4, 5, 3])] [(11, [2, 0, 1, 4, 5, 3])] [(8, [2, 4, 5, 3])]),
            (2018242036976880, .sub [18, 10, 6, 1] [34, 19, 10, 6] [19, 10, 6] [(12, [1, 2, 3, 4])] [(17, [1, 0, 4, 2, 3, 5])] [(18, [1, 0, 4, 2, 3])] [(13, [1, 2, 3, 4, 5])]),
            (23722164368221950, .cond [3] 1 [] 0 none (some (16, [0, 1])))
          ])))
      (RowTree.branch
        (RowTree.branch
          (RowTree.leaf [
            (27493395033442368, .cond [7] 1 [] 0 none (some (2, [0, 1, 2]))),
            (13178413257445128, .cond [15] 1 [] 0 none (some (3, [0, 1, 2, 3]))),
            (12342899786031540, .cond [31] 1 [] 0 none (some (17, [0, 1, 2, 3, 4])))
          ])
          (RowTree.leaf [
            (10285749821692950, .cond [63] 1 [] 0 none (some (18, [0, 1, 2, 3, 4, 5]))),
            (1519271862399870, .conv [] 4 [3] 1 [(5, [0, 1, 2])] [(0, [0, 1])] [] [] (some (4, [0, 1, 2])) none),
            (9617848180725051, .revcond [7] 25 [] 0 [(6, [0, 3, 4])] [] [(10, [0, 1, 3, 4, 2])] [(6, [0, 1, 2])] (some (1, [0, 3, 4])) (some (19, [0, 1, 2, 3, 4])))
          ]))
        (RowTree.branch
          (RowTree.leaf [
            (9617848180725051, .conv [] 8 [7] 17 [(10, [0, 1, 3, 4, 2])] [(6, [0, 1, 2])] [] [] (some (19, [0, 1, 2, 3, 4])) none),
            (2850518811259992, .cond [5, 3] 1 [3] 5 none (some (7, [0, 1, 2]))),
            (1633066485792720, .cond [51, 14] 1 [14] 0 none (some (20, [1, 2, 0, 4, 5, 3])))
          ])
          (RowTree.leaf [
            (1633066485792720, .revcond [51, 14] 1 [51] 0 [(6, [1, 4, 5])] [(3, [0, 1, 4, 5])] [(10, [1, 2, 4, 5, 3])] [(11, [1, 2, 0, 4, 5, 3])] (some (3, [0, 1, 4, 5])) (some (20, [1, 2, 0, 4, 5, 3]))),
            (424790611094850, .cond [12, 3] 5 [3] 0 (some (4, [0, 1, 2])) (some (9, [0, 2, 3, 1]))),
            (1009121018488440, .conv [] 4 [25, 3] 1 [(18, [0, 3, 4, 1, 2])] [(8, [0, 3, 4, 1])] [] [] (some (21, [0, 3, 4, 1, 2])) none)
          ]))))
    (RowTree.branch
      (RowTree.branch
        (RowTree.branch
          (RowTree.leaf [
            (2691476294839233, .conv [] 8 [5, 3] 49 [(4, [0, 3, 4, 5, 1, 2])] [(5, [0, 1, 2])] [] [] (some (22, [0, 1, 2, 3, 4, 5])) none),
            (2691476294839233, .revconv [] 56 [5, 3] 1 (some (22, [0, 1, 2, 3, 4, 5])) (some (1, [3, 4, 5]))),
            (3266132971585440, .cond [50, 13] 3 [13] 0 (some (5, [0, 2, 3, 1])) (some (11, [0, 2, 1, 4, 5, 3])))
          ])
          (RowTree.leaf [
            (3266132971585440, .revcond [52, 13] 3 [13] 0 [(8, [0, 2, 3, 1])] [(6, [0, 2, 3])] [(7, [0, 2, 4, 5, 3, 1])] [(10, [2, 0, 4, 5, 3])] (some (5, [0, 2, 3, 1])) (some (23, [2, 0, 4, 5, 3, 1]))),
            (3266132971585440, .conv [] 2 [52, 13] 1 [(7, [0, 2, 4, 5, 3, 1])] [(10, [2, 0, 4, 5, 3])] [] [] (some (23, [2, 0, 4, 5, 3, 1])) none),
            (1009121018488440, .conv [] 16 [9, 5, 3] 1 [(13, [0, 1, 2, 3, 4])] [(12, [0, 1, 2, 3])] [] [] (some (13, [0, 1, 2, 3, 4])) none)
          ]))
        (RowTree.branch
          (RowTree.leaf [
            (1009121018488440, .revcond [49, 12, 3] 5 [12, 3] 0 [(12, [0, 1, 2, 3])] [(0, [2, 3]), (0, [0, 1])] [(17, [0, 4, 5, 1, 2, 3])] [(0, [2, 3]), (8, [0, 4, 5, 1])] (some (9, [0, 2, 3, 1])) (some (24, [0, 2, 4, 5, 3, 1]))),
            (1009121018488440, .cond [49, 12, 3] 5 [49, 3] 0 (some (21, [0, 4, 5, 1, 2])) (some (24, [0, 2, 4, 5, 3, 1]))),
            (1009121018488440, .cond [48, 9, 5, 3] 17 [9, 5, 3] 0 (some (13, [0, 1, 2, 3, 4])) (some (15, [0, 4, 5, 1, 2, 3])))
          ])
          (RowTree.leaf [
            (12309324475564284, .mix [] 7 [(6, [0, 1, 2])] [] (some (1, [0, 1, 2])) [(2, [0, 1, 2, 3, 4, 5])] []),
            (8788866905357184, .mix [7] 1 [(0, [1, 2])] [(6, [0, 1, 2])] (some (2, [0, 1, 2])) [(14, [0, 1, 4, 5, 2, 3])] [(6, [3, 4, 5]), (6, [0, 1, 2])]),
            (1094481251305020, .mix [3] 5 [(5, [0, 1, 2])] [(0, [0, 1])] (some (4, [0, 1, 2])) [(15, [0, 3, 2, 5, 4, 1])] [(0, [3, 4]), (0, [0, 1])])
          ])))
      (RowTree.branch
        (RowTree.branch
          (RowTree.leaf [
            (2850518811259992, .mix [5, 3] 1 [] [(5, [0, 1, 2])] (some (7, [0, 1, 2])) [(16, [0, 1, 2, 3, 4, 5])] [(5, [3, 4, 5]), (5, [0, 1, 2])]),
            (1809379732819230, .ucyc [6, 1] 4 [6] 1 (.orb 1 [0, 1]) (.orb 1 [0, 1]) (.inW []) (.inW [(0, [0, 1])]) (.orb 2 [0, 1]) [] [(0, [0, 1])] (some (16, [0, 1]))),
            (21912784635402720, .ucyc [6, 1] 4 [6] 2 (.orb 1 [0, 1]) (.orb 1 [0, 1]) (.inW []) (.inW [(0, [0, 1])]) (.orb 2 [0, 1]) [] [(0, [0, 1])] (some (16, [0, 1])))
          ])
          (RowTree.leaf [
            (7070122675588104, .ucyc [14, 1] 12 [14] 0 (.orb 3 [1, 2, 0]) (.orb 3 [1, 2, 0]) (.inW [(0, [1, 2])]) (.inW [(6, [0, 1, 2])]) (.orb 4 [0, 1, 2]) [(0, [1, 2])] [(6, [0, 1, 2])] (some (2, [0, 1, 2]))),
            (11634405452497080, .ucyc [14, 1] 12 [14] 1 (.orb 3 [1, 2, 0]) (.orb 3 [1, 2, 0]) (.inW [(0, [1, 2])]) (.inW [(6, [0, 1, 2])]) (.orb 4 [0, 1, 2]) [(0, [1, 2])] [(6, [0, 1, 2])] (some (2, [0, 1, 2]))),
            (14811479743237848, .ucyc [30, 1] 28 [30] 0 (.orb 5 [1, 2, 3, 0]) (.orb 5 [1, 2, 3, 0]) (.inW [(6, [1, 2, 3])]) (.inW [(3, [0, 1, 2, 3])]) (.orb 6 [0, 1, 2, 3]) [(6, [1, 2, 3])] [(3, [0, 1, 2, 3])] (some (3, [0, 1, 2, 3])))
          ]))
        (RowTree.branch
          (RowTree.leaf [
            (12342899786031540, .ucyc [62, 1] 60 [62] 0 (.orb 7 [1, 2, 3, 4, 0]) (.orb 7 [1, 2, 3, 4, 0]) (.inW [(3, [1, 2, 3, 4])]) (.inW [(1, [0, 1, 2, 3, 4])]) (.orb 8 [0, 1, 2, 3, 4]) [(3, [1, 2, 3, 4])] [(1, [0, 1, 2, 3, 4])] (some (17, [0, 1, 2, 3, 4]))),
            (10285749821692950, .ucyc [126, 1] 124 [126] 0 (.orb 9 [1, 2, 3, 4, 5, 0]) (.orb 9 [1, 2, 3, 4, 5, 0]) (.inW [(1, [1, 2, 3, 4, 5])]) (.inW [(2, [0, 1, 2, 3, 4, 5])]) (.orb 0 [0, 1, 2, 3, 4, 5]) [(1, [1, 2, 3, 4, 5])] [(2, [0, 1, 2, 3, 4, 5])] (some (18, [0, 1, 2, 3, 4, 5]))),
            (1433911629583290, .cyc [12, 3] 9 [15] 1 [(0, [0, 3]), (0, [1, 2])] [(0, [1, 3]), (0, [0, 2])] [(12, [0, 1, 2, 3])] [(0, [2, 3]), (0, [0, 1])] [(3, [0, 1, 2, 3])] (some (9, [0, 2, 3, 1])))
          ])
          (RowTree.leaf [
            (3266132971585440, .cyc [50, 13] 49 [63] 1 [(6, [0, 4, 5]), (6, [1, 2, 3])] [(3, [2, 3, 4, 5]), (0, [0, 1])] [(14, [0, 2, 4, 5, 3, 1])] [(6, [1, 4, 5]), (6, [0, 2, 3])] [(2, [0, 1, 2, 3, 4, 5])] (some (11, [0, 2, 1, 4, 5, 3]))),
            (390069028237570, .cyc [48, 9, 5, 3] 33 [57, 5, 3] 1 [(0, [3, 4]), (12, [0, 1, 2, 5])] [(0, [3, 5]), (12, [0, 1, 2, 4])] [(16, [0, 1, 2, 3, 4, 5])] [(0, [4, 5]), (12, [0, 1, 2, 3])] [(4, [0, 3, 4, 5, 1, 2])] (some (15, [0, 4, 5, 1, 2, 3]))),
            (619051990250870, .cyc [48, 9, 5, 3] 33 [53, 12, 3] 0 [(5, [2, 3, 4]), (5, [0, 1, 5])] [(5, [2, 3, 5]), (5, [0, 1, 4])] [(16, [0, 1, 2, 3, 4, 5])] [(0, [4, 5]), (12, [0, 1, 2, 3])] [(15, [0, 2, 4, 5, 3, 1])] (some (15, [0, 4, 5, 1, 2, 3])))
          ]))))

theorem binCert1_verified :
    verifyBinCert true binHReps binUReps binRReps binH3Oid
      binCert1Denom binCert1LastW 40 80 6 1 binCert1Rows = true := rfl

def binCert2Denom : Int := 221205922229429091801
def binCert2LastW : Int := 1014158356011748376583
def binCert2Rows : RowTree (Int × BinRow) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.branch
        (RowTree.branch
          (RowTree.leaf [
            (162892157674169165319, .usub [1] [126] [] (.inW []) (.orb 0 [0, 1, 2, 3, 4, 5]) .empty (.inW [(2, [0, 1, 2, 3, 4, 5])])),
            (994335256417980779610, .usub [2] [4] [] .unit .unit .empty (.orb 1 [0, 1])),
            (497167628208990389805, .usub [4, 2] [5, 3] [6] (.orb 1 [0, 1]) (.orb 1 [0, 1]) (.orb 2 [0, 1]) (.inW []))
          ])
          (RowTree.leaf [
            (573298985403964040760, .usub [2] [12] [] .unit (.orb 2 [1, 2]) .empty (.orb 3 [1, 2, 0])),
            (439742552350286882928, .usub [2] [28] [] .unit (.orb 4 [1, 2, 3]) .empty (.orb 5 [1, 2, 3, 0])),
            (289586058087411849456, .usub [2] [60] [] .unit (.orb 6 [1, 2, 3, 4]) .empty (.orb 7 [1, 2, 3, 4, 0]))
          ]))
        (RowTree.branch
          (RowTree.leaf [
            (217189543565558887092, .usub [2] [124] [] .unit (.orb 8 [1, 2, 3, 4, 5]) .empty (.orb 9 [1, 2, 3, 4, 5, 0])),
            (91357628633968381146, .usub [8, 4, 2] [9, 5, 3] [10, 6] (.orb 10 [0, 1, 2]) (.orb 10 [0, 1, 2]) (.orb 11 [0, 1, 2]) (.inW [])),
            (182715257267936762292, .uminfo [8, 4, 2] [] (.orb 10 [0, 1, 2]))
          ])
          (RowTree.leaf [
            (53627808233737750320, .usub [24, 2] [26, 4] [26] (.orb 3 [2, 3, 0]) (.orb 5 [0, 2, 3, 1]) (.orb 4 [0, 2, 3]) (.orb 12 [2, 3, 0, 1])),
            (26813904116868875160, .usub [24, 4, 2] [25, 5, 3] [26, 6] (.orb 12 [2, 3, 0, 1]) (.orb 12 [2, 3, 0, 1]) (.orb 13 [0, 2, 3, 1]) (.inW [(0, [2, 3])])),
            (7082267724963876753, .sub [62, 1] [61, 2] [63] [(1, [1, 2, 3, 4, 5])] [(1, [0, 2, 3, 4, 5])] [(2, [0, 1, 2, 3, 4, 5])] [(3, [2, 3, 4, 5])])
          ])))
      (RowTree.branch
        (RowTree.branch
          (RowTree.leaf [
            (681550854729338682, .sub [53, 3] [53, 12] [53] [(9, [0, 2, 4, 5, 1])] [(9, [2, 0, 4, 5, 3])] [(3, [0, 2, 4, 5])] [(15, [0, 2, 4, 5, 3, 1])]),
            (18666314080880779456, .sub [4, 2, 1] [57, 5, 3] [5, 3] [] [(4, [0, 3, 4, 5, 1, 2])] [(5, [0, 1, 2])] [(6, [3, 4, 5])]),
            (53255980979037390512, .cond [7] 1 [] 0 none (some (2, [0, 1, 2])))
          ])
          (RowTree.leaf [
            (22442802750424742015, .cond [15] 1 [] 0 none (some (3, [0, 1, 2, 3]))),
            (15738372722141948340, .cond [31] 1 [] 0 none (some (17, [0, 1, 2, 3, 4]))),
            (11803779541606461255, .cond [63] 1 [] 0 none (some (18, [0, 1, 2, 3, 4, 5])))
          ]))
        (RowTree.branch
          (RowTree.leaf [
            (38836687158253277148, .revcond [7] 25 [] 0 [(6, [0, 3, 4])] [] [(10, [0, 1, 3, 4, 2])] [(6, [0, 1, 2])] (some (1, [0, 3, 4])) (some (19, [0, 1, 2, 3, 4]))),
            (38836687158253277148, .conv [] 8 [7] 17 [(10, [0, 1, 3, 4, 2])] [(6, [0, 1, 2])] [] [] (some (19, [0, 1, 2, 3, 4])) none),
            (23614247274603265920, .cond [5, 3] 1 [3] 5 none (some (7, [0, 1, 2])))
          ])
          (RowTree.leaf [
            (7485234389011862868, .conv [] 8 [5, 3] 1 [(12, [0, 1, 2, 3])] [(5, [0, 1, 2])] [] [] (some (8, [0, 1, 2, 3])) none),
            (656430224934560802, .cond [12, 3] 5 [3] 0 (some (4, [0, 1, 2])) (some (9, [0, 2, 3, 1]))),
            (27994129195096882123, .revcond [25, 3] 5 [3] 0 [(5, [0, 1, 2])] [(0, [0, 1])] [(18, [0, 3, 4, 1, 2])] [(8, [0, 3, 4, 1])] (some (4, [0, 1, 2])) (some (21, [0, 3, 4, 1, 2])))
          ]))))
    (RowTree.branch
      (RowTree.branch
        (RowTree.branch
          (RowTree.leaf [
            (27994129195096882123, .conv [] 4 [25, 3] 1 [(18, [0, 3, 4, 1, 2])] [(8, [0, 3, 4, 1])] [] [] (some (21, [0, 3, 4, 1, 2])) none),
            (1458305787568810895, .conv [60] 4 [3] 1 [(4, [0, 3, 4, 5, 1, 2])] [(3, [2, 3, 4, 5]), (0, [0, 1])] [(6, [3, 4, 5])] [(3, [2, 3, 4, 5])] (some (10, [0, 2, 3, 4, 5, 1])) (some (3, [2, 3, 4, 5]))),
            (11917290718608388960, .revcond [49, 13] 3 [13] 0 [(8, [0, 2, 3, 1])] [(6, [0, 2, 3])] [(14, [0, 2, 4, 5, 3, 1])] [(10, [0, 2, 4, 5, 3])] (some (5, [0, 2, 3, 1])) (some (25, [0, 2, 4, 5, 3, 1])))
          ])
          (RowTree.leaf [
            (11917290718608388960, .conv [] 2 [49, 13] 1 [(14, [0, 2, 4, 5, 3, 1])] [(10, [0, 2, 4, 5, 3])] [] [] (some (25, [0, 2, 4, 5, 3, 1])) none),
            (10427629378782340340, .cond [50, 13] 3 [13] 0 (some (5, [0, 2, 3, 1])) (some (11, [0, 2, 1, 4, 5, 3]))),
            (8117397500644872660, .conv [] 16 [9, 5, 3] 1 [(13, [0, 1, 2, 3, 4])] [(12, [0, 1, 2, 3])] [] [] (some (13, [0, 1, 2, 3, 4])) none)
          ]))
        (RowTree.branch
          (RowTree.leaf [
            (7485234389011862868, .cond [24, 5, 3] 9 [5, 3] 0 (some (8, [0, 1, 2, 3])) (some (14, [0, 3, 4, 1, 2]))),
            (7386458902819205088, .revcond [24, 5, 3] 9 [24, 3] 0 [(12, [0, 1, 3, 4])] [(0, [3, 4]), (0, [0, 1])] [(13, [0, 1, 2, 3, 4])] [(0, [3, 4]), (5, [0, 1, 2])] (some (9, [0, 3, 4, 1])) (some (14, [0, 3, 4, 1, 2]))),
            (8117397500644872660, .cond [48, 9, 5, 3] 17 [9, 5, 3] 0 (some (13, [0, 1, 2, 3, 4])) (some (15, [0, 4, 5, 1, 2, 3])))
          ])
          (RowTree.leaf [
            (38836687158253277148, .mix [] 7 [(6, [0, 1, 2])] [] (some (1, [0, 1, 2])) [(2, [0, 1, 2, 3, 4, 5])] []),
            (28059802691996115824, .mix [7] 1 [(0, [1, 2])] [(6, [0, 1, 2])] (some (2, [0, 1, 2])) [(14, [0, 1, 4, 5, 2, 3])] [(6, [3, 4, 5]), (6, [0, 1, 2])]),
            (22262275157164077924, .mix [3] 5 [(5, [0, 1, 2])] [(0, [0, 1])] (some (4, [0, 1, 2])) [(15, [0, 3, 2, 5, 4, 1])] [(0, [3, 4]), (0, [0, 1])])
          ])))
      (RowTree.branch
        (RowTree.branch
          (RowTree.leaf [
            (23614247274603265920, .mix [5, 3] 1 [] [(5, [0, 1, 2])] (some (7, [0, 1, 2])) [(16, [0, 1, 2, 3, 4, 5])] [(5, [3, 4, 5]), (5, [0, 1, 2])]),
            (25196178287041274688, .ucyc [14, 1] 12 [14] 2 (.orb 3 [1, 2, 0]) (.orb 3 [1, 2, 0]) (.inW [(0, [1, 2])]) (.inW [(6, [0, 1, 2])]) (.orb 4 [0, 1, 2]) [(0, [1, 2])] [(6, [0, 1, 2])] (some (2, [0, 1, 2]))),
            (20984496962855931120, .ucyc [30, 1] 28 [30] 1 (.orb 5 [1, 2, 3, 0]) (.orb 5 [1, 2, 3, 0]) (.inW [(6, [1, 2, 3])]) (.inW [(3, [0, 1, 2, 3])]) (.orb 6 [0, 1, 2, 3]) [(6, [1, 2, 3])] [(3, [0, 1, 2, 3])] (some (3, [0, 1, 2, 3])))
          ])
          (RowTree.leaf [
            (15738372722141948340, .ucyc [62, 1] 60 [62] 1 (.orb 7 [1, 2, 3, 4, 0]) (.orb 7 [1, 2, 3, 4, 0]) (.inW [(3, [1, 2, 3, 4])]) (.inW [(1, [0, 1, 2, 3, 4])]) (.orb 8 [0, 1, 2, 3, 4]) [(3, [1, 2, 3, 4])] [(1, [0, 1, 2, 3, 4])] (some (17, [0, 1, 2, 3, 4]))),
            (11803779541606461255, .ucyc [126, 1] 124 [126] 1 (.orb 9 [1, 2, 3, 4, 5, 0]) (.orb 9 [1, 2, 3, 4, 5, 0]) (.inW [(1, [1, 2, 3, 4, 5])]) (.inW [(2, [0, 1, 2, 3, 4, 5])]) (.orb 0 [0, 1, 2, 3, 4, 5]) [(1, [1, 2, 3, 4, 5])] [(2, [0, 1, 2, 3, 4, 5])] (some (18, [0, 1, 2, 3, 4, 5]))),
            (5075423812998243397, .ucyc [6, 1] 10 [6] 0 (.orb 11 [0, 1, 2]) (.orb 11 [0, 1, 2]) (.inW [(5, [0, 1, 2])]) (.inW [(0, [0, 1])]) (.orb 2 [0, 1]) [(5, [0, 1, 2])] [(0, [0, 1])] (some (4, [0, 1, 2])))
          ]))
        (RowTree.branch
          (RowTree.leaf [
            (1489661339826048620, .ucyc [26, 1] 6 [26] 0 (.orb 13 [0, 2, 3, 1]) (.orb 13 [0, 2, 3, 1]) (.inW [(8, [0, 2, 3, 1])]) (.inW [(6, [0, 2, 3])]) (.orb 4 [0, 2, 3]) [(8, [0, 2, 3, 1])] [(6, [0, 2, 3])] (some (5, [0, 2, 3, 1]))),
            (8042889127753765890, .cyc [12, 3] 9 [15] 1 [(0, [0, 3]), (0, [1, 2])] [(0, [1, 3]), (0, [0, 2])] [(12, [0, 1, 2, 3])] [(0, [2, 3]), (0, [0, 1])] [(3, [0, 1, 2, 3])] (some (9, [0, 2, 3, 1]))),
            (1458305787568810895, .cyc [60, 3] 57 [63] 1 [(3, [0, 3, 4, 5]), (0, [1, 2])] [(3, [1, 3, 4, 5]), (0, [0, 2])] [(4, [0, 3, 4, 5, 1, 2])] [(3, [2, 3, 4, 5]), (0, [0, 1])] [(2, [0, 1, 2, 3, 4, 5])] (some (10, [0, 2, 3, 4, 5, 1])))
          ])
          (RowTree.leaf [
            (10427629378782340340, .cyc [50, 13] 49 [63] 1 [(6, [0, 4, 5]), (6, [1, 2, 3])] [(3, [2, 3, 4, 5]), (0, [0, 1])] [(14, [0, 2, 4, 5, 3, 1])] [(6, [1, 4, 5]), (6, [0, 2, 3])] [(2, [0, 1, 2, 3, 4, 5])] (some (11, [0, 2, 1, 4, 5, 3]))),
            (98775486192657780, .cyc [24, 5, 3] 17 [29, 3] 1 [(0, [2, 3]), (5, [0, 1, 4])] [(0, [2, 4]), (5, [0, 1, 3])] [(13, [0, 1, 2, 3, 4])] [(0, [3, 4]), (5, [0, 1, 2])] [(9, [0, 2, 3, 4, 1])] (some (14, [0, 3, 4, 1, 2]))),
            (8117397500644872660, .cyc [48, 9, 5, 3] 33 [53, 12, 3] 0 [(5, [2, 3, 4]), (5, [0, 1, 5])] [(5, [2, 3, 5]), (5, [0, 1, 4])] [(16, [0, 1, 2, 3, 4, 5])] [(0, [4, 5]), (12, [0, 1, 2, 3])] [(15, [0, 2, 4, 5, 3, 1])] (some (15, [0, 4, 5, 1, 2, 3])))
          ]))))

theorem binCert2_verified :
    verifyBinCert true binHReps binUReps binRReps binH3Oid
      binCert2Denom binCert2LastW 80 80 23 5 binCert2Rows = true := rfl

def binCert3Denom : Int := 18625595604386318426
def binCert3LastW : Int := 76376484721981522584
def binCert3Rows : RowTree (Int × BinRow) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.branch
        (RowTree.branch
          (RowTree.leaf [
            (10407681710288848524, .usub [1] [126] [] (.inW []) (.orb 0 [0, 1, 2, 3, 4, 5]) .empty (.inW [(2, [0, 1, 2, 3, 4, 5])])),
            (136568890454934585120, .usub [2] [4] [] .unit .unit .empty (.orb 1 [0, 1])),
            (68284445227467292560, .usub [4, 2] [5, 3] [6] (.orb 1 [0, 1]) (.orb 1 [0, 1]) (.orb 2 [0, 1]) (.inW []))
          ])
          (RowTree.leaf [
            (50616843143216574840, .usub [2] [12] [] .unit (.orb 2 [1, 2]) .empty (.orb 3 [1, 2, 0])),
            (25308421571608287420, .usub [12, 2] [13, 3] [14] (.orb 3 [1, 2, 0]) (.orb 3 [1, 2, 0]) (.orb 4 [0, 1, 2]) (.inW [(0, [1, 2])])),
            (19783060332512099700, .usub [2] [28] [] .unit (.orb 4 [1, 2, 3]) .empty (.orb 5 [1, 2, 3, 0]))
          ]))
        (RowTree.branch
          (RowTree.leaf [
            (366663180832610475, .usub [28, 2] [29, 3] [30] (.orb 5 [1, 2, 3, 0]) (.orb 5 [1, 2, 3, 0]) (.orb 6 [0, 1, 2, 3]) (.inW [(6, [1, 2, 3])])),
            (17951261256229511100, .usub [2] [60] [] .unit (.orb 6 [1, 2, 3, 4]) .empty (.orb 7 [1, 2, 3, 4, 0])),
            (20393477968080257040, .usub [2] [124] [] .unit (.orb 8 [1, 2, 3, 4, 5]) .empty (.orb 9 [1, 2, 3, 4, 5, 0]))
          ])
          (RowTree.leaf [
            (6071120422577265000, .usub [6] [24] [] (.orb 2 [0, 1]) (.orb 2 [2, 3]) .empty (.orb 14 [0, 2, 3, 1])),
            (5525361239096187720, .usub [6] [56] [] (.orb 2 [0, 1]) (.orb 4 [2, 3, 4]) .empty (.orb 15 [0, 2, 3, 4, 1])),
            (1590006458482183104, .sub [62, 1] [61, 2] [63] [(1, [1, 2, 3, 4, 5])] [(1, [0, 2, 3, 4, 5])] [(2, [0, 1, 2, 3, 4, 5])] [(3, [2, 3, 4, 5])])
          ])))
      (RowTree.branch
        (RowTree.branch
          (RowTree.leaf [
            (5525361239096187720, .usub [124, 2] [112, 12] [124] (.orb 9 [1, 2, 3, 4, 5, 0]) (.orb 15 [1, 3, 4, 5, 2]) (.orb 8 [1, 2, 3, 4, 5]) (.orb 16 [1, 3, 4, 5, 2, 0])),
            (2762680619548093860, .usub [112, 12, 2] [113, 13, 3] [114, 14] (.orb 16 [1, 3, 4, 5, 2, 0]) (.orb 16 [1, 3, 4, 5, 2, 0]) (.orb 17 [0, 1, 3, 4, 5, 2]) (.inW [(6, [3, 4, 5]), (0, [1, 2])])),
            (1959559911322312862, .sub [4, 2, 1] [57, 5, 3] [5, 3] [] [(4, [0, 3, 4, 5, 1, 2])] [(5, [0, 1, 2])] [(6, [3, 4, 5])])
          ])
          (RowTree.leaf [
            (1671251238985883940, .sub [12, 2, 1] [52, 13, 3] [13, 3] [(0, [2, 3])] [(7, [0, 2, 4, 5, 3, 1])] [(8, [0, 2, 3, 1])] [(8, [2, 4, 5, 3])]),
            (1192700763355033152, .sub [9, 5, 3] [49, 5, 3] [5, 3] [(12, [0, 1, 2, 3])] [(18, [0, 4, 5, 1, 2])] [(5, [0, 1, 2])] [(17, [0, 4, 5, 1, 2, 3])]),
            (1192700763355033152, .sub [18, 10, 6, 1] [34, 19, 10, 6] [19, 10, 6] [(12, [1, 2, 3, 4])] [(17, [1, 0, 4, 2, 3, 5])] [(18, [1, 0, 4, 2, 3])] [(13, [1, 2, 3, 4, 5])])
          ]))
        (RowTree.branch
          (RowTree.leaf [
            (4497185152180196784, .cond [7] 1 [] 0 none (some (2, [0, 1, 2]))),
            (923623465253182000, .cond [15] 1 [] 0 none (some (3, [0, 1, 2, 3]))),
            (870364182120218720, .cond [31] 1 [] 0 none (some (17, [0, 1, 2, 3, 4])))
          ])
          (RowTree.leaf [
            (720878386859833664, .cond [63] 1 [] 0 none (some (18, [0, 1, 2, 3, 4, 5]))),
            (1921846789644892110, .conv [] 4 [3] 1 [(5, [0, 1, 2])] [(0, [0, 1])] [] [] (some (4, [0, 1, 2])) none),
            (5162332761513230656, .revcond [30] 7 [] 0 [(6, [0, 1, 2])] [] [(10, [0, 1, 3, 4, 2])] [(3, [1, 2, 3, 4])] (some (1, [0, 1, 2])) (some (6, [1, 2, 3, 4, 0]))),
            (5162332761513230656, .conv [] 1 [30] 6 [(10, [0, 1, 3, 4, 2])] [(3, [1, 2, 3, 4])] [] [] (some (6, [1, 2, 3, 4, 0])) none)
          ]))))
    (RowTree.branch
      (RowTree.branch
        (RowTree.branch
          (RowTree.leaf [
            (153482256641560770, .conv [] 1 [62] 6 [(11, [0, 1, 3, 4, 5, 2])] [(1, [1, 2, 3, 4, 5])] [] [] (some (26, [1, 2, 3, 4, 5, 0])) none),
            (1694548547188883496, .cond [5, 3] 1 [3] 5 none (some (7, [0, 1, 2]))),
            (294357353821928000, .conv [] 8 [5, 3] 1 [(12, [0, 1, 2, 3])] [(5, [0, 1, 2])] [] [] (some (8, [0, 1, 2, 3])) none)
          ])
          (RowTree.leaf [
            (799048242573042330, .cond [12, 3] 5 [3] 0 (some (4, [0, 1, 2])) (some (9, [0, 2, 3, 1]))),
            (1671251238985883940, .cond [50, 13] 3 [13] 0 (some (5, [0, 2, 3, 1])) (some (11, [0, 2, 1, 4, 5, 3]))),
            (119375088498991710, .conv [] 8 [52, 3] 5 [(7, [0, 2, 4, 5, 3, 1])] [(6, [2, 4, 5]), (0, [0, 1])] [] [] (some (12, [0, 2, 4, 5, 1, 3])) none)
          ]))
        (RowTree.branch
          (RowTree.leaf [
            (1671251238985883940, .revcond [52, 13] 3 [13] 0 [(8, [0, 2, 3, 1])] [(6, [0, 2, 3])] [(7, [0, 2, 4, 5, 3, 1])] [(10, [2, 0, 4, 5, 3])] (some (5, [0, 2, 3, 1])) (some (23, [2, 0, 4, 5, 3, 1]))),
            (1671251238985883940, .conv [] 2 [52, 13] 1 [(7, [0, 2, 4, 5, 3, 1])] [(10, [2, 0, 4, 5, 3])] [] [] (some (23, [2, 0, 4, 5, 3, 1])) none),
            (596350381677516576, .conv [] 16 [9, 5, 3] 1 [(13, [0, 1, 2, 3, 4])] [(12, [0, 1, 2, 3])] [] [] (some (13, [0, 1, 2, 3, 4])) none)
          ])
          (RowTree.leaf [
            (294357353821928000, .cond [57, 5, 3] 9 [5, 3] 0 (some (8, [0, 1, 2, 3])) (some (27, [0, 3, 4, 5, 1, 2]))),
            (294357353821928000, .revcond [57, 5, 3] 9 [60, 3] 57 [(0, [4, 5]), (0, [2, 3]), (0, [0, 1])] [(3, [2, 3, 4, 5]), (0, [0, 1])] [(0, [4, 5]), (12, [0, 1, 2, 3])] [(4, [0, 3, 4, 5, 1, 2])] (some (28, [2, 3, 4, 5])) (some (27, [0, 3, 4, 5, 1, 2]))),
            (596350381677516576, .cond [48, 9, 5, 3] 17 [9, 5, 3] 0 (some (13, [0, 1, 2, 3, 4])) (some (15, [0, 4, 5, 1, 2, 3]))),
            (5162332761513230656, .mix [] 7 [(6, [0, 1, 2])] [] (some (1, [0, 1, 2])) [(2, [0, 1, 2, 3, 4, 5])] [])
          ])))
      (RowTree.branch
        (RowTree.branch
          (RowTree.leaf [
            (4497185152180196784, .mix [7] 1 [(0, [1, 2])] [(6, [0, 1, 2])] (some (2, [0, 1, 2])) [(14, [0, 1, 4, 5, 2, 3])] [(6, [3, 4, 5]), (6, [0, 1, 2])]),
            (1122798547071849780, .mix [3] 5 [(5, [0, 1, 2])] [(0, [0, 1])] (some (4, [0, 1, 2])) [(15, [0, 3, 2, 5, 4, 1])] [(0, [3, 4]), (0, [0, 1])]),
            (1694548547188883496, .mix [5, 3] 1 [] [(5, [0, 1, 2])] (some (7, [0, 1, 2])) [(16, [0, 1, 2, 3, 4, 5])] [(5, [3, 4, 5]), (5, [0, 1, 2])])
          ])
          (RowTree.leaf [
            (923623465253182000, .ucyc [30, 1] 28 [30] 2 (.orb 5 [1, 2, 3, 0]) (.orb 5 [1, 2, 3, 0]) (.inW [(6, [1, 2, 3])]) (.inW [(3, [0, 1, 2, 3])]) (.orb 6 [0, 1, 2, 3]) [(6, [1, 2, 3])] [(3, [0, 1, 2, 3])] (some (3, [0, 1, 2, 3]))),
            (870364182120218720, .ucyc [62, 1] 60 [62] 2 (.orb 7 [1, 2, 3, 4, 0]) (.orb 7 [1, 2, 3, 4, 0]) (.inW [(3, [1, 2, 3, 4])]) (.inW [(1, [0, 1, 2, 3, 4])]) (.orb 8 [0, 1, 2, 3, 4]) [(3, [1, 2, 3, 4])] [(1, [0, 1, 2, 3, 4])] (some (17, [0, 1, 2, 3, 4]))),
            (720878386859833664, .ucyc [126, 1] 124 [126] 2 (.orb 9 [1, 2, 3, 4, 5, 0]) (.orb 9 [1, 2, 3, 4, 5, 0]) (.inW [(1, [1, 2, 3, 4, 5])]) (.inW [(2, [0, 1, 2, 3, 4, 5])]) (.orb 0 [0, 1, 2, 3, 4, 5]) [(1, [1, 2, 3, 4, 5])] [(2, [0, 1, 2, 3, 4, 5])] (some (18, [0, 1, 2, 3, 4, 5])))
          ]))
        (RowTree.branch
          (RowTree.leaf [
            (294357353821928000, .ucyc [30, 1] 24 [30] 2 (.orb 14 [0, 2, 3, 1]) (.orb 14 [0, 2, 3, 1]) (.inW [(0, [2, 3]), (0, [0, 1])]) (.inW [(3, [0, 1, 2, 3])]) (.orb 6 [0, 1, 2, 3]) [(0, [2, 3]), (0, [0, 1])] [(3, [0, 1, 2, 3])] (some (28, [0, 1, 2, 3]))),
            (153482256641560770, .ucyc [124, 1] 114 [124] 0 (.orb 17 [0, 1, 3, 4, 5, 2]) (.orb 17 [0, 1, 3, 4, 5, 2]) (.inW [(11, [0, 1, 3, 4, 5, 2])]) (.inW [(1, [1, 2, 3, 4, 5])]) (.orb 8 [1, 2, 3, 4, 5]) [(11, [0, 1, 3, 4, 5, 2])] [(1, [1, 2, 3, 4, 5])] (some (26, [1, 2, 3, 4, 5, 0]))),
            (799048242573042330, .cyc [12, 3] 9 [15] 1 [(0, [0, 3]), (0, [1, 2])] [(0, [1, 3]), (0, [0, 2])] [(12, [0, 1, 2, 3])] [(0, [2, 3]), (0, [0, 1])] [(3, [0, 1, 2, 3])] (some (9, [0, 2, 3, 1])))
          ])
          (RowTree.leaf [
            (1671251238985883940, .cyc [50, 13] 49 [63] 1 [(6, [0, 4, 5]), (6, [1, 2, 3])] [(3, [2, 3, 4, 5]), (0, [0, 1])] [(14, [0, 2, 4, 5, 3, 1])] [(6, [1, 4, 5]), (6, [0, 2, 3])] [(2, [0, 1, 2, 3, 4, 5])] (some (11, [0, 2, 1, 4, 5, 3]))),
            (119375088498991710, .cyc [52, 3] 13 [55] 0 [(11, [3, 0, 1, 4, 5, 2])] [(11, [3, 1, 0, 4, 5, 2])] [(7, [0, 2, 4, 5, 3, 1])] [(6, [2, 4, 5]), (0, [0, 1])] [(1, [0, 1, 2, 4, 5])] (some (12, [0, 2, 4, 5, 1, 3]))),
            (184657581084504990, .cyc [48, 9, 5, 3] 33 [57, 5, 3] 1 [(0, [3, 4]), (12, [0, 1, 2, 5])] [(0, [3, 5]), (12, [0, 1, 2, 4])] [(16, [0, 1, 2, 3, 4, 5])] [(0, [4, 5]), (12, [0, 1, 2, 3])] [(4, [0, 3, 4, 5, 1, 2])] (some (15, [0, 4, 5, 1, 2, 3]))),
            (411692800593011586, .cyc [48, 9, 5, 3] 33 [53, 12, 3] 0 [(5, [2, 3, 4]), (5, [0, 1, 5])] [(5, [2, 3, 5]), (5, [0, 1, 4])] [(16, [0, 1, 2, 3, 4, 5])] [(0, [4, 5]), (12, [0, 1, 2, 3])] [(15, [0, 2, 4, 5, 3, 1])] (some (15, [0, 4, 5, 1, 2, 3])))
          ]))))

theorem binCert3_verified :
    verifyBinCert true binHReps binUReps binRReps binH3Oid
      binCert3Denom binCert3LastW 120 80 33 8 binCert3Rows = true := rfl

/-! ## Four-Variable Relaxation Obstruction `FOUR` (`p = 2, n = 4, 1 < b <= 15/2`) -/

def fourLCD : Int := 59520
def allSpaces4C0 : RowTree (List Nat × Nat × List (Nat × List Nat × Nat)) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.leaf [
        ([], 0, [(1, [1], 1), (2, [2], 2), (3, [3], 3), (4, [4], 4), (5, [5], 5), (6, [6], 6), (7, [7], 7), (8, [8], 8), (9, [9], 9), (10, [10], 10), (11, [11], 11), (12, [12], 12), (13, [13], 13), (14, [14], 14), (15, [15], 15)]),
        ([1], 1, [(2, [1, 2], 3), (4, [1, 4], 5), (6, [1, 6], 7), (8, [1, 8], 9), (10, [1, 10], 11), (12, [1, 12], 13), (14, [1, 14], 15)]),
        ([1, 2], 3, [(4, [1, 2, 4], 7), (8, [1, 2, 8], 11), (12, [1, 2, 12], 15)]),
        ([1, 2, 4], 7, [(8, [1, 2, 4, 8], 15)])
      ])
      (RowTree.leaf [
        ([1, 2, 4, 8], 15, []),
        ([1, 2, 8], 11, [(4, [1, 2, 4, 8], 15)]),
        ([1, 2, 12], 15, [(4, [1, 2, 4, 8], 15)]),
        ([1, 4], 5, [(2, [1, 2, 4], 7), (8, [1, 4, 8], 13), (10, [1, 10, 4], 15)])
      ]))
    (RowTree.branch
      (RowTree.leaf [
        ([1, 4, 8], 13, [(2, [1, 2, 4, 8], 15)]),
        ([1, 6], 7, [(2, [1, 2, 4], 7), (8, [1, 6, 8], 15), (10, [1, 10, 12], 15)]),
        ([1, 6, 8], 15, [(2, [1, 2, 4, 8], 15)]),
        ([1, 8], 9, [(2, [1, 2, 8], 11), (4, [1, 4, 8], 13), (6, [1, 6, 8], 15)])
      ])
      (RowTree.leaf [
        ([1, 10], 11, [(2, [1, 2, 8], 11), (4, [1, 10, 4], 15), (6, [1, 10, 12], 15)]),
        ([1, 10, 4], 15, [(2, [1, 2, 4, 8], 15)]),
        ([1, 10, 12], 15, [(2, [1, 2, 4, 8], 15)]),
        ([1, 12], 13, [(2, [1, 2, 12], 15), (4, [1, 4, 8], 13), (6, [1, 10, 12], 15)]),
        ([1, 14], 15, [(2, [1, 2, 12], 15), (4, [1, 10, 4], 15), (6, [1, 6, 8], 15)])
      ]))

def allSpaces4C1 : RowTree (List Nat × Nat × List (Nat × List Nat × Nat)) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.leaf [
        ([2], 2, [(1, [1, 2], 3), (4, [2, 4], 6), (5, [5, 2], 7), (8, [2, 8], 10), (9, [9, 2], 11), (12, [2, 12], 14), (13, [13, 2], 15)]),
        ([2, 4], 6, [(1, [1, 2, 4], 7), (8, [2, 4, 8], 14), (9, [9, 2, 4], 15)]),
        ([2, 4, 8], 14, [(1, [1, 2, 4, 8], 15)]),
        ([2, 8], 10, [(1, [1, 2, 8], 11), (4, [2, 4, 8], 14), (5, [5, 2, 8], 15)])
      ])
      (RowTree.leaf [
        ([2, 12], 14, [(1, [1, 2, 12], 15), (4, [2, 4, 8], 14), (5, [9, 2, 12], 15)]),
        ([3], 3, [(1, [1, 2], 3), (4, [3, 4], 7), (5, [5, 6], 7), (8, [3, 8], 11), (9, [9, 10], 11), (12, [3, 12], 15), (13, [13, 14], 15)]),
        ([3, 4], 7, [(1, [1, 2, 4], 7), (8, [3, 4, 8], 15), (9, [9, 10, 4], 15)]),
        ([3, 4, 8], 15, [(1, [1, 2, 4, 8], 15)])
      ]))
    (RowTree.branch
      (RowTree.leaf [
        ([3, 8], 11, [(1, [1, 2, 8], 11), (4, [3, 4, 8], 15), (5, [5, 6, 8], 15)]),
        ([3, 12], 15, [(1, [1, 2, 12], 15), (4, [3, 4, 8], 15), (5, [9, 10, 12], 15)]),
        ([4], 4, [(1, [1, 4], 5), (2, [2, 4], 6), (3, [3, 4], 7), (8, [4, 8], 12), (9, [9, 4], 13), (10, [10, 4], 14), (11, [11, 4], 15)]),
        ([4, 8], 12, [(1, [1, 4, 8], 13), (2, [2, 4, 8], 14), (3, [3, 4, 8], 15)])
      ])
      (RowTree.leaf [
        ([5], 5, [(1, [1, 4], 5), (2, [5, 2], 7), (3, [5, 6], 7), (8, [5, 8], 13), (9, [9, 12], 13), (10, [5, 10], 15), (11, [5, 14], 15)]),
        ([5, 2], 7, [(1, [1, 2, 4], 7), (8, [5, 2, 8], 15), (9, [9, 2, 12], 15)]),
        ([5, 2, 8], 15, [(1, [1, 2, 4, 8], 15)]),
        ([5, 6], 7, [(1, [1, 2, 4], 7), (8, [5, 6, 8], 15), (9, [9, 10, 12], 15)]),
        ([5, 6, 8], 15, [(1, [1, 2, 4, 8], 15)])
      ]))

def allSpaces4C2 : RowTree (List Nat × Nat × List (Nat × List Nat × Nat)) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.leaf [
        ([5, 8], 13, [(1, [1, 4, 8], 13), (2, [5, 2, 8], 15), (3, [5, 6, 8], 15)]),
        ([5, 10], 15, [(1, [1, 10, 4], 15), (2, [5, 2, 8], 15), (3, [9, 10, 12], 15)]),
        ([5, 14], 15, [(1, [1, 10, 4], 15), (2, [9, 2, 12], 15), (3, [5, 6, 8], 15)]),
        ([6], 6, [(1, [1, 6], 7), (2, [2, 4], 6), (3, [5, 6], 7), (8, [6, 8], 14), (9, [9, 6], 15), (10, [10, 12], 14), (11, [13, 6], 15)])
      ])
      (RowTree.leaf [
        ([6, 8], 14, [(1, [1, 6, 8], 15), (2, [2, 4, 8], 14), (3, [5, 6, 8], 15)]),
        ([7], 7, [(1, [1, 6], 7), (2, [5, 2], 7), (3, [3, 4], 7), (8, [7, 8], 15), (9, [9, 14], 15), (10, [13, 10], 15), (11, [11, 12], 15)]),
        ([7, 8], 15, [(1, [1, 6, 8], 15), (2, [5, 2, 8], 15), (3, [3, 4, 8], 15)]),
        ([8], 8, [(1, [1, 8], 9), (2, [2, 8], 10), (3, [3, 8], 11), (4, [4, 8], 12), (5, [5, 8], 13), (6, [6, 8], 14), (7, [7, 8], 15)])
      ]))
    (RowTree.branch
      (RowTree.leaf [
        ([9], 9, [(1, [1, 8], 9), (2, [9, 2], 11), (3, [9, 10], 11), (4, [9, 4], 13), (5, [9, 12], 13), (6, [9, 6], 15), (7, [9, 14], 15)]),
        ([9, 2], 11, [(1, [1, 2, 8], 11), (4, [9, 2, 4], 15), (5, [9, 2, 12], 15)]),
        ([9, 2, 4], 15, [(1, [1, 2, 4, 8], 15)]),
        ([9, 2, 12], 15, [(1, [1, 2, 4, 8], 15)])
      ])
      (RowTree.leaf [
        ([9, 4], 13, [(1, [1, 4, 8], 13), (2, [9, 2, 4], 15), (3, [9, 10, 4], 15)]),
        ([9, 6], 15, [(1, [1, 6, 8], 15), (2, [9, 2, 4], 15), (3, [9, 10, 12], 15)]),
        ([9, 10], 11, [(1, [1, 2, 8], 11), (4, [9, 10, 4], 15), (5, [9, 10, 12], 15)]),
        ([9, 10, 4], 15, [(1, [1, 2, 4, 8], 15)]),
        ([9, 10, 12], 15, [(1, [1, 2, 4, 8], 15)])
      ]))

def allSpaces4C3 : RowTree (List Nat × Nat × List (Nat × List Nat × Nat)) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.leaf [
        ([9, 12], 13, [(1, [1, 4, 8], 13), (2, [9, 2, 12], 15), (3, [9, 10, 12], 15)]),
        ([9, 14], 15, [(1, [1, 6, 8], 15), (2, [9, 2, 12], 15), (3, [9, 10, 4], 15)]),
        ([10], 10, [(1, [1, 10], 11), (2, [2, 8], 10), (3, [9, 10], 11), (4, [10, 4], 14), (5, [5, 10], 15), (6, [10, 12], 14), (7, [13, 10], 15)]),
        ([10, 4], 14, [(1, [1, 10, 4], 15), (2, [2, 4, 8], 14), (3, [9, 10, 4], 15)])
      ])
      (RowTree.leaf [
        ([10, 12], 14, [(1, [1, 10, 12], 15), (2, [2, 4, 8], 14), (3, [9, 10, 12], 15)]),
        ([11], 11, [(1, [1, 10], 11), (2, [9, 2], 11), (3, [3, 8], 11), (4, [11, 4], 15), (5, [5, 14], 15), (6, [13, 6], 15), (7, [11, 12], 15)]),
        ([11, 4], 15, [(1, [1, 10, 4], 15), (2, [9, 2, 4], 15), (3, [3, 4, 8], 15)]),
        ([11, 12], 15, [(1, [1, 10, 12], 15), (2, [9, 2, 12], 15), (3, [3, 4, 8], 15)])
      ]))
    (RowTree.branch
      (RowTree.leaf [
        ([12], 12, [(1, [1, 12], 13), (2, [2, 12], 14), (3, [3, 12], 15), (4, [4, 8], 12), (5, [9, 12], 13), (6, [10, 12], 14), (7, [11, 12], 15)]),
        ([13], 13, [(1, [1, 12], 13), (2, [13, 2], 15), (3, [13, 14], 15), (4, [9, 4], 13), (5, [5, 8], 13), (6, [13, 6], 15), (7, [13, 10], 15)]),
        ([13, 2], 15, [(1, [1, 2, 12], 15), (4, [9, 2, 4], 15), (5, [5, 2, 8], 15)]),
        ([13, 6], 15, [(1, [1, 10, 12], 15), (2, [9, 2, 4], 15), (3, [5, 6, 8], 15)])
      ])
      (RowTree.leaf [
        ([13, 10], 15, [(1, [1, 10, 12], 15), (2, [5, 2, 8], 15), (3, [9, 10, 4], 15)]),
        ([13, 14], 15, [(1, [1, 2, 12], 15), (4, [9, 10, 4], 15), (5, [5, 6, 8], 15)]),
        ([14], 14, [(1, [1, 14], 15), (2, [2, 12], 14), (3, [13, 14], 15), (4, [10, 4], 14), (5, [5, 14], 15), (6, [6, 8], 14), (7, [9, 14], 15)]),
        ([15], 15, [(1, [1, 14], 15), (2, [13, 2], 15), (3, [3, 12], 15), (4, [11, 4], 15), (5, [5, 10], 15), (6, [9, 6], 15), (7, [7, 8], 15)])
      ]))

def allSpaces4Data : RowTree (List Nat × Nat × List (Nat × List Nat × Nat)) :=
  .branch (.branch allSpaces4C0 allSpaces4C1) (.branch allSpaces4C2 allSpaces4C3)

def allSpaces4Tree : RowTree (List Nat) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          [],
          [1],
          [1, 2],
          [1, 2, 4],
          [1, 2, 4, 8],
          [1, 2, 8],
          [1, 2, 12],
          [1, 4]
        ])
        (RowTree.leaf [
          [1, 4, 8],
          [1, 6],
          [1, 6, 8],
          [1, 8],
          [1, 10],
          [1, 10, 4],
          [1, 10, 12],
          [1, 12]
        ]))
      (RowTree.branch
        (RowTree.leaf [
          [1, 14],
          [2],
          [2, 4],
          [2, 4, 8],
          [2, 8],
          [2, 12],
          [3],
          [3, 4]
        ])
        (RowTree.branch
          (RowTree.leaf [
            [3, 4, 8],
            [3, 8],
            [3, 12],
            [4]
          ])
          (RowTree.leaf [
            [4, 8],
            [5],
            [5, 2],
            [5, 2, 8],
            [5, 6]
          ]))))
    (RowTree.branch
      (RowTree.branch
        (RowTree.leaf [
          [5, 6, 8],
          [5, 8],
          [5, 10],
          [5, 14],
          [6],
          [6, 8],
          [7],
          [7, 8]
        ])
        (RowTree.branch
          (RowTree.leaf [
            [8],
            [9],
            [9, 2],
            [9, 2, 4]
          ])
          (RowTree.leaf [
            [9, 2, 12],
            [9, 4],
            [9, 6],
            [9, 10],
            [9, 10, 4]
          ])))
      (RowTree.branch
        (RowTree.leaf [
          [9, 10, 12],
          [9, 12],
          [9, 14],
          [10],
          [10, 4],
          [10, 12],
          [11],
          [11, 4]
        ])
        (RowTree.branch
          (RowTree.leaf [
            [11, 12],
            [12],
            [13],
            [13, 2]
          ])
          (RowTree.leaf [
            [13, 6],
            [13, 10],
            [13, 14],
            [14],
            [15]
          ]))))

def fourECache : BitTrie (Nat × Int) :=
  (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (0, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (41, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (28, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (19, 0)) .empty .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node (some (4, 0)) .empty .empty) .empty) .empty) .empty)) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (8, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (24, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty))) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (20, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (5, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node (some (31, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty)) .empty)) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (38, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (10, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node (some (33, 100192)) .empty .empty) .empty) .empty) .empty) .empty) .empty)) .empty)) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (11, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (34, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (25, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (40, 92256)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (27, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (18, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (3, 0)) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some (44, 59520)) .empty .empty) .empty) .empty) .empty) .empty)) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (54, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (13, 59520)) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some (49, 100192)) .empty .empty) .empty) .empty) .empty) .empty)) .empty) .empty))) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (7, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (46, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (23, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (57, 92256)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (59, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (21, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (6, 59520)) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some (45, 100192)) .empty .empty) .empty) .empty) .empty) .empty)) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (55, 100192)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (14, 100192)) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some (50, 111104)) .empty .empty) .empty) .empty) .empty) .empty)) .empty) .empty))) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (15, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (51, 100192)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (26, 119040)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (58, 136717)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (17, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (2, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (43, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (30, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (61, 92256)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty))) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (53, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (12, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (48, 100192)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (35, 119040)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (63, 136717)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty))) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (37, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (9, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (47, 119040)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (32, 100192)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (62, 136717)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty))) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (65, 92256)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (16, 92256)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (52, 136717)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (36, 136717)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (64, 136717)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty))) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (1, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (42, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (29, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (60, 92256)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (22, 59520)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (56, 92256)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (39, 92256)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (66, 111104)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)))))

def fourQCache : BitTrie Int :=
  (.node none (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node none (.node none (.node none .empty (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 44461) .empty .empty) .empty))))) (.node none .empty (.node none (.node none .empty (.node none (.node none (.node (some 41843) .empty .empty) .empty) .empty)) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node (some 44461) .empty .empty)) .empty) .empty) .empty) .empty) .empty))) (.node none (.node none (.node none .empty (.node none .empty (.node none (.node none .empty (.node none (.node none (.node (some 40672) .empty .empty) .empty) .empty)) .empty))) (.node none (.node none .empty (.node none (.node none (.node none .empty (.node none (.node (some 40672) .empty .empty) .empty)) .empty) (.node none .empty (.node none (.node none (.node (some 40672) .empty .empty) .empty) .empty)))) .empty)) .empty)) (.node none (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none .empty (.node (some 18848) .empty .empty)) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 56902) .empty .empty) (.node (some 0) .empty .empty)) .empty) .empty) .empty) .empty) .empty)) .empty) (.node none (.node none (.node none .empty (.node none (.node none .empty (.node none (.node none .empty (.node none (.node (some 40672) .empty .empty) .empty)) .empty)) (.node none (.node none .empty (.node none (.node none (.node (some 40672) .empty .empty) .empty) .empty)) .empty))) (.node none (.node none .empty (.node none (.node none .empty (.node none .empty (.node none (.node (some 40672) .empty .empty) .empty))) .empty)) .empty)) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node none .empty (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none .empty (.node none (.node (some 59520) .empty .empty) .empty)) .empty) .empty) (.node none .empty (.node none (.node none .empty (.node none (.node (some 59520) .empty .empty) .empty)) .empty)))) (.node none .empty (.node none (.node none (.node none .empty (.node none .empty (.node none (.node (some 18848) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty) .empty))))) .empty) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none .empty (.node (some 18848) .empty .empty)) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none .empty (.node none (.node none .empty (.node none (.node (some 56902) .empty .empty) .empty)) .empty)) .empty) (.node none .empty (.node none (.node none (.node none .empty (.node none (.node (some 0) .empty .empty) .empty)) .empty) .empty)))) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node none (.node none .empty (.node none (.node (some 32736) .empty .empty) .empty)) .empty)) (.node none .empty (.node none .empty (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty)))) (.node none (.node none .empty (.node none .empty (.node none (.node none (.node (some 59520) .empty .empty) .empty) (.node none (.node (some 41843) .empty .empty) .empty)))) .empty)) (.node none (.node none (.node none .empty (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 32736) .empty .empty) .empty)))) .empty) (.node none .empty (.node none (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) .empty)))) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 56902) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty))) (.node none .empty (.node none (.node none .empty (.node none (.node (some 59520) .empty .empty) .empty)) .empty))) (.node none (.node none (.node none .empty (.node none .empty (.node none (.node (some 7936) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node (some 18848) .empty .empty) .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none .empty (.node none (.node (some 18848) .empty .empty) .empty)) (.node none .empty (.node none (.node (some 18848) .empty .empty) .empty))) .empty) (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node (some 59520) .empty .empty) .empty) (.node none (.node (some 18848) .empty .empty) .empty)) .empty))) (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) .empty) (.node none .empty (.node none .empty (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty)))))) .empty) (.node none (.node none (.node none (.node none (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 44461) .empty .empty) .empty)))) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node (some 44461) .empty .empty)) .empty) .empty) .empty) (.node none .empty (.node none .empty (.node none (.node none (.node (some 41843) .empty .empty) .empty) .empty)))) .empty)) .empty)) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) (.node none (.node none .empty (.node none (.node (some 0) .empty .empty) .empty)) .empty)) (.node none (.node none .empty (.node none .empty (.node none (.node (some 59520) .empty .empty) .empty))) .empty)) .empty)) .empty) (.node none (.node none (.node none .empty (.node none (.node none .empty (.node none (.node none .empty (.node none (.node (some 41843) .empty .empty) .empty)) .empty)) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node (some 44461) .empty .empty)) .empty) .empty) .empty) .empty) (.node none .empty (.node none (.node none (.node none .empty (.node none (.node (some 44461) .empty .empty) .empty)) .empty) .empty)))) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 32736) .empty .empty) .empty)))) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none .empty (.node none .empty (.node none (.node (some 0) .empty .empty) .empty))) .empty)) .empty)) .empty) (.node none (.node none (.node none .empty (.node none (.node none (.node none .empty (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty)) .empty) (.node none .empty (.node none (.node none .empty (.node none (.node (some 0) .empty .empty) .empty)) (.node none .empty (.node none (.node (some 41843) .empty .empty) .empty)))))) (.node none (.node none (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 32736) .empty .empty) .empty)))) (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 32736) .empty .empty) .empty))))) (.node none (.node none .empty (.node none (.node none .empty (.node none (.node (some 0) .empty .empty) .empty)) .empty)) (.node none .empty (.node none (.node none .empty (.node none (.node (some 59520) .empty .empty) .empty)) .empty))))) .empty)) (.node none (.node none (.node none .empty (.node none (.node none (.node none .empty (.node none (.node none .empty (.node none (.node (some 0) .empty .empty) .empty)) .empty)) .empty) (.node none (.node none .empty (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 59520) .empty .empty) .empty)))) .empty))) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 56902) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node none .empty (.node none (.node none .empty (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty)) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 38054) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none .empty (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 32736) .empty .empty) .empty))))) .empty) (.node none (.node none (.node none .empty (.node none (.node none .empty (.node none (.node (some 59520) .empty .empty) .empty)) .empty)) (.node none .empty (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)))) .empty)) .empty)) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) .empty) (.node none (.node none (.node none .empty (.node none (.node (some 59520) .empty .empty) .empty)) .empty) .empty)) (.node none (.node none .empty (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty))) .empty))) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node none (.node (some 10912) .empty .empty) .empty)) (.node none .empty (.node none (.node (some 10912) .empty .empty) .empty))) .empty) .empty) (.node none (.node none .empty (.node none .empty (.node none (.node none (.node (some 89280) .empty .empty) .empty) .empty))) .empty)) (.node none .empty (.node none (.node none (.node none (.node none .empty (.node none (.node (some 89280) .empty .empty) .empty)) (.node none .empty (.node none (.node (some 10912) .empty .empty) .empty))) .empty) (.node none (.node none .empty (.node none .empty (.node none (.node (some 10912) .empty .empty) .empty))) (.node none (.node none .empty (.node none (.node (some 89280) .empty .empty) .empty)) .empty))))) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node none (.node none (.node (some 32736) .empty .empty) .empty) .empty)) (.node none (.node none .empty (.node none (.node (some 32736) .empty .empty) .empty)) .empty)) (.node none (.node none .empty (.node none .empty (.node none (.node (some 41843) .empty .empty) .empty))) .empty)) (.node none .empty (.node none (.node none (.node none .empty (.node none (.node (some 0) .empty .empty) .empty)) .empty) .empty))) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty)) .empty) (.node none (.node none .empty (.node none (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none .empty (.node none (.node (some 59520) .empty .empty) .empty)) .empty))))) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none .empty (.node (some 73408) .empty .empty)) .empty) .empty) .empty) (.node none (.node none .empty (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty)) .empty))) (.node none .empty (.node none (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 59520) .empty .empty) .empty)))) .empty))) .empty) (.node none (.node none (.node none (.node none (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 44461) .empty .empty) .empty)))) .empty) .empty) (.node none .empty (.node none (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 41843) .empty .empty) .empty)))) (.node none (.node none (.node none .empty (.node none (.node (some 44461) .empty .empty) .empty)) .empty) .empty)))) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node (some 41843) .empty .empty)) .empty) (.node none (.node none (.node (some 32736) .empty .empty) .empty) .empty)) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty) .empty) (.node none .empty (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty))) .empty)) (.node none (.node none .empty (.node none (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) (.node none .empty (.node none .empty (.node none (.node (some 32736) .empty .empty) .empty))))) (.node none .empty (.node none .empty (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty))))) .empty) (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node (some 32736) .empty .empty)) .empty) .empty) (.node none (.node none .empty (.node none (.node (some 59520) .empty .empty) .empty)) .empty)) (.node none (.node none (.node none .empty (.node none (.node (some 0) .empty .empty) .empty)) .empty) .empty)) .empty)) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node (some 32736) .empty .empty)) .empty) .empty) .empty) (.node none (.node none .empty (.node none .empty (.node none (.node (some 0) .empty .empty) .empty))) .empty)) (.node none (.node none .empty (.node none .empty (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty))) .empty))) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node none .empty (.node none (.node none (.node none (.node (some 40672) .empty .empty) .empty) .empty) .empty))) (.node none (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 36525) .empty .empty) .empty)))) (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 36525) .empty .empty) .empty)))))) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node (some 40672) .empty .empty) .empty) .empty) .empty)) .empty) (.node none .empty (.node none (.node none .empty (.node none .empty (.node none (.node (some 0) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some 40672) .empty .empty) .empty) .empty) (.node none .empty (.node none (.node (some 36525) .empty .empty) .empty))))))) .empty) (.node none (.node none (.node none (.node none .empty (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 32736) .empty .empty) .empty))))) (.node none (.node none .empty (.node none (.node none .empty (.node none (.node (some 0) .empty .empty) .empty)) .empty)) .empty)) (.node none .empty (.node none (.node none .empty (.node none .empty (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty))) .empty))) .empty)) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none .empty (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty)) .empty) (.node none .empty (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)))) (.node none .empty (.node none (.node none (.node none .empty (.node none (.node (some 32736) .empty .empty) .empty)) .empty) .empty)))) .empty) (.node none (.node none (.node none (.node none (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 44461) .empty .empty) .empty)))) (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 44461) .empty .empty) .empty))))) .empty) (.node none (.node none .empty (.node none (.node none (.node none .empty (.node none (.node (some 41843) .empty .empty) .empty)) .empty) .empty)) .empty)) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 56902) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node (some 36525) .empty .empty)) (.node none (.node (some 0) .empty .empty) .empty)) .empty) .empty) (.node none (.node none (.node none .empty (.node none (.node (some 36525) .empty .empty) .empty)) .empty) .empty)) (.node none (.node none (.node none (.node none .empty (.node none (.node (some 40672) .empty .empty) .empty)) .empty) .empty) (.node none (.node none (.node none .empty (.node none (.node (some 40672) .empty .empty) .empty)) .empty) (.node none .empty (.node none .empty (.node none (.node (some 36525) .empty .empty) .empty)))))) (.node none (.node none (.node none .empty (.node none .empty (.node none (.node none (.node (some 40672) .empty .empty) .empty) .empty))) .empty) .empty)) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node (some 36525) .empty .empty)) .empty) (.node none .empty (.node none (.node (some 0) .empty .empty) .empty))) .empty) (.node none (.node none .empty (.node none .empty (.node none (.node (some 36525) .empty .empty) .empty))) .empty)) (.node none .empty (.node none (.node none .empty (.node none .empty (.node none (.node (some 40672) .empty .empty) .empty))) (.node none (.node none .empty (.node none (.node (some 40672) .empty .empty) .empty)) .empty)))) (.node none .empty (.node none .empty (.node none (.node none .empty (.node none (.node none (.node (some 40672) .empty .empty) .empty) .empty)) (.node none .empty (.node none .empty (.node none (.node (some 36525) .empty .empty) .empty))))))) .empty))) (.node none (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none .empty (.node none (.node (some 0) .empty .empty) .empty)) .empty) .empty)) (.node none .empty (.node none (.node none (.node none .empty (.node none (.node (some 32736) .empty .empty) .empty)) .empty) .empty)))) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 32736) .empty .empty) .empty)))) .empty) (.node none .empty (.node none (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) .empty))) (.node none (.node none (.node none .empty (.node none (.node none .empty (.node none (.node (some 59520) .empty .empty) .empty)) .empty)) .empty) .empty)) .empty) (.node none (.node none (.node none (.node none (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 0) .empty .empty) .empty)))) .empty) (.node none (.node none (.node none (.node none (.node none .empty (.node (some 18848) .empty .empty)) .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none .empty (.node none .empty (.node none (.node none (.node (some 56902) .empty .empty) .empty) .empty))) .empty))) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node none .empty (.node none (.node (some 18848) .empty .empty) .empty))) .empty) (.node none (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none .empty (.node none .empty (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty))) .empty) (.node none (.node none .empty (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 59520) .empty .empty) .empty)) .empty)) .empty))) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node (some 32736) .empty .empty)) .empty) (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty)) .empty) .empty) (.node none (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 0) .empty .empty) .empty)))) .empty))) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node none (.node none (.node (some 32736) .empty .empty) .empty) .empty)) .empty) (.node none (.node none (.node none .empty (.node none (.node (some 41843) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty))) (.node none .empty (.node none (.node none .empty (.node none .empty (.node none (.node (some 0) .empty .empty) .empty))) .empty))) (.node none (.node none (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 32736) .empty .empty) .empty)))) .empty) (.node none (.node none (.node none (.node none .empty (.node none (.node (some 59520) .empty .empty) .empty)) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty) .empty) .empty)))) .empty) (.node none (.node none (.node none (.node none .empty (.node none (.node none (.node none .empty (.node none (.node (some 36525) .empty .empty) .empty)) (.node none .empty (.node none (.node (some 36525) .empty .empty) .empty))) .empty)) (.node none (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 36525) .empty .empty) .empty)))) (.node none .empty (.node none .empty (.node none (.node none (.node (some 40672) .empty .empty) .empty) .empty))))) (.node none (.node none .empty (.node none (.node none .empty (.node none (.node none (.node (some 40672) .empty .empty) .empty) .empty)) .empty)) (.node none (.node none (.node none .empty (.node none .empty (.node none (.node (some 0) .empty .empty) .empty))) (.node none (.node none .empty (.node none (.node (some 40672) .empty .empty) .empty)) .empty)) .empty))) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none .empty (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 0) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none .empty (.node (some 18848) .empty .empty)) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none .empty (.node none (.node none (.node (some 56902) .empty .empty) .empty) .empty)) .empty) .empty) .empty)) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node none (.node (some 18848) .empty .empty) .empty)) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) .empty) (.node none .empty (.node none .empty (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty))))) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty) .empty)) .empty) (.node none .empty (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty)) .empty)))) .empty) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none .empty (.node (some 73408) .empty .empty)) .empty) .empty) .empty) .empty)) (.node none (.node none .empty (.node none (.node none .empty (.node none .empty (.node none (.node (some 59520) .empty .empty) .empty))) (.node none .empty (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty)))) .empty)) .empty)) (.node none (.node none (.node none (.node none (.node none .empty (.node none (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) .empty) (.node none (.node none (.node none .empty (.node none (.node (some 59520) .empty .empty) .empty)) (.node none .empty (.node none (.node (some 59520) .empty .empty) .empty))) .empty))) (.node none (.node none .empty (.node none (.node none .empty (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty)) .empty)) (.node none .empty (.node none (.node none .empty (.node none .empty (.node none (.node (some 18848) .empty .empty) .empty))) .empty)))) .empty) (.node none (.node none (.node none .empty (.node none (.node none .empty (.node none (.node none .empty (.node none (.node (some 40672) .empty .empty) .empty)) .empty)) .empty)) (.node none (.node none .empty (.node none .empty (.node none .empty (.node none (.node none (.node (some 40672) .empty .empty) .empty) .empty)))) (.node none (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 40672) .empty .empty) .empty)))) .empty))) .empty))) (.node none (.node none (.node none (.node none (.node none .empty (.node none (.node none .empty (.node none (.node none .empty (.node none (.node (some 59520) .empty .empty) .empty)) .empty)) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty) (.node none (.node none .empty (.node none (.node (some 0) .empty .empty) .empty)) .empty)) .empty) .empty)) .empty) (.node none (.node none (.node none (.node none (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 32736) .empty .empty) .empty)))) .empty) (.node none (.node none .empty (.node none (.node none .empty (.node none (.node (some 0) .empty .empty) .empty)) .empty)) .empty)) (.node none (.node none (.node none (.node none .empty (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty)) .empty) .empty) .empty)) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty) .empty) (.node none .empty (.node none .empty (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty)))) (.node none (.node none .empty (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty))) .empty))) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 56902) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none .empty (.node none .empty (.node none (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) .empty))) (.node none .empty (.node none (.node none .empty (.node none .empty (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty))) (.node none (.node none (.node none .empty (.node none (.node (some 32736) .empty .empty) .empty)) .empty) .empty)))) .empty) (.node none (.node none .empty (.node none (.node none .empty (.node none (.node none (.node none .empty (.node none (.node (some 40672) .empty .empty) .empty)) (.node none .empty (.node none (.node (some 40672) .empty .empty) .empty))) .empty)) (.node none (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 40672) .empty .empty) .empty)))) .empty))) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 32736) .empty .empty) .empty))))) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 0) .empty .empty) .empty)))) .empty))) .empty) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none .empty (.node (some 73408) .empty .empty)) .empty) .empty) (.node none (.node none .empty (.node none (.node (some 59520) .empty .empty) .empty)) .empty)) .empty)) (.node none (.node none .empty (.node none (.node none (.node none .empty (.node none (.node (some 59520) .empty .empty) .empty)) .empty) .empty)) .empty)) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node none (.node none .empty (.node none (.node (some 32736) .empty .empty) .empty)) .empty)) (.node none (.node none .empty (.node none (.node none (.node (some 59520) .empty .empty) .empty) .empty)) .empty)) (.node none (.node none (.node none (.node none .empty (.node none (.node (some 0) .empty .empty) .empty)) .empty) .empty) (.node none .empty (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty))))) (.node none (.node none .empty (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 32736) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none .empty (.node none (.node (some 59520) .empty .empty) .empty)) .empty) .empty) (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 41843) .empty .empty) .empty))))))) .empty) (.node none (.node none (.node none (.node none .empty (.node none .empty (.node none .empty (.node none .empty (.node none (.node (some 44461) .empty .empty) .empty))))) .empty) (.node none (.node none .empty (.node none (.node none .empty (.node none .empty (.node none (.node (some 41843) .empty .empty) .empty))) .empty)) (.node none .empty (.node none (.node none (.node none .empty (.node none (.node (some 44461) .empty .empty) .empty)) .empty) .empty)))) .empty)))))))

def packSpace4 (s : List Nat) : Nat :=
  s.foldl (fun acc x => acc * 16 + x) 0

def fourFastId (s : List Nat) : Nat :=
  match BitTrie.get 16 (packSpace4 s) fourECache with
  | some (sid, _) => sid
  | none => 999

def fourFastE (s : List Nat) : Int :=
  match BitTrie.get 16 (packSpace4 s) fourECache with
  | some (_, v) => v
  | none => -999999999

def fourFastQ (s t : List Nat) : Int :=
  match BitTrie.get 14 (fourFastId s * 128 + fourFastId t) fourQCache with
  | some v => v
  | none => -999999999

def quadNonnegOn1To15Half (c2 c1 c0 : Int) : Bool :=
  let v1 := c2 + c1 + c0
  let v75 := 225 * c2 + 30 * c1 + 4 * c0
  if v1 < 0 || v75 < 0 then false
  else if c2 ≤ 0 then true
  else (2 * c2 + c1 ≥ 0) || (15 * c2 + c1 ≤ 0) || (c1 * c1 ≤ 4 * c2 * c0)

def fourExts (s : List Nat) : List (Nat × List Nat) :=
  (List.range 15).foldl (fun (acc : List (Nat × List Nat)) i =>
    let x := i + 1
    match rref 2 4 (s ++ [x]) with
    | some t =>
      if t != s && !(acc.any (fun p => p.2 == t)) then acc ++ [(x, t)] else acc
    | none => acc) []

def verifyFourBasicEntry (entry : List Nat × Nat × List (Nat × List Nat × Nat)) : Bool :=
  let (s, sm, exts) := entry
  rref 2 4 s == some s &&
  sm == spaceSupportMask 2 4 s &&
  fourFastE s ≥ 0 &&
  (List.range 15).all (fun i =>
    match rref 2 4 (s ++ [i + 1]) with
    | some t => (BitTrie.get 16 (packSpace4 t) fourECache).isSome
    | none => false) &&
  pairPerms4List.all (fun perm =>
    match rref 2 4 (s.map (vecPerm 2 perm)) with
    | some ps => fourFastE ps == fourFastE s
    | none => false) &&
  exts.map (fun (x, t, _) => (x, t)) == fourExts s &&
  exts.all (fun (_, t, tm) =>
    tm == spaceSupportMask 2 4 t &&
    fourFastQ s t ≥ 0 &&
    pairPerms4List.all (fun perm =>
      match rref 2 4 (s.map (vecPerm 2 perm)), rref 2 4 (t.map (vecPerm 2 perm)) with
      | some ps, some pt => fourFastQ ps pt == fourFastQ s t
      | _, _ => false))

def fourCountFlags : RowTree (List Nat × Nat × List (Nat × List Nat × Nat)) → Nat
  | .leaf xs => xs.foldl (fun acc (_, _, exts) => acc + exts.length) 0
  | .branch l r => fourCountFlags l + fourCountFlags r

def verifyFourBasicHead : Bool :=
  let ss := allSpaces4Tree.toList
  ss.length == 67 &&
  allSpaces4Data.toList.map Prod.fst == ss &&
  fourCountFlags allSpaces4Data == 240 &&
  ss.contains [] &&
  fourFastE [] == 0 &&
  fourFastE [1] == 0 &&
  fourFastQ [] [1] == 0 &&
  fourFastE [5] == fourLCD

def verifyFourSpace (entry : List Nat × Nat × List (Nat × List Nat × Nat)) : Bool :=
  let (s, sm, exts) := entry
  let okUnit := [1, 2, 4, 8].all (fun x =>
    if s.contains x then fourFastE s == fourFastE (s.filter (· != x)) else true)
  let okInd := allSpaces4Data.all (fun (t, tm, _) =>
    if (sm &&& tm) == 0 then
      match rref 2 4 (s ++ t) with
      | some st => fourFastE st == fourFastE s + fourFastE t
      | none => false
    else true)
  let okPairs := exts.all (fun (x, t, _) =>
    exts.all (fun (y, u, _) =>
      if t == u then true
      else
        match rref 2 4 (s ++ [x, y]), rref 2 4 (s ++ [Nat.xor x y]) with
        | some w, some rr =>
          let sh := fourFastE t + fourFastE u - fourFastE s - fourFastE w
          let dq := fourFastQ s t - fourFastQ u w
          let okShCond := sh ≥ 0 && sh + dq ≥ 0 && sh - dq ≥ 0
          let A0 := 2 * fourFastE u + 2 * fourFastE rr - 3 * fourFastE s -
                    3 * fourFastE w + 2 * fourFastE t - fourLCD
          let B0_2 := fourFastQ u w + fourFastQ rr w
          let okMove0 := 15 * A0 + B0_2 ≥ 0
          let A1 := 2 * fourFastE u + 2 * fourFastE rr - 4 * fourFastE s -
                    4 * fourFastE w + 4 * fourFastE t - fourLCD
          let B1_2 := fourFastQ s u + fourFastQ s rr
          let okMove1 := quadNonnegOn1To15Half (2 * (A0 + A1)) (2 * A0 + B0_2 + B1_2) B0_2
          okShCond && okMove0 && okMove1
        | _, _ => false))
  okUnit && okInd && okPairs

def verifyFourDistForSpace (entry : List Nat × Nat × List (Nat × List Nat × Nat)) : Bool :=
  let (s, _, exts) := entry
  let eS := fourFastE s
  exts.all (fun (x, t, stMask) =>
    let eT := fourFastE t
    let qST := fourFastQ s t
    allSpaces4Data.all (fun (rr, rMask, rExts) =>
      if (stMask &&& rMask) != 0 then true
      else
        let eR := fourFastE rr
        rExts.all (fun (y, u, ruMask) =>
          if (stMask &&& ruMask) != 0 then true
          else
            match rref 2 4 (s ++ rr ++ [Nat.xor x y]) with
            | some j =>
              15 * (2 * fourFastE j - eS - eT - eR - fourFastE u - 2 * fourLCD) +
              2 * (qST + fourFastQ rr u) ≥ 0
            | none => false)))

def verifyFourObstruction : Bool :=
  verifyFourBasicHead &&
  allSpaces4Data.all verifyFourBasicEntry &&
  allSpaces4Data.all verifyFourSpace &&
  allSpaces4Data.all verifyFourDistForSpace

theorem four_head_verified : verifyFourBasicHead = true := rfl
theorem four_basic_c0 : allSpaces4C0.all verifyFourBasicEntry = true := rfl
theorem four_basic_c1 : allSpaces4C1.all verifyFourBasicEntry = true := rfl
theorem four_basic_c2 : allSpaces4C2.all verifyFourBasicEntry = true := rfl
theorem four_basic_c3 : allSpaces4C3.all verifyFourBasicEntry = true := rfl
theorem four_space_c0 : allSpaces4C0.all verifyFourSpace = true := rfl
theorem four_space_c1 : allSpaces4C1.all verifyFourSpace = true := rfl
theorem four_space_c2 : allSpaces4C2.all verifyFourSpace = true := rfl
theorem four_space_c3 : allSpaces4C3.all verifyFourSpace = true := rfl
theorem four_dist_c0 : allSpaces4C0.all verifyFourDistForSpace = true := rfl
theorem four_dist_c1 : allSpaces4C1.all verifyFourDistForSpace = true := rfl
theorem four_dist_c2 : allSpaces4C2.all verifyFourDistForSpace = true := rfl
theorem four_dist_c3 : allSpaces4C3.all verifyFourDistForSpace = true := rfl

theorem four_obstruction_verified : verifyFourObstruction = true := by
  unfold verifyFourObstruction allSpaces4Data
  rw [RowTree.all_branch, RowTree.all_branch, RowTree.all_branch,
      RowTree.all_branch, RowTree.all_branch, RowTree.all_branch,
      RowTree.all_branch, RowTree.all_branch, RowTree.all_branch,
      four_head_verified, four_basic_c0, four_basic_c1, four_basic_c2, four_basic_c3,
      four_space_c0, four_space_c1, four_space_c2, four_space_c3,
      four_dist_c0, four_dist_c1, four_dist_c2, four_dist_c3]
  rfl

/-! ## Four-Copy Diagonal Obstruction `four_diagonal` (`b = 7`) -/

def fourDiagLCD : Int := 112
def allBinSpaces4C0 : RowTree (List Nat) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.leaf [
        [],
        [1],
        [2],
        [3]
      ])
      (RowTree.leaf [
        [4],
        [5],
        [6],
        [7]
      ]))
    (RowTree.branch
      (RowTree.leaf [
        [8],
        [9],
        [10],
        [11]
      ])
      (RowTree.leaf [
        [12],
        [13],
        [14],
        [15],
        [2, 1]
      ]))

def allBinSpaces4C1 : RowTree (List Nat) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.leaf [
        [4, 1],
        [6, 1],
        [8, 1],
        [10, 1]
      ])
      (RowTree.leaf [
        [12, 1],
        [14, 1],
        [4, 2],
        [5, 2]
      ]))
    (RowTree.branch
      (RowTree.leaf [
        [8, 2],
        [9, 2],
        [12, 2],
        [13, 2]
      ])
      (RowTree.leaf [
        [4, 3],
        [5, 3],
        [8, 3],
        [9, 3],
        [12, 3]
      ]))

def allBinSpaces4C2 : RowTree (List Nat) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.leaf [
        [13, 3],
        [8, 4],
        [9, 4],
        [10, 4]
      ])
      (RowTree.leaf [
        [11, 4],
        [8, 5],
        [9, 5],
        [10, 5]
      ]))
    (RowTree.branch
      (RowTree.leaf [
        [11, 5],
        [8, 6],
        [9, 6],
        [10, 6]
      ])
      (RowTree.leaf [
        [11, 6],
        [8, 7],
        [9, 7],
        [10, 7],
        [11, 7]
      ]))

def allBinSpaces4C3 : RowTree (List Nat) :=
  RowTree.branch
    (RowTree.branch
      (RowTree.leaf [
        [4, 2, 1],
        [8, 2, 1],
        [12, 2, 1],
        [8, 4, 1]
      ])
      (RowTree.leaf [
        [10, 4, 1],
        [8, 6, 1],
        [10, 6, 1],
        [8, 4, 2]
      ]))
    (RowTree.branch
      (RowTree.leaf [
        [9, 4, 2],
        [8, 5, 2],
        [9, 5, 2],
        [8, 4, 3]
      ])
      (RowTree.leaf [
        [9, 4, 3],
        [8, 5, 3],
        [9, 5, 3],
        [8, 4, 2, 1]
      ]))

def allBinSpaces4Tree : RowTree (List Nat) :=
  .branch (.branch allBinSpaces4C0 allBinSpaces4C1) (.branch allBinSpaces4C2 allBinSpaces4C3)

def fdiagHCache : BitTrie (Nat × Int) :=
  (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (0, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (8, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (4, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (35, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty) (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (37, 112)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty)) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (36, 112)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty) (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (38, 160)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (12, 112)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (2, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (25, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (23, 0)) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some (58, 0)) .empty .empty) .empty) .empty) .empty) .empty)) .empty) .empty) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node (some (59, 112)) .empty .empty) .empty) .empty) .empty) .empty)) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (27, 112)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty))) .empty) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (26, 112)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (24, 112)) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some (60, 112)) .empty .empty) .empty) .empty) .empty) .empty)) .empty) .empty) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node (some (61, 160)) .empty .empty) .empty) .empty) .empty) .empty)) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (28, 160)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty))) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (10, 112)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (6, 112)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (43, 112)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty) (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (45, 160)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty)) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (44, 224)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty) (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (46, 231)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (14, 160)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (1, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (19, 0)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (17, 0)) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some (54, 0)) .empty .empty) .empty) .empty) .empty) .empty)) .empty) (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node (some (55, 112)) .empty .empty) .empty) .empty) .empty) .empty)) .empty)) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (21, 112)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (16, 0)) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some (52, 0)) .empty .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node (some (51, 0)) .empty .empty) (.node (some (66, 0)) .empty .empty)) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some (53, 112)) .empty .empty) .empty) .empty) .empty) .empty))) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (20, 112)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (18, 112)) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some (56, 112)) .empty .empty) .empty) .empty) .empty) .empty)) .empty) (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node (some (57, 160)) .empty .empty) .empty) .empty) .empty) .empty)) .empty)) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (22, 160)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)))) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (9, 112)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (5, 112)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (39, 112)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty) (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (41, 224)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty)) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (40, 160)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty) (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (42, 231)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (13, 160)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (3, 112)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (31, 112)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (29, 112)) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some (62, 112)) .empty .empty) .empty) .empty) .empty) .empty)) .empty) .empty) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node (some (63, 160)) .empty .empty) .empty) .empty) .empty) .empty)) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (33, 224)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty))) .empty) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (32, 160)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (30, 160)) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some (64, 160)) .empty .empty) .empty) .empty) .empty) .empty)) .empty) .empty) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node (some (65, 208)) .empty .empty) .empty) .empty) .empty) .empty)) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (34, 231)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty))) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (11, 160)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (7, 160)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (47, 160)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty) (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (49, 231)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty)) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (48, 231)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty) (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (50, 231)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some (15, 208)) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)))))

def fdiagRCache : BitTrie Int :=
  (.node none (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) .empty) (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty) (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) .empty) (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty) (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) (.node none .empty (.node none (.node (some 0) .empty .empty) .empty))) .empty) (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty)) (.node none (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty))) (.node none (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty))) (.node none (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty))) (.node none .empty (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty)) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) (.node none .empty (.node none (.node (some 0) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) (.node none .empty (.node none (.node (some 0) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) .empty))) (.node none (.node none (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) .empty)) (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) (.node none .empty (.node none (.node (some 0) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) .empty))) (.node none (.node none (.node none (.node none .empty (.node none (.node (some 0) .empty .empty) .empty)) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) .empty)) (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) (.node none .empty (.node none (.node (some 0) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none .empty (.node none (.node none (.node (some 96) .empty .empty) .empty) .empty)) .empty) (.node none (.node none (.node none (.node none (.node (some 96) .empty .empty) .empty) .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty)) .empty) (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node none (.node (some 142) .empty .empty) .empty) .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty)) (.node none (.node none .empty (.node none (.node none (.node (some 96) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some 96) .empty .empty) .empty) .empty) .empty))) (.node none (.node none .empty (.node none (.node none (.node none (.node (some 96) .empty .empty) .empty) .empty) .empty)) (.node none (.node none .empty (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty)) (.node none (.node none .empty (.node none (.node none (.node (some 96) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some 142) .empty .empty) .empty) .empty) .empty))) (.node none (.node none (.node none .empty (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some 142) .empty .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node (some 96) .empty .empty) .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) (.node (some 0) .empty .empty)) (.node none (.node (some 0) .empty .empty) .empty)) (.node none .empty (.node none (.node (some 0) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) (.node none .empty (.node none (.node (some 0) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node (some 0) .empty .empty)) (.node none (.node (some 0) .empty .empty) .empty)) (.node none .empty (.node none (.node (some 0) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty))))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) (.node none .empty (.node none (.node none (.node (some 96) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) (.node none .empty (.node none (.node none (.node (some 96) .empty .empty) .empty) .empty))))) (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node (some 96) .empty .empty) .empty) .empty) .empty) (.node none .empty (.node none (.node none (.node (some 96) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some 96) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some 142) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty)) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) (.node none (.node (some 96) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node (some 96) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 96) .empty .empty) .empty) .empty))) (.node none .empty (.node none (.node none (.node none (.node (some 142) .empty .empty) .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none .empty (.node none (.node (some 96) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some 96) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty))) (.node none .empty (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node none (.node (some 96) .empty .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node (some 142) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 96) .empty .empty) .empty) .empty))) (.node none .empty (.node none (.node none (.node none (.node (some 96) .empty .empty) .empty) .empty) (.node none (.node none (.node (some 96) .empty .empty) .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) (.node none .empty (.node none (.node (some 0) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) (.node none (.node (some 96) .empty .empty) .empty)) .empty)) (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) (.node none (.node (some 96) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) (.node none (.node (some 96) .empty .empty) .empty)) .empty))) (.node none (.node none (.node none .empty (.node none .empty (.node none (.node (some 0) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some 96) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) .empty)) (.node none (.node none (.node none (.node none (.node (some 96) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some 142) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) .empty)))) (.node none (.node none (.node none (.node none .empty (.node none .empty (.node none (.node (some 0) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some 96) .empty .empty) .empty) (.node none (.node (some 96) .empty .empty) .empty)) .empty)) (.node none (.node none (.node none (.node none (.node (some 96) .empty .empty) .empty) (.node none (.node (some 96) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some 142) .empty .empty) .empty) (.node none (.node (some 96) .empty .empty) .empty)) .empty))) (.node none (.node none (.node none (.node none .empty (.node none (.node (some 224) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 96) .empty .empty) .empty)) .empty)) (.node none (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) (.node none (.node (some 96) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some 96) .empty .empty) .empty) (.node none (.node (some 0) .empty .empty) .empty)) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) .empty))) (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node none (.node (some 142) .empty .empty) .empty) .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty))) (.node none (.node none .empty (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node (some 142) .empty .empty) .empty) .empty) .empty)))) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node (some 142) .empty .empty) .empty) .empty) .empty))) (.node none (.node none .empty (.node none (.node none (.node none (.node (some 142) .empty .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node (some 0) .empty .empty) .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some 224) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)))))

def fdiagOrbWits : BitTrie (List Nat) :=
  (.node none (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [3]) .empty .empty) .empty) .empty) (.node none (.node none (.node (some [3]) .empty .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node (some [3]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [3]) .empty .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node (some [3]) .empty .empty) .empty) .empty) (.node none (.node none (.node (some [3]) .empty .empty) .empty) .empty)) .empty) (.node none (.node none (.node none (.node none (.node (some [3]) .empty .empty) .empty) .empty) .empty) (.node none .empty (.node none (.node none (.node (some [3]) .empty .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [3]) .empty .empty) .empty) .empty) (.node none (.node none (.node (some [3]) .empty .empty) .empty) .empty)) .empty) (.node none (.node none (.node none (.node none (.node (some [3]) .empty .empty) .empty) .empty) .empty) (.node none .empty (.node none (.node none (.node (some [3]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [3]) .empty .empty) .empty) .empty) (.node none .empty (.node none (.node (some [3]) .empty .empty) .empty))) .empty) (.node none (.node none (.node none (.node none (.node (some [3]) .empty .empty) .empty) .empty) (.node none (.node none (.node (some [3]) .empty .empty) .empty) .empty)) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [2]) .empty .empty) .empty) (.node none (.node (some [2]) .empty .empty) .empty)) (.node none (.node none (.node (some [2]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [2]) .empty .empty) .empty) .empty) .empty)) (.node none (.node none .empty (.node none (.node none (.node (some [2]) .empty .empty) .empty) (.node none (.node (some [2]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [2, 3]) .empty .empty) .empty) .empty) (.node none (.node none (.node (some [2, 0, 3]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [2]) .empty .empty) .empty) (.node none (.node (some [0, 2, 3, 1]) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some [2]) .empty .empty) .empty) .empty) (.node none (.node none (.node (some [2]) .empty .empty) .empty) .empty))) (.node none (.node none .empty (.node none (.node none (.node (some [2, 1, 3]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [2, 1, 3]) .empty .empty) .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [2]) .empty .empty) .empty) (.node none (.node (some [2, 3]) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some [2]) .empty .empty) .empty) .empty) (.node none (.node none (.node (some [2]) .empty .empty) .empty) .empty))) (.node none (.node none .empty (.node none (.node none (.node (some [2, 3]) .empty .empty) .empty) (.node none (.node (some [2, 3]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [2, 0, 3]) .empty .empty) .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node none (.node (some [2]) .empty .empty) .empty) .empty) (.node none (.node none (.node (some [2]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [2]) .empty .empty) .empty) .empty) (.node none (.node none (.node (some [2, 3]) .empty .empty) .empty) .empty))) (.node none .empty (.node none (.node none (.node none (.node (some [2, 0, 1, 3]) .empty .empty) .empty) .empty) (.node none (.node none (.node (some [2]) .empty .empty) .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [2, 3]) .empty .empty) .empty) .empty) (.node none (.node none (.node (some [2, 3]) .empty .empty) .empty) .empty)) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node (some [2, 3]) .empty .empty) .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [2, 3]) .empty .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node (some [2, 3]) .empty .empty) .empty) .empty) .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [1]) .empty .empty) .empty) .empty) (.node none .empty (.node none (.node (some [0, 1, 2, 3]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [1]) .empty .empty) .empty) (.node none (.node (some [1]) .empty .empty) .empty)) (.node none .empty (.node none (.node (some [1, 2]) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some [1]) .empty .empty) .empty) (.node none (.node (some [1]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 3]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [1]) .empty .empty) .empty) (.node none (.node (some [1, 2]) .empty .empty) .empty)) .empty))) (.node none (.node none (.node none .empty (.node none (.node none (.node (some [1, 2]) .empty .empty) .empty) (.node none (.node (some [2, 1, 0, 3]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [1, 3]) .empty .empty) .empty) (.node none (.node (some [0, 1, 3, 2]) .empty .empty) .empty)) .empty)) (.node none (.node none (.node none (.node none (.node (some [1, 2]) .empty .empty) .empty) (.node none (.node (some [1, 0, 3]) .empty .empty) .empty)) (.node none (.node none (.node (some [1, 2, 3]) .empty .empty) .empty) (.node none (.node (some [1]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [1, 2, 3]) .empty .empty) .empty) (.node none (.node (some [1, 0, 3, 2]) .empty .empty) .empty)) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [1]) .empty .empty) .empty) .empty) (.node none (.node none (.node (some [1]) .empty .empty) .empty) (.node none (.node (some [1, 0, 2, 3]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [1]) .empty .empty) .empty) (.node none (.node (some [1, 3]) .empty .empty) .empty)) (.node none .empty (.node none (.node (some [1, 2, 3]) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some [1]) .empty .empty) .empty) (.node none (.node (some [1, 3]) .empty .empty) .empty)) (.node none (.node none (.node (some [1]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [1]) .empty .empty) .empty) (.node none (.node (some [1, 2, 3]) .empty .empty) .empty)) .empty))) (.node none (.node none (.node none (.node none .empty (.node none (.node (some [1]) .empty .empty) .empty)) (.node none (.node none (.node (some [1]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [1, 0, 3]) .empty .empty) .empty) (.node none (.node (some [1, 2]) .empty .empty) .empty)) .empty)) (.node none (.node none (.node none (.node none (.node (some [1, 0, 2]) .empty .empty) .empty) (.node none (.node (some [1]) .empty .empty) .empty)) (.node none .empty (.node none (.node (some [1, 3]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [1, 0, 2, 3]) .empty .empty) .empty) (.node none (.node (some [1, 0, 2]) .empty .empty) .empty)) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [1, 3]) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some [1, 3]) .empty .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none .empty (.node none (.node none (.node (some [1, 2, 3]) .empty .empty) .empty) .empty)) .empty) (.node none (.node none (.node none (.node none (.node (some [1, 2, 3]) .empty .empty) .empty) .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [1, 3]) .empty .empty) .empty) .empty) (.node none (.node none (.node (some [1, 3]) .empty .empty) .empty) .empty)) .empty) (.node none (.node none (.node none (.node none (.node (some [1, 3]) .empty .empty) .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node none (.node (some [1, 0, 2, 3]) .empty .empty) .empty) .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [1, 2]) .empty .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node (some [1, 2]) .empty .empty) .empty) .empty) .empty)) (.node none (.node none .empty (.node none (.node none (.node (some [1, 3, 2]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [2, 3, 1]) .empty .empty) .empty) .empty) .empty))) (.node none (.node none .empty (.node none (.node none (.node none (.node (some [1, 3, 2]) .empty .empty) .empty) .empty) .empty)) (.node none (.node none .empty (.node none (.node none (.node (some [3, 1, 2]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [3, 1, 2]) .empty .empty) .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [1, 2]) .empty .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node (some [1, 2]) .empty .empty) .empty) .empty) .empty)) (.node none (.node none .empty (.node none (.node none (.node (some [2, 3, 1]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [2, 0, 3, 1]) .empty .empty) .empty) .empty) .empty))) (.node none (.node none (.node none .empty (.node none (.node none (.node (some [1, 2]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [1, 0, 3, 2]) .empty .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node (some [0, 3, 1, 2]) .empty .empty) .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [1, 2, 3]) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [1, 2, 3]) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [0]) .empty .empty) (.node (some [0, 1, 2]) .empty .empty)) (.node none (.node (some [0, 1, 3]) .empty .empty) .empty)) (.node none .empty (.node none (.node (some [0, 1, 2, 3]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [0]) .empty .empty) .empty) (.node none (.node (some [0, 2, 3]) .empty .empty) .empty)) (.node none (.node none (.node (some [0, 2]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [0]) .empty .empty) .empty) (.node none (.node (some [0, 3]) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some [0]) .empty .empty) .empty) (.node none (.node (some [0, 3]) .empty .empty) .empty)) (.node none (.node none (.node (some [0, 2, 3]) .empty .empty) .empty) (.node none (.node (some [0, 2]) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some [0]) .empty .empty) .empty) (.node none (.node (some [0, 2, 3, 1]) .empty .empty) .empty)) (.node none .empty (.node none (.node (some [2, 0, 1, 3]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [0]) .empty .empty) .empty) (.node none (.node (some [0, 1, 3, 2]) .empty .empty) .empty)) (.node none (.node none (.node (some [0, 3]) .empty .empty) .empty) (.node none (.node (some [0]) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some [0]) .empty .empty) .empty) (.node none (.node (some [0, 1, 3]) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some [0]) .empty .empty) .empty) (.node none (.node (some [1, 0, 3, 2]) .empty .empty) .empty)) (.node none (.node none (.node (some [0, 1, 2]) .empty .empty) .empty) (.node none (.node (some [0, 1]) .empty .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none .empty (.node (some [0, 1, 2, 3]) .empty .empty)) (.node none (.node (some [0, 1]) .empty .empty) .empty)) (.node none .empty (.node none (.node (some [1, 0, 2, 3]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [0, 3]) .empty .empty) .empty) (.node none (.node (some [0, 2]) .empty .empty) .empty)) (.node none (.node none (.node (some [0]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [0, 2]) .empty .empty) .empty) (.node none (.node (some [0]) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some [0, 2, 3]) .empty .empty) .empty) (.node none (.node (some [0]) .empty .empty) .empty)) (.node none (.node none (.node (some [0, 1]) .empty .empty) .empty) (.node none (.node (some [0, 2, 3]) .empty .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node (some [0, 1]) .empty .empty) .empty) (.node none (.node (some [0]) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some [0, 1, 3]) .empty .empty) .empty) (.node none (.node (some [0]) .empty .empty) .empty)) (.node none (.node none (.node (some [0]) .empty .empty) .empty) (.node none (.node (some [0, 3]) .empty .empty) .empty)))) (.node none (.node none (.node none (.node none (.node (some [0, 1, 2]) .empty .empty) .empty) (.node none (.node (some [0, 2]) .empty .empty) .empty)) (.node none (.node none (.node (some [0]) .empty .empty) .empty) .empty)) (.node none (.node none (.node none (.node (some [0, 1, 2, 3]) .empty .empty) .empty) (.node none (.node (some [0, 1, 2]) .empty .empty) .empty)) (.node none (.node none (.node (some [0, 1]) .empty .empty) .empty) (.node none (.node (some [0, 1, 3]) .empty .empty) .empty))))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [0, 3]) .empty .empty) .empty) .empty) .empty) (.node none .empty (.node none (.node none (.node (some [0, 2, 3]) .empty .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node (some [0, 3]) .empty .empty) .empty) .empty) .empty) .empty)) (.node none (.node none (.node none (.node none (.node none (.node (some [0, 3]) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some [0, 3]) .empty .empty) .empty) .empty) .empty) (.node none .empty (.node none (.node none (.node (some [0, 1, 2, 3]) .empty .empty) .empty) .empty))))) (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node (some [0, 2, 3]) .empty .empty) .empty) .empty) .empty) (.node none .empty (.node none (.node none (.node (some [0, 1, 3]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [0, 1, 3]) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some [0, 1, 2, 3]) .empty .empty) .empty) .empty) (.node none (.node none (.node (some [0, 3]) .empty .empty) .empty) .empty)) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [0, 2]) .empty .empty) .empty) (.node none (.node (some [0, 1, 3, 2]) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some [0, 2]) .empty .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node (some [2, 3, 0]) .empty .empty) .empty) .empty) (.node none (.node none (.node (some [3, 0, 2]) .empty .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none (.node (some [0, 2]) .empty .empty) .empty) (.node none (.node (some [0, 3, 2, 1]) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some [0, 2]) .empty .empty) .empty) .empty) (.node none (.node none (.node (some [0, 3, 2]) .empty .empty) .empty) .empty))) (.node none .empty (.node none (.node none (.node none (.node (some [2, 1, 3, 0]) .empty .empty) .empty) .empty) .empty)))) (.node none (.node none (.node none (.node none (.node none .empty (.node none (.node (some [0, 2, 3, 1]) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some [0, 3, 2]) .empty .empty) .empty) .empty) (.node none (.node none (.node (some [0, 2]) .empty .empty) .empty) .empty))) (.node none .empty (.node none (.node none (.node none (.node (some [3, 0, 2]) .empty .empty) .empty) .empty) .empty))) (.node none (.node none (.node none (.node none (.node none (.node (some [0, 1, 2]) .empty .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node (some [0, 1, 3, 2]) .empty .empty) .empty) .empty) (.node none (.node none (.node (some [2, 3, 0]) .empty .empty) .empty) .empty))) (.node none .empty (.node none (.node none (.node none (.node (some [0, 2, 1, 3]) .empty .empty) .empty) .empty) (.node none (.node none (.node (some [0, 1, 2]) .empty .empty) .empty) .empty)))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [0, 2, 3]) .empty .empty) .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node none (.node (some [0, 2, 3]) .empty .empty) .empty) .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node none (.node none (.node (some [0, 1, 2, 3]) .empty .empty) .empty) .empty) .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [0, 1]) .empty .empty) .empty) .empty) (.node none .empty (.node none (.node (some [0, 2, 1, 3]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [0, 1]) .empty .empty) .empty) (.node none (.node (some [0, 2, 3, 1]) .empty .empty) .empty)) .empty)) (.node none (.node none (.node none (.node none (.node (some [0, 1]) .empty .empty) .empty) (.node none (.node (some [0, 3, 1]) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some [0, 1]) .empty .empty) .empty) (.node none (.node (some [0, 1, 2, 3]) .empty .empty) .empty)) .empty))) (.node none (.node none (.node none .empty (.node none .empty (.node none (.node (some [2, 0, 1, 3]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [1, 3, 0]) .empty .empty) .empty) (.node none (.node (some [0, 3, 1, 2]) .empty .empty) .empty)) .empty)) (.node none (.node none (.node none (.node none (.node (some [1, 2, 0]) .empty .empty) .empty) (.node none (.node (some [3, 0, 1]) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some [1, 2, 3, 0]) .empty .empty) .empty) (.node none (.node (some [1, 3, 0, 2]) .empty .empty) .empty)) .empty)))) (.node none (.node none (.node none (.node none .empty (.node none .empty (.node none (.node (some [1, 2, 0, 3]) .empty .empty) .empty))) (.node none (.node none (.node none (.node (some [0, 3, 1]) .empty .empty) .empty) (.node none (.node (some [0, 1, 3, 2]) .empty .empty) .empty)) .empty)) (.node none (.node none (.node none (.node none (.node (some [0, 2, 1]) .empty .empty) .empty) (.node none (.node (some [1, 3, 0]) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some [0, 2, 3, 1]) .empty .empty) .empty) (.node none (.node (some [1, 2, 3, 0]) .empty .empty) .empty)) .empty))) (.node none (.node none (.node none (.node none .empty (.node none (.node (some [0, 1]) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some [3, 0, 1]) .empty .empty) .empty) (.node none (.node (some [1, 2, 0]) .empty .empty) .empty)) .empty)) (.node none (.node none (.node none (.node none (.node (some [2, 0, 1]) .empty .empty) .empty) (.node none (.node (some [0, 2, 1]) .empty .empty) .empty)) .empty) (.node none (.node none (.node none (.node (some [0, 1, 2, 3]) .empty .empty) .empty) (.node none (.node (some [2, 0, 1]) .empty .empty) .empty)) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [0, 1, 3]) .empty .empty) .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node none (.node (some [0, 1, 3]) .empty .empty) .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node none (.node (some [1, 2, 0, 3]) .empty .empty) .empty) .empty) .empty) .empty))) (.node none (.node none .empty (.node none (.node none (.node none (.node none (.node (some [0, 2, 1, 3]) .empty .empty) .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node none (.node (some [2, 0, 1, 3]) .empty .empty) .empty) .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [0, 1, 2]) .empty .empty) .empty) .empty) .empty) (.node none (.node none (.node none (.node (some [0, 1, 2]) .empty .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node (some [2, 3, 0, 1]) .empty .empty) .empty) .empty) .empty))) (.node none (.node none .empty (.node none (.node none (.node none (.node (some [1, 3, 0, 2]) .empty .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node (some [3, 1, 2, 0]) .empty .empty) .empty) .empty) .empty)))) (.node none (.node none (.node none .empty (.node none (.node none (.node none (.node (some [0, 3, 1, 2]) .empty .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node (some [3, 0, 2, 1]) .empty .empty) .empty) .empty) .empty))) (.node none (.node none .empty (.node none (.node none (.node none (.node (some [3, 0, 1, 2]) .empty .empty) .empty) .empty) .empty)) (.node none .empty (.node none (.node none (.node none (.node (some [3, 0, 1, 2]) .empty .empty) .empty) .empty) .empty))))) (.node none (.node none (.node none (.node none (.node none (.node none (.node none (.node (some [0, 1, 2, 3]) .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)))))

def fourDiagOrbs : List (List Nat × Nat) := [
  ([], 1),
  ([], 3),
  ([], 7),
  ([], 15),
  ([3], 1),
  ([3], 5),
  ([3], 13),
  ([7], 1),
  ([7], 9),
  ([15], 1),
  ([15], 3),
  ([5, 3], 1),
  ([5, 3], 9),
  ([9, 6], 3),
  ([9, 7], 1),
  ([9, 7], 2),
  ([9, 5, 3], 1)
]

def fdiagFastId (w : List Nat) : Nat :=
  match BitTrie.get 16 (packSpace4 (binRref w)) fdiagHCache with
  | some (wid, _) => wid
  | none => 999

def fdiagFastH (w : List Nat) : Int :=
  match BitTrie.get 16 (packSpace4 (binRref w)) fdiagHCache with
  | some (_, val) => val
  | none => -999999

def fdiagFastR (w : List Nat) (v : Nat) : Int :=
  let w := binRref w
  let rem := binRem v w
  if rem == 0 then -999999
  else
    match BitTrie.get 11 (fdiagFastId w * 16 + rem) fdiagRCache with
    | some val => val
    | none => -999999

def fdiagOffset (w : List Nat) (v : Nat) : Int :=
  fdiagFastH (w ++ [v]) - fdiagFastH w

def fdiagCost (w : List Nat) (v : Nat) : Int :=
  fdiagFastR w v - fdiagOffset w v

def fdiagDist2 (f g : List Nat × Nat) : Int :=
  match binPosterior f.1 f.2, binPosterior g.1 g.2 with
  | some (w, v), some (z, u) =>
    let n := binBitLen (binSupport w ||| v)
    let q := w ++ z.map (· <<< n)
    2 * fdiagOffset q (Nat.xor v (u <<< n)) - fdiagOffset f.1 f.2 - fdiagOffset g.1 g.2
  | _, _ => -999999

def binElements (w : List Nat) : List Nat :=
  w.foldl (fun acc v => acc ++ acc.map (Nat.xor v)) [0]

def s4Gens : List (List Nat) := [[1, 0, 2, 3], [0, 2, 1, 3], [0, 1, 3, 2]]

def verifyFourDiagBasicHead : Bool :=
  let ss := allBinSpaces4Tree.toList
  ss.length == 67 &&
  ss.contains [] &&
  fdiagFastH [] == 0 &&
  fdiagFastR [] 1 == 0 &&
  fdiagFastH [3] == fourDiagLCD

def verifyFourDiagBasicSpace (w : List Nat) : Bool :=
  let wid := fdiagFastId w
  binRref w == w &&
  fdiagFastH w ≥ 0 &&
  s4Gens.all (fun ord => fdiagFastH (w.map (binRelabel ord)) == fdiagFastH w) &&
  (List.range 15).all (fun i =>
    let v := i + 1
    (BitTrie.get 16 (packSpace4 (binRref (w ++ [v]))) fdiagHCache).isSome &&
    (if binRem v w != v then true
     else
       match binPosterior w v, BitTrie.get 11 (wid * 16 + v) fdiagOrbWits with
       | some (pw, pv), some ord =>
         let sup := binSupport pw ||| pv
         let z := binRref (pw.map (binRelabel ord))
         let v' := binRem (binRelabel ord pv) z
         fdiagFastR w v == fdiagFastR pw pv &&
         s4Gens.all (fun g => fdiagFastR (w.map (binRelabel g)) (binRelabel g v) == fdiagFastR w v) &&
         listNodup ord &&
         ord.length == binPopcount sup &&
         ord.all (fun k => ((sup >>> k) &&& 1) != 0) &&
         fourDiagOrbs.contains (z, v')
       | _, _ => false))

def verifyFourDiagSub (w : List Nat) : Bool :=
  let hw := fdiagFastH w
  let ew := binElements w
  allBinSpaces4Tree.all (fun z =>
    let k := binRref (ew.filter (fun x => binRem x z == 0))
    hw + fdiagFastH z - fdiagFastH k - fdiagFastH (w ++ z) ≥ 0)

def verifyFourDiagFlags (w : List Nat) : Bool :=
  let goal : Int := 7 * fourDiagLCD
  let hw := fdiagFastH w
  let ew := binElements w
  (List.range 15).all (fun i =>
    let v := i + 1
    if binRem v w != v then true
    else
      let top := fdiagFastH (w ++ [v])
      let offWV := top - hw
      let costWV := fdiagFastR w v - offWV
      allBinSpaces4Tree.all (fun z =>
        if !binSubset z w then true
        else
          let hz := fdiagFastH z
          let okCyc :=
            if z.length + 1 == w.length then
              match w.find? (fun x => binRem x z != 0) with
              | some t =>
                let ends := fdiagFastH (z ++ [v]) + fdiagFastH (z ++ [Nat.xor v t])
                let x := ends - top - hz
                let s := ends + 2 * hw - 2 * top - 2 * hz
                7 * x + 7 * s + costWV - goal ≥ 0
              | none => false
            else true
          let okCond := ew.all (fun u =>
            if binRem u z != u then true
            else
              let vu := Nat.xor v u
              let offZ := fdiagFastH (z ++ [vu]) - hz
              let costZ := fdiagFastR z vu - offZ
              let dOff := offZ - offWV
              let dCost := costZ - costWV
              dOff + dCost ≥ 0 && dOff - dCost ≥ 0)
          okCyc && okCond))

def verifyFourDiagPairs : Bool :=
  let goal : Int := 7 * fourDiagLCD
  let fsize (f : List Nat × Nat) : Nat := binPopcount (binSupport f.1 ||| f.2)
  fourDiagOrbs.all (fun f =>
    fourDiagOrbs.all (fun g =>
      if fsize f + fsize g > 4 then true
      else
        let a := binBitLen (binSupport f.1 ||| f.2)
        let goW := g.1.map (· <<< a)
        let goV := g.2 <<< a
        let dOff := fdiagOffset (f.1 ++ goW) (Nat.xor f.2 goV) - fdiagOffset f.1 f.2
        let dCost := fdiagCost (f.1 ++ goW) (Nat.xor f.2 goV) - fdiagCost f.1 f.2
        let okConv := dOff + dCost ≥ 0 && dOff - dCost ≥ 0
        let okPair := 8 * fdiagDist2 f g + fdiagCost f.1 f.2 + fdiagCost g.1 g.2 - 2 * goal ≥ 0
        let okMix :=
          if fsize f ≤ 2 && fsize g ≤ 2 then
            [(0, 1), (1, 5), (1, 4), (1, 2), (3, 4), (4, 5), (1, 1)].all (fun (pn, pd) =>
              let qn := pd - pn
              2 * pd * pn * fdiagCost f.1 f.2 +
              2 * pd * qn * fdiagCost g.1 g.2 -
              2 * pd * pd * goal +
              7 * pn * pn * fdiagDist2 f f +
              7 * qn * qn * fdiagDist2 g g +
              14 * pn * qn * fdiagDist2 f g ≥ 0)
          else true
        okConv && okPair && okMix))

def verifyFourDiagonal : Bool :=
  verifyFourDiagBasicHead &&
  allBinSpaces4Tree.all verifyFourDiagBasicSpace &&
  allBinSpaces4Tree.all verifyFourDiagSub &&
  allBinSpaces4Tree.all verifyFourDiagFlags &&
  verifyFourDiagPairs

theorem four_diag_head_verified : verifyFourDiagBasicHead = true := rfl
theorem four_diag_basic_c0 : allBinSpaces4C0.all verifyFourDiagBasicSpace = true := rfl
theorem four_diag_basic_c1 : allBinSpaces4C1.all verifyFourDiagBasicSpace = true := rfl
theorem four_diag_basic_c2 : allBinSpaces4C2.all verifyFourDiagBasicSpace = true := rfl
theorem four_diag_basic_c3 : allBinSpaces4C3.all verifyFourDiagBasicSpace = true := rfl
theorem four_diag_sub_c0 : allBinSpaces4C0.all verifyFourDiagSub = true := rfl
theorem four_diag_sub_c1 : allBinSpaces4C1.all verifyFourDiagSub = true := rfl
theorem four_diag_sub_c2 : allBinSpaces4C2.all verifyFourDiagSub = true := rfl
theorem four_diag_sub_c3 : allBinSpaces4C3.all verifyFourDiagSub = true := rfl
theorem four_diag_flags_c0 : allBinSpaces4C0.all verifyFourDiagFlags = true := rfl
theorem four_diag_flags_c1 : allBinSpaces4C1.all verifyFourDiagFlags = true := rfl
theorem four_diag_flags_c2 : allBinSpaces4C2.all verifyFourDiagFlags = true := rfl
theorem four_diag_flags_c3 : allBinSpaces4C3.all verifyFourDiagFlags = true := rfl
theorem four_diag_pairs_verified : verifyFourDiagPairs = true := rfl

theorem four_diagonal_verified : verifyFourDiagonal = true := by
  unfold verifyFourDiagonal allBinSpaces4Tree
  rw [RowTree.all_branch, RowTree.all_branch, RowTree.all_branch,
      RowTree.all_branch, RowTree.all_branch, RowTree.all_branch,
      RowTree.all_branch, RowTree.all_branch, RowTree.all_branch,
      four_diag_head_verified,
      four_diag_basic_c0, four_diag_basic_c1, four_diag_basic_c2, four_diag_basic_c3,
      four_diag_sub_c0, four_diag_sub_c1, four_diag_sub_c2, four_diag_sub_c3,
      four_diag_flags_c0, four_diag_flags_c1, four_diag_flags_c2, four_diag_flags_c3,
      four_diag_pairs_verified]
  rfl

end PFRShear.CertData
