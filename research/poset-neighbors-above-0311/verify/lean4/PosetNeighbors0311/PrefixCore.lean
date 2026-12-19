module

@[expose] public section

namespace PosetNeighbors0311

/-!
# Computable Multivariate Binomial-Orthant Prefix Engine (Core)

Pure-kernel executable definitions (zero Mathlib imports, zero non-kernel bitwise ops,
zero nested inductives, unboxed `SVec`/`TransList`, lockstep single-pass `N = K - Id`,
and closed-form final-step expansion) for:
- Bitmask-encoded prefix posets `p : List Nat` and their ideals.
- Exact integer score specifications `ScoreSpec` and `formSpec` for all 5 row modes
  (`x`, `m`, `h`, `b`, `d`).
- Sparse ideal state vectors `SVec`, precomputed ideal transitions `TransList`,
  lockstep nilpotent operator `svecAdvanceNLockstep`, and binomial-basis polynomial trees
  `PolyTree α` / `PolyList α`.
- Explicit Pascal-split witness trees `PosTree` and deadline-order trees `OrderTree` / `OrderList`,
  with pure-kernel `rfl`-decidable verifier `checkRowCert`.
-/

/-- Row mode of a prefix certificate from Section 6 of the paper. -/
inductive RowMode where
  | x   -- pure impossibility
  | m   -- `h_4 > 3.900` (at `a = 4`)
  | h   -- `h_4 > 4.515` (at `a = 4`) or `h_6 > 6.300` (at `a = 6`)
  | b   -- `Pr(E) > 0.85` (at `a = 6`)
  | d   -- delayed-gap linear combination `> 8.980` (at `a = 6`)
  deriving DecidableEq, Repr

/-- Integer-scaled score specification on a prefix word `p` of length `a`. -/
structure ScoreSpec where
  p : List Nat
  base : Int
  ranks : List Int
  votes : List Int
  bonus : Int
  deriving Repr

/-- Exact positive integer scale factor used by `formSpec`. -/
def modeScale (mode : RowMode) : Nat :=
  match mode with
  | .d => 200000
  | _  => 1000

/-- Add `delta` to index `idx` of a list of integers. -/
def addAt (xs : List Int) (idx : Nat) (delta : Int) : List Int :=
  match xs, idx with
  | [], _ => []
  | x :: rest, 0 => (x + delta) :: rest
  | x :: rest, k + 1 => x :: addAt rest k delta

/-- Safe list access for `List Nat` with default `0`. -/
def getNat (xs : List Nat) (i : Nat) : Nat :=
  match xs, i with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: rest, k + 1 => getNat rest k

/-- Safe list access for `List Int` with default `0`. -/
def getInt (xs : List Int) (i : Nat) : Int :=
  match xs, i with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: rest, k + 1 => getInt rest k

/-- Compute the exact integer-scaled `ScoreSpec` from prefix word `p`, mode, and
    nonnegative weight list `z` (matching `form(p, mode, z)` in `verify_poset_neighbors_030.py`,
    scaled uniformly by `modeScale mode`). -/
def formSpec (p : List Nat) (mode : RowMode) (z : List Nat) : ScoreSpec :=
  let a := p.length
  let sc : Int := (modeScale mode : Int)
  let sc1000 : Int := sc / 1000
  let rankW : List Int := (List.range a).map fun i => (getNat z i : Int)
  let voteW : List Int := (List.range (a - 1)).map fun i => (getNat z (a + i) : Int)
  let gapW : List Int := (List.range (a - 1)).map fun i => (getNat z (2 * a - 1 + i) : Int)
  let baseRank : Int := (List.range a).foldl
    (fun acc i => acc - (getNat z i : Int) * (1000 * ((i : Int) + 1) + 975)) 0
  let baseGap : Int := (List.range (a - 1)).foldl
    (fun acc i => acc + 789 * (getNat z (2 * a - 1 + i) : Int)) 0
  let baseVote : Int := (List.range (a - 1)).foldl
    (fun acc i => acc - 311 * (getNat z (a + i) : Int)) 0
  let base0 : Int := (baseRank + baseGap + baseVote) * sc1000
  let ranks0 : List Int := (List.range a).map fun i =>
    let r := getInt rankW i
    let gPlus := if i + 1 < a then getInt gapW i else 0
    let gMinus := if 0 < i then getInt gapW (i - 1) else 0
    (r + gPlus - gMinus) * sc
  let votes0 : List Int := voteW.map fun v => v * sc
  match mode with
  | .x =>
    { p := p, base := base0, ranks := ranks0, votes := votes0, bonus := 0 }
  | .m =>
    let w : Int := (getNat z (3 * a - 2) : Int)
    let c : Int := if a == 4 then 3900 else 6300
    { p := p
      base := base0 - c * w * sc1000
      ranks := addAt ranks0 (a - 1) (w * sc)
      votes := votes0
      bonus := 0 }
  | .h =>
    let w : Int := (getNat z (3 * a - 2) : Int)
    let c : Int := if a == 6 then 6300 else 4515
    { p := p
      base := base0 - c * w * sc1000
      ranks := addAt ranks0 (a - 1) (w * sc)
      votes := votes0
      bonus := 0 }
  | .b =>
    let w : Int := (getNat z (3 * a - 2) : Int)
    { p := p
      base := base0 - 850 * w * sc1000
      ranks := ranks0
      votes := votes0
      bonus := w * sc }
  | .d =>
    -- Exact scaling by 200000:
    -- `a_c = 115/100`, `u = 246/1000`, `v = 4329/10000 = 86580/200000`,
    -- `a_c * (1 + u) = 14329/10000 = 286580/200000`,
    -- `const = a_c*(344/1000 + u*15/100) + v + 43/100 - 898/100 = -1535813/200000`.
    let w : Int := (getNat z (3 * a - 2) : Int)
    let r1 := addAt ranks0 (a - 1) (w * 286580)
    let r2 := addAt r1 0 (-(w * 86580))
    let r3 := addAt r2 1 (-(w * 86580))
    { p := p
      base := base0 - w * 1535813
      ranks := r3
      votes := votes0
      bonus := 0 }

/-!
## Pure-Kernel Bitmask & Sign Primitives
-/

/-- Pure-kernel `v == 0` check on `Int` without `Decidable` overhead. -/
def intIsZero : Int → Bool
  | .ofNat 0 => true
  | _ => false

/-- Pure-kernel `0 ≤ v` check on `Int` without `Decidable` overhead. -/
def intNonneg : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

/-- Pure-kernel `0 < v` check on `Int` without `Decidable` overhead. -/
def intPos : Int → Bool
  | .ofNat (_ + 1) => true
  | _ => false

/-- Pure-kernel `r < (mask : Int)` check without `Decidable` overhead. -/
def intLtNat (r : Int) (mask : Nat) : Bool :=
  match r with
  | .negSucc _ => true
  | .ofNat a => Nat.ble (Nat.succ a) mask

/-- Test whether bit `i` is set in `mask`. -/
def hasBit (mask i : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.div mask (Nat.pow 2 i)) 2) 1

/-- Test whether every bit `< w` set in `a` is also set in `b`. -/
def submask : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, a, b =>
    match Nat.beq a 0 with
    | true => true
    | false =>
      match Nat.beq (Nat.mod a 2) 0 with
      | true => submask k (Nat.div a 2) (Nat.div b 2)
      | false =>
        match Nat.beq (Nat.mod b 2) 1 with
        | true => submask k (Nat.div a 2) (Nat.div b 2)
        | false => false

/-- Count set bits of `mask` in positions `0, ..., a - 1`. -/
def popcount (a mask : Nat) : Nat :=
  (List.range a).foldl (fun acc i => match hasBit mask i with | true => acc + 1 | false => acc) 0

/-- Full bitmask `2 ^ a - 1` of `{0, ..., a - 1}`. -/
def fullMask (a : Nat) : Nat :=
  2 ^ a - 1

/-- Insert into a strictly increasing `List Nat`, deduplicating. -/
def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    match Nat.ble (Nat.succ x) y with
    | true => x :: y :: ys
    | false =>
      match Nat.beq x y with
      | true => y :: ys
      | false => y :: insertSortedNat x ys

/-- Merge two sorted `List Nat`s, deduplicating. -/
def mergeSortedNat (xs ys : List Nat) : List Nat :=
  ys.foldl (fun acc y => insertSortedNat y acc) xs

/-- Enumerate ideals of prefix word `p` in strictly increasing numeric order. -/
def idealsAux (w i : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | m :: ms, acc =>
    let added := (acc.filter fun j => submask w m j).map fun j => j + 2 ^ i
    idealsAux w (i + 1) ms (mergeSortedNat acc added)

def ideals (p : List Nat) : List Nat :=
  idealsAux p.length 0 p [0]

/-- Sum of `ranks[i]` over unplaced elements `i ∉ j` (`0 ≤ i < p.length`). -/
def remainingRank (spec : ScoreSpec) (j : Nat) : Int :=
  (List.range spec.p.length).foldl
    (fun acc i => match hasBit j i with | true => acc | false => Int.add acc (getInt spec.ranks i)) 0

/-- Bonus indicator for the four initial prefixes `{2, 12, 132, 142}` (0-based masks `{0, 1, 5, 9}`). -/
def isBonusMove (i j : Nat) : Bool :=
  Nat.beq i 1 && (Nat.beq j 0 || Nat.beq j 1 || Nat.beq j 5 || Nat.beq j 9)

/-- Weight added when placing named element `i` onto current ideal `j`. -/
def moveWeight (spec : ScoreSpec) (first : Bool) (j i : Nat) : Int :=
  let a := spec.p.length
  let rk : Int := Int.mul ((popcount a j + 1 : Nat) : Int) (getInt spec.ranks i)
  let vt : Int := if Nat.ble 1 i && !hasBit j (i - 1) then getInt spec.votes (i - 1) else 0
  let bn : Int := if first && isBonusMove i j then spec.bonus else 0
  Int.add (Int.add rk vt) bn

/-- Valid single-element moves out of ideal `j`, in increasing order of `i`. -/
def validMoves (p : List Nat) (j : Nat) : List Nat :=
  let w := p.length
  (List.range w).filter fun i => !hasBit j i && submask w (getNat p i) j

/-- Next masks reachable from `mask` by adding one valid named element. -/
def nextMasks (p : List Nat) (mask : Nat) : List Nat :=
  (validMoves p mask).map fun i => mask + 2 ^ i

/-!
## Unboxed Sparse State Vectors `SVec` and Lockstep Transition Operator `N = K - Id`
-/

/-- Unboxed sparse association list of `(idealMask, count, scoreSum)` in strictly increasing order. -/
inductive SVec where
  | nil
  | cons (j : Nat) (c : Int) (b : Int) (tl : SVec)
  deriving Repr

/-- Unboxed list of valid moves `(targetMask, moveWeight)` out of a single ideal. -/
inductive MoveList where
  | nil
  | cons (j' : Nat) (w : Int) (tl : MoveList)
  deriving Repr

/-- Unboxed sorted list of `(idealMask, remainingRank, moves)` across all ideals of `p`. -/
inductive TransList where
  | nil
  | cons (j : Nat) (rem : Int) (moves : MoveList) (tl : TransList)
  deriving Repr

def svecIsEmpty : SVec → Bool
  | .nil => true
  | .cons _ _ _ _ => false

/-- Add `(c, b)` to entry `k` in a sorted `SVec`, pruning zero entries. -/
def svecAddAt (k : Nat) (c b : Int) : SVec → SVec
  | .nil =>
    match intIsZero c with
    | true => match intIsZero b with | true => .nil | false => .cons k c b .nil
    | false => .cons k c b .nil
  | .cons j c0 b0 rest =>
    match Nat.ble (Nat.succ k) j with
    | true =>
      match intIsZero c with
      | true => match intIsZero b with | true => .cons j c0 b0 rest | false => .cons k c b (.cons j c0 b0 rest)
      | false => .cons k c b (.cons j c0 b0 rest)
    | false =>
      match Nat.beq k j with
      | true =>
        let c1 := Int.add c0 c
        let b1 := Int.add b0 b
        match intIsZero c1 with
        | true => match intIsZero b1 with | true => rest | false => .cons j c1 b1 rest
        | false => .cons j c1 b1 rest
      | false => .cons j c0 b0 (svecAddAt k c b rest)

/-- Filter an `SVec` to ideals `j` containing `req` (`submask w req j`). -/
def svecFilter (w req : Nat) : SVec → SVec
  | .nil => .nil
  | .cons j c b rest =>
    match submask w req j with
    | true => .cons j c b (svecFilter w req rest)
    | false => svecFilter w req rest

/-- Lookup the score component `b` at mask `target` in a sorted `SVec`. -/
def svecGetScore (target : Nat) : SVec → Int
  | .nil => 0
  | .cons j _ b rest =>
    match Nat.beq j target with
    | true => b
    | false =>
      match Nat.ble (Nat.succ target) j with
      | true => 0
      | false => svecGetScore target rest

/-- Lookup `(count, scoreSum)` at ideal mask `k` in a sorted `SVec`. -/
def svecLookup (k : Nat) : SVec → Int × Int
  | .nil => (0, 0)
  | .cons j c b rest =>
    match Nat.beq j k with
    | true => (c, b)
    | false =>
      match Nat.ble (Nat.succ k) j with
      | true => (0, 0)
      | false => svecLookup k rest

/-- Build a `MoveList` from `validMoves spec.p j`. -/
def buildMoves (spec : ScoreSpec) (first : Bool) (j : Nat) : List Nat → MoveList
  | [] => .nil
  | i :: is => .cons (j + 2 ^ i) (moveWeight spec first j i) (buildMoves spec first j is)

/-- Build the full sorted `TransList` for all ideals `its` (`first = false`). -/
def buildTrans (spec : ScoreSpec) : List Nat → TransList
  | [] => .nil
  | j :: js =>
    .cons j (remainingRank spec j) (buildMoves spec false j (validMoves spec.p j)) (buildTrans spec js)

/-- Filter a `TransList` to ideals containing `req` (`submask w req j`). -/
def filterTrans (w req : Nat) : TransList → TransList
  | .nil => .nil
  | .cons j rem ms rest =>
    match submask w req j with
    | true => .cons j rem ms (filterTrans w req rest)
    | false => filterTrans w req rest

/-- Propagate `(c, b)` along a `MoveList` into an accumulator `SVec`. -/
def applyMoves (c b : Int) : MoveList → SVec → SVec
  | .nil, acc => acc
  | .cons j' w ms, acc =>
    let b' := match intIsZero w with | true => b | false => Int.add b (Int.mul c w)
    applyMoves c b ms (svecAddAt j' c b' acc)

/-- Lockstep single-pass computation of `N v = K v - v` (`cur` holds contributions from `< j`). -/
def svecAdvanceNLockstep : TransList → SVec → SVec → SVec
  | .nil, _, _ => .nil
  | .cons j rem moves ts, orig, cur =>
    let (co, bo, orig') :=
      match orig with
      | .cons jo c b r =>
        match Nat.beq jo j with
        | true => (c, b, r)
        | false => (0, 0, orig)
      | .nil => (0, 0, .nil)
    let (cc, bc, cur') :=
      match cur with
      | .cons jc c b r =>
        match Nat.beq jc j with
        | true => (c, b, r)
        | false => (0, 0, cur)
      | .nil => (0, 0, .nil)
    let shiftB := match intIsZero co with
      | true => 0
      | false => match intIsZero rem with | true => 0 | false => Int.mul co rem
    let outC := cc
    let outB := Int.add shiftB bc
    let inC := Int.add co cc
    let inB := Int.add bo outB
    let cur'' := match intIsZero inC with
      | true => match intIsZero inB with | true => cur' | false => applyMoves inC inB moves cur'
      | false => applyMoves inC inB moves cur'
    let tail := svecAdvanceNLockstep ts orig' cur''
    match intIsZero outC with
    | true => match intIsZero outB with | true => tail | false => .cons j outC outB tail
    | false => .cons j outC outB tail

/-- Initial placement pass (`first = true`) starting from `[(0, 1, spec.base)]`. -/
def svecPlaceInit (spec : ScoreSpec) : List Nat → SVec → SVec
  | [], acc => acc
  | j :: js, acc =>
    let (c, b) := svecLookup j acc
    let acc' := match intIsZero c with
      | true => match intIsZero b with
        | true => acc
        | false => applyMoves c b (buildMoves spec true j (validMoves spec.p j)) acc
      | false => applyMoves c b (buildMoves spec true j (validMoves spec.p j)) acc
    svecPlaceInit spec js acc'

/-- Initial state vector `v_0` after slot `0` (before the first exterior element). -/
def svecInit (spec : ScoreSpec) (its : List Nat) : SVec :=
  svecPlaceInit spec its (.cons 0 1 spec.base .nil)

/-- Iterate `N` up to `fuel` times in a single pass, returning `some [v, N v, ...]` iff
    `N^fuel v = 0`, and `none` otherwise. -/
def iterAdvanceNChecked (ts : TransList) : Nat → SVec → Option (List SVec)
  | 0, v => match svecIsEmpty v with | true => some [] | false => none
  | fuel + 1, v =>
    match svecIsEmpty v with
    | true => some []
    | false =>
      match iterAdvanceNChecked ts fuel (svecAdvanceNLockstep ts v .nil) with
      | none => none
      | some rest => some (v :: rest)

/-!
## Non-Nested Mutual Polynomial Trees `PolyTree α` / `PolyList α` and Witness Verifiers
-/

mutual
  inductive PolyTree (α : Type) where
    | leaf (v : α)
    | node (cs : PolyList α)
    deriving Repr

  inductive PolyList (α : Type) where
    | nil
    | cons (hd : PolyTree α) (tl : PolyList α)
    deriving Repr
end

/-- Convert a plain `List α` to a `PolyList α` of leaves. -/
def PolyList.ofLeafList {α : Type} : List α → PolyList α
  | [] => .nil
  | x :: xs => .cons (.leaf x) (PolyList.ofLeafList xs)

/-- Integer polynomial tree in the multivariate binomial basis. -/
abbrev Poly := PolyTree Int

/-- Integer polynomial coefficient list. -/
abbrev PolyL := PolyList Int

/-- State-vector polynomial tree tracked during deadline-order traversal. -/
abbrev StatePoly := PolyTree SVec

/-- State-vector polynomial coefficient list. -/
abbrev StatePolyL := PolyList SVec

-- Map a function over all leaves of a `PolyTree` / `PolyList`.
mutual
  def PolyTree.map {α β : Type} (f : α → β) : PolyTree α → PolyTree β
    | .leaf v => .leaf (f v)
    | .node cs => .node (PolyList.map f cs)

  def PolyList.map {α β : Type} (f : α → β) : PolyList α → PolyList β
    | .nil => .nil
    | .cons c cs => .cons (PolyTree.map f c) (PolyList.map f cs)
end

/-- Closed-form degree-≤2 polynomial at the penultimate mask `mask` with sole move `mask → fMask`. -/
def lastStepSVec (mask fMask : Nat) (rem w : Int) (v : SVec) : Poly :=
  let (c, b, rest) :=
    match v with
    | .cons j c0 b0 r =>
      match Nat.beq j mask with
      | true => (c0, b0, r)
      | false => (0, 0, v)
    | .nil => (0, 0, .nil)
  let p0 := svecGetScore fMask rest
  let p1 := Int.add b (Int.mul c (Int.add rem w))
  let p2 := Int.mul c rem
  match intIsZero p2 with
  | false => .node (.cons (.leaf p0) (.cons (.leaf p1) (.cons (.leaf p2) .nil)))
  | true =>
    match intIsZero p1 with
    | false => .node (.cons (.leaf p0) (.cons (.leaf p1) .nil))
    | true =>
      match intIsZero p0 with
      | false => .node (.cons (.leaf p0) .nil)
      | true => .node .nil

-- Closed-form final-step expansion from `StatePoly` directly to `Poly`.
mutual
  def expandLastStep (mask fMask : Nat) (rem w : Int) : StatePoly → Poly
    | .leaf v => lastStepSVec mask fMask rem w v
    | .node cs => .node (expandLastStepList mask fMask rem w cs)

  def expandLastStepList (mask fMask : Nat) (rem w : Int) : StatePolyL → PolyL
    | .nil => .nil
    | .cons c cs => .cons (expandLastStep mask fMask rem w c) (expandLastStepList mask fMask rem w cs)
end

-- Single-pass nilpotency check + binomial expansion of one exterior gap variable `z` at leaves.
mutual
  def expandCheckStatePoly (ts : TransList) (fuel : Nat) : StatePoly → Option StatePoly
    | .leaf v =>
      match iterAdvanceNChecked ts fuel v with
      | none => none
      | some vs => some (.node (PolyList.ofLeafList vs))
    | .node cs =>
      match expandCheckStatePolyList ts fuel cs with
      | none => none
      | some cs' => some (.node cs')

  def expandCheckStatePolyList (ts : TransList) (fuel : Nat) : StatePolyL → Option StatePolyL
    | .nil => some .nil
    | .cons c cs =>
      match expandCheckStatePoly ts fuel c with
      | none => none
      | some c' =>
        match expandCheckStatePolyList ts fuel cs with
        | none => none
        | some cs' => some (.cons c' cs')
end

-- Pointwise addition of two `Poly` trees / `PolyL` lists.
mutual
  def addPoly : Poly → Poly → Poly
    | .leaf a, .leaf b => .leaf (Int.add a b)
    | .node xs, .node ys => .node (addPolyList xs ys)
    | p, _ => p

  def addPolyList : PolyL → PolyL → PolyL
    | .nil, ys => ys
    | xs, .nil => xs
    | .cons x xs, .cons y ys => .cons (addPoly x y) (addPolyList xs ys)
end

/-- Pascal adjacent-sum transform `[p_0 + p_1, p_1 + p_2, ..., p_r]` for `z_0 = 1 + z_0'`. -/
def pascalShiftList : PolyL → PolyL
  | .nil => .nil
  | .cons x .nil => .cons x .nil
  | .cons x (.cons y rest) => .cons (addPoly x y) (pascalShiftList (.cons y rest))

-- Low branch (`z_dim = 0`): keep only degree `0` slice at dimension `dim`.
mutual
  def pascalLow : Nat → Poly → Poly
    | _, .leaf v => .leaf v
    | 0, .node .nil => .node .nil
    | 0, .node (.cons c _) => .node (.cons c .nil)
    | d + 1, .node cs => .node (pascalLowList d cs)

  def pascalLowList : Nat → PolyL → PolyL
    | _, .nil => .nil
    | d, .cons c cs => .cons (pascalLow d c) (pascalLowList d cs)
end

-- High branch (`z_dim = 1 + z_dim'`): Pascal-shift dimension `dim`.
mutual
  def pascalHigh : Nat → Poly → Poly
    | _, .leaf v => .leaf v
    | 0, .node cs => .node (pascalShiftList cs)
    | d + 1, .node cs => .node (pascalHighList d cs)

  def pascalHighList : Nat → PolyL → PolyL
    | _, .nil => .nil
    | d, .cons c cs => .cons (pascalHigh d c) (pascalHighList d cs)
end

/-- Constant term (degree `(0, ..., 0)`) of a `Poly`. -/
def polyConst : Poly → Int
  | .leaf v => v
  | .node .nil => 0
  | .node (.cons c _) => polyConst c

-- Check that every coefficient in `Poly` is `≥ 0`.
mutual
  def polyAllNonneg : Poly → Bool
    | .leaf v => intNonneg v
    | .node cs => polyAllNonnegList cs

  def polyAllNonnegList : PolyL → Bool
    | .nil => true
    | .cons c cs =>
      match polyAllNonneg c with
      | true => polyAllNonnegList cs
      | false => false
end

/-- Explicit Pascal-split witness tree certifying strict positivity on `Nat^depth`. -/
inductive PosTree where
  | leaf
  | split (dim : Nat) (low high : PosTree)
  deriving Repr

/-- Pure-kernel checker for a `PosTree` witness on a `Poly`. -/
def checkPosTree : PosTree → Poly → Bool
  | .leaf, poly =>
    match intPos (polyConst poly) with
    | true => polyAllNonneg poly
    | false => false
  | .split d low high, poly =>
    match checkPosTree low (pascalLow d poly) with
    | true => checkPosTree high (pascalHigh d poly)
    | false => false

-- Explicit deadline-order traversal tree matching `nextMasks p mask` at each internal node.
mutual
  inductive OrderTree where
    | done (pt : PosTree)
    | branch (children : OrderList)
    deriving Repr

  inductive OrderList where
    | nil
    | cons (hd : OrderTree) (tl : OrderList)
    deriving Repr
end

/-- Convert a `List OrderTree` to an `OrderList`. -/
def OrderList.ofList : List OrderTree → OrderList
  | [] => .nil
  | t :: ts => .cons t (OrderList.ofList ts)

/-- Convenience constructor for `OrderTree.branch` from a `List OrderTree`. -/
def OrderTree.ofBranch (children : List OrderTree) : OrderTree :=
  .branch (OrderList.ofList children)

/-- Length of an `OrderList`. -/
def OrderList.length : OrderList → Nat
  | .nil => 0
  | .cons _ tl => Nat.succ tl.length

-- Pure-kernel checker for an `OrderTree` on a `StatePoly`.
mutual
  def checkOrderTreeAux (p : List Nat) (w fMask : Nat) (ts : TransList) (r : Int) (fuel : Nat) :
      Nat → StatePoly → OrderTree → Bool
    | mask, st, .done pt =>
      match Nat.beq mask fMask with
      | true => checkPosTree pt (st.map (svecGetScore mask))
      | false => false
    | mask, st, .branch children =>
      match Nat.beq mask fMask with
      | true => false
      | false =>
        let nexts := nextMasks p mask
        match nexts, children with
        | [a], .cons (.done pt) .nil =>
          match Nat.beq a fMask with
          | false => false
          | true =>
            match intLtNat r mask with
            | false => checkPosTree pt (st.map (svecGetScore fMask))
            | true =>
              match ts with
              | .cons jm rem (.cons jf wMove .nil) (.cons jf2 0 .nil .nil) =>
                match Nat.beq jm mask with
                | true =>
                  match Nat.beq jf fMask with
                  | true =>
                    match Nat.beq jf2 fMask with
                    | true => checkPosTree pt (expandLastStep mask fMask rem wMove st)
                    | false => false
                  | false => false
                | false => false
              | _ =>
                match expandCheckStatePoly ts fuel st with
                | none => false
                | some st' => checkPosTree pt (st'.map (svecGetScore fMask))
        | _, _ =>
          match Nat.beq children.length nexts.length with
          | false => false
          | true =>
            match intLtNat r mask with
            | true =>
              match expandCheckStatePoly ts fuel st with
              | none => false
              | some st' => checkOrderTreeList p w fMask ts r fuel st' nexts children
            | false => checkOrderTreeList p w fMask ts r fuel st nexts children

  def checkOrderTreeList (p : List Nat) (w fMask : Nat) (ts : TransList) (r : Int) (fuel : Nat)
      (st' : StatePoly) : List Nat → OrderList → Bool
    | [], .nil => true
    | a :: as, .cons c cs =>
      match checkOrderTreeAux p w fMask (filterTrans w a ts) r fuel a (st'.map (svecFilter w a)) c with
      | true => checkOrderTreeList p w fMask ts r fuel st' as cs
      | false => false
    | _, _ => false
end

/-- Top-level pure-kernel certificate verifier for a single prefix row `(p, mode, r, z, tree)`. -/
def checkRowCert (p : List Nat) (mode : RowMode) (r : Int) (z : List Nat) (tree : OrderTree) : Bool :=
  let w := p.length
  let fMask := fullMask w
  let spec := formSpec p mode z
  let its := ideals p
  let ts := buildTrans spec its
  let fuel := w + 2
  let init := PolyTree.leaf (svecInit spec its)
  checkOrderTreeAux p w fMask ts r fuel 0 init tree

end PosetNeighbors0311
