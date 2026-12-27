module

public import PosetNeighbors0311.PrefixCore

@[expose] public section

namespace PosetNeighbors0311

/-!
# Pure-Kernel Small-Poset (`5 ≤ n ≤ 9`) Certificate Checker (Core)

Zero Mathlib imports, zero non-kernel bitwise operations, zero nested inductives.
Reuses `SVec`, `MoveList`, `TransList`, `ScoreSpec`, `ideals`, `buildTrans`, `svecInit`,
`svecFilter`, `applyMoves`, `hasBit`, `submask`, `fullMask` from `PrefixCore.lean`.

Verifies finite branch-and-bound Farkas certificates in expected-rank order `σ` for all
reduced width `≥ 3` posets of cardinality `5 ≤ n ≤ 9` under `N(P, σ) < 1 / 3` and
duality `h_0 + h_{n-1} ≤ n + 1`.
-/

/-- The eight atomic linear inequalities (all scaled by `12`, nonpositive in expectation,
    with `.inv i` strictly negative under `N(P, σ) < 1 / 3`). -/
inductive SmallAtom where
  | inv   (i : Nat)
  | gap   (i : Nat)
  | dual  (i : Nat)
  | sumR
  | minUb (i : Nat)
  | min2  (i : Nat)
  | twoM  (i j : Nat)
  | jump  (i : Nat)
  deriving DecidableEq, Repr

/-- Check whether `i` has a strict successor inside prefix `p`. -/
def hasSuccInPrefix (p : List Nat) (i : Nat) : Bool :=
  p.any fun mask => hasBit mask i

/-- Check whether `atom` is syntactically valid for prefix `p` and target size `n`. -/
def atomValid (p : List Nat) (n : Nat) : SmallAtom → Bool
  | .inv i => Nat.ble (i + 2) p.length
  | .gap i => Nat.ble (i + 2) p.length
  | .dual i => Nat.ble (i + 1) p.length && Nat.ble p.length n
  | .sumR => Nat.ble 1 p.length && Nat.ble p.length n
  | .minUb i => Nat.ble (i + 1) p.length && Nat.beq (getNat p i) 0
  | .min2 i => Nat.ble 1 i && Nat.ble (i + 1) p.length && Nat.beq (getNat p i) 0
  | .twoM i j =>
      Nat.ble (i + 1) j && Nat.ble (j + 1) p.length &&
      Nat.beq (getNat p i) 0 && hasBit (getNat p j) i
  | .jump i => Nat.ble (i + 2) p.length && Nat.beq (getNat p (i + 1)) 0

/-- Add `delta` to every entry of a `List Int`. -/
def addAllInt (delta : Int) : List Int → List Int
  | [] => []
  | x :: xs => Int.add x delta :: addAllInt delta xs

/-- Add one weighted atom `(atom, w)` to an existing `ScoreSpec`. -/
def addAtomSpec (n : Nat) (spec : ScoreSpec) (atom : SmallAtom) (w : Nat) : ScoreSpec :=
  let m := spec.p.length
  let wi : Int := (w : Int)
  match atom with
  | .inv i =>
    { spec with
      base := Int.add spec.base (Int.mul (-4) wi)
      votes := addAt spec.votes i (Int.mul 12 wi) }
  | .gap i =>
    let g12 : Int := match hasBit (getNat spec.p (i + 1)) i with | true => 12 | false => 8
    let r1 := addAt spec.ranks i (Int.mul 12 wi)
    let r2 := addAt r1 (i + 1) (Int.mul (-12) wi)
    { spec with
      base := Int.add spec.base (Int.mul g12 wi)
      ranks := r2 }
  | .dual i =>
    let ub12 : Int := Int.sub (Int.mul 12 ((n + 1 : Nat) : Int)) (Int.mul 8 ((n - 1 - i : Nat) : Int))
    let r1 := addAt spec.ranks 0 (Int.mul 12 wi)
    let r2 := addAt r1 i (Int.mul 12 wi)
    { spec with
      base := Int.sub spec.base (Int.mul ub12 wi)
      ranks := r2 }
  | .sumR =>
    let k := n - m
    let rhs12 : Int := Int.sub ((6 * n * (n + 1) : Nat) : Int) ((4 * k * (k + 1) : Nat) : Int)
    let r1 := addAllInt (Int.mul 12 wi) spec.ranks
    let r2 := addAt r1 (m - 1) (Int.mul ((12 * k : Nat) : Int) wi)
    { spec with
      base := Int.sub spec.base (Int.mul rhs12 wi)
      ranks := r2 }
  | .minUb i =>
    let ub : Nat := match hasSuccInPrefix spec.p i with | true => n | false => n + 1
    { spec with
      base := Int.sub spec.base (Int.mul ((12 * ub : Nat) : Int) wi)
      ranks := addAt spec.ranks i (Int.mul 24 wi) }
  | .min2 i =>
    { spec with
      base := Int.add spec.base (Int.mul 24 wi)
      ranks := addAt spec.ranks i (Int.mul (-12) wi) }
  | .twoM i j =>
    let r1 := addAt spec.ranks i (Int.mul 24 wi)
    let r2 := addAt r1 j (Int.mul (-12) wi)
    { spec with ranks := r2 }
  | .jump i =>
    let r1 := addAt spec.ranks i (Int.mul 15 wi)
    let r2 := addAt r1 (i + 1) (Int.mul (-12) wi)
    { spec with
      base := Int.add spec.base (Int.mul 4 wi)
      ranks := r2 }

/-- Zero `ScoreSpec` on prefix `p`. -/
def zeroScoreSpec (p : List Nat) : ScoreSpec :=
  { p := p
    base := 0
    ranks := List.replicate p.length 0
    votes := List.replicate (p.length - 1) 0
    bonus := 0 }

/-- Compile a list of weighted atoms into a `ScoreSpec` (with `bonus = 0`). -/
def compileSmallTerms (p : List Nat) (n : Nat) : List (SmallAtom × Nat) → ScoreSpec
  | [] => zeroScoreSpec p
  | (a, w) :: rest => addAtomSpec n (compileSmallTerms p n rest) a w

/-- Check that every term in `terms` is valid for `(p, n)`. -/
def allTermsValid (p : List Nat) (n : Nat) : List (SmallAtom × Nat) → Bool
  | [] => true
  | (a, _) :: rest =>
    match atomValid p n a with
    | true => allTermsValid p n rest
    | false => false

/-- Check whether `terms` contains at least one strictly negative `.inv i` term with `w > 0`. -/
def hasStrictInvTerm : List (SmallAtom × Nat) → Bool
  | [] => false
  | (.inv _, w) :: rest =>
    match Nat.ble 1 w with
    | true => true
    | false => hasStrictInvTerm rest
  | _ :: rest => hasStrictInvTerm rest

/-!
## Lockstep Exact `K` Operator and Backward Dot-Product Evaluator
-/

/-- Lockstep single-pass computation of `K v` (`cur` holds propagated contributions from `< j`). -/
def svecAdvanceKLockstep : TransList → SVec → SVec → SVec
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
    let inC := Int.add co cc
    let inB := Int.add (Int.add bo shiftB) bc
    let cur'' := match intIsZero inC with
      | true => match intIsZero inB with | true => cur' | false => applyMoves inC inB moves cur'
      | false => applyMoves inC inB moves cur'
    let tail := svecAdvanceKLockstep ts orig' cur''
    match intIsZero inC with
    | true => match intIsZero inB with | true => tail | false => .cons j inC inB tail
    | false => .cons j inC inB tail

/-- Unboxed backward-evaluation table `(idealMask, remRank, bwdCount, bwdScoreSum)` in increasing mask order. -/
inductive BwdList where
  | nil
  | cons (j : Nat) (rem : Int) (bc : Int) (bs : Int) (tl : BwdList)
  deriving Repr

/-- Lookup `(bc, bs)` at mask `k` in a `BwdList`. -/
def bwdLookup (k : Nat) : BwdList → Int × Int
  | .nil => (0, 0)
  | .cons j _ bc bs rest =>
    match Nat.beq j k with
    | true => (bc, bs)
    | false =>
      match Nat.ble (Nat.succ k) j with
      | true => (0, 0)
      | false => bwdLookup k rest

/-- Accumulate `(bc, bs)` over all moves out of ideal `j` using already-computed suffix `bwd`. -/
def sumMovesBwd (bwd : BwdList) (bcAcc bsAcc : Int) : MoveList → Int × Int
  | .nil => (bcAcc, bsAcc)
  | .cons j' w ms =>
    let (nc, ns) := bwdLookup j' bwd
    let bc' := Int.add bcAcc nc
    let bs' := Int.add (Int.add bsAcc ns) (Int.mul nc w)
    sumMovesBwd bwd bc' bs' ms

/-- Compute the exact backward functional `bwd` for `(vecPlace false its · full).2` in one reverse pass. -/
def buildBwd (full : Nat) : TransList → BwdList
  | .nil => .nil
  | .cons j rem moves ts =>
    let rest := buildBwd full ts
    match Nat.beq j full with
    | true => .cons j rem 1 0 rest
    | false =>
      let (bc, bs) := sumMovesBwd rest 0 0 moves
      .cons j rem bc bs rest

/-- Lockstep single-pass evaluation of `(K (vecFilter w req v) full).2` using precomputed `bwd`
    (structurally recursive on `BwdList`; assumes `v.keys ⊆ bwd.keys`, both strictly increasing). -/
def dotBwdFilter (w req : Nat) : BwdList → SVec → Int → Int
  | .nil, _, acc => acc
  | .cons jb rem bc bs brest, v, acc =>
    match v with
    | .nil => acc
    | .cons jv c b vrest =>
      match Nat.beq jb jv with
      | true =>
        let acc' :=
          match submask w req jb with
          | true =>
            let bShift := match intIsZero rem with | true => b | false => Int.add b (Int.mul c rem)
            Int.add acc (Int.add (Int.mul bc bShift) (Int.mul bs c))
          | false => acc
        dotBwdFilter w req brest vrest acc'
      | false =>
        dotBwdFilter w req brest (.cons jv c b vrest) acc

/-- Check sign of final fiber score (`strictOk = true` checks `0 ≤ sc`, `false` checks `0 < sc`). -/
def checkFiberSign (strictOk : Bool) (sc : Int) : Bool :=
  match strictOk with
  | true => intNonneg sc
  | false => intPos sc

/-- Check all masks `M ∈ its` with `curMask ⊆ M` at the final step (`rem = 1`). -/
def checkLastMasks (w curMask : Nat) (bwd : BwdList) (v : SVec) (strictOk : Bool) : List Nat → Bool
  | [] => true
  | M :: ms =>
    match submask w curMask M with
    | true =>
      match checkFiberSign strictOk (dotBwdFilter w M bwd v 0) with
      | true => checkLastMasks w curMask bwd v strictOk ms
      | false => false
    | false => checkLastMasks w curMask bwd v strictOk ms

/-- Pure structural list loop for `checkChainsDFS`. -/
def checkChainsLoop (w full : Nat) (ts : TransList) (strictOk : Bool)
    (curMask : Nat) (v : SVec) (go : Nat → SVec → Bool) : List Nat → Bool
  | [] => true
  | M :: ms =>
    match submask w curMask M with
    | true =>
      let ok :=
        match Nat.beq M full with
        | true => checkFiberSign strictOk (svecGetScore full v)
        | false =>
          let v' := svecAdvanceKLockstep ts (svecFilter w M v) .nil
          go M v'
      match ok with
      | true => checkChainsLoop w full ts strictOk curMask v go ms
      | false => false
    | false => checkChainsLoop w full ts strictOk curMask v go ms

/-- DFS over all nondecreasing chains `M_0 ⊆ M_1 ⊆ ... ⊆ M_{rem-1}` of ideals in `its`
    starting above `curMask`, verifying `checkFiberSign strictOk` at every leaf.
    Pure structural recursion on `rem : Nat`. -/
def checkChainsDFS (w full : Nat) (its : List Nat) (ts : TransList) (bwd : BwdList)
    (strictOk : Bool) : Nat → Nat → SVec → Bool
  | 0, _, v => checkFiberSign strictOk (svecGetScore full v)
  | rem' + 1, curMask, v =>
    match rem' with
    | 0 => checkLastMasks w curMask bwd v strictOk its
    | _ =>
      checkChainsLoop w full ts strictOk curMask v
        (fun M v' => checkChainsDFS w full its ts bwd strictOk rem' M v') its

/-!
## Structural Filters (At `m = n`: `< 2` Minima, `< 2` Maxima, or Width `≤ 2`)
-/

/-- Count minimal elements (`mask == 0`) in prefix `p`. -/
def countMinima : List Nat → Nat
  | [] => 0
  | m :: ms => match Nat.beq m 0 with | true => countMinima ms + 1 | false => countMinima ms

/-- Count maximal elements (indices `i < p.length` that appear in NO mask of `p`). -/
def countMaximaAux (p : List Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    let rest := countMaximaAux p i
    match hasSuccInPrefix p i with
    | true => rest
    | false => rest + 1

def countMaxima (p : List Nat) : Nat :=
  countMaximaAux p p.length

/-- Check whether `p` contains a `3`-element antichain `i < j < k` (pairwise incomparable). -/
def hasAC3k (p : List Nat) (i j : Nat) : Nat → Bool
  | 0 => false
  | k + 1 =>
    match Nat.ble (j + 1) k with
    | true =>
      let mk := getNat p k
      match hasBit mk i with
      | false =>
        match hasBit mk j with
        | false => true
        | true => hasAC3k p i j k
      | true => hasAC3k p i j k
    | false => false

def hasAC3j (p : List Nat) (m i : Nat) : Nat → Bool
  | 0 => false
  | j + 1 =>
    match Nat.ble (i + 1) j with
    | true =>
      match hasBit (getNat p j) i with
      | false =>
        match hasAC3k p i j m with
        | true => true
        | false => hasAC3j p m i j
      | true => hasAC3j p m i j
    | false => false

def hasAC3i (p : List Nat) (m : Nat) : Nat → Bool
  | 0 => false
  | i + 1 =>
    match hasAC3j p m i m with
    | true => true
    | false => hasAC3i p m i

def hasAC3 (p : List Nat) : Bool :=
  hasAC3i p p.length p.length

/-- Structural rejection check for a complete poset `p` of length `n`:
    rejects if `#minima < 2`, `#maxima < 2`, or width `≤ 2` (`!hasAC3 p`). -/
def checkStructKill (p : List Nat) (n : Nat) : Bool :=
  Nat.beq p.length n &&
  (Nat.ble (countMinima p) 1 || Nat.ble (countMaxima p) 1 || !hasAC3 p)

/-- Check one Farkas LP kill leaf `(p, n, terms, strictOk)`. -/
def checkSmallKill (p : List Nat) (n : Nat) (terms : List (SmallAtom × Nat)) (strictOk : Bool) : Bool :=
  match Nat.ble p.length n with
  | false => false
  | true =>
    match allTermsValid p n terms with
    | false => false
    | true =>
      let strictReady := match strictOk with | true => hasStrictInvTerm terms | false => true
      match strictReady with
      | false => false
      | true =>
        let spec := compileSmallTerms p n terms
        let w := p.length
        let full := fullMask w
        let its := ideals p
        let ts := buildTrans spec its
        let bwd := buildBwd full ts
        let v0 := svecInit spec its
        checkChainsDFS w full its ts bwd strictOk (n - w) 0 v0

/-!
## Non-Nested Mutual Certificate Tree `SmallTree` / `SmallList`
-/

mutual
inductive SmallTree where
  | struct
  | kill (terms : List (SmallAtom × Nat)) (strictOk : Bool)
  | branch (cs : SmallList)
  deriving Repr

inductive SmallList where
  | nil
  | cons (hd : SmallTree) (tl : SmallList)
  deriving Repr
end

def SmallTree.ofBranch (cs : List SmallTree) : SmallTree :=
  .branch (cs.foldr .cons .nil)

mutual
def checkSmallTree (n : Nat) (p : List Nat) : SmallTree → Bool
  | .struct => checkStructKill p n
  | .kill terms strictOk => checkSmallKill p n terms strictOk
  | .branch cs => checkSmallList n p (ideals p) cs

def checkSmallList (n : Nat) (p : List Nat) : List Nat → SmallList → Bool
  | [], .nil => true
  | mask :: ms, .cons t ts =>
    match checkSmallTree n (p ++ [mask]) t with
    | true => checkSmallList n p ms ts
    | false => false
  | _, _ => false
end

/-!
## Pure-Kernel Splitting Combinators for `SmallTree`
-/

theorem checkSmallList_nil_true (n : Nat) (p : List Nat) :
    checkSmallList n p [] .nil = true := rfl

theorem checkSmallList_cons_true {n : Nat} {p : List Nat} {mask : Nat} {ms : List Nat}
    {t : SmallTree} {ts : SmallList}
    (ht : checkSmallTree n (p ++ [mask]) t = true)
    (hts : checkSmallList n p ms ts = true) :
    checkSmallList n p (mask :: ms) (.cons t ts) = true := by
  change (match checkSmallTree n (p ++ [mask]) t with
    | true => checkSmallList n p ms ts
    | false => false) = true
  rw [ht, hts]

theorem checkSmallTree_branch_true {n : Nat} {p : List Nat} {its : List Nat} {cs : SmallList}
    (hits : ideals p = its)
    (hcs : checkSmallList n p its cs = true) :
    checkSmallTree n p (.branch cs) = true := by
  change checkSmallList n p (ideals p) cs = true
  rw [hits]
  exact hcs

end PosetNeighbors0311
