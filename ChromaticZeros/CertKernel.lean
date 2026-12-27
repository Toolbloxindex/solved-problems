module

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace ChromaticZeros

def scaleS : Int := 10000000000
def halfTurnP : Int := 240000
def scaleQ : Int := 1000000000000000
def piQ : Int := 3141592653589793

/-- Strict kernel reduction barrier for `Int` (prevents zeta-duplication in WHNF). -/
@[inline] def seqInt {α : Type} (x : Int) (f : Int → α) : α :=
  match x with
  | .ofNat n => f (.ofNat n)
  | .negSucc n => f (.negSucc n)

/-- Strict kernel reduction barrier for `List Int`. -/
def seqListInt {α : Type} : List Int → (List Int → α) → α
  | [], f => f []
  | x :: rest, f =>
    match x with
    | .ofNat n => seqListInt rest (fun ys => f (.ofNat n :: ys))
    | .negSucc n => seqListInt rest (fun ys => f (.negSucc n :: ys))

/-- Strict max of two `Int` values (evaluates each argument once in kernel WHNF). -/
@[inline] def maxInt (a b : Int) : Int :=
  seqInt a fun a => seqInt b fun b => if a ≤ b then b else a

/-- Floor division `⌊n / d⌋` for `d > 0`. -/
@[inline] def fdiv (n d : Int) : Int := Int.ediv n d

/-- Ceiling division `⌈n / d⌉` for `d > 0`. -/
@[inline] def cdiv (n d : Int) : Int := -(Int.ediv (-n) d)

/-- Upward-rounded fixed-point product at scale `S`. -/
@[inline] def mulUp (a b : Int) : Int := cdiv (a * b) scaleS

/-- Ceiling of `(num / den) * S` for `den > 0`. -/
@[inline] def hiRat (num den : Int) : Int := cdiv (num * scaleS) den

/-- Floor of `(num / den) * S` for `den > 0`. -/
@[inline] def loRat (num den : Int) : Int := fdiv (num * scaleS) den

/-- 8-term pure-`Int` cosine approximation at scale `Q = 10^15` for `0 ≤ a ≤ 60000`. -/
def cosApproxQ (a : Int) : Int :=
  seqInt (fdiv (a * piQ) halfTurnP) fun xj =>
  seqInt (fdiv (xj * xj) scaleQ) fun x2 =>
  seqInt (fdiv (scaleQ * x2) (2 * scaleQ)) fun t1 =>
  seqInt (fdiv (t1 * x2) (12 * scaleQ)) fun t2 =>
  seqInt (fdiv (t2 * x2) (30 * scaleQ)) fun t3 =>
  seqInt (fdiv (t3 * x2) (56 * scaleQ)) fun t4 =>
  seqInt (fdiv (t4 * x2) (90 * scaleQ)) fun t5 =>
  seqInt (fdiv (t5 * x2) (132 * scaleQ)) fun t6 =>
  seqInt (fdiv (t6 * x2) (182 * scaleQ)) fun t7 =>
  scaleQ - t1 + t2 - t3 + t4 - t5 + t6 - t7

/-- 8-term pure-`Int` sine approximation at scale `Q = 10^15` for `0 ≤ a ≤ 60000`. -/
def sinApproxQ (a : Int) : Int :=
  seqInt (fdiv (a * piQ) halfTurnP) fun xj =>
  seqInt (fdiv (xj * xj) scaleQ) fun x2 =>
  seqInt (fdiv (xj * x2) (6 * scaleQ)) fun u1 =>
  seqInt (fdiv (u1 * x2) (20 * scaleQ)) fun u2 =>
  seqInt (fdiv (u2 * x2) (42 * scaleQ)) fun u3 =>
  seqInt (fdiv (u3 * x2) (72 * scaleQ)) fun u4 =>
  seqInt (fdiv (u4 * x2) (110 * scaleQ)) fun u5 =>
  seqInt (fdiv (u5 * x2) (156 * scaleQ)) fun u6 =>
  seqInt (fdiv (u6 * x2) (210 * scaleQ)) fun u7 =>
  xj - u1 + u2 - u3 + u4 - u5 + u6 - u7

/-- Certified upper bound on `cos(j * π / P) * S`. -/
def cosUp (j : Int) : Int :=
  seqInt (Int.emod (j + halfTurnP) (2 * halfTurnP) - halfTurnP) fun r =>
  seqInt (Int.ofNat r.natAbs) fun a =>
  seqInt (
    if a ≤ 60000 then cosApproxQ a
    else if a ≤ 120000 then sinApproxQ (120000 - a)
    else if a ≤ 180000 then -(sinApproxQ (a - 120000))
    else -(cosApproxQ (240000 - a))) fun val =>
  cdiv (val + 200) 100000

/-- Certified upper bound on `sup_{θ ∈ [lπ/P, rπ/P]} cos(θ) * S`. -/
def cosMax (l r : Int) : Int :=
  if cdiv l (2 * halfTurnP) * (2 * halfTurnP) ≤ r then scaleS
  else maxInt (cosUp l) (cosUp r)

def expUpLoop (yQ : Int) : Nat → Int → Int → Int
  | 0, _, acc => acc
  | k' + 1, t, acc =>
    let idx : Int := Int.ofNat (16 - (k' + 1))
    seqInt (cdiv (t * yQ) (idx * scaleQ)) fun t' =>
    seqInt (acc + t') fun acc' =>
    expUpLoop yQ k' t' acc'

/-- Certified upper bound on `exp(num / den) * S` for `0 ≤ num ≤ 2 * den`, `den > 0`. -/
def expUp (num den : Int) : Int :=
  seqInt (cdiv (num * scaleQ) (4 * den)) fun yQ =>
  seqInt (expUpLoop yQ 15 scaleQ scaleQ + 1) fun e1 =>
  seqInt (cdiv (e1 * e1) scaleQ) fun e2 =>
  seqInt (cdiv (e2 * e2) scaleQ) fun e4 =>
  cdiv e4 100000

structure InterpWeights where
  idx : Int
  aHi : Int
  aLo : Int
  bHi : Int
  bLo : Int
  deriving Repr

def seqWeights {α : Type} (w : InterpWeights) (f : InterpWeights → α) : α :=
  match w with
  | ⟨idx, aHi, aLo, bHi, bLo⟩ =>
    seqInt idx fun idx =>
    seqInt aHi fun aHi =>
    seqInt aLo fun aLo =>
    seqInt bHi fun bHi =>
    seqInt bLo fun bLo =>
    f ⟨idx, aHi, aLo, bHi, bLo⟩

def mkWeights (angle h : Int) : InterpWeights :=
  seqInt (fdiv angle h) fun i =>
  seqInt (Int.emod angle h) fun j =>
  seqInt (-(cosUp (halfTurnP / 2 + h))) fun denHi =>
  seqInt (cosUp (halfTurnP / 2 - h)) fun denLo =>
  seqInt (cdiv (scaleS * cosUp (halfTurnP / 2 - (h - j))) denHi) fun aHi =>
  seqInt (fdiv (-(scaleS * cosUp (halfTurnP / 2 + (h - j)))) denLo) fun aLo =>
  seqInt (cdiv (scaleS * cosUp (halfTurnP / 2 - j)) denHi) fun bHi =>
  seqInt (fdiv (-(scaleS * cosUp (halfTurnP / 2 + j))) denLo) fun bLo =>
  { idx := i, aHi := aHi, aLo := aLo, bHi := bHi, bLo := bLo }

def rotateList (xs : List Int) (shift : Nat) : List Int :=
  match xs with
  | [] => []
  | _ =>
    let k := shift % xs.length
    xs.drop k ++ xs.take k

def getWrap (xs : List Int) (i : Int) : Int :=
  let m := xs.length
  if m == 0 then 0
  else
    let idx := (Int.emod i (Int.ofNat m)).toNat
    xs.getD idx 0

def singleBound (row : List Int) (w : InterpWeights) (k : Int := 0) : Int :=
  seqInt (getWrap row (w.idx + k)) fun x =>
  seqInt (getWrap row (w.idx + k + 1)) fun y =>
  let cx := if x ≥ 0 then w.aHi else w.aLo
  let cy := if y ≥ 0 then w.bHi else w.bLo
  cdiv (cx * x + cy * y) scaleS

structure ArcData where
  scale : Int
  w0 : InterpWeights
  w1 : InterpWeights
  insideLo : Int
  insideLen : Nat
  wide : Bool
  deriving Repr

def seqArc {α : Type} (arc : ArcData) (f : ArcData → α) : α :=
  match arc with
  | ⟨scale, w0, w1, insideLo, insideLen, wide⟩ =>
    seqInt scale fun scale =>
    seqWeights w0 fun w0 =>
    seqWeights w1 fun w1 =>
    seqInt insideLo fun insideLo =>
    match wide with
    | true => f ⟨scale, w0, w1, insideLo, insideLen, true⟩
    | false => f ⟨scale, w0, w1, insideLo, insideLen, false⟩

def mkArc (m : Nat) (l r : Int) : ArcData :=
  seqInt (fdiv (2 * halfTurnP) (Int.ofNat m)) fun h =>
  seqInt (cdiv (scaleS * scaleS) (-(cosUp (halfTurnP - h / 2)))) fun scale =>
  seqInt (cdiv l h) fun lo =>
  seqInt (fdiv r h) fun hi =>
  let len := if hi < lo then 0 else (hi - lo + 1).toNat
  { scale := scale
    w0 := mkWeights l h
    w1 := mkWeights r h
    insideLo := lo
    insideLen := len
    wide := decide (l < r) }

def arcBoundInside (row : List Int) (k lo : Int) : Nat → Int → Int
  | 0, acc => acc
  | cnt + 1, acc =>
    seqInt (maxInt acc (getWrap row (k + lo + Int.ofNat cnt))) fun acc' =>
    arcBoundInside row k lo cnt acc'

def arcBound (arc : ArcData) (row : List Int) (k : Int := 0) : Int :=
  seqInt (singleBound row arc.w0 k) fun v0 =>
  if !arc.wide then v0
  else
    seqInt (maxInt v0 (singleBound row arc.w1 k)) fun v1 =>
    seqInt (arcBoundInside row k arc.insideLo arc.insideLen v1) fun v2 =>
    if v2 > 0 then mulUp v2 arc.scale else v2

def combinePair (xs ys : List Int) (hiA loA hiB loB : Int) : List Int :=
  List.zipWith (fun x y =>
    (if x ≥ 0 then hiA else loA) * x + (if y ≥ 0 then hiB else loB) * y) xs ys

def listMaxAux : Int → List Int → Int
  | acc, [] => acc
  | acc, x :: rest =>
    seqInt (maxInt acc x) fun acc' =>
    listMaxAux acc' rest

def listMax : List Int → Int
  | [] => 0
  | x :: rest => listMaxAux x rest

/-- Power-of-2 doubling sliding-window max over `len` cyclic shifts of `cur`. -/
def windowMaxLoop (len : Nat) : Nat → Nat → List Int → List Int
  | 0, _, cur => cur
  | fuel + 1, span, cur =>
    if 2 * span ≤ len then
      seqListInt (List.zipWith maxInt cur (rotateList cur span)) fun cur' =>
      windowMaxLoop len fuel (2 * span) cur'
    else if span == len then cur
    else List.zipWith maxInt cur (rotateList cur (len - span))

def windowMax (row : List Int) (lo : Int) (len : Nat) : List Int :=
  let m := row.length
  if len == 0 || m == 0 then []
  else if len ≥ m then List.replicate m (listMax row)
  else
    seqListInt (rotateList row (Int.emod lo (Int.ofNat m)).toNat) fun base =>
    windowMaxLoop len len 1 base

def arcSweep (arc : ArcData) (row : List Int) : List Int :=
  let m := row.length
  if m == 0 then []
  else
    let mI := Int.ofNat m
    let u0 := rotateList row (Int.emod arc.w0.idx mI).toNat
    let u1 := rotateList u0 1
    let v0 := rotateList row (Int.emod arc.w1.idx mI).toNat
    let v1 := rotateList v0 1
    let wu := combinePair u0 u1 arc.w0.aHi arc.w0.aLo arc.w0.bHi arc.w0.bLo
    let wv := combinePair v0 v1 arc.w1.aHi arc.w1.aLo arc.w1.bHi arc.w1.bLo
    let wInit := List.zipWith maxInt wu wv
    let wAll :=
      if arc.insideLen == 0 then wInit
      else
        let rmax := windowMax row arc.insideLo arc.insideLen
        List.zipWith (fun s t => maxInt s (t * scaleS)) wInit rmax
    let den := scaleS * scaleS
    wAll.map (fun t => seqInt t fun t => if t > 0 then cdiv (t * arc.scale) den else cdiv t scaleS)

def projectRow (row : List Int) (angle : Int) : Int :=
  seqInt (fdiv (2 * halfTurnP) (Int.ofNat row.length)) fun h =>
  seqWeights (mkWeights angle h) fun w =>
  singleBound row w 0

def intPow (b : Int) : Nat → Int
  | 0 => 1
  | k + 1 => b * intPow b k

def rowLe : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (x ≤ y) && rowLe xs ys
  | _, _ => false

def rowsConvexAux (r0 r1 : List Int) : List (List Int) → Bool
  | [] => true
  | r2 :: tail =>
    rowLe (List.zipWith (fun u v => 2 * v - u) r0 r1) r2 && rowsConvexAux r1 r2 tail

def tableConvex : List (List Int) → Bool
  | r0 :: r1 :: rest => rowsConvexAux r0 r1 rest
  | _ => true

def tableShapeOk (y : List (List Int)) (rows cols : Nat) : Bool :=
  decide (y.length == rows) && y.all (fun r => decide (r.length == cols))

structure BinSpec where
  d : Nat
  rnum : Int
  rden : Int
  triangle : Bool
  left : Int
  right : Int
  a : Int
  p : Int
  lower : Int
  upper : Int
  limit : Int
  n : Nat
  endIdx : Nat
  m : Nat
  table : List (List Int)
  deriving Repr

def curvRowAt (b : BinSpec) (co tail : List Int) (arc2 : ArcData) (c2 small : Int)
    (k : Nat) (isRight : Bool) : List Int :=
  if k > b.endIdx || (k == b.endIdx && isRight) then
    seqInt (mulUp c2 (tail.getD (k - b.endIdx) 0)) fun v =>
    List.replicate b.m v
  else
    seqListInt (List.zipWith maxInt co (b.table.getD k [])) fun row =>
    seqListInt (arcSweep arc2 row) fun sw =>
    sw.map (fun v => mulUp (if v ≥ 0 then c2 else small) v)

def checkStepsLoop (b : BinSpec) (co linStep tail : List Int) (arc2 : ArcData) (c2 small : Int)
    (j : Nat) (deriv acc : List Int) (prevOpt cachedNext : Option (List Int)) :
    List (List Int) → Bool
  | [] => true
  | targetRow :: restRows =>
    let nI : Int := Int.ofNat b.n
    let k := j + 2 * b.n
    let leftRaw :=
      if b.d > 0 then curvRowAt b co tail arc2 c2 small k false
      else if k == b.endIdx then curvRowAt b co tail arc2 c2 small k true
      else match cachedNext with
        | some r => r
        | none => curvRowAt b co tail arc2 c2 small k true
    seqListInt (match prevOpt with
      | none => leftRaw
      | some pr => List.zipWith maxInt leftRaw pr) fun left =>
    let jp1 : Int := Int.ofNat (j + 1)
    if b.d > 0 then
      seqListInt (List.zipWith (fun a0 b0 => a0 + cdiv b0 nI) acc deriv) fun acc' =>
      seqListInt (List.zipWith (fun b0 v0 => b0 + cdiv v0 nI) deriv left) fun deriv' =>
      let vals := List.zipWith (fun cf w => cf + maxInt 0 w)
        (List.zipWith (fun u f => u + jp1 * f) co linStep) acc'
      if !rowLe vals targetRow then false
      else checkStepsLoop b co linStep tail arc2 c2 small (j + 1)
        deriv' acc' (some left) none restRows
    else
      seqListInt (curvRowAt b co tail arc2 c2 small (k + 1) false) fun rNext =>
      seqListInt (List.zipWith maxInt left rNext) fun prev' =>
      seqListInt (List.zipWith (fun b0 vw => b0 + cdiv vw (2 * nI))
        deriv (List.zipWith (· + ·) left prev')) fun deriv' =>
      seqListInt (List.zipWith (fun a0 bc => a0 + cdiv bc (2 * nI))
        acc (List.zipWith (· + ·) deriv deriv')) fun acc' =>
      let vals := List.zipWith (fun cf w => cf + maxInt 0 w)
        (List.zipWith (fun u f => u + jp1 * f) co linStep) acc'
      if !rowLe vals targetRow then false
      else checkStepsLoop b co linStep tail arc2 c2 small (j + 1)
        deriv' acc' (some prev') (some rNext) restRows

def checkEvalSlacks (b : BinSpec) (xnum xden secant slope need0 need1 : Int)
    (garc : ArcData) : Bool :=
  let nI : Int := Int.ofNat b.n
  let row0 := b.table.getD 0 []
  let rowN := b.table.getD b.n []
  let rowEnd := b.table.getD b.endIdx []
  seqInt (mulUp (listMax rowEnd) secant) fun ma =>
  let rootIdx := if b.d > 0 then b.n + 1 else 2 * b.n
  seqInt (0 - ((b.table.getD rootIdx []).getD (b.m / 2) 0)) fun root =>
  seqInt (0 - (projectRow rowN (b.lower - halfTurnP / 2))) fun low =>
  seqInt (0 - (projectRow rowN (b.upper + halfTurnP / 2))) fun high =>
  seqInt (0 - (rowN.getD (b.m / 2) 0)) fun pos =>
  seqInt (0 - (cosUp (halfTurnP + b.p)) - slope) fun base =>
  seqInt (listMax rowN) fun u1 =>
  if !decide (u1 > 0) then false
  else
    seqListInt ((List.range (2 * b.n + 1)).map (fun i =>
      let iI : Int := Int.ofNat i
      mulUp secant (cdiv ((2 * nI - iI) * scaleS + iI * u1) (2 * nI)))) fun maxr =>
    seqInt (arcBound garc row0 0) fun g0 =>
    seqListInt (b.table.map (fun row => maxInt g0 (arcBound garc row 0))) fun supports =>
    seqInt (xnum * xnum * scaleS * scaleS) fun x2S2 =>
    seqInt (xden * xden) fun xden2 =>
    let gain (j : Nat) : Int :=
      let slice := (supports.drop j).take (2 * b.n + 1)
      let vals := List.zipWith (fun w u =>
        let den := if w ≥ 0 then b.a else u
        cdiv (x2S2 * w) (xden2 * den * den)) slice maxr
      0 - listMax vals
    seqListInt ((List.range (b.n + 1)).map gain) fun gs =>
    seqInt (
      if b.d > 0 then
        let s := (List.range (b.n - 1)).foldl (fun acc j =>
          acc + (nI - Int.ofNat j - 1) * gs.getD j 0) 0
        fdiv s (nI * nI)
      else
        let s := (List.range b.n).foldl (fun acc j =>
          let gj := gs.getD j 0
          let gj1 := gs.getD (j + 1) 0
          let nj := nI - Int.ofNat j
          acc + (3 * nj - 1) * gj + (3 * nj - 2) * gj1) 0
        fdiv s (6 * nI * nI)) fun gam =>
    seqInt (
      if b.triangle && decide (gam > 0) && decide (slope ≥ 2 * gam) then
        fdiv (5 * gam) 6
      else
        min 0 gam) fun bonus =>
    decide (b.limit - ma > 0) &&
    decide (root > 0) &&
    decide (low > 0) &&
    decide (high > 0) &&
    decide (pos > 0) &&
    decide (base + bonus - b.a > 0) &&
    decide (base - need0 > 0) &&
    decide (base + gam - need1 > 0)

def computeTailParams (b : BinSpec) (xnum xden : Int) : Option (List Int × Int × Int) :=
  let nI : Int := Int.ofNat b.n
  let dI : Int := Int.ofNat b.d
  if b.d > 0 then
    let dm1 : Int := dI - 1
    seqListInt ((List.range (2 * b.n + 1)).map (fun i =>
      cdiv (b.limit * intPow dI i) (intPow dm1 i))) fun tail =>
    seqInt (intPow dI (b.d - 1)) fun powD =>
    seqInt (intPow dm1 (b.d - 1)) fun powDm1 =>
    seqInt (xnum * powD) fun tnum =>
    seqInt (xden * powDm1) fun tden =>
    seqInt (hiRat tnum tden) fun need1 =>
    seqInt (tden * b.a * dI - tnum * dm1 * scaleS) fun deltaNum2 =>
    seqInt (tden * b.a) fun deltaNum1 =>
    if deltaNum2 ≤ 0 then none
    else
      seqInt (min deltaNum1 deltaNum2) fun deltaNum =>
      seqInt (tden * tden * b.a * dI) fun commonDen =>
      seqInt (tnum * tden * b.a * dI - deltaNum * xnum * (powD - powDm1)) fun need0Num =>
      seqInt (hiRat need0Num commonDen) fun need0 =>
      some (tail, need0, need1)
  else
    seqListInt ((List.range (2 * b.n + 1)).map (fun i =>
      mulUp b.limit (expUp (Int.ofNat i) nI))) fun tail =>
    seqInt (hiRat (2 * xnum) xden) fun need0 =>
    seqInt (mulUp (hiRat xnum xden) (expUp 1 1)) fun need1 =>
    some (tail, need0, need1)

def checkBasicParams (b : BinSpec) : Bool :=
  let mI : Int := Int.ofNat b.m
  decide (b.rnum > 0) && decide (b.rden > 0) &&
  decide (0 ≤ b.left) && decide (b.left < b.right) && decide (b.right ≤ halfTurnP) &&
  decide (-(halfTurnP / 2) < b.lower) && decide (b.lower ≤ 0) &&
  decide (0 ≤ b.upper) && decide (b.upper < halfTurnP / 2) &&
  decide (0 < b.a) && decide (b.a < scaleS) &&
  decide (b.limit ≥ scaleS) &&
  decide (b.m ≥ 16) && decide (b.m % 4 == 0) &&
  decide (b.n ≥ 2) && decide (b.endIdx ≥ 3 * b.n) &&
  decide (-(halfTurnP / 2) < b.p) && decide (b.p ≤ 0) &&
  (if b.d == 0 then true else decide (b.d == b.n && b.d ≥ 2 && !b.triangle)) &&
  decide (Int.emod (2 * halfTurnP) mI == 0)

/-- Pure-`Int` post-fixpoint and acceptance checker for a single phase bin. -/
def checkBin (b : BinSpec) : Bool :=
  if !checkBasicParams b then false
  else
    let nI : Int := Int.ofNat b.n
    let mI : Int := Int.ofNat b.m
    let dI : Int := Int.ofNat b.d
    seqInt (fdiv (2 * halfTurnP) mI) fun h =>
    if !(decide (Int.emod h 2 == 0) &&
         decide (-(cosUp (halfTurnP - h / 2)) > 0) &&
         decide (-(cosUp (halfTurnP / 2 + h)) > 0)) then false
    else if !tableShapeOk b.table (b.endIdx + 1) b.m then false
    else
      seqInt ((if b.d == 0 then 1 else dI) * b.rden) fun xnum =>
      let xden : Int := b.rnum
      seqListInt ((List.range b.m).map (fun k => cosUp (Int.ofNat k * h))) fun co =>
      seqListInt ((List.range b.m).map (fun k =>
        let kh := Int.ofNat k * h
        let cm := cosMax (b.left - kh + halfTurnP) (b.right - kh + halfTurnP)
        cdiv (cdiv (xnum * cm) xden) nI)) fun linStep =>
      seqInt (cdiv (xnum * xnum * scaleS * scaleS * scaleS) (xden * xden * b.a * b.a)) fun c2 =>
      seqInt (cdiv (scaleS * scaleS) (-(cosUp (halfTurnP - h / 2)))) fun secant =>
      seqInt (mulUp (hiRat xnum xden) (maxInt 0 (cosMax (b.left - b.p) (b.right - b.p)))) fun slope =>
      seqArc (mkArc b.m (2 * (b.lower - b.right)) (2 * (b.upper - b.left))) fun arc2 =>
      seqArc (mkArc b.m (b.p + halfTurnP + 2 * (b.lower - b.right))
                        (b.p + halfTurnP + 2 * (b.upper - b.left))) fun garc =>
      let row0 := b.table.getD 0 []
      if !(decide (row0 == co) && tableConvex b.table) then false
      else
        match computeTailParams b xnum xden with
        | none => false
        | some (tail, need0, need1) =>
          let rowN := b.table.getD b.n []
          seqInt (mulUp (maxInt scaleS (listMax rowN)) secant) fun umax =>
          seqInt (fdiv (xnum * xnum * scaleS * scaleS * scaleS) (xden * xden * umax * umax)) fun small =>
          let zeros := List.replicate b.m (0 : Int)
          if !checkStepsLoop b co linStep tail arc2 c2 small 0 zeros zeros none none (b.table.drop 1) then
            false
          else
            checkEvalSlacks b xnum xden secant slope need0 need1 garc

end ChromaticZeros
