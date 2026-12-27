module

@[expose] public section

namespace RandomizedMakespan1913.Cert

/-!
Pure-kernel fixed-point `Nat` certificate checker for Theorem 1 (1.913 upper bound).
Uses only `Nat` arithmetic so Lean 4's kernel executes every arithmetic step via
native C++ GMP primitives (`reduce_nat`), with zero Mathlib imports in shards.
-/

def S : Nat := 10000000000000
def D_OUT : Nat := 28160000
def D_IN : Nat := 51200
def E_DEN : Nat := 1000000
def EPS_FP : Nat := 1000000000
def D_NUM : Nat := 167737
def D_DEN : Nat := 90000

@[inline] def divUp (a b : Nat) : Nat := (a + b - 1) / b

def expLowerLoop : Nat → Nat → Nat → Nat
  | 0, _, v => v
  | i + 1, t, v =>
    expLowerLoop i t (S + (t * v) / ((i + 1) * S))

def expLowerFP (t : Nat) : Nat :=
  expLowerLoop 10 t S

def linearFlowFP (v n zUp cn cd : Nat) : Nat :=
  if v * cn >= zUp * cd then
    let cnn := (cn * n) / cd
    if cnn <= S then
      let eLo := expLowerFP cnn
      v + ((v * cn - zUp * cd) * (eLo - S)) / (cn * S)
    else 0
  else 0

def atanhUpperFP (a : Nat) : Nat :=
  let a2 := divUp (a * a) S
  if a2 >= S then S * 100
  else
    let s0 := divUp (S * S) (11 * (S - a2))
    let s1 := divUp S 9 + divUp (a2 * s0) S
    let s2 := divUp S 7 + divUp (a2 * s1) S
    let s3 := divUp S 5 + divUp (a2 * s2) S
    let s4 := divUp S 3 + divUp (a2 * s3) S
    let s5 := S + divUp (a2 * s4) S
    divUp (2 * a * s5) S

def flowFP (v n zUp eN capLo : Nat) : Nat :=
  if !(eN * D_DEN >= D_NUM * E_DEN && v * D_NUM > zUp * D_DEN && capLo > zUp) then
    0
  else if n == 0 then
    v
  else
    let (v1, n1, done1, res1) :=
      if v * eN < capLo * E_DEN then
        let num := capLo * E_DEN - v * eN
        let den := capLo * E_DEN + v * eN - 2 * zUp * E_DEN
        if !(0 < num && num < den) then (v, n, true, 0)
        else
          let aUp := divUp (num * S) den
          if aUp >= S then (v, n, true, 0)
          else
            let untilUp := divUp (atanhUpperFP aUp * E_DEN) eN
            let capE := (capLo * E_DEN) / eN
            if untilUp >= n then
              let lf := linearFlowFP v n zUp eN E_DEN
              (v, n, true, min capE lf)
            else
              (capE, n - untilUp, false, 0)
      else (v, n, false, 0)
    if done1 then res1
    else
      let (v2, n2, done2, res2) :=
        if v1 * D_NUM < capLo * D_DEN then
          let untilUp2 := divUp ((capLo * D_DEN - v1 * D_NUM) * S) (D_NUM * (capLo - zUp))
          if untilUp2 >= n1 then
            (v1, n1, true, v1 + (n1 * (capLo - zUp)) / S)
          else
            ((capLo * D_DEN) / D_NUM, n1 - untilUp2, false, 0)
        else (v1, n1, false, 0)
      if done2 then res2
      else
        linearFlowFP v2 n2 zUp D_NUM D_DEN

structure OuterCommon where
  loLo : Nat
  hiUp : Nat
  y0Up : Nat
  y1Lo : Nat
  capLo : Nat
  p0Lo : Nat
  q0Lo : Nat

def computeOuterCommon (loN hiN eN : Nat) : Option OuterCommon :=
  if !(23705600 <= loN && loN < hiN && hiN <= 26844928) then none
  else if !(D_NUM * E_DEN <= eN * D_DEN && eN * 200 <= 409 * E_DEN) then none
  else
    let loLo := (loN * S) / D_OUT
    let hiUp := divUp (hiN * S) D_OUT
    let y0Up := divUp ((913 * D_OUT - 550 * loN) * S) (450 * D_OUT)
    let y1Lo := ((913 * D_OUT - 550 * hiN) * S) / (450 * D_OUT)
    if y1Lo == 0 then none
    else
      let capLo := (1174159 * loN * S) / (642609 * D_OUT)
      let p0Lo := (3899 * min S ((500 * y1Lo) / 453)) / 10000
      let q0Lo := (237 * y1Lo) / 302
      if !(q0Lo > 0 && 642694797 * eN < 1677370000000000) then none
      else
        let thetaNum := 1677370000000000 - 642694797 * eN
        let tLo := (q0Lo * thetaNum) / (2999 * 167737 * 1000000)
        if !(0 < tLo && tLo < loLo) then none
        else
          let numR := 25 * hiUp
          let denR := 53 * (hiUp - tLo)
          let rLo :=
            if numR >= denR then (2999 * S) / 10000
            else (2999 * numR * S) / (10000 * denR)
          if rLo < EPS_FP then none
          else
            let sLo := max ((7 * loLo + 3 * tLo) / 10) ((91 * loLo) / 106)
            let slopeLo := (74 * (loLo - tLo)) / 21
            let slopeEpsUp := divUp (slopeLo * EPS_FP) S
            if !(sLo > slopeEpsUp) then none
            else if !(sLo + (slopeLo * (rLo - EPS_FP)) / S > S) then none
            else if !(linearFlowFP (sLo - slopeEpsUp) rLo hiUp 361 200 > S) then none
            else if !(122 * capLo + 78 * y1Lo > 261 * S) then none
            else if !(237 * eN > 302 * E_DEN && (237 * eN - 302 * E_DEN) * y1Lo > 151 * E_DEN * S) then none
            else some { loLo, hiUp, y0Up, y1Lo, capLo, p0Lo, q0Lo }

def checkDirect (loN hiN eN : Nat) : Bool :=
  match computeOuterCommon loN hiN eN with
  | none => false
  | some c =>
    c.p0Lo >= EPS_FP && flowFP c.q0Lo (c.p0Lo - EPS_FP) c.y0Up eN c.capLo > S

structure JointParams where
  y0Up : Nat
  eN : Nat
  capLo : Nat
  p0Lo : Nat
  q0Lo : Nat
  rALo : Nat
  rrAUp : Nat
  s0Lo : Nat

def computeJointOuter (loN hiN eN : Nat) : Option JointParams :=
  if loN < 25653760 then none
  else
    match computeOuterCommon loN hiN eN with
    | none => none
    | some c =>
      let rALo := (2999 * c.loLo) / 10600
      let rrAUp := divUp (15 * c.hiUp) 53
      let s0Base := (91 * c.loLo) / 106
      let s0Sub := divUp (11 * S) 62500
      if !(s0Base > s0Sub) then none
      else
        let s0Lo := s0Base - s0Sub
        if !(c.p0Lo > rrAUp + EPS_FP) then none
        else if !(c.q0Lo + (112 * (c.p0Lo - EPS_FP)) / 100 > S) then none
        else if !(linearFlowFP (c.q0Lo + (112 * (c.p0Lo - rrAUp - EPS_FP)) / 100)
            rrAUp c.y0Up D_NUM D_DEN > S) then none
        else some {
          y0Up := c.y0Up, eN := eN, capLo := c.capLo,
          p0Lo := c.p0Lo, q0Lo := c.q0Lo,
          rALo := rALo, rrAUp := rrAUp, s0Lo := s0Lo
        }

def checkJointBox (jp : JointParams) (aN bN : Nat) : Bool :=
  if !(aN < bN && bN <= 19968) then false
  else
    let aLo := (aN * S) / D_IN
    let bUp := divUp (bN * S) D_IN
    let vLo := flowFP jp.q0Lo (jp.p0Lo - (bUp + EPS_FP)) jp.y0Up jp.eN jp.capLo
    if !(vLo * D_NUM > jp.y0Up * D_DEN) then false
    else
      let dFp := (195 * S) / 1000 - EPS_FP
      let hUp := min (S / 10) (jp.rrAUp - aLo)
      if !(hUp < dFp) then false
      else
        let gainLo := ((dFp - hUp) * S) / (bUp + dFp)
        if !(0 < gainLo && gainLo < S) then false
        else
          let startLo := vLo + (gainLo * (jp.s0Lo - vLo)) / S
          let jUp := divUp ((vLo - jp.s0Lo) * 25) 44
          let c1 := min (S / 2) ((gainLo * 44) / 25)
          let c2 := min (S / 10 - EPS_FP) (jp.rALo - (bUp + jUp))
          let creditLo := (c1 * c2) / S
          flowFP startLo aLo jp.y0Up jp.eN jp.capLo + creditLo > S

def coversChain : Nat → Nat → List (Nat × Nat) → Bool
  | cur, target, [] => cur == target
  | cur, target, (a, b) :: rest =>
    a == cur && a < b && coversChain b target rest

def checkJointBoxes (jp : JointParams) : List (Nat × Nat) → Bool
  | [] => true
  | (aN, bN) :: rest => checkJointBox jp aN bN && checkJointBoxes jp rest

def checkJointItem (loN hiN eN : Nat) (boxes : List (Nat × Nat)) : Bool :=
  match computeJointOuter loN hiN eN with
  | none => false
  | some jp => coversChain 0 19968 boxes && checkJointBoxes jp boxes

inductive OuterEntry where
  | direct (loN hiN eN : Nat)
  | joint (loN hiN eN : Nat) (boxes : List (Nat × Nat))

def OuterEntry.bounds : OuterEntry → Nat × Nat
  | .direct loN hiN _ => (loN, hiN)
  | .joint loN hiN _ _ => (loN, hiN)

def OuterEntry.valid : OuterEntry → Bool
  | .direct loN hiN eN => checkDirect loN hiN eN
  | .joint loN hiN eN boxes => checkJointItem loN hiN eN boxes

def checkOuterList : List OuterEntry → Bool
  | [] => true
  | e :: rest => e.valid && checkOuterList rest

/-- Terminal check for Assertion (1) of Lemma 2.1: `a_start(X, X, X - 1/2)`. -/
def checkATerminal : Bool :=
  let xFp : Nat := (9533 * S) / 10000
  let tFp : Nat := (4533 * S) / 10000
  let numR := 25 * xFp
  let denR := 53 * (xFp - tFp)
  let rLo :=
    if numR >= denR then (2999 * S) / 10000
    else (2999 * numR * S) / (10000 * denR)
  let sLo := max ((7 * xFp + 3 * tFp) / 10) ((91 * xFp) / 106)
  let slopeLo := (74 * (xFp - tFp)) / 21
  let slopeEpsUp := divUp (slopeLo * EPS_FP) S
  rLo >= EPS_FP &&
    sLo > slopeEpsUp &&
    sLo + (slopeLo * (rLo - EPS_FP)) / S > S &&
    linearFlowFP (sLo - slopeEpsUp) rLo xFp 361 200 > S

theorem checkATerminal_ok : checkATerminal = true := by rfl

end RandomizedMakespan1913.Cert
