module

public import PPT2Dim10.Pack
public meta import PPT2Dim10.Pack
public meta import Lean.Elab.Term

@[expose] public section

/- Only data are generated here. The kernel checks each packed product separately. -/
namespace QCh
open Lean Elab Term
set_option maxHeartbeats 0
set_option maxRecDepth 8192

meta partial def natToTree (chunk : ℕ) (n : ℕ) : Expr :=
  let bits := n.log2 + 1
  if bits ≤ chunk then mkRawNatLit n
  else
    let half := ((bits / chunk + 1) / 2) * chunk
    let lo := n % (1 <<< half)
    let hi := n >>> half
    if hi == 0 then natToTree chunk lo
    else if lo == 0 then
      mkApp2 (mkConst ``Nat.shiftLeft) (natToTree chunk hi) (mkRawNatLit half)
    else
      mkApp3 (mkConst ``joinBits) (mkRawNatLit half) (natToTree chunk hi) (natToTree chunk lo)

meta def intToTree (chunk : ℕ) (z : ℤ) : Expr :=
  match z with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (natToTree chunk n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (natToTree chunk n)

elab "cacheRow%" kind:num i:num : term => do
  let k := i.getNat
  match kind.getNat with
  | 0 => return intToTree 1024 (code55 14144 (fun t => ls (symRep k) (symRep t)))
  | 1 => return intToTree 1024 (code55 1600 (fun t => yf k (symRep t)))
  | _ => throwError "invalid row table"

meta def generateSym (x : Tab) (y : Array ℤ) (w : ℕ) : Array ℕ :=
  Array.ofFn fun t : Fin 55 => (productCodeSym w x (fun k => y[k]!) t.val).toNat

meta def generate55 (x : Tab) (y : Array ℤ) (w : ℕ) : Array ℕ :=
  Array.ofFn fun t : Fin 55 => (productCode55 w y.size x (fun k => y[k]!) t.val).toNat

meta def makeTable55 (rows : Array ℕ) : Expr :=
  let n := Lean.mkConst ``Nat
  let test := Lean.mkConst ``Nat.ble
  let choose := mkApp (Lean.mkConst ``cond [.succ .zero]) n
  let aux := fun (i : ℕ) (l r : Expr) =>
    mkApp3 choose (mkApp2 test (.bvar 0) (mkRawNatLit i)) l r
  let rec tree (fuel lo hi : ℕ) : Expr :=
    match fuel with
    | 0 => mkRawNatLit 0
    | k+1 =>
      if lo == hi then natToTree 1024 rows[lo]!
      else
        let mid := (lo+hi)/2
        aux mid (tree k lo mid) (tree k (mid+1) hi)
  .lam `i n (tree 8 0 54) .default

elab "makeProduct%" kind:num : term => do
  if kind.getNat == 1 then
    let ya := Array.ofFn fun i : Fin 308 => code55 1600 (fun t => yf i.val (symRep t))
    return makeTable55 (generate55 xf ya 1600)
  let la := Array.ofFn fun i : Fin 55 => code55 14144 (fun t => ls (symRep i.val) (symRep t))
  let sa := generateSym ls la 14144
  if kind.getNat == 0 then return makeTable55 sa
  return makeTable55 (generateSym (decode55 14144 (fun i => sa[i]!)) la 14144)

end QCh
