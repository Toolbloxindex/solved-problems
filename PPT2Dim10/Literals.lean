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

elab "cacheRow%" kind:num i:num : term => do
  let k := i.getNat
  match kind.getNat with
  | 0 => return toExpr (code 15360 (ls k))
  | 1 => return toExpr (code 4096 (yf k))
  | _ => throwError "invalid row table"

meta def generate (x : Tab) (y : Array ℤ) (w : ℕ) : Array ℕ :=
  Array.ofFn fun i : Fin 100 => (productCode w y.size x (fun j => y[j]!) i).toNat

meta def makeTable (rows : Array ℕ) : Expr :=
  let n := Lean.mkConst ``Nat
  let test := Lean.mkConst ``Nat.ble
  let choose := mkApp (Lean.mkConst ``cond [.succ .zero]) n
  let aux := fun (i : ℕ) (l r : Expr) =>
    mkApp3 choose (mkApp2 test (.bvar 0) (mkRawNatLit i)) l r
  let rec tree (fuel lo hi : ℕ) : Expr :=
    match fuel with
    | 0 => mkRawNatLit 0
    | k+1 =>
      if lo == hi then mkRawNatLit rows[lo]!
      else
        let mid := (lo+hi)/2
        aux mid (tree k lo mid) (tree k (mid+1) hi)
  .lam `i n (tree 10 0 99) .default

elab "makeProduct%" kind:num : term => do
  if kind.getNat == 1 then
    let ya := Array.ofFn fun i : Fin 308 => code 4096 (yf i)
    return makeTable (generate xf ya 4096)
  let la := Array.ofFn fun i : Fin 100 => code 15360 (ls i)
  let sa := generate ls la 15360
  if kind.getNat == 0 then return makeTable sa
  return makeTable (generate (decode 15360 (fun i => sa[i]!)) la 15360)

end QCh
