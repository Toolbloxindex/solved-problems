module

public import Init

@[expose] public section

namespace UnionClosed040111.Cert

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
local infixl:75 " >>>ₙ " => Nat.shiftRight
local infixl:75 " <<<ₙ " => Nat.shiftLeft

def N : Nat := 1000000000
def P : Nat := 100000000000
def S : Nat := 1000000000000000000000

def field (v i w : Nat) : Nat := (v >>>ₙ (i *ₙ w)) %ₙ (2 ^ₙ w)

def batch (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && batch f n

def series (u v : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => series u v n + 2*S*u^(2*n+1) / ((2*n+1)*v^(2*n+1))

def atanhCheck (u v n : Nat) : Bool :=
  Nat.ble (3 *ₙ u) v &&
  Nat.blt (2 *ₙ S *ₙ u ^ₙ (2 *ₙ n +ₙ 1) *ₙ v ^ₙ 2) (v ^ₙ (2 *ₙ n +ₙ 1) *ₙ (v ^ₙ 2 -ₙ u ^ₙ 2))

def expTail (a b : Nat) : Nat → Nat → Nat
  | 0, t => 2*t
  | n+1, t =>
    let d := (31 -ₙ n) *ₙ b
    t +ₙ expTail a b n ((t *ₙ a +ₙ d -ₙ 1) /ₙ d)

def expHi (a b : Nat) := expTail a b 31 S

structure Band where
  lo : Nat
  hi : Nat
  nodes : Nat
  refs : Nat
  xs : Nat
  rs : Nat

def node (b : Band) (i : Nat) := field b.xs i 432
def xVal (x : Nat) := field x 0 72
def low (x : Nat) := field x 4 72
def high (x : Nat) := field x 5 72
def refAt (b : Band) (i : Nat) := field b.rs i 200
def entry (r i : Nat) := field r i 40

structure Test where
  bits : Nat
  size : Band → Nat
  compare : Band → Nat → Nat → Nat → Bool

def rowTest (t : Test) (b : Band) (i w : Nat) :=
  batch (fun j => t.compare b i (i +ₙ j) (field w j t.bits)) (t.size b -ₙ i)

def cubic (e y z a b c d o r s t u : Nat) : Bool :=
  let den := (o +ₙ r) *ₙ (o +ₙ s) *ₙ (o +ₙ t) *ₙ (o +ₙ u)
  let q := o ^ₙ 4
  let m := o ^ₙ 3 *ₙ r
  let n := o ^ₙ 3 *ₙ s
  let k := o ^ₙ 3 *ₙ t
  let l := o ^ₙ 3 *ₙ u
  let m0 := den -ₙ (q +ₙ m +ₙ n +ₙ k +ₙ l)
  let w := den -ₙ (q +ₙ m)
  let x := den -ₙ (q +ₙ n)
  let v := den -ₙ (q +ₙ k)
  let h := den -ₙ (q +ₙ l)
  let rhs := S *ₙ y ^ₙ 3 *ₙ den
  Nat.blt 0 o && Nat.ble (q +ₙ m +ₙ n +ₙ k +ₙ l) den && Nat.blt 0 (w *ₙ x *ₙ v *ₙ h) &&
  Nat.ble (e *ₙ z ^ₙ 3 *ₙ w *ₙ x *ₙ v *ₙ h) (rhs *ₙ m0 ^ₙ 3) &&
  Nat.ble (e *ₙ a ^ₙ 3 *ₙ (q +ₙ m) *ₙ x *ₙ v *ₙ h) (rhs *ₙ m ^ₙ 3) &&
  Nat.ble (e *ₙ b ^ₙ 3 *ₙ (q +ₙ n) *ₙ w *ₙ v *ₙ h) (rhs *ₙ n ^ₙ 3) &&
  Nat.ble (e *ₙ c ^ₙ 3 *ₙ (q +ₙ k) *ₙ w *ₙ x *ₙ h) (rhs *ₙ k ^ₙ 3) &&
  Nat.ble (e *ₙ d ^ₙ 3 *ₙ (q +ₙ l) *ₙ w *ₙ x *ₙ v) (rhs *ₙ l ^ₙ 3)

def checkDual (p q w : Nat) : Bool :=
  let f := entry p 4
  let g := entry q 4
  let num := (entry p 3 +ₙ entry q 3) *ₙ P +ₙ 2 *ₙ f *ₙ g -ₙ 2 *ₙ (f +ₙ g) *ₙ P
  let a := 2 *ₙ num
  let den := 5 *ₙ N ^ₙ 4
  let e := expHi a (P ^ₙ 2)
  let h := 4 *ₙ entry p 0 *ₙ entry q 0 +ₙ entry p 1 *ₙ entry q 1
  let d := entry p 2
  let t := entry q 2
  let y := h *ₙ d *ₙ t
  let z := den -ₙ h *ₙ N ^ₙ 2
  Nat.beq num 0 || (Nat.ble num (P ^ₙ 2) && Nat.ble (h *ₙ N ^ₙ 2) den &&
    (if Nat.beq y (h *ₙ N ^ₙ 2) then
      Nat.ble ((y *ₙ z) ^ₙ 3) (w ^ₙ 2) && Nat.ble (e *ₙ (y ^ₙ 3 +ₙ z ^ₙ 3 +ₙ 2 *ₙ w)) (S *ₙ den ^ₙ 3)
    else
      cubic e den z y (h *ₙ d *ₙ (N -ₙ t)) (h *ₙ (N -ₙ d) *ₙ t) (h *ₙ (N -ₙ d) *ₙ (N -ₙ t))
        (w >>>ₙ 320) (field w 0 80) (field w 1 80) (field w 2 80) (field w 3 80)))

def dual : Test := ⟨544, Band.refs, fun b i j => checkDual (refAt b i) (refAt b j)⟩

end UnionClosed040111.Cert
