module

public import PPT2Dim10.Factors

@[expose] public section

namespace QCh

def joinBits (s hi lo : ℕ) : ℕ := (hi <<< s) + lo

def symPair (i j : ℕ) : ℕ :=
  if i ≤ j then i * 10 - i * (i + 1) / 2 + j
  else j * 10 - j * (j + 1) / 2 + i

def symIdx (r : ℕ) : ℕ := symPair (r / 10) (r % 10)

def symRep : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4
  | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 9
  | 10 => 11 | 11 => 12 | 12 => 13 | 13 => 14 | 14 => 15
  | 15 => 16 | 16 => 17 | 17 => 18 | 18 => 19
  | 19 => 22 | 20 => 23 | 21 => 24 | 22 => 25 | 23 => 26
  | 24 => 27 | 25 => 28 | 26 => 29
  | 27 => 33 | 28 => 34 | 29 => 35 | 30 => 36 | 31 => 37
  | 32 => 38 | 33 => 39
  | 34 => 44 | 35 => 45 | 36 => 46 | 37 => 47 | 38 => 48 | 39 => 49
  | 40 => 55 | 41 => 56 | 42 => 57 | 43 => 58 | 44 => 59
  | 45 => 66 | 46 => 67 | 47 => 68 | 48 => 69
  | 49 => 77 | 50 => 78 | 51 => 79
  | 52 => 88 | 53 => 89
  | 54 => 99
  | _ => 0

def symWt (t : ℕ) : ℤ :=
  let r := symRep t
  if r / 10 == r % 10 then 1 else 2

def shiftInt (w : ℕ) : ℤ → ℤ
  | .ofNat n => .ofNat (n <<< w)
  | .negSucc n => Int.negOfNat ((n + 1) <<< w)

def codeAux (w : ℕ) (f : ℕ → ℤ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | n + 1, acc => codeAux w f n (shiftInt w acc + f n)

def code55 (w : ℕ) (f : ℕ → ℤ) : ℤ := codeAux w f 55 0
def half (w : ℕ) : ℤ := ↑(1 <<< (w - 1) : ℕ)
def bias55 (w : ℕ) : ℤ := code55 w (fun _ => half w)

def superZ (c : Four) : Tab := fun r s => c (r/10) (r%10) (s/10) (s%10)
def unSuper (a : Tab) : Four := fun i j u v => a (10*i+j) (10*u+v)

def ls := superZ L
def lsSym : Tab := fun t j => ls (symRep t) j
def xf : Tab := fun r k => leftF k (r/10) (r%10)
def yf : Tab := fun k r => rightF k (r/10) (r%10)

def productCodeSym (w : ℕ) (x : Tab) (y : ℕ → ℤ) (t : ℕ) : ℤ :=
  total 55 (fun k => symWt k * x (symRep t) (symRep k) * y k) + bias55 w

def productCode55 (w m : ℕ) (x : Tab) (y : ℕ → ℤ) (t : ℕ) : ℤ :=
  total m (fun k => x (symRep t) k * y k) + bias55 w

def decode55 (w : ℕ) (z : ℕ → ℕ) : Tab := fun i j => pack w (z (symIdx i)) (symIdx j)

def within (e : ℕ) (x : ℤ) := decide (x.natAbs ≤ 1 <<< e)

def rowTest55 (w e : ℕ) (y : Tab) (yc : ℕ → ℤ) (i : ℕ) : Bool :=
  (code55 w (fun t => y i (symRep t)) == yc i) && every 55 (fun t => within e (y i (symRep t)))

def multTestSym (w e : ℕ) (x : Tab) (yc : ℕ → ℤ) (z : ℕ → ℕ) (t : ℕ) : Bool :=
  (productCodeSym w x yc t == (↑(z t) : ℤ)) && every 55 (fun k => within e (x (symRep t) (symRep k)))

def multTest55 (w m e : ℕ) (x : Tab) (yc : ℕ → ℤ) (z : ℕ → ℕ) (t : ℕ) : Bool :=
  (productCode55 w m x yc t == (↑(z t) : ℤ)) && every m (fun k => within e (x (symRep t) k))

end QCh
