module

public import PPT2Dim10.Factors

@[expose] public section

namespace QCh

def code (w : ℕ) (f : ℕ → ℤ) := total 100 fun j => f j * (↑((2^w : ℕ)^j) : ℤ)
def half (w : ℕ) : ℤ := ↑(2^(w-1) : ℕ)
def bias (w : ℕ) := code w (fun _ => half w)

def superZ (c : Four) : Tab := fun r s => c (r/10) (r%10) (s/10) (s%10)
def unSuper (a : Tab) : Four := fun i j u v => a (10*i+j) (10*u+v)

def ls := superZ L
def xf : Tab := fun r k => leftF k (r/10) (r%10)
def yf : Tab := fun k r => rightF k (r/10) (r%10)

def productCode (w m : ℕ) (x : Tab) (y : ℕ → ℤ) (i : ℕ) :=
  total m (fun k => x i k * y k) + bias w

def decode (w : ℕ) (z : ℕ → ℕ) : Tab := fun i j => pack w (z i) j

def within (e : ℕ) (x : ℤ) := decide (x.natAbs ≤ 2^e)
def rowTest (w e : ℕ) (y : Tab) (yc : ℕ → ℤ) (i : ℕ) :=
  (code w (y i) == yc i) && every 100 (fun j => within e (y i j))
def multTest (w m e : ℕ) (x : Tab) (yc : ℕ → ℤ) (z : ℕ → ℕ) (i : ℕ) :=
  (productCode w m x yc i == (↑(z i) : ℤ)) && every m (fun j => within e (x i j))

end QCh
