module

public import PPT2Dim10.Kernel

@[expose] public section

namespace QCh

def psd : ℕ → Tab → ℤ → Bool
  | 0, _, _ => true
  | n+1, a, p =>
    if a n n == 0 then
      (every n fun i => a i n == 0) && psd n a p
    else pivot a p n && psd n (step a p n) (a n n)

def sym (n : ℕ) (a : Tab) := eqT n n a (fun i j => a j i)
def isPSD (a : Tab) := sym 10 a && psd 10 a 1

abbrev Four := ℕ → ℕ → ℕ → ℕ → ℤ

def check4 (f : ℕ → ℕ → ℕ → ℕ → Bool) :=
  every 10 fun i => every 10 fun j => every 10 fun a => every 10 fun b => f i j a b

def pairCheck (f : ℕ → ℕ → ℕ → ℕ → Bool) (i : ℕ) :=
  every (i+1) fun j => every 10 fun a => every (a+1) fun b => f i j a b

def toFour (c : Tab) : Four := fun i j a b => c (10*i+a) (10*j+b)

def kronZ (x y : Tab) : Four := fun i j a b => x i j * y a b

def compose (x y : Four) : Four := fun i j a b =>
  total 10 fun u => total 10 fun v => x i j u v * y u v a b

def gramZ (n : ℕ) (x : Tab) : Tab := fun i j => total n fun k => x k i * x k j

def trZ (c : Four) (x : Tab) : Tab := fun i j =>
  total 10 fun a => total 10 fun b => c i j a b * x a b

def pack (width row j : ℕ) : ℤ :=
  (↑((row >>> (width*j)) % (2^width)) : ℤ) - ↑(2^(width-1) : ℕ)

def mulZ (x y : Tab) : Tab := fun i j => total 10 fun k => x i k * y k j
def diagZ (c : ℤ) : Tab := fun i j => if i == j then c else 0
end QCh
