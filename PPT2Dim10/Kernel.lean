module

public import Mathlib.Data.Int.Basic

@[expose] public section

namespace QCh

abbrev Tab := ℕ → ℕ → ℤ

def every : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && every n f

def total : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => f n + total n f

def eqT (m n : ℕ) (a b : Tab) : Bool :=
  every m fun i => every n fun j => a i j == b i j

def border (a : Tab) (i j k : ℕ) : ℤ :=
  a i i * a j k - a j i * a i k

def step (a : Tab) (p : ℤ) (i j k : ℕ) : ℤ :=
  border a i j k / p

def pivot (a : Tab) (p : ℤ) (i : ℕ) : Bool :=
  decide (0 < a i i) && every i fun j => every i fun k => border a i j k % p == 0

def ck : ℕ → ℕ → Tab → ℤ → Bool
  | 0, _, _, _ => true
  | n+1, m, a, p =>
    if m == 0 then true else
    pivot a p n && ck n (m-1) (step a p n) (a n n) &&
    (if m < n+1 then ck n m a p else true)

theorem splitCk {n m : ℕ} {a : Tab} {p : ℤ} (h : pivot a p n = true)
    (l : ck n m (step a p n) (a n n) = true) (r : ck n (m+1) a p = true) :
    ck (n+1) (m+1) a p = true := by
  simp [ck, h, l, r]
end QCh
