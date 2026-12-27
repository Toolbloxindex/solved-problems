module

public import Mathlib.Tactic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace DuongHan

noncomputable section

/-- Legendre polynomials evaluated at x, normalized by P₀ = 1 and P₁ = x. -/
def P : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => ((2*((n : ℝ)+1)+1)*x*P (n+1) x - ((n : ℝ)+1)*P n x)/((n : ℝ)+2)

def L (d next current previous : ℝ) : ℝ :=
  (2*d+1)*current^4 - previous^2*((2*d-1)*next^2 + 2*current^2)

def H (n : ℕ) (x : ℝ) :=
  ((n : ℝ)+1)^2 * (P (n+1) x^2 + P n x^2 - 2*x*P (n+1) x*P n x)

def xOf (t : ℝ) := (1+t^2)/(1-t^2)

/-- This is (2πf)^2 on 0 < t < 1, with n+2 the number of players. -/
def scaledDensitySq (n : ℕ) (t : ℝ) :=
  -H n (xOf t) / (t^2 * P (n+1) (xOf t)^2)

def atOne (n : ℕ) : ℝ := ((n : ℝ)+1) / Real.sqrt (2*(n : ℝ)+1)

/-- Duong and Han's pointwise density formula, with n+2 the number of players.
The identification with the expected Gaussian root count is the written Kac-Rice argument. -/
def density (n : ℕ) (t : ℝ) : ℝ :=
  if t < 1 then Real.sqrt (scaledDensitySq n t)/(2*Real.pi)
  else if t = 1 then atOne n/(2*Real.pi)
  else Real.sqrt (scaledDensitySq n (1/t))/(2*Real.pi)/t^2

end

end DuongHan
