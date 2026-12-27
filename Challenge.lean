module

public import Mathlib.Tactic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Expected Internal-Equilibrium Density Monotonicity in Random Evolutionary Games

Challenge interface for the Legendre quartic inequality and strict monotonicity of
the Duong-Han closed-form expected internal-equilibrium density in two-strategy
Gaussian evolutionary games (Zenodo DOI 10.5281/zenodo.25023328).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

open DuongHan

set_option warn.sorry false

/-- Strict quartic Legendre inequality `L_{n+1}(x) > 0` for every `n : ℕ` and `x > 1`. -/
theorem duong_han_legendre_quartic (n : ℕ) {x : ℝ} (hx : 1 < x) :
    0 < L ((n : ℝ)+1) (P (n+2) x) (P (n+1) x) (P n x) := by sorry

/-- Exact Eq. (35) identification of the scaled squared density on `(0, 1)`. -/
theorem duong_han_scaled_density_sq_eq35 (n : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    scaledDensitySq n t = (2*((n : ℝ)+1)/(1-t^2))^2 -
      (((n : ℝ)+1)/t*(xOf t-P n (xOf t)/P (n+1) (xOf t)))^2 := by sorry

/-- Exact closed-form evaluation of `f_{n+2}(1)`. -/
theorem duong_han_density_at_one (n : ℕ) :
    density n 1 = ((n : ℝ)+1)/(2*Real.pi*Real.sqrt (2*(n : ℝ)+1)) := by sorry

/-- Reciprocal symmetry `f_{n+2}(t) = t^{-2} f_{n+2}(1/t)` for `t > 1`. -/
theorem duong_han_density_reciprocal (n : ℕ) {t : ℝ} (ht : 1 < t) :
    density n t = t⁻¹ ^ 2 * density n (1/t) := by sorry

/-- Strict monotonicity in player count `d = n + 2` of the Duong-Han density at every `t > 0`. -/
theorem duong_han_density_strictMono {t : ℝ} (ht : 0 < t) :
    StrictMono (fun n => density n t) := by sorry
