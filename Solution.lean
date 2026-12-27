module

public import DuongHan

/-!
# Expected Internal-Equilibrium Density Monotonicity in Random Evolutionary Games

Complete proofs of the five exported results from Zenodo DOI 10.5281/zenodo.25023328,
delegating to the `DuongHan` library.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open DuongHan

/-- Strict quartic Legendre inequality `L_{n+1}(x) > 0` for every `n : ℕ` and `x > 1`. -/
theorem duong_han_legendre_quartic (n : ℕ) {x : ℝ} (hx : 1 < x) :
    0 < L ((n : ℝ)+1) (P (n+2) x) (P (n+1) x) (P n x) :=
  DuongHan.legendre_quartic n hx

/-- Exact Eq. (35) identification of the scaled squared density on `(0, 1)`. -/
theorem duong_han_scaled_density_sq_eq35 (n : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    scaledDensitySq n t = (2*((n : ℝ)+1)/(1-t^2))^2 -
      (((n : ℝ)+1)/t*(xOf t-P n (xOf t)/P (n+1) (xOf t)))^2 :=
  DuongHan.scaledDensitySq_eq35 n ht ht1

/-- Exact closed-form evaluation of `f_{n+2}(1)`. -/
theorem duong_han_density_at_one (n : ℕ) :
    density n 1 = ((n : ℝ)+1)/(2*Real.pi*Real.sqrt (2*(n : ℝ)+1)) :=
  DuongHan.density_at_one n

/-- Reciprocal symmetry `f_{n+2}(t) = t^{-2} f_{n+2}(1/t)` for `t > 1`. -/
theorem duong_han_density_reciprocal (n : ℕ) {t : ℝ} (ht : 1 < t) :
    density n t = t⁻¹ ^ 2 * density n (1/t) :=
  DuongHan.density_reciprocal n ht

/-- Strict monotonicity in player count `d = n + 2` of the Duong-Han density at every `t > 0`. -/
theorem duong_han_density_strictMono {t : ℝ} (ht : 0 < t) :
    StrictMono (fun n => density n t) :=
  DuongHan.density_strictMono ht

#print axioms duong_han_legendre_quartic
#print axioms duong_han_scaled_density_sq_eq35
#print axioms duong_han_density_at_one
#print axioms duong_han_density_reciprocal
#print axioms duong_han_density_strictMono
