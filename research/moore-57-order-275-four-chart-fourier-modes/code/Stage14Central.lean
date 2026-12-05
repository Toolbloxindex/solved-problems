-- SPDX-License-Identifier: Apache-2.0
import Std

namespace Moore57Stage14

def cube (x : Fin 5) : Fin 5 := x * x * x

theorem cube_injective : ∀ x y : Fin 5, cube x = cube y → x = y := by decide

theorem shifted_square_moment : ∀ a b h : Fin 5,
    let g := fun s : Fin 5 => a * cube s + b * s + h
    let f := fun s : Fin 5 => g s * g s
    f 0 + f 1 + f 2 + f 3 + f 4 = 0 - 2 * a * b := by decide

theorem rank_one_scalar : ∀ lam x : Fin 5, lam * x * x = 0 → lam * x = 0 := by decide

theorem four_coefficients_isotropic : (1 : Fin 5) * 1 + 2 * 2 + 3 * 3 + 4 * 4 = 0 := by decide

#print axioms cube_injective
#print axioms shifted_square_moment
#print axioms rank_one_scalar
#print axioms four_coefficients_isotropic

end Moore57Stage14
