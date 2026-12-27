module

public import CsirmazIngleton

/-!
# Stabilization strictly enlarges the Ingleton region of a fair bit

This module proves the five theorems matching `Challenge.lean`, backed by the
complete `CsirmazIngleton` library formalizing
[the manuscript](https://doi.org/10.5281/zenodo.24988103).
-/

@[expose] public section

open CsirmazConj3 CsirmazConj2Z0

/-- Theorem 1 (Core Analytical Inequality on `W_{1/2}`): Every `(x, y, z) ∈ W_half` satisfies
`(1 - x)^2 * (1 - y)^2 ≤ 4 * Real.log 2 * (x + y + 2 * z - 1)`. -/
theorem csirmaz_conj3_ineq :
    ∀ p ∈ W_half, (1 - p.1) ^ 2 * (1 - p.2.1) ^ 2 ≤
      4 * Real.log 2 * (p.1 + p.2.1 + 2 * p.2.2 - 1) :=
  CsirmazConj3.csirmaz_conj3_ineq

/-- Theorem 1 (Midpoint Lower Bound): Any `(1/2, 1/2, z) ∈ W_{1/2}` satisfies
`1 / (128 * Real.log 2) ≤ z`. -/
theorem csirmaz_midpoint_lower_bound {z : ℝ} (hz : ((2 : ℝ)⁻¹, (2 : ℝ)⁻¹, z) ∈ W_half) :
    1 / (128 * Real.log 2) ≤ z :=
  CsirmazConj3.csirmaz_midpoint_lower_bound hz

/-- Theorem 1 (Two-Copy Stabilized Witness): The midpoint `(1/2, 1/2, 0)` belongs to the
stabilized Ingleton region `W_{1/2}^*`. -/
theorem midpoint_mem_W_half_stab :
    ((2 : ℝ)⁻¹, (2 : ℝ)⁻¹, (0 : ℝ)) ∈ W_half_stab :=
  CsirmazConj3.midpoint_mem_W_half_stab

/-- Theorem 1 (Csirmaz-Csirmaz Conjecture 3): Stabilization strictly enlarges the Ingleton
region of the fair bit (`p = 1/2`), i.e. `W_{1/2} ⊂ W_{1/2}^*`. -/
theorem csirmaz_conj3 :
    W_half ⊂ W_half_stab :=
  CsirmazConj3.csirmaz_conj3

/-- Exact `z = 0` boundary sufficiency inside `W_{1/2}` and exact Binary-`C` face inequality
toward Conjecture 2. -/
theorem csirmaz_z0_boundary_and_binary_face :
    (∀ {α β : ℝ}, (2 : ℝ)⁻¹ ≤ α → α ≤ 1 → (2 : ℝ)⁻¹ ≤ β → β ≤ 1 → (2 : ℝ)⁻¹ ≤ α * β →
      (f_bits β, f_bits α, (0 : ℝ)) ∈ W_half) ∧
    (∀ {p U1 U2 α β : ℝ}, 0 ≤ p → p ≤ 1 → 0 ≤ U1 → U1 ≤ U2 → U2 ≤ 1 →
      p * U2 + (1 - p) * U1 = (2 : ℝ)⁻¹ →
      (2 : ℝ)⁻¹ ≤ α → α ≤ 1 → (2 : ℝ)⁻¹ ≤ β → β ≤ 1 →
      f_nat β = p * Real.binEntropy U2 + (1 - p) * Real.binEntropy U1 →
      f_nat α = (U2 - U1) * Real.binEntropy p →
      (2 : ℝ)⁻¹ ≤ α * β) :=
  ⟨fun hα0 hα1 hβ0 hβ1 hprod => CsirmazConj2Z0.z0_sufficiency hα0 hα1 hβ0 hβ1 hprod,
   fun hp0 hp1 hU1 hU12 hU2 hmean hα0 hα1 hβ0 hβ1 hx hy =>
     CsirmazConj2Z0.binary_face_ineq hp0 hp1 hU1 hU12 hU2 hmean hα0 hα1 hβ0 hβ1 hx hy⟩

#print axioms _root_.csirmaz_conj3_ineq
#print axioms _root_.csirmaz_midpoint_lower_bound
#print axioms _root_.midpoint_mem_W_half_stab
#print axioms _root_.csirmaz_conj3
#print axioms _root_.csirmaz_z0_boundary_and_binary_face
