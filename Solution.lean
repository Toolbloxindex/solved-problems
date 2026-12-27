module

public import ChromaticZeros

/-!
# Chromatic and Antiferromagnetic Potts Zeros Below 3.67(Δ - 1) and Below 5.94 for Subcubic Graphs

Top-level proofs for Theorems 1 and 2 and Corollary 1 of
[the manuscript](https://doi.org/10.5281/zenodo.25403100), delegating directly
to the complete `ChromaticZeros` library.
-/

@[expose] public section

open ChromaticZeros

/-- Theorem 1(i) (Weighted general bound): for any finite simple graph `G` with
antiferromagnetic Potts weights `p_e ∈ [0, 1]` and any `q ∈ ℂ \ {0}` with
`|q| ≥ (367/100) * D`, we have `Z_G(q) ≠ 0`. -/
theorem chromatic_zeros_weighted_general {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    {q : ℂ} (hq : q ≠ 0) (hr : (367 / 100 : ℝ) * weightedRemDeg G p ≤ ‖q‖) :
    pottsZ G p q ≠ 0 :=
  thm_weighted_general hp hq hr

/-- Theorem 1(ii) (Weighted triangle-free bound): for any finite triangle-free simple graph `G`
with antiferromagnetic Potts weights `p_e ∈ [0, 1]` and any `q ∈ ℂ \ {0}` with
`|q| ≥ (365/100) * max(D, 6 * p_*)`, we have `Z_G(q) ≠ 0`. -/
theorem chromatic_zeros_weighted_triangle_free {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    (htri : IsTriangleFree G) {q : ℂ} (hq : q ≠ 0)
    (hr : (365 / 100 : ℝ) * max (weightedRemDeg G p) (6 * maxEdgeWeight G p) ≤ ‖q‖) :
    pottsZ G p q ≠ 0 :=
  thm_weighted_triangle_free hp htri hq hr

/-- Theorem 2 (Small-degree exterior bounds): for every finite simple graph `G` of maximum
degree at most `Δ ∈ {3, 4, 5, 6}` and all antiferromagnetic Potts weights `p_e ∈ [0, 1]`,
`Z_G(q) ≠ 0` throughout `|q| ≥ ρ_Δ` with `ρ_3 = 297/50`, `ρ_4 = 963/100`, `ρ_5 = 333/25`,
and `ρ_6 = 1699/100`. -/
theorem chromatic_zeros_small_degree_bounds {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p) {q : ℂ} :
    (HasMaxDegLe G 3 → (297 / 50 : ℝ) ≤ ‖q‖ → pottsZ G p q ≠ 0) ∧
    (HasMaxDegLe G 4 → (963 / 100 : ℝ) ≤ ‖q‖ → pottsZ G p q ≠ 0) ∧
    (HasMaxDegLe G 5 → (333 / 25 : ℝ) ≤ ‖q‖ → pottsZ G p q ≠ 0) ∧
    (HasMaxDegLe G 6 → (1699 / 100 : ℝ) ≤ ‖q‖ → pottsZ G p q ≠ 0) :=
  ⟨fun hdeg hr => thm_small_delta3 hp hdeg hr,
   fun hdeg hr => thm_small_delta4 hp hdeg hr,
   fun hdeg hr => thm_small_delta5 hp hdeg hr,
   fun hdeg hr => thm_small_delta6 hp hdeg hr⟩

/-- Corollary 1 (Unconditional general degree bound): for every `Δ ≥ 3`, every finite simple
graph `G` of maximum degree `≤ Δ`, and all antiferromagnetic Potts weights `p_e ∈ [0, 1]`,
every complex zero `q` of `Z_G(q)` satisfies `|q| < (367/100) * (Δ - 1)`. -/
theorem chromatic_zeros_degree_general {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : HasMaxDegLe G Δ)
    {q : ℂ} (hzero : pottsZ G p q = 0) :
    ‖q‖ < (367 / 100 : ℝ) * ((Δ : ℝ) - 1) :=
  cor_deg_general hp hΔ hdeg hzero

/-- Corollary 1 (Unconditional triangle-free degree bound): for every `Δ ≥ 3`, every finite
triangle-free simple graph `G` of maximum degree `≤ Δ`, and all antiferromagnetic Potts
weights `p_e ∈ [0, 1]`, every complex zero `q` of `Z_G(q)` satisfies
`|q| < (365/100) * (Δ - 1)`. -/
theorem chromatic_zeros_degree_triangle_free {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    (htri : IsTriangleFree G) {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : HasMaxDegLe G Δ)
    {q : ℂ} (hzero : pottsZ G p q = 0) :
    ‖q‖ < (365 / 100 : ℝ) * ((Δ : ℝ) - 1) :=
  cor_deg_triangle_free hp htri hΔ hdeg hzero

/-- Corollary 1 (Subcubic threshold `|q| ≥ 6`): for every finite subcubic simple graph `G`
(`Δ ≤ 3`) and all antiferromagnetic Potts weights `p_e ∈ [0, 1]`, `Z_G(q) ≠ 0` whenever
`|q| ≥ 6`. -/
theorem chromatic_zeros_subcubic_six {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    (hdeg : HasMaxDegLe G 3) {q : ℂ} (hr : (6 : ℝ) ≤ ‖q‖) :
    pottsZ G p q ≠ 0 :=
  cor_subcubic_six hp hdeg hr

#print axioms chromatic_zeros_weighted_general
#print axioms chromatic_zeros_weighted_triangle_free
#print axioms chromatic_zeros_small_degree_bounds
#print axioms chromatic_zeros_degree_general
#print axioms chromatic_zeros_degree_triangle_free
#print axioms chromatic_zeros_subcubic_six
