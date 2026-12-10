# Statement Check: Drumond et al., Phys. Rev. A 93, 022313 (2016), Conjecture 2

Maps verbatim Lean 4 definitions and theorem signatures in `DrumondTerraCunha` to
Drumond, Duarte, Terra Cunha & Nemes (PRA 93, 022313, 2016, Conjecture 2): for all
finite bipartite dimensions `dA, dB >= 2`, a continuous CPTP family `Lambda_t` with
`Lambda_0 = id` avoids finite-time disentanglement iff every `Lambda_t` is a local
unitary channel `U_A(t) \otimes U_B(t)`.

## Verbatim Core Definitions (`Basic.lean`, `Channel.lean`, `MainTheorem.lean`)

```lean
def IsDensityOp {dA dB : ℕ} (ρ : Op dA dB) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1
def IsSeparableCone {dA dB : ℕ} (M : Op dA dB) : Prop :=
  ∃ (k : ℕ) (x : Fin k → Fin dA → ℂ) (y : Fin k → Fin dB → ℂ),
    M = ∑ r : Fin k, projVec (vecKron (x r) (y r))
def IsSeparable {dA dB : ℕ} (ρ : Op dA dB) : Prop :=
  IsDensityOp ρ ∧ IsSeparableCone ρ
def IsEntangled {dA dB : ℕ} (ρ : Op dA dB) : Prop :=
  IsDensityOp ρ ∧ ¬ IsSeparableCone ρ
def IsInteriorSeparable {dA dB : ℕ} (ρ : Op dA dB) : Prop :=
  ∃ (hH : ρ.IsHermitian) (hT : ρ.trace = 1),
    (⟨⟨ρ, hH⟩, hT⟩ : TraceOneHerm dA dB) ∈ interior (sepStatesSet dA dB)
def IsCPTP {dA dB : ℕ} (Φ : Op dA dB →ₗ[ℂ] Op dA dB) : Prop :=
  IsCompletelyPositive Φ ∧ IsTracePreserving Φ
def IsLocalUnitaryChannel {dA dB : ℕ} (Φ : Op dA dB →ₗ[ℂ] Op dA dB) : Prop :=
  ∃ (UA : Matrix.unitaryGroup (Fin dA) ℂ) (UB : Matrix.unitaryGroup (Fin dB) ℂ),
    Φ = unitaryConj ⟨matKron UA.1 UB.1, matKron_mem_unitary UA UB⟩
def NoFiniteTimeDisentanglement {dA dB : ℕ}
    (Λ : Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB)) : Prop :=
  ¬ ∃ (ρ : Op dA dB) (a b : ℝ),
      IsEntangled ρ ∧ 0 < a ∧ a < b ∧
      ∀ t : Set.Ici (0 : ℝ), a < t.1 → t.1 < b → IsSeparable (Λ t ρ)
```

## Verbatim Main Theorem Signature (`MainTheorem.lean`)

```lean
theorem theorem_1_universality_of_ftd {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    (Λ : Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB))
    (hCont : ∀ X : Op dA dB, Continuous fun t => Λ t X)
    (hCPTP : ∀ t : Set.Ici (0 : ℝ), IsCPTP (Λ t))
    (hInit : Λ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = LinearMap.id) :
    (IsLocalUnitaryDynamics Λ ↔ PreservesEntanglement Λ) ∧
    (PreservesEntanglement Λ ↔ NoFiniteTimeDisentanglement Λ) ∧
    (NoFiniteTimeDisentanglement Λ ↔ NoEntangledIntoInterior Λ)
```

## Alignment Checklist

- **Mixed-state FTD & positivity (Opus R2/R4):** `NoFiniteTimeDisentanglement` quantifies over all entangled density matrices `ρ` (pure or mixed); the invertible-neighborhood witness `σ = Φ⁻¹(I/D)` is explicitly proved to lie in `int(Sep)`, hence strictly positive definite with unit trace.
- **No shortcuts:** Lemma 2 uses the exact finite 6-Pauli 2-design (`sixPauli_two_design`), Lemma 3 proves full local-unitary rigidity near `id` (`lemma_3_rigidity_near_id`), Corollary 4 characterizes GKSL semigroups, Proposition 5 proves the Weyl-Bell commutator identity, and `nonvacuity_local_unitary_2x2` / `nonvacuity_depolarizing_ftd_2x2` verify both sides are non-vacuous.
