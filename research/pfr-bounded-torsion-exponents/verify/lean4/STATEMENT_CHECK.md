# Statement Check: Polynomial Freiman-Ruzsa for Bounded-Torsion Abelian Groups (`PFRTorsion`)

Target: Bounded-torsion Polynomial Freiman-Ruzsa (PFR) prime-factorization theorem (`Theorem 1`), matching `O(log m)` / `Omega(log m)` `2`-group bounds (`Corollary 1.1`), unconditional `O(p^2)` odd-torsion PFR with explicit `F_3^n` covering bound `3 * K^33` (`Theorem 2`), and unified `O(m^2)` torsion bound for every `m >= 2` (`Corollary 2.1`).

## Verbatim Lean 4 Declarations (`PFRTorsion`, standard axioms only)

```lean
structure Dist (α : Type*) [Fintype α] where
  p : α → ℝ; nonneg : ∀ x, 0 ≤ p x; sum_eq_one : ∑ x : α, p x = 1
noncomputable def H {α : Type*} [Fintype α] (X : Dist α) : ℝ := - ∑ x : α, X.p x * Real.logb 2 (X.p x)
noncomputable def ruzsaDist (X Y : Dist G) : ℝ := H (X.sub Y) - (1 / 2) * H X - (1 / 2) * H Y
noncomputable def multiDist {p : ℕ} (X : Fin p → Dist G) : ℝ :=
  H (Dist.sumPi X) - (1 / (p : ℝ)) * ∑ r : Fin p, H (X r)
def HasTorsion (m : ℕ) (G : Type*) [AddCommGroup G] : Prop := ∀ g : G, m • g = 0

structure OneSidedAdmissible {G : Type*} [AddCommGroup G] [Fintype G] (τ : Dist G → ℝ) : Prop where
  trans_inv : ∀ (X : Dist G) (g : G), τ (X.translate g) = τ X
  conv_bound : ∀ (X Y : Dist G), τ (X.conv Y) ≤ τ X + (1 / 2) * (H (X.conv Y) - H X)
  cond_bound : ∀ {ι : Type} [Fintype ι] (μ : Dist (G × ι)), condPenalty τ μ ≤ τ μ.fst + (1 / 2) * I_mut μ
structure TwoSidedAdmissible {G : Type*} [AddCommGroup G] [Fintype G] (τ : Dist G → ℝ) : Prop where
  trans_inv : ∀ (X : Dist G) (g : G), τ (X.translate g) = τ X
  cond_bound : ∀ {ι : Type} [Fintype ι] (μ : Dist (G × ι)), |condPenalty τ μ - τ μ.fst| ≤ (1 / 2) * I_mut μ

def ValidDiagBound.{u} (m : ℕ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ (G : Type u) [AddCommGroup G] [Fintype G], HasTorsion m G →
    ∀ (τ : Dist G → ℝ), TwoSidedAdmissible τ → ∀ (X : Dist G),
      ∃ H : AddSubgroup G, 2 * τ (Dist.uniformSubgroup H) ≤ 2 * τ X + B * ruzsaDist X X
def ValidSumBound.{u} (m : ℕ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ (G : Type u) [AddCommGroup G] [Fintype G], HasTorsion m G →
    ∀ (τ : Dist G → ℝ), TwoSidedAdmissible τ → ∀ (X : Dist G),
      ∃ H : AddSubgroup G, 2 * τ (Dist.uniformSubgroup H) ≤ 2 * τ X + B * ruzsaDist X X.neg

theorem theorem_1_prime_factorization.{u} {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {B₁ B₂ : ℝ} (hB₁ : ValidDiagBound.{u} m₁ B₁) (hB₂ : ValidDiagBound.{u} m₂ B₂) :
    ValidDiagBound.{u} (m₁ * m₂) (B₁ + B₂ + 2 + (bukhF (min m₁ m₂) : ℝ))
theorem corollary_two_groups_B2_eight.{u} {a : ℕ} (ha : 1 ≤ a) (hB₂ : ValidDiagBound.{u} 2 8) :
    ValidDiagBound.{u} (2 ^ a) (13 * (a : ℝ) - 5)
theorem theorem_2_odd_torsion_pfr.{u} {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p) :
    ValidDiagBound.{u} p (oddTorsionBound p) ∧ oddTorsionBound p ≤ 10 * (p : ℝ) ^ 2 - 12 * (p : ℝ) ∧
    oddTorsionBound p < 10 * (p : ℝ) ^ 2 ∧ ValidSumBound.{u} p (oddTorsionSumBound p) ∧
    1 + oddTorsionSumBound p < 10 * (p : ℝ) ^ 2
theorem corollary_f3_world_record.{u} :
    oddTorsionL 3 = 0 ∧ oddTorsionEta 3 = 1 / 24 ∧ oddTorsionBound 3 = 48 ∧ oddTorsionSumBound 3 = 32 ∧
    ValidDiagBound.{u} 3 48 ∧ ValidSumBound.{u} 3 32 ∧ (∀ (n : ℕ) (A : Finset (Fin n → ZMod 3))
      (_hA : A.Nonempty) (K : ℝ), 1 ≤ K → ((A + A).card : ℝ) ≤ K * (A.card : ℝ) →
      ∃ (H' : AddSubgroup (Fin n → ZMod 3)) (X : Finset (Fin n → ZMod 3)),
        (Dist.subgroupFinset H').card ≤ A.card ∧ (X.card : ℝ) ≤ 3 * K ^ (33 : ℝ) ∧ ∀ a ∈ A, ∃ x ∈ X, a - x ∈ H')
```

## Fidelity Map to Manuscript & External Hypothesis Boundary

- **Discrete entropy & Ruzsa calculus (`Entropy.lean`, `Ruzsa.lean`):** Pure finite-type `Dist` and base-2 Shannon entropy `H` prove Gibbs/KL nonnegativity, chain rule, submodularity, Ruzsa fibring identity, Ruzsa submodularity, Kaimonovich-Vershik-Madiman, homomorphism sum contraction, zero-multidistance subgroup characterization, entropic BSG with constant `1`, and Bukh self-dilate bounds `bukh_self_dilate` / `bukhF_closed_form` on arbitrary finite abelian groups.
- **Penalties, covering & ensemble (`PenaltyAndEnsemble.lean`):** Compactness attainment (`exists_min_phi`), Liao's KL penalty `tauA` (`tauA_twoSidedAdmissible`, `tauA_uniformSubgroup`), composition-series subgroup shrinking (`exists_shrunk_subgroup`), covering bridges (`covering_of_validDiagBound_diff`, `covering_of_validSumBound_add`, `covering_of_validDiagBound_add`), and the `G^N` chain-power ensemble lemma (`chain_power_ensemble`).
- **Theorem 1 & 2-groups (`Theorem1Factorization.lean`):** Unconditional 5-step proof of `theorem_1_prime_factorization`, `corollary_prime_power`, `corollary_prime_factorization`, `corollary_two_groups`, and matching lower bound `corollary_two_group_lower_bound` on `ZMod (2^(2*h))`. Covering corollaries `corollary_two_groups_B2_eight`, `corollary_two_groups_covering_diff` (`2 * K^(13a - 4)`), and `corollary_two_groups_covering_add` (`2 * K^(26a - 9)`) take Liao's `p = 2` bound `hB₂ : ValidDiagBound 2 8` as an explicit hypothesis.
- **Theorem 2 & unified torsion (`Theorem2OddTorsion.lean`):** Unconditional Latin-square multidistance chain rule, balanced dilate bound, and exact `Delta`-cancellation proving `theorem_2_odd_torsion_multi`, `theorem_2_odd_torsion_pfr`, `theorem_2_odd_torsion_covering`, `theorem_2_odd_prime_covering`, and `corollary_f3_world_record` (`3 * K^33` translates in `F_3^n`). `corollary_unified_all_torsion` takes `hB₂ : ValidDiagBound.{0} 2 8` explicitly and proves `B_m < 10 * m^2` (`< 5 * m^2` for composite `m`) and covering `<= m * K^(20 * m^2)` for all `m >= 2`.
