module

public import RSWShuffling.SameTopNoncomm
public import RSWShuffling.TripleIrrational
public import RSWShuffling.FourAltDisc
public import RSWShuffling.FourIrrational

@[expose] public section

/-!
# Non-Vacuity Controls for Main Theorems 1 through 4

This module provides concrete small-`n` witnesses demonstrating that every hypothesis of
Theorems 1, 2, 3, and 4 is non-vacuously inhabited, including:
- commuting hook pair `(3, 1)` and `(2, 1, 1)` at `n = 4`;
- commuting matching pair `(2, 2)` and `(2, 1, 1)` at `n = 4`;
- noncommuting mixed/matching pair `(3, 2)` and `(2, 2, 1)` at `n = 5` with explicit
  noncommutativity on the ordered-pair representation `rhoOrd 5`;
- concrete irrational-spectrum witnesses in `(3, 2^k, 1^m)` at `n = 5, 6, 7, 13` (including
  both the `Λ³ V₀` and `Λ² V₀` sectors);
- concrete irrational-spectrum witnesses in `(4, 2^k, 1^m)` at `n = 6, 7, 18`, showing that
  at `(k, m) = (3, 8)` (`n = 18`), `F_fourSym 18 3 = 852^2` is a perfect square matching the
  divisor criterion while `nu_{(4, 2^3, 1^8)}` still has an irrational eigenvalue via Theorem 3(c);
- concrete non-integral spectrum witness `(4, 2, 1)` (`n = 7`, `F_fourSym 7 1 = 12025`, non-square)
  via Theorem 4.
-/

namespace RSWShuffling

/-- Non-vacuity control for Theorem 1 (hook commuting case):
at `n = 4`, `(3, 1)` and `(2, 1, 1)` are distinct nontrivial hooks and commute in `ℂ[S_4]`. -/
theorem nonvacuity_comm_hooks_4 :
    let lam := hookPartition 4 3 (by decide) (by decide)
    let gam := hookPartition 4 2 (by decide) (by decide)
    lam ≠ gam ∧ IsNontrivial lam ∧ IsNontrivial gam ∧
      nu ℂ lam * nu ℂ gam = nu ℂ gam * nu ℂ lam := by
  intro lam gam
  have hne : lam ≠ gam := by
    intro h
    have hc := congrArg (fun p : Nat.Partition 4 => p.parts.count 3) h
    simp [lam, gam, hookPartition] at hc
  have hlam : IsNontrivial lam := by
    refine ⟨?_, ?_⟩
    · intro h
      have hc := congrArg (fun p : Nat.Partition 4 => p.parts.count 4) h
      simp [lam, hookPartition, Nat.Partition.indiscrete_parts] at hc
    · intro h
      have hc := congrArg (fun p : Nat.Partition 4 => p.parts.count 3) h
      simp [lam, hookPartition, discretePartition] at hc
  have hgam : IsNontrivial gam := by
    refine ⟨?_, ?_⟩
    · intro h
      have hc := congrArg (fun p : Nat.Partition 4 => p.parts.count 4) h
      simp [gam, hookPartition, Nat.Partition.indiscrete_parts] at hc
    · intro h
      have hc := congrArg (fun p : Nat.Partition 4 => p.parts.count 2) h
      simp [gam, hookPartition, discretePartition] at hc
  have hH1 : IsHook lam := (isHook_iff_exists (by decide) lam).mpr ⟨3, by decide, by decide, rfl⟩
  have hH2 : IsHook gam := (isHook_iff_exists (by decide) gam).mpr ⟨2, by decide, by decide, rfl⟩
  have hcomm := (theorem_1_commutativity_classification (by decide) lam gam hne hlam hgam).1.mpr
    (Or.inl ⟨hH1, hH2⟩)
  exact ⟨hne, hlam, hgam, hcomm⟩

/-- Non-vacuity control for Theorem 1 (matching commuting case):
at `n = 4`, `(2, 2)` and `(2, 1, 1)` are distinct nontrivial matching types and commute in `ℂ[S_4]`. -/
theorem nonvacuity_comm_matchings_4 :
    let lam := matchingPartition 4 2 (by decide)
    let gam := matchingPartition 4 1 (by decide)
    lam ≠ gam ∧ IsNontrivial lam ∧ IsNontrivial gam ∧
      nu ℂ lam * nu ℂ gam = nu ℂ gam * nu ℂ lam := by
  intro lam gam
  have hne : lam ≠ gam := by
    intro h
    have hc := congrArg (fun p : Nat.Partition 4 => p.parts.count 2) h
    simp [lam, gam, matchingPartition] at hc
  have hlam : IsNontrivial lam := by
    refine ⟨?_, ?_⟩
    · intro h
      have hc := congrArg (fun p : Nat.Partition 4 => p.parts.count 4) h
      simp [lam, matchingPartition, Nat.Partition.indiscrete_parts] at hc
    · intro h
      have hc := congrArg (fun p : Nat.Partition 4 => p.parts.count 2) h
      simp [lam, matchingPartition, discretePartition] at hc
  have hgam : IsNontrivial gam := by
    refine ⟨?_, ?_⟩
    · intro h
      have hc := congrArg (fun p : Nat.Partition 4 => p.parts.count 4) h
      simp [gam, matchingPartition, Nat.Partition.indiscrete_parts] at hc
    · intro h
      have hc := congrArg (fun p : Nat.Partition 4 => p.parts.count 2) h
      simp [gam, matchingPartition, discretePartition] at hc
  have hM1 : HasPartsLeTwo lam := (hasPartsLeTwo_iff_exists lam).mpr ⟨2, by decide, rfl⟩
  have hM2 : HasPartsLeTwo gam := (hasPartsLeTwo_iff_exists gam).mpr ⟨1, by decide, rfl⟩
  have hcomm := (theorem_1_commutativity_classification (by decide) lam gam hne hlam hgam).1.mpr
    (Or.inr ⟨hM1, hM2⟩)
  exact ⟨hne, hlam, hgam, hcomm⟩

/-- Non-vacuity control for Theorem 1 (noncommuting case):
at `n = 5`, `(3, 2)` and `(2, 2, 1)` are distinct nontrivial partitions that fail to commute
both in `ℂ[S_5]` and already on the ordered-pair representation `rhoOrd 5`. -/
theorem nonvacuity_noncomm_5 :
    let lam := tripleFamilyPartition 1 0
    let gam := matchingPartition 5 2 (by decide)
    lam ≠ gam ∧ IsNontrivial lam ∧ IsNontrivial gam ∧
      nu ℂ lam * nu ℂ gam ≠ nu ℂ gam * nu ℂ lam ∧
      evalRep (rhoOrd 5) (nu ℝ lam) * evalRep (rhoOrd 5) (nu ℝ gam) ≠
        evalRep (rhoOrd 5) (nu ℝ gam) * evalRep (rhoOrd 5) (nu ℝ lam) := by
  intro lam gam
  have hne : lam ≠ gam := by
    intro h
    have hc := congrArg (fun p : Nat.Partition 5 => p.parts.count 3) h
    simp [lam, gam, tripleFamilyPartition, matchingPartition] at hc
  have hlam : IsNontrivial lam := by
    refine ⟨?_, ?_⟩
    · intro h
      have hc := congrArg (fun p : Nat.Partition 5 => p.parts.count 5) h
      simp [lam, tripleFamilyPartition, Nat.Partition.indiscrete_parts] at hc
    · intro h
      have hc := congrArg (fun p : Nat.Partition 5 => p.parts.count 3) h
      simp [lam, tripleFamilyPartition, discretePartition] at hc
  have hgam : IsNontrivial gam := by
    refine ⟨?_, ?_⟩
    · intro h
      have hc := congrArg (fun p : Nat.Partition 5 => p.parts.count 5) h
      simp [gam, matchingPartition, Nat.Partition.indiscrete_parts] at hc
    · intro h
      have hc := congrArg (fun p : Nat.Partition 5 => p.parts.count 2) h
      simp [gam, matchingPartition, discretePartition] at hc
  have hnotH : ¬ IsHook lam := by
    intro h
    unfold IsHook at h
    have hcard : (lam.parts.filter (1 < ·)).card = 2 := by
      simp [lam, tripleFamilyPartition, Multiset.filter_singleton]
    omega
  have hnot2 : ¬ HasPartsLeTwo lam := by
    intro h
    have hmem : 3 ∈ lam.parts := by simp [lam, tripleFamilyPartition]
    have hle := h 3 hmem
    omega
  have hnot : ¬ ((IsHook lam ∧ IsHook gam) ∨ (HasPartsLeTwo lam ∧ HasPartsLeTwo gam)) := by
    rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact hnotH h1
    · exact hnot2 h1
  have hthm := theorem_1_commutativity_classification (by decide) lam gam hne hlam hgam
  refine ⟨hne, hlam, hgam, fun hcomm => hnot (hthm.1.mp hcomm), hthm.2 hnot⟩

/-- Non-vacuity control for Theorem 2:
concrete irrational eigenvalues for `(3, 2)` (`n = 5`), `(3, 2, 1)` (`n = 6`),
`(3, 2, 1^2)` (`n = 7`, with two distinct irrational eigenvalues on `Λ³ V₀`),
and `(3, 2, 1^8)` (`n = 13`, with two distinct irrational eigenvalues on `Λ² V₀`). -/
theorem nonvacuity_triple_small :
    HasIrrationalEigenvalue (tripleFamilyPartition 1 0) ∧
    HasIrrationalEigenvalue (tripleFamilyPartition 1 1) ∧
    (∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧ Irrational μ₁ ∧ Irrational μ₂ ∧
      (∃ w₁ : AltVec (5 + 2) 3, w₁ ≠ 0 ∧ projAlt (5 + 2) 2 w₁ = w₁ ∧
        evalRep (rhoAlt (5 + 2) 3) (nu ℝ (tripleFamilyPartition 1 2)) w₁ = μ₁ • w₁) ∧
      (∃ w₂ : AltVec (5 + 2) 3, w₂ ≠ 0 ∧ projAlt (5 + 2) 2 w₂ = w₂ ∧
        evalRep (rhoAlt (5 + 2) 3) (nu ℝ (tripleFamilyPartition 1 2)) w₂ = μ₂ • w₂)) ∧
    (∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧ Irrational μ₁ ∧ Irrational μ₂ ∧
      (∃ w₁ : AltVec (3 + 2 * 1 + 8) 2, w₁ ≠ 0 ∧ projAlt (3 + 2 * 1 + 8) 1 w₁ = w₁ ∧
        evalRep (rhoAlt (3 + 2 * 1 + 8) 2) (nu ℝ (tripleFamilyPartition 1 8)) w₁ = μ₁ • w₁) ∧
      (∃ w₂ : AltVec (3 + 2 * 1 + 8) 2, w₂ ≠ 0 ∧ projAlt (3 + 2 * 1 + 8) 1 w₂ = w₂ ∧
        evalRep (rhoAlt (3 + 2 * 1 + 8) 2) (nu ℝ (tripleFamilyPartition 1 8)) w₂ = μ₂ • w₂)) :=
  ⟨theorem_2_triple_irrational.1 1 0 (by decide),
   theorem_2_triple_irrational.1 1 1 (by decide),
   theorem_2_triple_irrational.2.1 2 (by decide) (by decide) (by decide),
   theorem_2_triple_irrational.2.2 8 (Or.inr (Or.inr rfl))⟩

/-- Non-vacuity control for Theorem 3:
concrete irrational eigenvalues for `(4, 2)` (`m = 0`), `(4, 2, 1)` (`m = 1`),
and `(4, 2^3, 1^8)` (`n = 18`, `t = 1` affine ray, where `F_fourSym 18 3 = 852^2` is a square). -/
theorem nonvacuity_four_small :
    HasIrrationalEigenvalue (fourFamilyPartition 1 0) ∧
    HasIrrationalEigenvalue (fourFamilyPartition 1 1) ∧
    HasIrrationalEigenvalue (fourFamilyPartition 3 8) ∧
    IsSquare (F_fourSym 18 3) :=
  ⟨(theorem_3_four_irrational.1 1 (by decide)).1,
   (theorem_3_four_irrational.1 1 (by decide)).2,
   theorem_3_four_irrational.2.2 1 (by decide),
   ⟨852, by norm_num [F_fourSym]⟩⟩

/-- Non-vacuity control for Theorem 4:
`(1, 1)` belongs to `fourAdmissiblePairs 7`, `F_fourSym 7 1 = 12025` is not a square so
`(4, 2, 1)` does not have integral spectrum, and `(n, k) = (18, 3)` satisfies the exact
divisor-pair criterion with `(u, v) = (1800, 197568)`. -/
theorem nonvacuity_four_density :
    (1, 1) ∈ fourAdmissiblePairs 7 ∧
    ¬ HasIntegralSpectrum (fourFamilyPartition 1 1) ∧
    (0 < 1800 ∧ 1800 < 197568 ∧ 1800 * 197568 = C_four 18 ∧
      4 * (a0_four 18) ^ 2 * 3 + 2 * b0_four 18 + 1800 = 197568 ∧
      (2 * a0_four 18) ∣ (1800 + 197568)) := by
  refine ⟨by simp [fourAdmissiblePairs], ?_, by norm_num, by norm_num,
    by norm_num [C_four], by norm_num [a0_four, b0_four], ⟨852, by norm_num [a0_four]⟩⟩
  intro hint
  have hsq : IsSquare (F_fourSym 7 1) := theorem_4_four_density_one.1 1 1 (by decide) hint
  rcases hsq with ⟨r, hr⟩
  have hval : F_fourSym 7 1 = 12025 := by norm_num [F_fourSym]
  rw [hval] at hr
  have h1 : 109 < r := by nlinarith
  have h2 : r < 110 := by nlinarith
  omega

end RSWShuffling
