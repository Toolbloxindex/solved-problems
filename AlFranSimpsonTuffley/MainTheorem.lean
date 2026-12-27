module

public import AlFranSimpsonTuffley.SmallCases
public import AlFranSimpsonTuffley.Reduction

@[expose] public section

/-!
# Al Fran, Simpson & Tuffley (2019), Conjecture 8.1

This module establishes the complete end-to-end characterization of edge-slide
connectivity for spanning trees of the hypercube `Q_n` with fixed directional
edge-count signature `S : Fin n → ℕ` (Al Fran, Simpson & Tuffley,
*Australas. J. Combin.* 75(3), 2019, Conjecture 8.1):

- `edgeSlideGraphConnected_of_irreducible`: for all `n ≥ 1` and every irreducible
  signature `S : Fin n → ℕ`, the edge-slide graph `E(S)` is connected.
- `edgeSlideGraphConnected_of_unsatIrreducible`: extends connectivity to all
  irreducible and quasi-irreducible signatures via saturated-coordinate reduction.
- `conjecture_8_1_iff_unsatIrreducible` & `conjecture_8_1`: for all `n ≥ 1` and
  every signature `S : Fin n → ℕ`,
  `EdgeSlideGraphConnected S ↔ IsIrreducible S ∨ IsQuasiIrreducible S`.
- Concrete verified non-vacuity examples for `n = 2, 3, 4, 5` covering irreducible,
  quasi-irreducible, and disconnected strictly reducible signatures.
-/

namespace AlFranSimpsonTuffley

open Finset

/-- Main sufficiency theorem for irreducible signatures: for every `n ≥ 1` and every
irreducible signature `S : Fin n → ℕ`, the edge-slide graph `E(S)` is connected. -/
theorem edgeSlideGraphConnected_of_irreducible :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {S : Fin n → ℕ}, IsIrreducible S → EdgeSlideGraphConnected S := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn S hS
    by_cases h1 : n = 1
    · subst h1; exact connected_dim_1 hS
    by_cases h2 : n = 2
    · subst h2; exact (no_irreducible_dim_2 hS).elim
    by_cases h3 : n = 3
    · subst h3; exact connected_dim_3 hS
    by_cases h4 : n = 4
    · subst h4; exact connected_dim_4 hS
    -- Uniform inductive step for all n ≥ 5 (n = m + 1 with m ≥ 4)!
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hm4 : 4 ≤ m := by omega
    refine edgeSlideGraphConnected_of_monotone_perm hS fun I hI_mono hI_irr => ?_
    obtain ⟨D, hD_mono, hD_irr, hD_le, hD_basin, _, hgap3_imp, _⟩ :=
      exists_water_splitting_signature (by omega) hI_mono hI_irr
    have hgap3 := hgap3_imp hm4
    have hD_conn : EdgeSlideGraphConnected D := ih m (by omega) (by omega) hD_irr
    refine ast19_theorem_8_2 (by omega) hI_mono hI_irr hD_mono hD_irr hD_le hD_basin ?_ ?_
    · intro f₁ f₂ hsig₁ hsig₂ hlo₁ hlo₂
      exact basin_class_connected hD_irr hD_conn hD_le hgap3 hsig₁ hsig₂ hlo₁ hlo₂
    · intro k hk1 hkm S' hS'
      exact ih k (by omega) hk1 hS'

/-- Sufficiency for all irreducible and quasi-irreducible signatures (`IsUnsatIrreducible`). -/
theorem edgeSlideGraphConnected_of_unsatIrreducible {n : ℕ} (hn : 1 ≤ n)
    {S : Fin n → ℕ} (h : IsUnsatIrreducible S) :
    EdgeSlideGraphConnected S := by
  induction h with
  | base hirr =>
    exact edgeSlideGraphConnected_of_irreducible hn hirr
  | @sat m S' k hm hsat hsub ih =>
    exact (edgeSlideGraphConnected_iff_of_saturated k hsat).mpr (ih hm)

/-- **Al Fran, Simpson & Tuffley (2019), Conjecture 8.1 (`IsUnsatIrreducible` form):**
For every `n ≥ 1` and every spanning-tree signature `S : Fin n → ℕ` of `Q_n`,
the edge-slide graph `E(S)` is connected if and only if `S` is `IsUnsatIrreducible`. -/
theorem conjecture_8_1_iff_unsatIrreducible {n : ℕ} (hn : 1 ≤ n)
    (S : Fin n → ℕ) (hS : IsSignature S) :
    EdgeSlideGraphConnected S ↔ IsUnsatIrreducible S := by
  constructor
  · intro hconn
    by_contra hnot
    exact not_edgeSlideGraphConnected_of_not_unsatIrreducible hn hS hnot hconn
  · exact edgeSlideGraphConnected_of_unsatIrreducible hn

/-- **Al Fran, Simpson & Tuffley (2019), Conjecture 8.1 (Main Theorem):**
For every `n ≥ 1` and every spanning-tree signature `S : Fin n → ℕ` of `Q_n`,
the edge-slide graph `E(S)` is connected if and only if `S` is irreducible or
quasi-irreducible. -/
theorem conjecture_8_1 {n : ℕ} (hn : 1 ≤ n) (S : Fin n → ℕ) (hS : IsSignature S) :
    EdgeSlideGraphConnected S ↔ IsIrreducible S ∨ IsQuasiIrreducible S :=
  (conjecture_8_1_iff_unsatIrreducible hn S hS).trans (isIrreducible_or_quasi_iff hS).symm

/-! ### Verified Concrete Non-Vacuity Examples (`n = 2, 3, 4, 5`) -/

/-- Monotone prefix criterion for `IsSignature`: if `S : Fin n → ℕ` is monotone with
`∑ S = 2^n - 1` and every prefix of length `k` (`1 ≤ k < n`) has sum `≥ 2^k - 1`,
then `IsSignature S`. -/
private theorem isSignature_of_monotone_prefixes {n : ℕ} {S : Fin n → ℕ}
    (hmono : Monotone S) (hsum : ∑ i : Fin n, S i = 2 ^ n - 1)
    (hpref : ∀ k : ℕ, 1 ≤ k → k < n →
      2 ^ k - 1 ≤ ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), S i) :
    IsSignature S := by
  rw [isSignature_iff]
  refine ⟨hsum, fun A => ?_⟩
  by_cases hAne : A.Nonempty
  · by_cases hAneU : A = Finset.univ
    · subst hAneU; simp [hsum]
    · let k := A.card
      have hk1 : 1 ≤ k := Finset.card_pos.mpr hAne
      have hkn : k < n := by
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hAneU); simpa using this
      let P : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.1 < k
      have hPcard : P.card = k := by
        have h1 : P.card = (Finset.univ : Finset (Fin k)).card := by
          refine Finset.card_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k)) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ _ j₂ _ hEq; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hEq)
          · intro i _; exact ⟨⟨i.1, i.2.trans hkn⟩, by simp [P, i.2], rfl⟩
        simpa using h1
      have hle_sum : ∑ i ∈ P, S i ≤ ∑ i ∈ A, S i := by
        have hdisj1 : Disjoint (P ∩ A) (P \ A) :=
          Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hdisj2 : Disjoint (A ∩ P) (A \ P) :=
          Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have h1 : ∑ i ∈ P, S i = ∑ i ∈ P ∩ A, S i + ∑ i ∈ P \ A, S i := by
          rw [← Finset.sum_union hdisj1]
          congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have h2 : ∑ i ∈ A, S i = ∑ i ∈ A ∩ P, S i + ∑ i ∈ A \ P, S i := by
          rw [← Finset.sum_union hdisj2]
          congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        rw [h1, h2, Finset.inter_comm A P]
        refine Nat.add_le_add_left ?_ _
        have hdiff_card : (P \ A).card = (A \ P).card := by
          have hp := Finset.card_inter_add_card_sdiff P A
          have ha := Finset.card_inter_add_card_sdiff A P
          rw [Finset.inter_comm A P] at ha; omega
        calc ∑ i ∈ P \ A, S i
            ≤ ∑ _i ∈ P \ A, S ⟨k, hkn⟩ := by
              refine Finset.sum_le_sum fun i hi => hmono ?_
              have hip := (Finset.mem_sdiff.mp hi).1
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hip
              exact Fin.mk_le_mk.mpr (Nat.le_of_lt hip)
          _ = (P \ A).card * S ⟨k, hkn⟩ := by simp
          _ = (A \ P).card * S ⟨k, hkn⟩ := by rw [hdiff_card]
          _ = ∑ _i ∈ A \ P, S ⟨k, hkn⟩ := by simp
          _ ≤ ∑ i ∈ A \ P, S i := by
              refine Finset.sum_le_sum fun i hi => hmono ?_
              have hnip := (Finset.mem_sdiff.mp hi).2
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnip
              exact Fin.mk_le_mk.mpr hnip
      exact (hpref k hk1 hkn).trans hle_sum
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]; simp

/-- Non-vacuity (`n = 2`): `![1, 2]` is quasi-irreducible and `E(![1, 2])` is connected. -/
theorem example_dim2_quasi :
    IsQuasiIrreducible (![1, 2] : Fin 2 → ℕ) ∧
    EdgeSlideGraphConnected (![1, 2] : Fin 2 → ℕ) := by
  have hsig : IsSignature (![1, 2] : Fin 2 → ℕ) := by
    refine isSignature_of_monotone_prefixes (by decide) (by decide) fun k hk1 hk2 => ?_
    have hk : k = 1 := by omega
    subst hk; decide
  have hred : IsReducible (![1, 2] : Fin 2 → ℕ) :=
    ⟨{0}, Finset.singleton_nonempty _, by decide, by decide⟩
  have hunsat : IsUnsatIrreducible (![1, 2] : Fin 2 → ℕ) := by
    refine IsUnsatIrreducible.sat (1 : Fin 2) le_rfl (by decide) ?_
    refine IsUnsatIrreducible.base ?_
    rw [isIrreducible_iff]
    refine ⟨by decide, fun A hAne hAneU => ?_⟩
    exfalso
    have h1 := Finset.card_pos.mpr hAne
    have h2 := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hAneU)
    rw [Finset.card_univ, Fintype.card_fin] at h2; omega
  have hq : IsQuasiIrreducible (![1, 2] : Fin 2 → ℕ) := ⟨hsig, hred, hunsat⟩
  exact ⟨hq, (conjecture_8_1 (by omega) _ hsig).mpr (Or.inr hq)⟩

/-- Non-vacuity (`n = 3`): `![2, 2, 3]` is irreducible and `E(![2, 2, 3])` is connected. -/
theorem example_dim3_irred :
    IsIrreducible (![2, 2, 3] : Fin 3 → ℕ) ∧
    EdgeSlideGraphConnected (![2, 2, 3] : Fin 3 → ℕ) := by
  have hirr : IsIrreducible (![2, 2, 3] : Fin 3 → ℕ) := by
    refine isIrreducible_of_ordered (by decide) (by decide) fun k hk1 hk3 => ?_
    have hk : k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl <;> decide
  exact ⟨hirr, (conjecture_8_1 (by omega) _ hirr.1).mpr (Or.inl hirr)⟩

/-- Non-vacuity (`n = 3`): `![1, 2, 4]` is quasi-irreducible and `E(![1, 2, 4])` is connected. -/
theorem example_dim3_quasi :
    IsQuasiIrreducible (![1, 2, 4] : Fin 3 → ℕ) ∧
    EdgeSlideGraphConnected (![1, 2, 4] : Fin 3 → ℕ) := by
  have hsig : IsSignature (![1, 2, 4] : Fin 3 → ℕ) := by
    refine isSignature_of_monotone_prefixes (by decide) (by decide) fun k hk1 hk3 => ?_
    have hk : k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl <;> decide
  have hred : IsReducible (![1, 2, 4] : Fin 3 → ℕ) :=
    ⟨{0}, Finset.singleton_nonempty _, by decide, by decide⟩
  have hunsat : IsUnsatIrreducible (![1, 2, 4] : Fin 3 → ℕ) := by
    refine IsUnsatIrreducible.sat (2 : Fin 3) (by omega) (by decide) ?_
    have hcomp : ((![1, 2, 4] : Fin 3 → ℕ) ∘ (2 : Fin 3).succAbove) = (![1, 2] : Fin 2 → ℕ) := by
      funext i; fin_cases i <;> decide
    rw [hcomp]
    exact example_dim2_quasi.1.2.2
  have hq : IsQuasiIrreducible (![1, 2, 4] : Fin 3 → ℕ) := ⟨hsig, hred, hunsat⟩
  exact ⟨hq, (conjecture_8_1 (by omega) _ hsig).mpr (Or.inr hq)⟩

/-- Non-vacuity (`n = 4`): `![3, 4, 4, 4]` is irreducible and `E(![3, 4, 4, 4])` is connected. -/
theorem example_dim4_irred :
    IsIrreducible (![3, 4, 4, 4] : Fin 4 → ℕ) ∧
    EdgeSlideGraphConnected (![3, 4, 4, 4] : Fin 4 → ℕ) := by
  have hirr : IsIrreducible (![3, 4, 4, 4] : Fin 4 → ℕ) := by
    refine isIrreducible_of_ordered (by decide) (by decide) fun k hk1 hk4 => ?_
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl <;> decide
  exact ⟨hirr, (conjecture_8_1 (by omega) _ hirr.1).mpr (Or.inl hirr)⟩

/-- Non-vacuity (`n = 4`): `![1, 3, 5, 6]` is a signature and `E(![1, 3, 5, 6])` is disconnected. -/
theorem example_dim4_reducible_disc :
    IsSignature (![1, 3, 5, 6] : Fin 4 → ℕ) ∧
    ¬ EdgeSlideGraphConnected (![1, 3, 5, 6] : Fin 4 → ℕ) := by
  have hsig : IsSignature (![1, 3, 5, 6] : Fin 4 → ℕ) := by
    refine isSignature_of_monotone_prefixes (by decide) (by decide) fun k hk1 hk4 => ?_
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl <;> decide
  have hred : IsReducible (![1, 3, 5, 6] : Fin 4 → ℕ) :=
    ⟨{0}, Finset.singleton_nonempty _, by decide, by decide⟩
  have hnot : ¬ IsUnsatIrreducible (![1, 3, 5, 6] : Fin 4 → ℕ) := by
    intro h
    cases h with
    | base hirr => exact hirr.2 hred
    | sat k _ hsat _ => fin_cases k <;> simp at hsat
  exact ⟨hsig, fun hconn => hnot ((conjecture_8_1_iff_unsatIrreducible (by omega) _ hsig).mp hconn)⟩

/-- Non-vacuity (`n = 5`): `![2, 5, 8, 8, 8]` is irreducible and `E(![2, 5, 8, 8, 8])` is connected. -/
theorem example_dim5_irred :
    IsIrreducible (![2, 5, 8, 8, 8] : Fin 5 → ℕ) ∧
    EdgeSlideGraphConnected (![2, 5, 8, 8, 8] : Fin 5 → ℕ) := by
  have hirr : IsIrreducible (![2, 5, 8, 8, 8] : Fin 5 → ℕ) := by
    refine isIrreducible_of_ordered (by decide) (by decide) fun k hk1 hk5 => ?_
    have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk with rfl | rfl | rfl | rfl <;> decide
  exact ⟨hirr, (conjecture_8_1 (by omega) _ hirr.1).mpr (Or.inl hirr)⟩

/-- Non-vacuity (`n = 5`): `![1, 3, 5, 11, 11]` is a signature and `E(![1, 3, 5, 11, 11])` is disconnected. -/
theorem example_dim5_reducible_disc :
    IsSignature (![1, 3, 5, 11, 11] : Fin 5 → ℕ) ∧
    ¬ EdgeSlideGraphConnected (![1, 3, 5, 11, 11] : Fin 5 → ℕ) := by
  have hsig : IsSignature (![1, 3, 5, 11, 11] : Fin 5 → ℕ) := by
    refine isSignature_of_monotone_prefixes (by decide) (by decide) fun k hk1 hk5 => ?_
    have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk with rfl | rfl | rfl | rfl <;> decide
  have hred : IsReducible (![1, 3, 5, 11, 11] : Fin 5 → ℕ) :=
    ⟨{0}, Finset.singleton_nonempty _, by decide, by decide⟩
  have hnot : ¬ IsUnsatIrreducible (![1, 3, 5, 11, 11] : Fin 5 → ℕ) := by
    intro h
    cases h with
    | base hirr => exact hirr.2 hred
    | sat k _ hsat _ => fin_cases k <;> simp at hsat
  exact ⟨hsig, fun hconn => hnot ((conjecture_8_1_iff_unsatIrreducible (by omega) _ hsig).mp hconn)⟩

end AlFranSimpsonTuffley
