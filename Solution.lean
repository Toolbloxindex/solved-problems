module

public import HeningerRainsSloane

/-!
# Integral roots of extended primitive narrow-sense binary BCH weight enumerators

Complete proofs of the five exported results from Zenodo DOI 10.5281/zenodo.25023464,
delegating to the `HeningerRainsSloane` library.
-/

@[expose] public section

open HeningerRainsSloane

/-- Theorem 1 (Heninger-Rains-Sloane Conjecture 2, moment model). -/
theorem heninger_rains_sloane_conjecture_2
    {F : Type*} [Field F] [Fintype F]
    {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (htm : t ≤ 2 ^ (m - 1))
    (hcard : Fintype.card F = 2 ^ m) :
    let k := Nat.clog 2 (2 * t)
    let d' := 2 ^ k
    (1 ≤ k ∧ k ≤ m ∧ 2 ^ (k - 1) < 2 * t ∧ 2 * t ≤ d' ∧ 2 ^ m / d' = 2 ^ (m - k)) ∧
    (∀ w, (2 : ℤ) ^ (m - k + 1) ∣
      PowerSeries.coeff w
        (weightSeries (EBCHSet F t) - (1 + PowerSeries.X ^ d') ^ (2 ^ m / d'))) ∧
    ((2 : PowerSeries ℤ) ^ (m - k + 1) ∣
      weightSeries (EBCHSet F t) - (1 + PowerSeries.X ^ d') ^ (2 ^ m / d')) ∧
    IsIntegralPowerSeriesRoot (2 ^ m / d') (weightSeries (EBCHSet F t)) ∧
    (∃ g : PowerSeries ℤ, PowerSeries.constantCoeff g = 1 ∧
      g ^ (2 ^ m / d') = weightSeries (EBCHSet F t)) :=
  theorem_1_heninger_rains_sloane_conjecture_2 hm ht htm hcard

/-- Theorem 1 (cyclic parity-extension form). -/
theorem heninger_rains_sloane_cyclic_parity_extension
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (htm : t ≤ 2 ^ (m - 1))
    (hcard : Fintype.card F = 2 ^ m) (α : Fˣ) (hα : orderOf α = 2 ^ m - 1) :
    let k := Nat.clog 2 (2 * t)
    let d' := 2 ^ k
    (∀ c ∈ extendedCyclicBCHSet α (2 ^ m - 1) t, c ≠ 0 → 2 * t ≤ hammingWeight c) ∧
    (∀ w, (2 : ℤ) ^ (m - k + 1) ∣
      PowerSeries.coeff w
        (weightSeries (extendedCyclicBCHSet α (2 ^ m - 1) t) -
          (1 + PowerSeries.X ^ d') ^ (2 ^ m / d'))) ∧
    ((2 : PowerSeries ℤ) ^ (m - k + 1) ∣
      weightSeries (extendedCyclicBCHSet α (2 ^ m - 1) t) -
        (1 + PowerSeries.X ^ d') ^ (2 ^ m / d')) ∧
    IsIntegralPowerSeriesRoot (2 ^ m / d')
      (weightSeries (extendedCyclicBCHSet α (2 ^ m - 1) t)) :=
  theorem_1_cyclic_parity_extension hm ht htm hcard α hα

/-- Non-vacuous existence of a finite field `F` of size `2^m` with a primitive element `α`
satisfying Theorem 1 for every admissible `(m, t)`. -/
theorem heninger_rains_sloane_exists_field_and_primitive
    {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (htm : t ≤ 2 ^ (m - 1)) :
    let k := Nat.clog 2 (2 * t)
    let d' := 2 ^ k
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (α : Fˣ),
      Fintype.card F = 2 ^ m ∧
      orderOf α = 2 ^ m - 1 ∧
      (∀ c ∈ extendedCyclicBCHSet α (2 ^ m - 1) t, c ≠ 0 → 2 * t ≤ hammingWeight c) ∧
      ((2 : PowerSeries ℤ) ^ (m - k + 1) ∣
        weightSeries (extendedCyclicBCHSet α (2 ^ m - 1) t) -
          (1 + PowerSeries.X ^ d') ^ (2 ^ m / d')) ∧
      IsIntegralPowerSeriesRoot (2 ^ m / d')
        (weightSeries (extendedCyclicBCHSet α (2 ^ m - 1) t)) :=
  theorem_1_exists_field_and_primitive hm ht htm

/-- Theorem 2 (concrete form). -/
theorem heninger_rains_sloane_translation_invariant_sets
    (r m : ℕ) (hrm : r ≤ m)
    (A : Set ((Fin m → ZMod 2) → ZMod 2))
    (hA : ∀ a c, c ∈ A → (fun x => c (x + a)) ∈ A)
    (hr : ∀ c ∈ RM r m, c ∈ A) :
    (∀ w, (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w
        (weightSeries A - weightSeries (RM r m : Set ((Fin m → ZMod 2) → ZMod 2)))) ∧
    (∀ w, (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w (weightSeries A - (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r))) ∧
    ((2 : PowerSeries ℤ) ^ (r + 1) ∣
      weightSeries A - (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r)) ∧
    IsIntegralPowerSeriesRoot (2 ^ r) (weightSeries A) ∧
    (∃ g : PowerSeries ℤ, PowerSeries.constantCoeff g = 1 ∧ g ^ (2 ^ r) = weightSeries A) :=
  theorem_2_translation_invariant_sets r m hrm A hA hr

/-- Theorem 2 (coordinate-free vector space form). -/
theorem heninger_rains_sloane_translation_invariant_vectorSpace
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [Module.Finite (ZMod 2) V]
    (r m : ℕ) (hm : Module.finrank (ZMod 2) V = m) (hrm : r ≤ m)
    (A : Set (V → ZMod 2))
    (hA : ∀ a c, c ∈ A → (fun x => c (x + a)) ∈ A)
    (hr : ∀ c ∈ reedMuller V r, c ∈ A) :
    (∀ w, (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w
        (weightSeries A - weightSeries (reedMuller V r : Set (V → ZMod 2)))) ∧
    (∀ w, (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w (weightSeries A - (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r))) ∧
    ((2 : PowerSeries ℤ) ^ (r + 1) ∣
      weightSeries A - (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r)) ∧
    IsIntegralPowerSeriesRoot (2 ^ r) (weightSeries A) :=
  theorem_2_translation_invariant_sets_vectorSpace r m hm hrm A hA hr

#print axioms heninger_rains_sloane_conjecture_2
#print axioms heninger_rains_sloane_cyclic_parity_extension
#print axioms heninger_rains_sloane_exists_field_and_primitive
#print axioms heninger_rains_sloane_translation_invariant_sets
#print axioms heninger_rains_sloane_translation_invariant_vectorSpace
