module

public import HeningerRainsSloane.PowerSeriesRoot
public import HeningerRainsSloane.ReedMuller
public import HeningerRainsSloane.OrbitTheorem
public import HeningerRainsSloane.BCHCode

/-!
# Main Theorems: Settling Heninger-Rains-Sloane (2006) Conjecture 2

Unified public exports for:
1. **Theorem 1** (`theorem_1_heninger_rains_sloane_conjecture_2`): Complete resolution of
   Conjecture 2 of Nadia Heninger, Eric M. Rains, and Neil J. A. Sloane
   (*J. Combin. Theory Ser. A* 113(8), 2006, §4, p. 1739; `arXiv:math/0509316v4`, p. 9)
   for every `m ≥ 1` and every `1 ≤ t ≤ 2^(m-1)`, in both the moment model `EBCHSet F t`
   and the cyclic parity-extension model `extendedCyclicBCH α (2^m - 1) t`.
2. **Theorem 2** (`theorem_2_translation_invariant_sets` and
   `theorem_2_translation_invariant_sets_vectorSpace`): The translation-orbit generalization
   for arbitrary (linear or nonlinear) translation-invariant sets `A ⊇ RM(r, m)`.
3. Concrete non-vacuity witnesses, including a provably nonlinear translation-invariant
   subset `A ⊇ RM(1, 3)` and explicit parameter instantiations of Theorem 1 (including
   length 128 beyond the published `m ≤ 6` verification).
-/

@[expose] public section

namespace HeningerRainsSloane

open PowerSeries
open scoped BigOperators

/-! ## Headline Theorem 1: Heninger-Rains-Sloane Conjecture 2 -/

/-- **Theorem 1 (Heninger-Rains-Sloane 2006, Conjecture 2):**
For every `m ≥ 1`, every `1 ≤ t ≤ 2^(m-1)`, and every finite field `F` of cardinality `2^m`,
let `d' = 2^k` be the smallest power of `2` with `2 * t ≤ d'` (`k = Nat.clog 2 (2 * t)`).
Then the weight enumerator `W_C(X)` of the extended primitive narrow-sense binary BCH code
`C = EBCHSet F t` of length `2^m` and designed distance `2 * t` satisfies:
1. `1 ≤ k ≤ m`, `2^(k-1) < 2 * t ≤ d'`, and `2^m / d' = 2^(m-k)`,
2. `W_C(X) ≡ (1 + X^{d'})^{2^m / d'} (mod 2^{m - k + 1})` coefficientwise and in `ℤ[[X]]`,
3. `W_C(X) ∈ P_{2^m / d'}`, i.e., `∃ g : PowerSeries ℤ, constantCoeff g = 1 ∧ g ^ (2^m / d') = W_C(X)`. -/
theorem theorem_1_heninger_rains_sloane_conjecture_2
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
      g ^ (2 ^ m / d') = weightSeries (EBCHSet F t)) := by
  have h2tm : 2 * t ≤ 2 ^ m := by
    have hpow : 2 * 2 ^ (m - 1) = 2 ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    omega
  have h := EBCH_congruence_and_root ht h2tm hcard
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, h.2.2.2.2⟩

/-- **Theorem 1 (cyclic parity-extension form):**
Directly for the overall parity extension `extendedCyclicBCH α (2^m - 1) t` of the cyclic
primitive narrow-sense binary BCH code with defining zeros `α, α^2, ..., α^{2t-2}`,
together with the Vandermonde minimum distance bound `d ≥ 2 * t`. -/
theorem theorem_1_cyclic_parity_extension
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (htm : t ≤ 2 ^ (m - 1))
    (hcard : Fintype.card F = 2 ^ m) (α : Fˣ) (hα : orderOf α = 2 ^ m - 1) :
    let k := Nat.clog 2 (2 * t)
    let d' := 2 ^ k
    (∀ c ∈ extendedCyclicBCH α (2 ^ m - 1) t, c ≠ 0 → 2 * t ≤ hammingWeight c) ∧
    (∀ w, (2 : ℤ) ^ (m - k + 1) ∣
      PowerSeries.coeff w
        (weightSeries (extendedCyclicBCH α (2 ^ m - 1) t :
            Set (Option (Fin (2 ^ m - 1)) → ZMod 2)) -
          (1 + PowerSeries.X ^ d') ^ (2 ^ m / d'))) ∧
    ((2 : PowerSeries ℤ) ^ (m - k + 1) ∣
      weightSeries (extendedCyclicBCH α (2 ^ m - 1) t :
          Set (Option (Fin (2 ^ m - 1)) → ZMod 2)) -
        (1 + PowerSeries.X ^ d') ^ (2 ^ m / d')) ∧
    IsIntegralPowerSeriesRoot (2 ^ m / d')
      (weightSeries (extendedCyclicBCH α (2 ^ m - 1) t :
        Set (Option (Fin (2 ^ m - 1)) → ZMod 2))) := by
  have h2tm : 2 * t ≤ 2 ^ m := by
    have hpow : 2 * 2 ^ (m - 1) = 2 ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    omega
  have h := extendedCyclicBCH_congruence_and_root ht h2tm hcard α hα
  exact ⟨fun c hc hne => extendedCyclicBCH_min_distance hcard α hα t hc hne,
    h.1, h.2.1, h.2.2⟩

/-- **Non-vacuous field existence + Theorem 1 for every `(m, t)` with `1 ≤ m` and `1 ≤ t ≤ 2^(m-1)`:**
Constructs `F = GaloisField 2 m` together with a primitive element `α : Fˣ` of order `2^m - 1`
and certifies both the congruence modulo `2^(m-k+1)` and the integral `(2^m / d')`-th root. -/
theorem theorem_1_exists_field_and_primitive
    {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (htm : t ≤ 2 ^ (m - 1)) :
    let k := Nat.clog 2 (2 * t)
    let d' := 2 ^ k
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (α : Fˣ),
      Fintype.card F = 2 ^ m ∧
      orderOf α = 2 ^ m - 1 ∧
      (∀ c ∈ extendedCyclicBCH α (2 ^ m - 1) t, c ≠ 0 → 2 * t ≤ hammingWeight c) ∧
      ((2 : PowerSeries ℤ) ^ (m - k + 1) ∣
        weightSeries (extendedCyclicBCH α (2 ^ m - 1) t :
            Set (Option (Fin (2 ^ m - 1)) → ZMod 2)) -
          (1 + PowerSeries.X ^ d') ^ (2 ^ m / d')) ∧
      IsIntegralPowerSeriesRoot (2 ^ m / d')
        (weightSeries (extendedCyclicBCH α (2 ^ m - 1) t :
          Set (Option (Fin (2 ^ m - 1)) → ZMod 2))) := by
  intro k d'
  let F := GaloisField 2 m
  let instFin : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m (by omega)
  have instChar : CharP F 2 := charP_two_of_card_two_pow hcard
  obtain ⟨α, hα⟩ := exists_primitive_element (F := F) hcard
  have h := theorem_1_cyclic_parity_extension (F := F) hm ht htm hcard α hα
  exact ⟨F, inferInstance, instFin, instChar, α, hcard, hα, h.1, h.2.2.1, h.2.2.2⟩

/-! ## Headline Theorem 2: Arbitrary Translation-Invariant Sets Containing `RM(r, m)` -/

/-- **Theorem 2 (Translation-Invariant Sets Containing `RM(r, m)`):**
Let `0 ≤ r ≤ m`, and let `A ⊆ ((Fin m → ZMod 2) → ZMod 2)` be ANY translation-invariant
set of Boolean functions (linear or nonlinear) containing `RM r m`. Then:
1. `W_A(X) ≡ W_{RM(r,m)}(X) (mod 2^{r+1})` coefficientwise,
2. `W_A(X) ≡ (1 + X^{2^{m-r}})^{2^r} (mod 2^{r+1})` coefficientwise and in `ℤ[[X]]`,
3. `W_A(X) ∈ P_{2^r}`, i.e., `∃ g : PowerSeries ℤ, constantCoeff g = 1 ∧ g ^ (2^r) = W_A(X)`. -/
theorem theorem_2_translation_invariant_sets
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
    (∃ g : PowerSeries ℤ, PowerSeries.constantCoeff g = 1 ∧ g ^ (2 ^ r) = weightSeries A) := by
  have h := translation_invariant_RM_congruence_and_root r m hrm A hA hr
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, h.2.2.2.2⟩

/-- **Theorem 2 (coordinate-free vector space form):**
Same result on an arbitrary finite-dimensional `ZMod 2`-vector space `V` of dimension `m`. -/
theorem theorem_2_translation_invariant_sets_vectorSpace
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
  translation_invariant_congruence_and_root A r m hm hrm hA hr

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Quadratic Boolean function `x ↦ x 0 * x 1` on `Fin 3 → ZMod 2`. -/
def witnessQuad : (Fin 3 → ZMod 2) → ZMod 2 :=
  sqfreeMonomial 3 ({0, 1} : Finset (Fin 3))

/-- Explicit nonlinear translation-invariant set `RM(1, 3) ∪ orbit(x₀ x₁)` on `Fin 3 → ZMod 2`. -/
def witnessNonlinearSet : Set ((Fin 3 → ZMod 2) → ZMod 2) :=
  (RM 1 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)) ∪
    {c | ∃ a : Fin 3 → ZMod 2, c = fun x => witnessQuad (x + a)}

private theorem witnessQuad_not_mem_RM13 : witnessQuad ∉ RM 1 3 := by
  intro hmem
  have hlin := sqfreeMonomial_linearIndependent 3
  let T : Finset (Finset (Fin 3)) := Finset.univ.filter fun S : Finset (Fin 3) => S.card ≤ 1
  have hspan : RM 1 3 = Submodule.span (ZMod 2) (sqfreeMonomial 3 '' (T : Set (Finset (Fin 3)))) := by
    unfold RM
    congr 1
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, T]
    constructor
    · rintro ⟨S, hS, rfl⟩; exact ⟨S, hS, rfl⟩
    · rintro ⟨S, hS, rfl⟩; exact ⟨S, hS, rfl⟩
  rw [hspan] at hmem
  have hnot : ({0, 1} : Finset (Fin 3)) ∉ (T : Set (Finset (Fin 3))) := by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, T]
    decide
  exact hlin.notMem_span_image hnot hmem

private theorem hammingWeight_witnessQuad : hammingWeight witnessQuad = 2 := by
  classical
  have hcard : (Finset.univ.filter fun x : Fin 3 → ZMod 2 => witnessQuad x ≠ 0).card = 2 := by
    decide
  exact hcard

private theorem hammingWeight_witnessQuad_add_one :
    hammingWeight (witnessQuad + (fun _ => 1)) = 6 := by
  classical
  have hcard :
      (Finset.univ.filter fun x : Fin 3 → ZMod 2 => witnessQuad x + (1 : ZMod 2) ≠ 0).card = 6 := by
    decide
  exact hcard

/-- Concrete non-vacuity witness for **Theorem 2**: `witnessNonlinearSet` is a provably
**nonlinear** translation-invariant set strictly containing `RM(1, 3)` whose weight enumerator
satisfies `W_A(X) ≡ (1 + X^4)^2 (mod 4)` and lies in `P_2`. -/
theorem concrete_nonlinear_theorem_2_witness :
    witnessQuad ∈ witnessNonlinearSet ∧
    (fun _ : Fin 3 → ZMod 2 => (1 : ZMod 2)) ∈ witnessNonlinearSet ∧
    (witnessQuad + fun _ => (1 : ZMod 2)) ∉ witnessNonlinearSet ∧
    ((2 : PowerSeries ℤ) ^ 2 ∣
      weightSeries witnessNonlinearSet - (1 + PowerSeries.X ^ 4) ^ 2) ∧
    IsIntegralPowerSeriesRoot 2 (weightSeries witnessNonlinearSet) := by
  have h1_RM : (fun _ : Fin 3 → ZMod 2 => (1 : ZMod 2)) ∈ RM 1 3 := by
    have h0 : sqfreeMonomial 3 ∅ ∈ RM 1 3 := sqfreeMonomial_mem_RM (by simp)
    convert h0 using 1
    funext x
    simp [sqfreeMonomial]
  have hq_mem : witnessQuad ∈ witnessNonlinearSet :=
    Or.inr ⟨0, funext fun x => by simp⟩
  have h1_mem : (fun _ : Fin 3 → ZMod 2 => (1 : ZMod 2)) ∈ witnessNonlinearSet :=
    Or.inl h1_RM
  have hsum_not_mem : (witnessQuad + fun _ => (1 : ZMod 2)) ∉ witnessNonlinearSet := by
    rintro (hRM | ⟨a, ha⟩)
    · apply witnessQuad_not_mem_RM13
      have hsub := (RM 1 3).sub_mem hRM h1_RM
      simpa using hsub
    · have hw1 : hammingWeight (witnessQuad + fun _ => (1 : ZMod 2)) = 6 :=
        hammingWeight_witnessQuad_add_one
      have hw2 : hammingWeight (fun x : Fin 3 → ZMod 2 => witnessQuad (x + a)) = 2 := by
        rw [hammingWeight_translate, hammingWeight_witnessQuad]
      rw [ha, hw2] at hw1
      omega
  have htrans : ∀ a c, c ∈ witnessNonlinearSet → (fun x => c (x + a)) ∈ witnessNonlinearSet := by
    intro a c hc
    rcases hc with hRM | ⟨b, rfl⟩
    · exact Or.inl (RM_translate a hRM)
    · refine Or.inr ⟨a + b, funext fun x => ?_⟩
      simp [add_assoc]
  have hthm := theorem_2_translation_invariant_sets 1 3 (by decide) witnessNonlinearSet
    htrans (fun c hc => Or.inl hc)
  exact ⟨hq_mem, h1_mem, hsum_not_mem, hthm.2.2.1, hthm.2.2.2.1⟩

/-- Concrete non-vacuity witness for **Theorem 1** at the endpoint `m = 1, t = 1` over `ZMod 2`. -/
theorem concrete_theorem_1_m1_t1 :
    Nat.clog 2 2 = 1 ∧
    ((2 : PowerSeries ℤ) ^ 1 ∣
      weightSeries (EBCHSet (ZMod 2) 1) - (1 + PowerSeries.X ^ 2) ^ 1) ∧
    IsIntegralPowerSeriesRoot 1 (weightSeries (EBCHSet (ZMod 2) 1)) := by
  have hcard : Fintype.card (ZMod 2) = 2 ^ 1 := by decide
  have h := theorem_1_heninger_rains_sloane_conjecture_2 (F := ZMod 2) (m := 1) (t := 1)
    (by decide) (by decide) (by decide) hcard
  have hclog : Nat.clog 2 2 = 1 := by decide
  refine ⟨hclog, ?_, ?_⟩
  · simpa [hclog] using h.2.2.1
  · simpa [hclog] using h.2.2.2.1

/-- Concrete non-vacuity witness for **Theorem 1** at length 128 (`m = 7, t = 5`, `d' = 16`,
root order `8`, modulus `16`), strictly beyond Heninger, Rains, and Sloane's `m ≤ 6` range. -/
theorem concrete_theorem_1_m7_t5 :
    Nat.clog 2 10 = 4 ∧
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (α : Fˣ),
      Fintype.card F = 128 ∧
      orderOf α = 127 ∧
      (∀ c ∈ extendedCyclicBCH α 127 5, c ≠ 0 → 10 ≤ hammingWeight c) ∧
      ((2 : PowerSeries ℤ) ^ 4 ∣
        weightSeries (extendedCyclicBCH α 127 5 :
            Set (Option (Fin 127) → ZMod 2)) -
          (1 + PowerSeries.X ^ 16) ^ 8) ∧
      IsIntegralPowerSeriesRoot 8
        (weightSeries (extendedCyclicBCH α 127 5 :
          Set (Option (Fin 127) → ZMod 2))) := by
  have hclog : Nat.clog 2 10 = 4 := by decide
  refine ⟨hclog, ?_⟩
  have h := theorem_1_exists_field_and_primitive (m := 7) (t := 5)
    (by decide) (by decide) (by decide)
  simpa [hclog] using h

end HeningerRainsSloane
