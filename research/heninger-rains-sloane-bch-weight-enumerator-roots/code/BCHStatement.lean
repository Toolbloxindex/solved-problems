import OrbitComparison
import PowerSeriesRoot
import Mathlib.Data.ZMod.Basic

/-! The BCH target in the parity-extended moment model. -/

namespace BCHWeightRoots

open PowerSeries

/-- The length-`card F` binary words with vanishing moments of orders
`0, …, 2*t-2` in the indexing field. Order zero is the parity check. -/
def bchWords (F : Type*) [Field F] [Fintype F] [CharP F 2] (t : ℕ) :
    Set (F → ZMod 2) :=
  {c | ∀ j ≤ 2 * t - 2, moment (fun z => ZMod.castHom (dvd_refl 2) F (c z)) j = 0}

theorem bchWords_translate {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (t : ℕ) (b : F) (c : F → ZMod 2) (hc : c ∈ bchWords F t) :
    (fun z => c (z + b)) ∈ bchWords F t :=
  moments_translate _ b (2 * t - 2) hc

/-- Hamming weight as the number of nonzero coordinates. -/
noncomputable def hammingWeight {F : Type*} [Fintype F] (c : F → ZMod 2) : ℕ := by
  classical
  exact (Finset.univ.filter fun z => c z ≠ 0).card

theorem hammingWeight_eq_zero_iff {F : Type*} [Fintype F] (c : F → ZMod 2) :
    hammingWeight c = 0 ↔ c = 0 := by
  classical
  simp [hammingWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff, funext_iff]

/-- The integer formal series with Hamming weight distribution as coefficients. -/
noncomputable def weightSeries {F : Type*} [Fintype F] (S : Set (F → ZMod 2)) :
    PowerSeries ℤ :=
  mk fun i => Int.ofNat (Nat.card {c : F → ZMod 2 // c ∈ S ∧ hammingWeight c = i})

theorem weightSeries_constantCoeff {F : Type*} [Fintype F]
    (S : Set (F → ZMod 2)) (h : 0 ∈ S) :
    constantCoeff (weightSeries S) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  unfold weightSeries
  rw [coeff_mk]
  let e : {c : F → ZMod 2 // c ∈ S ∧ hammingWeight c = 0} ≃ PUnit.{1} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨0, h, (hammingWeight_eq_zero_iff _).2 rfl⟩
      left_inv := fun c => Subtype.ext ((hammingWeight_eq_zero_iff _).1 c.property.2).symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_punit]
  rfl

/-- The original root claim for the primitive narrow-sense BCH moment model.
Here `2^k` is the least power of two at least `2*t`. -/
def Conjecture2 (F : Type*) [Field F] [Fintype F] [CharP F 2] : Prop :=
  ∀ m t k : ℕ, 1 ≤ m → 1 ≤ t → k ≤ m → Fintype.card F = 2 ^ m →
    2 ^ (k - 1) < 2 * t → 2 * t ≤ 2 ^ k →
    ∃ G : PowerSeries ℤ, constantCoeff G = 1 ∧
      G ^ (2 ^ (m - k)) = weightSeries (bchWords F t)

/-- The target follows from the integer coefficient congruence with the
Reed–Muller baseline. -/
theorem bch_root_of_congruence {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (m t k : ℕ)
    (h : ∀ i, (2 : ℤ) ^ (m - k + 1) ∣
      coeff i (weightSeries (bchWords F t) - (1 + X ^ (2 ^ k)) ^ (2 ^ (m - k)))) :
    ∃ G : PowerSeries ℤ, constantCoeff G = 1 ∧
      G ^ (2 ^ (m - k)) = weightSeries (bchWords F t) := by
  refine power_of_two_root_of_coeff_congruence (m - k) _ _ ?_ ?_ h
  · apply weightSeries_constantCoeff
    simp [bchWords, moment]
  · simp

#print axioms bchWords_translate
#print axioms bch_root_of_congruence

end BCHWeightRoots
