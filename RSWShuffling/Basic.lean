module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Basic Definitions for Symmetrized Shuffling Operators

This module defines the symmetrized shuffling operators `nu R lam` in `MonoidAlgebra R (Equiv.Perm (Fin n))`
directly from set partitions of `Fin n` of block-size multiset `lam.parts`, together with:
- partition classification predicates (`IsNontrivial`, `IsHook`, `HasPartsLeTwo`, `IsMixed`);
- special partition families (hooks, matchings, `(3, 2^k, 1^m)`, `(4, 2^k, 1^m)`);
- the labeled-word placement factorization `D_lam * nu_lam = K_lam * K_lam^*` in the group algebra;
- representation eigenvalue lifting and `2 x 2` irrational-discriminant certification.
-/

namespace RSWShuffling

open Finset BigOperators

/-- A set partition of `{0, ..., n - 1}`. -/
abbrev SetPartition (n : ℕ) := Finpartition (Finset.univ : Finset (Fin n))

/-- The multiset of block cardinalities of a set partition of `Fin n`. -/
def blockType {n : ℕ} (P : SetPartition n) : Multiset ℕ :=
  P.parts.val.map Finset.card

/-- A permutation `w` is strictly increasing on every block of `P`. -/
def isBlockIncreasing {n : ℕ} (P : SetPartition n) (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ B ∈ P.parts, ∀ i ∈ B, ∀ j ∈ B, i < j → w i < w j

instance {n : ℕ} (P : SetPartition n) (w : Equiv.Perm (Fin n)) :
    Decidable (isBlockIncreasing P w) :=
  inferInstanceAs (Decidable (∀ B ∈ P.parts, ∀ i ∈ B, ∀ j ∈ B, i < j → w i < w j))

/-- The number of set partitions of `Fin n` of block-size type `lam` on whose blocks
`w` is strictly increasing (`noninv_lam(w)` in Reiner-Saliola-Welker). -/
noncomputable def noninv {n : ℕ} (lam : Nat.Partition n) (w : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (SetPartition n)).filter
    (fun P => blockType P = lam.parts ∧ isBlockIncreasing P w)).card

/-- The symmetrized shuffling operator `nu_lam = sum_{w in S_n} noninv_lam(w) * w`
in the symmetric group algebra `R[S_n]`. -/
noncomputable def nu (R : Type*) [Semiring R] {n : ℕ} (lam : Nat.Partition n) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  ∑ w : Equiv.Perm (Fin n), MonoidAlgebra.single w (noninv lam w : R)

lemma nu_coeff (R : Type*) [Semiring R] {n : ℕ} (lam : Nat.Partition n)
    (w : Equiv.Perm (Fin n)) :
    (nu R lam).coeff w = (noninv lam w : R) := by
  classical
  simp [nu, Finsupp.single_apply]

lemma monoidAlgebra_coeff_mul_univ {R : Type*} [CommSemiring R] {n : ℕ}
    (x y : MonoidAlgebra R (Equiv.Perm (Fin n))) (w : Equiv.Perm (Fin n)) :
    (x * y).coeff w = ∑ a : Equiv.Perm (Fin n), x.coeff a * y.coeff (a⁻¹ * w) := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  have h1 : ∀ a : Equiv.Perm (Fin n),
      (∑ b ∈ y.coeff.support, if a * b = w then x.coeff a * y.coeff b else 0) =
      x.coeff a * y.coeff (a⁻¹ * w) := by
    intro a
    rw [Finset.sum_eq_single (a⁻¹ * w)]
    · simp
    · intro b _ hb
      have hne : a * b ≠ w := by
        intro h
        apply hb
        calc b = a⁻¹ * (a * b) := by group
          _ = a⁻¹ * w := by rw [h]
      simp [hne]
    · intro hnot
      have h0 : y.coeff (a⁻¹ * w) = 0 := by
        simpa [Finsupp.mem_support_iff] using hnot
      rw [h0, mul_zero, ite_self]
  have hsum : (∑ a ∈ x.coeff.support,
        ∑ b ∈ y.coeff.support, if a * b = w then x.coeff a * y.coeff b else 0) =
      ∑ a ∈ x.coeff.support, x.coeff a * y.coeff (a⁻¹ * w) :=
    Finset.sum_congr rfl fun a _ => h1 a
  rw [hsum]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro a _ ha
  have h0 : x.coeff a = 0 := by
    simpa [Finsupp.mem_support_iff] using ha
  rw [h0, zero_mul]

lemma nu_mul_coeff (R : Type*) [CommSemiring R] {n : ℕ} (lam gam : Nat.Partition n)
    (w : Equiv.Perm (Fin n)) :
    (nu R lam * nu R gam).coeff w =
      ∑ v : Equiv.Perm (Fin n), (noninv lam (w * v⁻¹) : R) * (noninv gam v : R) := by
  rw [monoidAlgebra_coeff_mul_univ]
  refine Fintype.sum_equiv (Equiv.mulLeft w⁻¹ |>.trans (Equiv.inv (Equiv.Perm (Fin n)))) _ _ ?_
  intro a
  simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.inv_apply, nu_coeff]
  congr 2
  group

lemma nu_comm_iff_nat {n : ℕ} (lam gam : Nat.Partition n)
    (R : Type*) [CommRing R] [CharZero R] :
    nu R lam * nu R gam = nu R gam * nu R lam ↔
    ∀ w : Equiv.Perm (Fin n),
      ∑ v : Equiv.Perm (Fin n), noninv lam (w * v⁻¹) * noninv gam v =
      ∑ v : Equiv.Perm (Fin n), noninv gam (w * v⁻¹) * noninv lam v := by
  constructor
  · intro h w
    have hw := congrArg (fun f => f.coeff w) h
    rw [nu_mul_coeff, nu_mul_coeff] at hw
    exact_mod_cast hw
  · intro h
    ext w
    rw [nu_mul_coeff, nu_mul_coeff]
    exact_mod_cast h w

lemma nu_comm_complex_iff_rat {n : ℕ} (lam gam : Nat.Partition n) :
    nu ℂ lam * nu ℂ gam = nu ℂ gam * nu ℂ lam ↔
    nu ℚ lam * nu ℚ gam = nu ℚ gam * nu ℚ lam := by
  rw [nu_comm_iff_nat lam gam ℂ, nu_comm_iff_nat lam gam ℚ]

lemma nu_comm_complex_iff_real {n : ℕ} (lam gam : Nat.Partition n) :
    nu ℂ lam * nu ℂ gam = nu ℂ gam * nu ℂ lam ↔
    nu ℝ lam * nu ℝ gam = nu ℝ gam * nu ℝ lam := by
  rw [nu_comm_iff_nat lam gam ℂ, nu_comm_iff_nat lam gam ℝ]

/-- The image of a set partition under a permutation `w`. -/
def mapSetPartition {n : ℕ} (w : Equiv.Perm (Fin n)) (P : SetPartition n) : SetPartition n where
  parts := P.parts.map ⟨Finset.map w.toEmbedding, Finset.map_injective _⟩
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro s hs t ht hst
    rcases Finset.mem_map.mp hs with ⟨B₁, hB₁, rfl⟩
    rcases Finset.mem_map.mp ht with ⟨B₂, hB₂, rfl⟩
    have hne : B₁ ≠ B₂ := fun h => hst (by simp [h])
    have hdisj : Disjoint B₁ B₂ := P.supIndep.pairwiseDisjoint hB₁ hB₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left] at hdisj ⊢
    intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨b, hb, hab⟩
    have : a = b := w.injective hab.symm
    exact hdisj ha (this ▸ hb)
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_univ,
      iff_true]
    have hx : w⁻¹ x ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [← P.sup_parts, Finset.mem_sup] at hx
    rcases hx with ⟨B, hB, hmem⟩
    exact ⟨B.map w.toEmbedding, ⟨B, hB, rfl⟩, Finset.mem_map.mpr ⟨w⁻¹ x, hmem, by simp⟩⟩
  bot_notMem := by
    intro h
    rcases Finset.mem_map.mp h with ⟨B, hB, hbot⟩
    have : B = ⊥ := by
      ext x
      simp only [Finset.bot_eq_empty, Finset.notMem_empty, iff_false]
      intro hmem
      have hwx : w x ∈ B.map w.toEmbedding := Finset.mem_map.mpr ⟨x, hmem, rfl⟩
      change w x ∈ ({ toFun := Finset.map w.toEmbedding, inj' := Finset.map_injective _ } :
        Finset (Fin n) ↪ Finset (Fin n)) B at hwx
      rw [hbot] at hwx
      exact Finset.notMem_empty _ hwx
    exact P.bot_notMem (this ▸ hB)

lemma blockType_mapSetPartition {n : ℕ} (w : Equiv.Perm (Fin n)) (P : SetPartition n) :
    blockType (mapSetPartition w P) = blockType P := by
  simp [blockType, mapSetPartition, Multiset.map_map]

lemma mapSetPartition_inv {n : ℕ} (w : Equiv.Perm (Fin n)) (P : SetPartition n) :
    mapSetPartition w⁻¹ (mapSetPartition w P) = P := by
  ext B
  simp only [mapSetPartition, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨B', ⟨B₀, hB₀, rfl⟩, rfl⟩
    have hEq : (B₀.map w.toEmbedding).map w⁻¹.toEmbedding = B₀ := by
      ext x
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hx
        exact ⟨w x, ⟨x, hx, rfl⟩, by simp⟩
    simpa [hEq] using hB₀
  · intro hB
    refine ⟨B.map w.toEmbedding, ⟨B, hB, rfl⟩, ?_⟩
    ext x
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨w x, ⟨x, hx, rfl⟩, by simp⟩

lemma isBlockIncreasing_inv_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (P : SetPartition n) :
    isBlockIncreasing (mapSetPartition w P) w⁻¹ ↔ isBlockIncreasing P w := by
  constructor
  · intro h B hB i hi j hj hij
    have hB' : B.map w.toEmbedding ∈ (mapSetPartition w P).parts :=
      Finset.mem_map.mpr ⟨B, hB, rfl⟩
    by_contra hle
    have hlt : w j < w i := lt_of_le_of_ne (not_lt.mp hle) (fun heq => (ne_of_lt hij) (w.injective heq.symm))
    have hback := h _ hB' (w j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
      (w i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩) hlt
    have hwi : w⁻¹ (w i) = i := w.symm_apply_apply i
    have hwj : w⁻¹ (w j) = j := w.symm_apply_apply j
    rw [hwi, hwj] at hback
    exact not_lt_of_gt hij hback
  · intro h B' hB' x hx y hy hxy
    rcases Finset.mem_map.mp hB' with ⟨B, hB, rfl⟩
    rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨j, hj, rfl⟩
    simp only [Equiv.toEmbedding_apply] at hxy ⊢
    have hwi : w⁻¹ (w i) = i := w.symm_apply_apply i
    have hwj : w⁻¹ (w j) = j := w.symm_apply_apply j
    rw [hwi, hwj]
    by_contra hle
    have hlt : j < i := lt_of_le_of_ne (not_lt.mp hle) (fun heq => (ne_of_lt hxy) (congrArg w heq.symm))
    exact not_lt_of_gt hxy (h B hB j hj i hi hlt)

/-- `noninv_lam(w⁻¹) = noninv_lam(w)` for every partition `lam` and permutation `w`. -/
lemma noninv_inv {n : ℕ} (lam : Nat.Partition n) (w : Equiv.Perm (Fin n)) :
    noninv lam w⁻¹ = noninv lam w := by
  unfold noninv
  refine Finset.card_bij (fun P _ => mapSetPartition w⁻¹ P) ?_ ?_ ?_
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    refine ⟨by rw [blockType_mapSetPartition, hP.1], ?_⟩
    have := (isBlockIncreasing_inv_iff w⁻¹ P).mpr hP.2
    simpa using this
  · intro P₁ _ P₂ _ h
    have := congrArg (mapSetPartition w) h
    have h1 : mapSetPartition w (mapSetPartition w⁻¹ P₁) = P₁ := by
      simpa using mapSetPartition_inv w⁻¹ P₁
    have h2 : mapSetPartition w (mapSetPartition w⁻¹ P₂) = P₂ := by
      simpa using mapSetPartition_inv w⁻¹ P₂
    rw [h1, h2] at this
    exact this
  · intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
    refine ⟨mapSetPartition w Q, ?_, mapSetPartition_inv w Q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rw [blockType_mapSetPartition, hQ.1], (isBlockIncreasing_inv_iff w Q).mpr hQ.2⟩

/-! ### Partition Classification & Special Families -/

lemma discretePartition_parts_pos (n : ℕ) {i : ℕ} (hi : i ∈ Multiset.replicate n 1) : 0 < i :=
  (Multiset.mem_replicate.mp hi).2 ▸ Nat.zero_lt_one

lemma discretePartition_parts_sum (n : ℕ) : (Multiset.replicate n 1).sum = n := by simp

/-- The all-singletons partition `(1^n)` of `n`. -/
def discretePartition (n : ℕ) : Nat.Partition n where
  parts := Multiset.replicate n 1
  parts_pos := discretePartition_parts_pos n
  parts_sum := discretePartition_parts_sum n

/-- A partition `lam` of `n` is nontrivial if `lam ∉ {(n), (1^n)}`. -/
def IsNontrivial {n : ℕ} (lam : Nat.Partition n) : Prop :=
  lam ≠ Nat.Partition.indiscrete n ∧ lam ≠ discretePartition n

/-- A partition `lam` is a hook if it has at most one part strictly greater than `1`. -/
def IsHook {n : ℕ} (lam : Nat.Partition n) : Prop :=
  (lam.parts.filter (1 < ·)).card ≤ 1

/-- A partition `lam` has all parts at most `2` (a matching type). -/
def HasPartsLeTwo {n : ℕ} (lam : Nat.Partition n) : Prop :=
  ∀ b ∈ lam.parts, b ≤ 2

/-- A partition `lam` is mixed if it is neither a hook nor has all parts at most `2`. -/
def IsMixed {n : ℕ} (lam : Nat.Partition n) : Prop :=
  ¬ IsHook lam ∧ ¬ HasPartsLeTwo lam

/-- The parts of `lam` sorted in weakly decreasing order. -/
def sortedParts {n : ℕ} (lam : Nat.Partition n) : List ℕ :=
  lam.parts.sort (· ≥ ·)

/-- The largest part `lam_1` (or `0` if `n = 0`). -/
def part1 {n : ℕ} (lam : Nat.Partition n) : ℕ :=
  (sortedParts lam).getD 0 0

/-- The second largest part `lam_2` (or `0` if fewer than 2 parts). -/
def part2 {n : ℕ} (lam : Nat.Partition n) : ℕ :=
  (sortedParts lam).getD 1 0

/-- Multiplicity of part `b` in `lam`. -/
def partMult {n : ℕ} (lam : Nat.Partition n) (b : ℕ) : ℕ :=
  lam.parts.count b

lemma sortedParts_coe {n : ℕ} (lam : Nat.Partition n) :
    (sortedParts lam : Multiset ℕ) = lam.parts :=
  Multiset.sort_eq lam.parts (· ≥ ·)

lemma sortedParts_sum {n : ℕ} (lam : Nat.Partition n) :
    (sortedParts lam).sum = n := by
  rw [← Multiset.sum_coe, sortedParts_coe, lam.parts_sum]

lemma sortedParts_pos {n : ℕ} (lam : Nat.Partition n) {b : ℕ} (hb : b ∈ sortedParts lam) :
    0 < b := by
  have : b ∈ lam.parts := by
    rw [← sortedParts_coe]
    exact Multiset.mem_coe.mpr hb
  exact lam.parts_pos this

lemma sortedParts_pairwise {n : ℕ} (lam : Nat.Partition n) :
    (sortedParts lam).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort lam.parts (· ≥ ·)

/-- The hook partition `(a, 1^{n-a})` for `1 ≤ a ≤ n`. -/
def hookPartition (n a : ℕ) (ha1 : 1 ≤ a) (han : a ≤ n) : Nat.Partition n where
  parts := a ::ₘ Multiset.replicate (n - a) 1
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | hi'
    · omega
    · rw [Multiset.mem_replicate] at hi'
      omega
  parts_sum := by
    simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega

/-- The matching partition `(2^k, 1^{n - 2k})` for `2k ≤ n`. -/
def matchingPartition (n k : ℕ) (hk : 2 * k ≤ n) : Nat.Partition n where
  parts := Multiset.replicate k 2 + Multiset.replicate (n - 2 * k) 1
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.mp hi with h | h
    · rw [Multiset.mem_replicate] at h; omega
    · rw [Multiset.mem_replicate] at h; omega
  parts_sum := by
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega

lemma tripleFamilyPartition_parts_pos (k m : ℕ) {i : ℕ}
    (hi : i ∈ (3 ::ₘ (Multiset.replicate k 2 + Multiset.replicate m 1))) : 0 < i :=
  (Multiset.mem_cons.mp hi).elim
    (fun h => h ▸ Nat.zero_lt_succ 2)
    (fun h => (Multiset.mem_add.mp h).elim
      (fun h2 => (Multiset.mem_replicate.mp h2).2 ▸ Nat.zero_lt_succ 1)
      (fun h1 => (Multiset.mem_replicate.mp h1).2 ▸ Nat.zero_lt_one))

lemma tripleFamilyPartition_parts_sum (k m : ℕ) :
    (3 ::ₘ (Multiset.replicate k 2 + Multiset.replicate m 1)).sum = 3 + 2 * k + m :=
  (Multiset.sum_cons 3 _).trans <|
    (congrArg (3 + ·) <|
      (Multiset.sum_add _ _).trans <|
        congrArg₂ (· + ·)
          (((Multiset.sum_replicate k 2).trans (smul_eq_mul k 2)).trans (Nat.mul_comm k 2))
          (((Multiset.sum_replicate m 1).trans (smul_eq_mul m 1)).trans (Nat.mul_one m))).trans
      (Nat.add_assoc 3 (2 * k) m).symm

/-- The mixed partition `(3, 2^k, 1^m)` of `3 + 2k + m`. -/
def tripleFamilyPartition (k m : ℕ) : Nat.Partition (3 + 2 * k + m) where
  parts := 3 ::ₘ (Multiset.replicate k 2 + Multiset.replicate m 1)
  parts_pos := tripleFamilyPartition_parts_pos k m
  parts_sum := tripleFamilyPartition_parts_sum k m

lemma fourFamilyPartition_parts_pos (k m : ℕ) {i : ℕ}
    (hi : i ∈ (4 ::ₘ (Multiset.replicate k 2 + Multiset.replicate m 1))) : 0 < i :=
  (Multiset.mem_cons.mp hi).elim
    (fun h => h ▸ Nat.zero_lt_succ 3)
    (fun h => (Multiset.mem_add.mp h).elim
      (fun h2 => (Multiset.mem_replicate.mp h2).2 ▸ Nat.zero_lt_succ 1)
      (fun h1 => (Multiset.mem_replicate.mp h1).2 ▸ Nat.zero_lt_one))

lemma fourFamilyPartition_parts_sum (k m : ℕ) :
    (4 ::ₘ (Multiset.replicate k 2 + Multiset.replicate m 1)).sum = 4 + 2 * k + m :=
  (Multiset.sum_cons 4 _).trans <|
    (congrArg (4 + ·) <|
      (Multiset.sum_add _ _).trans <|
        congrArg₂ (· + ·)
          (((Multiset.sum_replicate k 2).trans (smul_eq_mul k 2)).trans (Nat.mul_comm k 2))
          (((Multiset.sum_replicate m 1).trans (smul_eq_mul m 1)).trans (Nat.mul_one m))).trans
      (Nat.add_assoc 4 (2 * k) m).symm

/-- The mixed partition `(4, 2^k, 1^m)` of `4 + 2k + m`. -/
def fourFamilyPartition (k m : ℕ) : Nat.Partition (4 + 2 * k + m) where
  parts := 4 ::ₘ (Multiset.replicate k 2 + Multiset.replicate m 1)
  parts_pos := fourFamilyPartition_parts_pos k m
  parts_sum := fourFamilyPartition_parts_sum k m

lemma isHook_iff_exists {n : ℕ} (hn : 1 ≤ n) (lam : Nat.Partition n) :
    IsHook lam ↔ ∃ (a : ℕ) (ha1 : 1 ≤ a) (han : a ≤ n), lam = hookPartition n a ha1 han := by
  constructor
  · intro h
    by_cases h0 : (lam.parts.filter (1 < ·)) = 0
    · refine ⟨1, le_refl 1, hn, ?_⟩
      ext : 1
      have hall1 : ∀ b ∈ lam.parts, b = 1 := by
        intro b hb
        have hpos := lam.parts_pos hb
        by_contra hne
        have hgt : 1 < b := by omega
        have hmem : b ∈ lam.parts.filter (1 < ·) := Multiset.mem_filter.mpr ⟨hb, hgt⟩
        rw [h0] at hmem
        exact Multiset.notMem_zero b hmem
      have hrep := Multiset.eq_replicate_card.mpr hall1
      have hcard : lam.parts.card = n := by
        have := lam.parts_sum
        rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
        exact this
      have hn1 : n - 1 + 1 = n := by omega
      change lam.parts = 1 ::ₘ Multiset.replicate (n - 1) 1
      rw [hrep, hcard]
      conv_lhs => rw [← hn1]
      rw [Multiset.replicate_succ]
    · have hcard : (lam.parts.filter (1 < ·)).card = 1 := by
        have hpos : 0 < (lam.parts.filter (1 < ·)).card :=
          Multiset.card_pos.mpr h0
        unfold IsHook at h
        omega
      rcases Multiset.card_eq_one.mp hcard with ⟨a, ha⟩
      have hamem : a ∈ lam.parts.filter (1 < ·) := by
        rw [ha]; exact Multiset.mem_singleton_self a
      have ha_in : a ∈ lam.parts := (Multiset.mem_filter.mp hamem).1
      have ha_gt : 1 < a := (Multiset.mem_filter.mp hamem).2
      have ha_le : a ≤ n := Nat.Partition.le_of_mem_parts ha_in
      refine ⟨a, by omega, ha_le, ?_⟩
      ext : 1
      have hsplit := (Multiset.filter_add_not (1 < ·) lam.parts).symm
      rw [ha] at hsplit
      have hnot : ∀ b ∈ lam.parts.filter (fun x => ¬ 1 < x), b = 1 := by
        intro b hb
        have hb1 := lam.parts_pos (Multiset.mem_filter.mp hb).1
        have hb2 := (Multiset.mem_filter.mp hb).2
        omega
      have hrep := Multiset.eq_replicate_card.mpr hnot
      have hsum := lam.parts_sum
      rw [hsplit, hrep, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate,
        smul_eq_mul, mul_one] at hsum
      have hcard_not : (lam.parts.filter (fun x => ¬ 1 < x)).card = n - a := by omega
      rw [hsplit, hrep, hcard_not]
      change ({a} : Multiset ℕ) + Multiset.replicate (n - a) 1 = a ::ₘ Multiset.replicate (n - a) 1
      rw [Multiset.singleton_add]
  · rintro ⟨a, ha1, han, rfl⟩
    unfold IsHook hookPartition
    simp only [Multiset.filter_cons]
    have hrep : Multiset.filter (1 < ·) (Multiset.replicate (n - a) 1) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro b hb
      rw [Multiset.mem_replicate] at hb
      omega
    rw [hrep]
    split_ifs
    · exact le_of_eq (Multiset.card_singleton a)
    · exact Nat.zero_le 1

lemma hasPartsLeTwo_iff_exists {n : ℕ} (lam : Nat.Partition n) :
    HasPartsLeTwo lam ↔ ∃ (k : ℕ) (hk : 2 * k ≤ n), lam = matchingPartition n k hk := by
  constructor
  · intro h
    set k := lam.parts.count 2
    have hsplit := (Multiset.filter_add_not (2 = ·) lam.parts).symm
    have h2 : lam.parts.filter (2 = ·) = Multiset.replicate k 2 := by
      rw [Multiset.filter_eq]
    have h1_all : ∀ b ∈ lam.parts.filter (fun x => ¬ 2 = x), b = 1 := by
      intro b hb
      have hb1 := lam.parts_pos (Multiset.mem_filter.mp hb).1
      have hb2 := h b (Multiset.mem_filter.mp hb).1
      have hb3 := (Multiset.mem_filter.mp hb).2
      omega
    have h1 := Multiset.eq_replicate_card.mpr h1_all
    have hsum := lam.parts_sum
    rw [hsplit, h2, h1, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
      smul_eq_mul, smul_eq_mul, mul_one] at hsum
    have hk : 2 * k ≤ n := by omega
    refine ⟨k, hk, ?_⟩
    ext : 1
    have hcard1 : (lam.parts.filter (fun x => ¬ 2 = x)).card = n - 2 * k := by omega
    rw [hsplit, h2, h1, hcard1]
    rfl
  · rintro ⟨k, hk, rfl⟩ b hb
    rcases Multiset.mem_add.mp hb with h2 | h1
    · rw [Multiset.mem_replicate] at h2; omega
    · rw [Multiset.mem_replicate] at h1; omega

lemma isMixed_iff_parts {n : ℕ} (lam : Nat.Partition n) :
    IsMixed lam ↔ 3 ≤ part1 lam ∧ 2 ≤ part2 lam := by
  unfold IsMixed IsHook HasPartsLeTwo part1 part2
  have hsorted := sortedParts_coe lam
  have hpair := sortedParts_pairwise lam
  constructor
  · rintro ⟨hnh, hn2⟩
    push Not at hn2
    rcases hn2 with ⟨b, hb, hb2⟩
    have hlen : 2 ≤ (sortedParts lam).length := by
      by_contra hlt
      have hle : (sortedParts lam).length ≤ 1 := by omega
      have hcard : (lam.parts.filter (1 < ·)).card ≤ lam.parts.card :=
        Multiset.card_le_card (Multiset.filter_le _ _)
      have hcl : lam.parts.card = (sortedParts lam).length := by
        rw [← hsorted, Multiset.coe_card]
      exact hnh (by omega)
    match hL : sortedParts lam with
    | [] => simp [hL] at hlen
    | [x] => simp [hL] at hlen
    | x :: y :: rest =>
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      have hx : 3 ≤ x := by
        have hbmem : b ∈ x :: y :: rest := by
          rw [← hL, ← Multiset.mem_coe, hsorted]; exact hb
        rcases List.mem_cons.mp hbmem with rfl | hb'
        · omega
        · rw [hL, List.pairwise_cons] at hpair
          have hxb := hpair.1 b hb'
          omega
      have hy : 2 ≤ y := by
        by_contra hylt
        have hyle : y ≤ 1 := by omega
        rw [hL, List.pairwise_cons] at hpair
        have hpair2 := hpair.2
        rw [List.pairwise_cons] at hpair2
        have hrest : ∀ z ∈ rest, z ≤ 1 := fun z hz => le_trans (hpair2.1 z hz) hyle
        have hfilt : (lam.parts.filter (1 < ·)).card ≤ 1 := by
          rw [← hsorted, hL]
          have hrest0 : Multiset.filter (1 < ·) (rest : Multiset ℕ) = 0 := by
            rw [Multiset.filter_eq_nil]
            intro z hz
            have := hrest z (Multiset.mem_coe.mp hz)
            omega
          change (Multiset.filter (1 < ·) (x ::ₘ y ::ₘ (rest : Multiset ℕ))).card ≤ 1
          have hny : ¬ (1 < y) := by omega
          simp only [Multiset.filter_cons, hrest0, hny, ite_false]
          split_ifs
          · exact le_of_eq (Multiset.card_singleton x)
          · exact Nat.zero_le 1
        exact hnh hfilt
      exact ⟨hx, hy⟩
  · rintro ⟨h1, h2⟩
    match hL : sortedParts lam with
    | [] => simp [hL] at h1
    | [x] => simp [hL] at h2
    | x :: y :: rest =>
      simp only [hL, List.getD_cons_zero, List.getD_cons_succ] at h1 h2
      constructor
      · intro hhook
        have hcard : 2 ≤ (lam.parts.filter (1 < ·)).card := by
          rw [← hsorted, hL]
          change 2 ≤ (Multiset.filter (1 < ·) (x ::ₘ y ::ₘ (rest : Multiset ℕ))).card
          simp only [Multiset.filter_cons]
          have hx1 : 1 < x := by omega
          have hy1 : 1 < y := by omega
          simp [hx1, hy1]
        omega
      · intro hle2
        have hxmem : x ∈ lam.parts := by
          rw [← hsorted, hL]; simp
        have := hle2 x hxmem
        omega

/-! ### Labeled Words and Placement Factorization (`eq:H1`) -/

/-- The reference block index of position `i` for a list of positive block sizes `L`. -/
def blockOfAux : (L : List ℕ) → (offset : ℕ) → (i : ℕ) → ℕ
  | [], _, _ => 0
  | b :: rest, off, i => if i < off + b then 0 else 1 + blockOfAux rest (off + b) i

/-- Reference block index in `Fin L.length` for `i : Fin n` given `L.sum = n`. -/
def blockOf {n : ℕ} (L : List ℕ) (hsum : L.sum = n) (i : Fin n) : Fin L.length :=
  ⟨blockOfAux L 0 i.val, by
    have haux : ∀ (M : List ℕ) (off k : ℕ), off ≤ k → k < off + M.sum →
        blockOfAux M off k < M.length := by
      intro M
      induction M with
      | nil => intro off k h1 h2; simp at h2; omega
      | cons b rest ih =>
        intro off k h1 h2
        simp only [blockOfAux, List.length_cons, List.sum_cons] at h2 ⊢
        split_ifs with hlt
        · omega
        · have := ih (off + b) k (by omega) (by omega)
          omega
    exact haux L 0 i.val (Nat.zero_le _) (by omega)⟩

/-- A labeled word of block-size list `L` is a permutation `s` of `Fin n` that is
strictly increasing on each reference block `blockOf L ⁻¹' {b}`. -/
abbrev LabeledWord {n : ℕ} (L : List ℕ) (hsum : L.sum = n) : Type :=
  { s : Equiv.Perm (Fin n) // ∀ i j : Fin n, blockOf L hsum i = blockOf L hsum j → i < j → s i < s j }

/-- The block-label symmetry factor `D_lam = prod_{b >= 1} m_b(lam)!`. -/
def D_factor {n : ℕ} (lam : Nat.Partition n) : ℕ :=
  ∏ b ∈ lam.parts.toFinset, Nat.factorial (lam.parts.count b)

lemma D_factor_pos {n : ℕ} (lam : Nat.Partition n) : 0 < D_factor lam := by
  unfold D_factor
  exact Finset.prod_pos (fun _ _ => Nat.factorial_pos _)

/-- The reference block `b` as a `Finset (Fin n)`. -/
def refBlock {n : ℕ} (L : List ℕ) (hsum : L.sum = n) (b : Fin L.length) : Finset (Fin n) :=
  Finset.univ.filter (fun i => blockOf L hsum i = b)

lemma card_refBlock {n : ℕ} (L : List ℕ) (hsum : L.sum = n) (b : Fin L.length) :
    (refBlock L hsum b).card = L[b.val] := by
  have haux : ∀ (M : List ℕ) (off : ℕ) (m : ℕ) (hm : m < M.length),
      ((Finset.Ico off (off + M.sum)).filter (fun k => blockOfAux M off k = m)).card = M[m] := by
    intro M
    induction M with
    | nil => intro _ m hm; simp at hm
    | cons a rest ih =>
      intro off m hm
      cases m with
      | zero =>
        have hEq : (Finset.Ico off (off + (a :: rest).sum)).filter
            (fun k => blockOfAux (a :: rest) off k = 0) = Finset.Ico off (off + a) := by
          ext k
          rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ico]
          simp only [blockOfAux, List.sum_cons]
          constructor
          · rintro ⟨⟨h1, _⟩, h2⟩
            split_ifs at h2 with hlt
            · exact ⟨h1, hlt⟩
            · omega
          · rintro ⟨h1, h2⟩
            refine ⟨⟨h1, by omega⟩, ?_⟩
            simp [h2]
        rw [hEq, Nat.card_Ico]
        simp
      | succ m' =>
        have hEq : (Finset.Ico off (off + (a :: rest).sum)).filter
            (fun k => blockOfAux (a :: rest) off k = m' + 1) =
            (Finset.Ico (off + a) (off + a + rest.sum)).filter
            (fun k => blockOfAux rest (off + a) k = m') := by
          ext k
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ico]
          simp only [blockOfAux, List.sum_cons]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            split_ifs at h3 with hlt
            exact ⟨⟨by omega, by omega⟩, by omega⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩
            have hnot : ¬ k < off + a := by omega
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [ite_eq_right hnot, h3, add_comm]
        rw [hEq]
        exact ih (off + a) m' (by simpa using hm)
  have hcard := haux L 0 b.val b.isLt
  simp only [zero_add, hsum] at hcard
  rw [← hcard]
  refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    simp only [refBlock, Finset.mem_filter, Finset.mem_univ, true_and, blockOf, Fin.ext_iff] at hi
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨Nat.zero_le _, i.isLt⟩, hi⟩
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ico] at hk
    refine ⟨⟨k, hk.1.2⟩, ?_, rfl⟩
    simp [refBlock, blockOf, Fin.ext_iff, hk.2]

/-- The group-algebra placement element `K_L = sum_{u : LabeledWord L} u`. -/
noncomputable def K_elem (R : Type*) [Semiring R] {n : ℕ} (L : List ℕ) (hsum : L.sum = n) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  ∑ u : LabeledWord L hsum, MonoidAlgebra.single u.1 (1 : R)

/-- The adjoint placement element `K_L^* = sum_{u : LabeledWord L} u⁻¹`. -/
noncomputable def K_elem_adj (R : Type*) [Semiring R] {n : ℕ} (L : List ℕ) (hsum : L.sum = n) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  ∑ u : LabeledWord L hsum, MonoidAlgebra.single u.1⁻¹ (1 : R)

/-- Any set partition of `Fin n` induced by a labeled word `u` has block-size multiset `lam.parts`. -/
def wordToSetPartition {n : ℕ} (lam : Nat.Partition n)
    (u : LabeledWord (sortedParts lam) (sortedParts_sum lam)) : SetPartition n where
  parts := Finset.univ.image (fun b : Fin (sortedParts lam).length =>
    (refBlock (sortedParts lam) (sortedParts_sum lam) b).map u.1.toEmbedding)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro s hs t ht hst
    rcases Finset.mem_image.mp hs with ⟨b₁, _, rfl⟩
    rcases Finset.mem_image.mp ht with ⟨b₂, _, rfl⟩
    have hne : b₁ ≠ b₂ := fun h => hst (by simp [h])
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨j, hj, hij⟩
    have heq : i = j := u.1.injective hij.symm
    simp only [refBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hne (hi.symm.trans (heq ▸ hj))
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    refine ⟨(refBlock (sortedParts lam) (sortedParts_sum lam)
        (blockOf (sortedParts lam) (sortedParts_sum lam) (u.1⁻¹ x))).map u.1.toEmbedding,
      ⟨blockOf (sortedParts lam) (sortedParts_sum lam) (u.1⁻¹ x), rfl⟩, ?_⟩
    exact Finset.mem_map.mpr ⟨u.1⁻¹ x, by simp [refBlock], by simp⟩
  bot_notMem := by
    intro h
    rcases Finset.mem_image.mp h with ⟨b, _, hbot⟩
    have hcard : ((refBlock (sortedParts lam) (sortedParts_sum lam) b).map u.1.toEmbedding).card = 0 := by
      rw [hbot]; rfl
    rw [Finset.card_map, card_refBlock] at hcard
    have hpos := sortedParts_pos lam (List.getElem_mem b.isLt)
    omega

lemma blockType_wordToSetPartition {n : ℕ} (lam : Nat.Partition n)
    (u : LabeledWord (sortedParts lam) (sortedParts_sum lam)) :
    blockType (wordToSetPartition lam u) = lam.parts := by
  have hinj : Function.Injective (fun b : Fin (sortedParts lam).length =>
      (refBlock (sortedParts lam) (sortedParts_sum lam) b).map u.1.toEmbedding) := by
    intro b₁ b₂ h
    have hne : (refBlock (sortedParts lam) (sortedParts_sum lam) b₁).Nonempty := by
      rw [← Finset.card_pos, card_refBlock]
      exact sortedParts_pos lam (List.getElem_mem b₁.isLt)
    rcases hne with ⟨i, hi⟩
    have hmem : u.1 i ∈ (refBlock (sortedParts lam) (sortedParts_sum lam) b₂).map u.1.toEmbedding := by
      have hmem1 : u.1 i ∈ (refBlock (sortedParts lam) (sortedParts_sum lam) b₁).map u.1.toEmbedding :=
        Finset.mem_map.mpr ⟨i, hi, rfl⟩
      dsimp only at h
      rwa [← h]
    rcases Finset.mem_map.mp hmem with ⟨j, hj, hij⟩
    have heq : i = j := u.1.injective hij.symm
    simp only [refBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hi.symm.trans (heq ▸ hj)
  unfold blockType wordToSetPartition
  simp only
  have hval : (Finset.univ.image (fun b : Fin (sortedParts lam).length =>
      (refBlock (sortedParts lam) (sortedParts_sum lam) b).map u.1.toEmbedding)).val =
      (Finset.univ : Finset (Fin (sortedParts lam).length)).val.map
        (fun b => (refBlock (sortedParts lam) (sortedParts_sum lam) b).map u.1.toEmbedding) := by
    rw [Finset.image_val_of_injOn (fun a _ b _ h => hinj h)]
  rw [hval, Multiset.map_map]
  have hfun : (Finset.card ∘ fun b : Fin (sortedParts lam).length =>
      (refBlock (sortedParts lam) (sortedParts_sum lam) b).map u.1.toEmbedding) =
      fun b => (sortedParts lam)[b.val] := by
    ext b
    simp [card_refBlock]
  rw [hfun]
  have hlist : ((Finset.univ : Finset (Fin (sortedParts lam).length)).val.map
      (fun b => (sortedParts lam)[b.val])) = ((sortedParts lam : List ℕ) : Multiset ℕ) := by
    have h1 : (Finset.univ : Finset (Fin (sortedParts lam).length)).val =
        ((List.finRange (sortedParts lam).length : List (Fin (sortedParts lam).length)) : Multiset _) := by
      simp [Fin.univ_def]
    rw [h1, Multiset.map_coe, List.map_getElem_finRange]
  rw [hlist, sortedParts_coe]

lemma iso_val_eq {n : ℕ} {L : List ℕ} {hsum : L.sum = n} {f : Fin L.length → Finset (Fin n)}
    (iso : ∀ b, refBlock L hsum b ≃o f b) {b₁ b₂ : Fin L.length} (hb : b₁ = b₂)
    {i : Fin n} (hi₁ : i ∈ refBlock L hsum b₁) (hi₂ : i ∈ refBlock L hsum b₂) :
    (iso b₁ ⟨i, hi₁⟩).val = (iso b₂ ⟨i, hi₂⟩).val := by
  subst hb
  rfl

/-- Exact labeled-word placement factorization in `MonoidAlgebra R (Equiv.Perm (Fin n))`
(`eq:H1` in `paper.tex`): `D_lam * nu_lam = K_lam * K_lam^*`. -/
theorem placement_factorization (R : Type*) [CommSemiring R] {n : ℕ} (lam : Nat.Partition n) :
    (D_factor lam : R) • nu R lam =
      K_elem R (sortedParts lam) (sortedParts_sum lam) *
      K_elem_adj R (sortedParts lam) (sortedParts_sum lam) := by
  classical
  ext w
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, nu_coeff]
  simp only [K_elem, K_elem_adj, Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single,
    mul_one, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.single_apply]
  suffices hnat :
      D_factor lam * noninv lam w =
      ∑ u : LabeledWord (sortedParts lam) (sortedParts_sum lam),
        ∑ v : LabeledWord (sortedParts lam) (sortedParts_sum lam),
          if v.1 * u.1⁻¹ = w then 1 else 0 by
    have hcast := congrArg (fun m : ℕ => (m : R)) hnat
    rw [Nat.cast_mul] at hcast
    rw [hcast]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  set L := sortedParts lam
  set hsum := sortedParts_sum lam
  have hrhs :
      (∑ u : LabeledWord L hsum, ∑ v : LabeledWord L hsum, if v.1 * u.1⁻¹ = w then 1 else 0) =
      ((Finset.univ : Finset (LabeledWord L hsum)).filter
        (fun u => ∀ i j : Fin n, blockOf L hsum i = blockOf L hsum j → i < j →
          (w * u.1) i < (w * u.1) j)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hwu : ∀ i j : Fin n, blockOf L hsum i = blockOf L hsum j → i < j →
        (w * u.1) i < (w * u.1) j
    · rw [ite_eq_left hwu]
      rw [Finset.sum_eq_single ⟨w * u.1, hwu⟩]
      · simp
      · intro v _ hv
        have hne : v.1 * u.1⁻¹ ≠ w := by
          intro heq
          apply hv
          ext x
          have : v.1 = w * u.1 := by
            calc v.1 = v.1 * u.1⁻¹ * u.1 := by group
              _ = w * u.1 := by rw [heq]
          simp [this]
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hwu]
      refine Finset.sum_eq_zero fun v _ => ?_
      have hne : v.1 * u.1⁻¹ ≠ w := by
        intro heq
        have hv : v.1 = w * u.1 := by
          calc v.1 = v.1 * u.1⁻¹ * u.1 := by group
            _ = w * u.1 := by rw [heq]
        exact hwu (hv ▸ v.2)
      simp [hne]
  rw [hrhs]
  have hinc_iff : ∀ u : LabeledWord L hsum,
      (∀ i j : Fin n, blockOf L hsum i = blockOf L hsum j → i < j → (w * u.1) i < (w * u.1) j) ↔
      isBlockIncreasing (wordToSetPartition lam u) w := by
    intro u
    constructor
    · intro h B hB x hx y hy hxy
      rcases Finset.mem_image.mp hB with ⟨b, _, rfl⟩
      rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨j, hj, rfl⟩
      simp only [refBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hij : i < j := by
        by_contra hle
        have hji : j < i := lt_of_le_of_ne (not_lt.mp hle) (fun heq => (ne_of_lt hxy) (congrArg u.1 heq.symm))
        exact not_lt_of_gt hxy (u.2 j i (hj.trans hi.symm) hji)
      exact h i j (hi.trans hj.symm) hij
    · intro h i j hblk hij
      have hB : (refBlock L hsum (blockOf L hsum i)).map u.1.toEmbedding ∈
          (wordToSetPartition lam u).parts :=
        Finset.mem_image.mpr ⟨blockOf L hsum i, Finset.mem_univ _, rfl⟩
      have hx : u.1 i ∈ (refBlock L hsum (blockOf L hsum i)).map u.1.toEmbedding :=
        Finset.mem_map.mpr ⟨i, by simp [refBlock], rfl⟩
      have hy : u.1 j ∈ (refBlock L hsum (blockOf L hsum i)).map u.1.toEmbedding :=
        Finset.mem_map.mpr ⟨j, by simp [refBlock, hblk], rfl⟩
      exact h _ hB (u.1 i) hx (u.1 j) hy (u.2 i j hblk hij)
  set S_P := (Finset.univ : Finset (SetPartition n)).filter
    (fun P => blockType P = lam.parts ∧ isBlockIncreasing P w)
  set S_u := (Finset.univ : Finset (LabeledWord L hsum)).filter
    (fun u => isBlockIncreasing (wordToSetPartition lam u) w)
  have hSu_eq :
      ((Finset.univ : Finset (LabeledWord L hsum)).filter
        (fun u => ∀ i j : Fin n, blockOf L hsum i = blockOf L hsum j → i < j →
          (w * u.1) i < (w * u.1) j)) = S_u := by
    ext u
    simp only [S_u, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hinc_iff u
  rw [hSu_eq]
  have hfiber : ∀ P ∈ S_P,
      (S_u.filter (fun u => wordToSetPartition lam u = P)).card = D_factor lam := by
    intro P hP
    simp only [S_P, Finset.mem_filter, Finset.mem_univ, true_and] at hP
    let GoodMap := { f : Fin L.length → Finset (Fin n) //
      Function.Injective f ∧ (∀ b, f b ∈ P.parts) ∧ (∀ b, (f b).card = L[b.val]) }
    have hEquiv : (S_u.filter (fun u => wordToSetPartition lam u = P)).card =
        Fintype.card GoodMap := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      refine
        { toFun := fun ⟨u, hu⟩ =>
            ⟨fun b => (refBlock L hsum b).map u.1.toEmbedding, ?_, ?_, ?_⟩
          invFun := fun f => ?_
          left_inv := ?_
          right_inv := ?_ }
      · intro b₁ b₂ h
        have hne : (refBlock L hsum b₁).Nonempty := by
          rw [← Finset.card_pos, card_refBlock]
          exact sortedParts_pos lam (List.getElem_mem b₁.isLt)
        rcases hne with ⟨i, hi⟩
        have hmem1 : u.1 i ∈ (refBlock L hsum b₁).map u.1.toEmbedding :=
          Finset.mem_map.mpr ⟨i, hi, rfl⟩
        dsimp only at h
        have hmem : u.1 i ∈ (refBlock L hsum b₂).map u.1.toEmbedding := h ▸ hmem1
        rcases Finset.mem_map.mp hmem with ⟨j, hj, hij⟩
        have heq : i = j := u.1.injective hij.symm
        simp only [refBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        exact hi.symm.trans (heq ▸ hj)
      · intro b
        simp only [Finset.mem_filter] at hu
        rw [← hu.2]
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
      · intro b
        rw [Finset.card_map, card_refBlock]
      · have hsurj : ∀ B ∈ P.parts, ∃ b : Fin L.length, f.1 b = B := by
          have hcardP : P.parts.card = L.length := by
            have := congrArg Multiset.card hP.1
            simp only [blockType, Multiset.card_map, Finset.card_def] at this
            rw [← sortedParts_coe lam, Multiset.coe_card] at this
            exact this
          have himg : Finset.univ.image f.1 = P.parts := by
            apply Finset.eq_of_subset_of_card_le
            · intro B hB
              rcases Finset.mem_image.mp hB with ⟨b, _, rfl⟩
              exact f.2.2.1 b
            · rw [Finset.card_image_of_injective _ f.2.1, Finset.card_fin, hcardP]
          intro B hB
          rw [← himg] at hB
          rcases Finset.mem_image.mp hB with ⟨b, _, hb⟩
          exact ⟨b, hb⟩
        let iso : ∀ b : Fin L.length, refBlock L hsum b ≃o f.1 b := fun b =>
          (Finset.orderIsoOfFin (refBlock L hsum b) (card_refBlock L hsum b)).symm.trans
            (Finset.orderIsoOfFin (f.1 b) (f.2.2.2 b))
        let toFunPerm : Fin n → Fin n := fun i =>
          (iso (blockOf L hsum i) ⟨i, by simp [refBlock]⟩).val
        have hinjPerm : Function.Injective toFunPerm := by
          intro i j hij
          have hi : toFunPerm i ∈ f.1 (blockOf L hsum i) := (iso _ _).2
          have hj : toFunPerm j ∈ f.1 (blockOf L hsum j) := (iso _ _).2
          have hblk : blockOf L hsum i = blockOf L hsum j := by
            by_contra hne
            have hdisj := P.supIndep.pairwiseDisjoint (f.2.2.1 (blockOf L hsum i))
              (f.2.2.1 (blockOf L hsum j)) (fun h => hne (f.2.1 h))
            change Disjoint _ _ at hdisj
            rw [Finset.disjoint_left] at hdisj
            exact hdisj hi (hij ▸ hj)
          have h1 : (iso (blockOf L hsum i) ⟨i, by simp [refBlock]⟩).val =
              (iso (blockOf L hsum i) ⟨j, by simp [refBlock, hblk]⟩).val :=
            hij.trans (iso_val_eq iso hblk.symm (by simp [refBlock]) (by simp [refBlock, hblk]))
          have h2 := (iso (blockOf L hsum i)).injective (Subtype.ext h1)
          exact congrArg Subtype.val h2
        let perm : Equiv.Perm (Fin n) := Equiv.ofBijective toFunPerm
          (Finite.injective_iff_bijective.mp hinjPerm)
        have hword : ∀ i j : Fin n, blockOf L hsum i = blockOf L hsum j → i < j → perm i < perm j := by
          intro i j hblk hij
          change toFunPerm i < toFunPerm j
          have hlt : (⟨i, by simp [refBlock]⟩ : refBlock L hsum (blockOf L hsum i)) <
              ⟨j, by simp [refBlock, hblk]⟩ := hij
          have hlt' : (iso (blockOf L hsum i) ⟨i, by simp [refBlock]⟩).val <
              (iso (blockOf L hsum i) ⟨j, by simp [refBlock, hblk]⟩).val :=
            (iso (blockOf L hsum i)).strictMono hlt
          have hjeq : (iso (blockOf L hsum i) ⟨j, by simp [refBlock, hblk]⟩).val = toFunPerm j :=
            iso_val_eq iso hblk (by simp [refBlock, hblk]) (by simp [refBlock])
          rw [hjeq] at hlt'
          exact hlt'
        let u : LabeledWord L hsum := ⟨perm, hword⟩
        have hpart : wordToSetPartition lam u = P := by
          ext B
          simp only [wordToSetPartition, Finset.mem_image, Finset.mem_univ, true_and]
          have hmap : ∀ b, (refBlock L hsum b).map perm.toEmbedding = f.1 b := by
            intro b
            ext x
            simp only [Finset.mem_map, Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨i, hi, rfl⟩
              have hb : blockOf L hsum i = b := by simpa [refBlock] using hi
              have hx : toFunPerm i ∈ f.1 (blockOf L hsum i) := (iso _ _).2
              change toFunPerm i ∈ f.1 b
              rwa [← hb]
            · intro hx
              let y := (iso b).symm ⟨x, hx⟩
              refine ⟨y.1, y.2, ?_⟩
              have hb : blockOf L hsum y.1 = b := by simpa [refBlock] using y.2
              change toFunPerm y.1 = x
              have hval : toFunPerm y.1 = (iso b y).val :=
                iso_val_eq iso hb (by simp [refBlock]) y.2
              rw [hval]
              exact congrArg Subtype.val ((iso b).apply_symm_apply ⟨x, hx⟩)
          constructor
          · rintro ⟨b, hb⟩
            rw [hmap b] at hb
            rw [← hb]; exact f.2.2.1 b
          · intro hB
            rcases hsurj B hB with ⟨b, hb⟩
            exact ⟨b, (hmap b).trans hb⟩
        exact ⟨u, by
          simp only [S_u, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hpart.symm ▸ hP.2, hpart⟩⟩
      · rintro ⟨u, hu⟩
        apply Subtype.ext
        apply Subtype.ext
        ext i
        set b := blockOf L hsum i
        have hinc_b : StrictMono (fun x : refBlock L hsum b =>
            (⟨u.1 x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩ :
              (refBlock L hsum b).map u.1.toEmbedding)) := by
          intro x y hxy
          have hbx : blockOf L hsum x.1 = b := by simpa [refBlock] using x.2
          have hby : blockOf L hsum y.1 = b := by simpa [refBlock] using y.2
          exact u.2 x.1 y.1 (hbx.trans hby.symm) hxy
        have hbij_b : Function.Bijective (fun x : refBlock L hsum b =>
            (⟨u.1 x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩ :
              (refBlock L hsum b).map u.1.toEmbedding)) := by
          refine ⟨fun x y h => Subtype.ext (u.1.injective (congrArg Subtype.val h)), ?_⟩
          rintro ⟨z, hz⟩
          rcases Finset.mem_map.mp hz with ⟨x, hx, rfl⟩
          exact ⟨⟨x, hx⟩, rfl⟩
        let e_u : refBlock L hsum b ≃o (refBlock L hsum b).map u.1.toEmbedding :=
          ⟨Equiv.ofBijective _ hbij_b, by
            intro x y
            exact hinc_b.le_iff_le⟩
        let e_std : refBlock L hsum b ≃o (refBlock L hsum b).map u.1.toEmbedding :=
          (Finset.orderIsoOfFin (refBlock L hsum b) (card_refBlock L hsum b)).symm.trans
            (Finset.orderIsoOfFin ((refBlock L hsum b).map u.1.toEmbedding)
              (by rw [Finset.card_map, card_refBlock]))
        have heq : e_std = e_u := Subsingleton.elim _ _
        exact congrArg Fin.val
          (congrArg Subtype.val (congrFun (OrderIso.ext_iff.mp heq) ⟨i, by simp [refBlock, b]⟩))
      · intro f
        apply Subtype.ext
        ext b x
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        let iso : ∀ b' : Fin L.length, refBlock L hsum b' ≃o f.1 b' := fun b' =>
          (Finset.orderIsoOfFin (refBlock L hsum b') (card_refBlock L hsum b')).symm.trans
            (Finset.orderIsoOfFin (f.1 b') (f.2.2.2 b'))
        constructor
        · rintro ⟨i, hi, rfl⟩
          have hb : blockOf L hsum i = b := by simpa [refBlock] using hi
          have hx : (iso (blockOf L hsum i) ⟨i, by simp [refBlock]⟩).val ∈ f.1 (blockOf L hsum i) :=
            (iso _ _).2
          change (iso (blockOf L hsum i) ⟨i, by simp [refBlock]⟩).val ∈ f.1 b
          rwa [← hb]
        · intro hx
          let y := (iso b).symm ⟨x, hx⟩
          refine ⟨y.1, y.2, ?_⟩
          have hb : blockOf L hsum y.1 = b := by simpa [refBlock] using y.2
          change (iso (blockOf L hsum y.1) ⟨y.1, by simp [refBlock]⟩).val = x
          have hval : (iso (blockOf L hsum y.1) ⟨y.1, by simp [refBlock]⟩).val = (iso b y).val :=
            iso_val_eq iso hb (by simp [refBlock]) y.2
          rw [hval]
          exact congrArg Subtype.val ((iso b).apply_symm_apply ⟨x, hx⟩)
    rw [hEquiv]
    let idxOf (s : ℕ) := { b : Fin L.length // L[b.val] = s }
    let blkOf (s : ℕ) := { B : Finset (Fin n) // B ∈ P.parts ∧ B.card = s }
    have hcard_idx : ∀ s, Fintype.card (idxOf s) = lam.parts.count s := by
      intro s
      have h1 : Fintype.card (idxOf s) = (List.finRange L.length).countP (fun b => L[b.val] == s) := by
        rw [Fintype.card_subtype]
        have hfin : (Finset.univ.filter (fun b : Fin L.length => L[b.val] = s)).card =
            ((List.finRange L.length).filter (fun b => decide (L[b.val] = s))).length := by
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange L.length).filter _)]
          congr 1
          ext b
          simp
        rw [hfin, List.countP_eq_length_filter]
        congr 1
      rw [h1, List.countP_eq_length_filter]
      have h2 : ((List.finRange L.length).filter (fun b => L[b.val] == s)).length =
          (L.filter (fun x => x == s)).length := by
        have hmap := List.map_getElem_finRange (l := L)
        conv_rhs => rw [← hmap, List.filter_map, List.length_map]
        rfl
      rw [h2, ← List.countP_eq_length_filter, ← List.count_eq_countP', ← Multiset.coe_count,
        sortedParts_coe lam]
    have hcard_blk : ∀ s, Fintype.card (blkOf s) = lam.parts.count s := by
      intro s
      have h1 : lam.parts.count s = (blockType P).count s := by rw [hP.1]
      rw [h1, blockType, Multiset.count_map]
      rw [Fintype.card_subtype]
      have h2 : (Finset.univ.filter (fun B : Finset (Fin n) => B ∈ P.parts ∧ B.card = s)).card =
          (P.parts.filter (fun B => B.card = s)).card := by
        congr 1; ext B; simp
      rw [h2, Finset.card_def]
      congr 1
      change Multiset.filter (fun B => B.card = s) P.parts.val =
        Multiset.filter (fun a => s = a.card) P.parts.val
      congr 1; ext B; exact eq_comm
    have hg_eq : ∀ (g : ∀ s : lam.parts.toFinset, idxOf s.1 ≃ blkOf s.1)
        (s₁ s₂ : lam.parts.toFinset) (hs : s₁ = s₂)
        (b : Fin L.length) (hb₁ : L[b.val] = s₁.1) (hb₂ : L[b.val] = s₂.1),
        (g s₁ ⟨b, hb₁⟩).1 = (g s₂ ⟨b, hb₂⟩).1 := by
      intro g s₁ s₂ hs b hb₁ hb₂
      subst hs
      rfl
    have hGoodEquiv : GoodMap ≃ ∀ s : lam.parts.toFinset, idxOf s.1 ≃ blkOf s.1 :=
      { toFun := fun f s =>
          Equiv.ofBijective (fun b => ⟨f.1 b.1, f.2.2.1 b.1, (f.2.2.2 b.1).trans b.2⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun b₁ b₂ h => Subtype.ext (f.2.1 (congrArg Subtype.val h)),
               by rw [hcard_idx, hcard_blk]⟩)
        invFun := fun g =>
          ⟨fun b =>
            have hmem : L[b.val] ∈ lam.parts.toFinset := by
              rw [Multiset.mem_toFinset, ← sortedParts_coe lam]
              exact Multiset.mem_coe.mpr (List.getElem_mem b.isLt)
            (g ⟨L[b.val], hmem⟩ ⟨b, rfl⟩).1,
           by
            intro b₁ b₂ h
            dsimp only at h
            have hmem₁ : L[b₁.val] ∈ lam.parts.toFinset := by
              rw [Multiset.mem_toFinset, ← sortedParts_coe lam]
              exact Multiset.mem_coe.mpr (List.getElem_mem b₁.isLt)
            have hmem₂ : L[b₂.val] ∈ lam.parts.toFinset := by
              rw [Multiset.mem_toFinset, ← sortedParts_coe lam]
              exact Multiset.mem_coe.mpr (List.getElem_mem b₂.isLt)
            have hc₁ : (g ⟨L[b₁.val], hmem₁⟩ ⟨b₁, rfl⟩).1.card = L[b₁.val] :=
              (g ⟨L[b₁.val], hmem₁⟩ ⟨b₁, rfl⟩).2.2
            have hc₂ : (g ⟨L[b₂.val], hmem₂⟩ ⟨b₂, rfl⟩).1.card = L[b₂.val] :=
              (g ⟨L[b₂.val], hmem₂⟩ ⟨b₂, rfl⟩).2.2
            have hs : L[b₁.val] = L[b₂.val] := by rw [← hc₁, h, hc₂]
            have hpair : (⟨L[b₂.val], hmem₂⟩ : lam.parts.toFinset) = ⟨L[b₁.val], hmem₁⟩ :=
              Subtype.ext hs.symm
            have hsub : g ⟨L[b₁.val], hmem₁⟩ ⟨b₁, rfl⟩ = g ⟨L[b₁.val], hmem₁⟩ ⟨b₂, hs.symm⟩ :=
              Subtype.ext (h.trans (hg_eq g _ _ hpair b₂ rfl hs.symm))
            have hinj := (g ⟨L[b₁.val], hmem₁⟩).injective hsub
            exact congrArg Subtype.val hinj,
           by
            intro b
            exact (g ⟨L[b.val], by
              rw [Multiset.mem_toFinset, ← sortedParts_coe lam]
              exact Multiset.mem_coe.mpr (List.getElem_mem b.isLt)⟩ ⟨b, rfl⟩).2.1,
           by
            intro b
            exact (g ⟨L[b.val], by
              rw [Multiset.mem_toFinset, ← sortedParts_coe lam]
              exact Multiset.mem_coe.mpr (List.getElem_mem b.isLt)⟩ ⟨b, rfl⟩).2.2⟩
        left_inv := by
          intro f
          apply Subtype.ext
          ext b
          rfl
        right_inv := by
          intro g
          funext s
          apply Equiv.ext
          rintro ⟨b, hb⟩
          apply Subtype.ext
          have hmem : L[b.val] ∈ lam.parts.toFinset := by
            rw [Multiset.mem_toFinset, ← sortedParts_coe lam]
            exact Multiset.mem_coe.mpr (List.getElem_mem b.isLt)
          have hpair : (⟨L[b.val], hmem⟩ : lam.parts.toFinset) = s := Subtype.ext hb
          exact hg_eq g _ _ hpair b rfl hb }
    rw [Fintype.card_congr hGoodEquiv, Fintype.card_pi]
    unfold D_factor
    rw [← Finset.prod_coe_sort lam.parts.toFinset]
    refine Finset.prod_congr rfl fun s _ => ?_
    have heq : Fintype.card (idxOf s.1) = Fintype.card (blkOf s.1) := by
      rw [hcard_idx, hcard_blk]
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq heq.symm)),
      Fintype.card_perm, hcard_idx]
  have hmaps : ∀ u ∈ S_u, wordToSetPartition lam u ∈ S_P := by
    intro u hu
    simp only [S_u, S_P, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨blockType_wordToSetPartition lam u, hu⟩
  have hsum_fibers := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hsum_fibers]
  have hconst : ∑ P ∈ S_P, (S_u.filter (fun u => wordToSetPartition lam u = P)).card =
      ∑ _P ∈ S_P, D_factor lam := Finset.sum_congr rfl hfiber
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

/-! ### Eigenvalues, Representation Lifting, and `2 x 2` Irrationality -/

/-- Left multiplication by `nu ℝ lam` has an irrational real eigenvalue on `ℝ[S_n]`. -/
def HasIrrationalEigenvalue {n : ℕ} (lam : Nat.Partition n) : Prop :=
  ∃ μ : ℝ, Irrational μ ∧
    ∃ v : MonoidAlgebra ℝ (Equiv.Perm (Fin n)), v ≠ 0 ∧ nu ℝ lam * v = μ • v

/-- Every real eigenvalue of left multiplication by `nu ℝ lam` on `ℝ[S_n]` is an integer. -/
def HasIntegralSpectrum {n : ℕ} (lam : Nat.Partition n) : Prop :=
  ∀ μ : ℝ, (∃ v : MonoidAlgebra ℝ (Equiv.Perm (Fin n)), v ≠ 0 ∧ nu ℝ lam * v = μ • v) →
    ∃ z : ℤ, μ = (z : ℝ)

lemma not_hasIntegralSpectrum_of_irrational {n : ℕ} {lam : Nat.Partition n}
    (h : HasIrrationalEigenvalue lam) : ¬ HasIntegralSpectrum lam := by
  rintro hint
  rcases h with ⟨μ, hirr, v, hv, heig⟩
  rcases hint μ ⟨v, hv, heig⟩ with ⟨z, rfl⟩
  exact hirr ⟨(z : ℚ), by simp⟩

/-- Evaluate a group-algebra element `x ∈ ℝ[S_n]` in a linear representation `ρ : S_n →* End(V)`. -/
noncomputable def evalRep {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℝ] V))
    (x : MonoidAlgebra ℝ (Equiv.Perm (Fin n))) : V →ₗ[ℝ] V :=
  ∑ w : Equiv.Perm (Fin n), x.coeff w • ρ w

lemma evalRep_single {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℝ] V)) (w : Equiv.Perm (Fin n)) (c : ℝ) :
    evalRep ρ (MonoidAlgebra.single w c) = c • ρ w := by
  classical
  unfold evalRep
  rw [Finset.sum_eq_single w]
  · simp
  · intro u _ hu
    simp [hu.symm]
  · intro h; exact absurd (Finset.mem_univ w) h

lemma evalRep_add {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℝ] V))
    (p q : MonoidAlgebra ℝ (Equiv.Perm (Fin n))) :
    evalRep ρ (p + q) = evalRep ρ p + evalRep ρ q := by
  simp [evalRep, add_smul, Finset.sum_add_distrib]

lemma evalRep_zero {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℝ] V)) :
    evalRep ρ 0 = 0 := by
  simp [evalRep]

lemma evalRep_sum {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℝ] V))
    {ι : Type*} (s : Finset ι) (f : ι → MonoidAlgebra ℝ (Equiv.Perm (Fin n))) :
    evalRep ρ (∑ i ∈ s, f i) = ∑ i ∈ s, evalRep ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalRep_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalRep_add, ih]

lemma evalRep_smul {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℝ] V)) (c : ℝ)
    (x : MonoidAlgebra ℝ (Equiv.Perm (Fin n))) :
    evalRep ρ (c • x) = c • evalRep ρ x := by
  simp [evalRep, Finset.smul_sum, smul_smul]

lemma evalRep_mul {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℝ] V))
    (x y : MonoidAlgebra ℝ (Equiv.Perm (Fin n))) :
    evalRep ρ (x * y) = evalRep ρ x * evalRep ρ y := by
  classical
  have hx : x = ∑ a : Equiv.Perm (Fin n), MonoidAlgebra.single a (x.coeff a) := by
    ext w; simp [MonoidAlgebra.coeff_sum]
  have hy : y = ∑ b : Equiv.Perm (Fin n), MonoidAlgebra.single b (y.coeff b) := by
    ext w; simp [MonoidAlgebra.coeff_sum]
  conv_lhs => rw [hx, hy, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
  rw [evalRep_sum]
  simp_rw [evalRep_sum, evalRep_single, map_mul]
  unfold evalRep
  simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_smul, mul_comm]

/-- **Representation Eigenvalue Lifting Lemma:**
If `μ` is an eigenvalue of `evalRep ρ (nu ℝ lam)` on ANY real `S_n`-representation `V`,
then `μ` is an eigenvalue of left multiplication by `nu ℝ lam` on `ℝ[S_n]`. -/
theorem exists_eigenvalue_of_rep {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℝ] V))
    (lam : Nat.Partition n) (μ : ℝ) (v : V) (φ : V →ₗ[ℝ] ℝ)
    (hφv : φ v ≠ 0) (heig : evalRep ρ (nu ℝ lam) v = μ • v) :
    ∃ f : MonoidAlgebra ℝ (Equiv.Perm (Fin n)), f ≠ 0 ∧ nu ℝ lam * f = μ • f := by
  classical
  let f : MonoidAlgebra ℝ (Equiv.Perm (Fin n)) :=
    ∑ σ : Equiv.Perm (Fin n), MonoidAlgebra.single σ (φ (ρ σ⁻¹ v))
  have hf_coeff : ∀ σ : Equiv.Perm (Fin n), f.coeff σ = φ (ρ σ⁻¹ v) := by
    intro σ
    simp [f, MonoidAlgebra.coeff_sum, Finsupp.single_apply]
  refine ⟨f, ?_, ?_⟩
  · intro hf0
    have h1 : f.coeff 1 = 0 := by rw [hf0]; simp
    have h1' : f.coeff 1 = φ v := by rw [hf_coeff]; simp
    exact hφv (h1'.symm.trans h1)
  · ext τ
    rw [monoidAlgebra_coeff_mul_univ, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      smul_eq_mul, hf_coeff]
    simp_rw [hf_coeff, mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]
    have hlin : (∑ w : Equiv.Perm (Fin n), (nu ℝ lam).coeff w * φ (ρ τ⁻¹ (ρ w v))) =
        φ (ρ τ⁻¹ (evalRep ρ (nu ℝ lam) v)) := by
      simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
        smul_eq_mul]
    rw [hlin, heig, map_smul, map_smul, smul_eq_mul]

/-- Twisting a representation `ρ` by `Equiv.Perm.sign` gives another `S_n`-representation. -/
noncomputable def signTwistRep {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℝ] V)) : Equiv.Perm (Fin n) →* (V →ₗ[ℝ] V) where
  toFun w := ((Equiv.Perm.sign w : ℤ) : ℝ) • ρ w
  map_one' := by simp
  map_mul' u v := by
    simp only [map_mul, Units.val_mul, Int.cast_mul, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul]
    rw [mul_comm]

/-- **2x2 Rational Matrix Irrational Eigenvalue Lemma:**
If `a, b, c, d : ℚ` have positive nonsquare discriminant `Δ = (a + d)^2 - 4(ad - bc)`,
then the real `2 x 2` matrix `[[a, b], [c, d]]` has an irrational real eigenvalue `μ`
with a nonzero eigenvector `(x, y) ∈ ℝ^2`. -/
theorem exists_irrational_eig_2x2 (a b c d : ℚ)
    (hpos : (0 : ℚ) < (a + d) ^ 2 - 4 * (a * d - b * c))
    (hnsq : ¬ IsSquare ((a + d) ^ 2 - 4 * (a * d - b * c))) :
    ∃ μ : ℝ, Irrational μ ∧
      ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
        (a : ℝ) * x + (b : ℝ) * y = μ * x ∧
        (c : ℝ) * x + (d : ℝ) * y = μ * y := by
  set Δ : ℚ := (a + d) ^ 2 - 4 * (a * d - b * c)
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hpos
  set μ : ℝ := ((a + d : ℚ) + Real.sqrt (Δ : ℝ)) / 2
  have hsqrt_irr : Irrational (Real.sqrt (Δ : ℝ)) := by
    intro ⟨q, hq⟩
    apply hnsq
    refine ⟨q, ?_⟩
    have hq2 : (q : ℝ) ^ 2 = (Δ : ℝ) := by
      rw [hq, Real.sq_sqrt hΔpos.le]
    have hq2' : (q * q : ℚ) = Δ := by
      exact_mod_cast (by simpa [sq] using hq2 : ((q * q : ℚ) : ℝ) = (Δ : ℝ))
    exact hq2'.symm
  have hμ_irr : Irrational μ := by
    intro ⟨q, hq⟩
    apply hsqrt_irr
    refine ⟨2 * q - (a + d), ?_⟩
    have hμeq : ((a + d : ℚ) : ℝ) + Real.sqrt (Δ : ℝ) = 2 * (q : ℝ) := by
      have : (((a + d : ℚ) : ℝ) + Real.sqrt (Δ : ℝ)) / 2 = (q : ℝ) := hq.symm
      linarith
    have hcast : ((2 * q - (a + d) : ℚ) : ℝ) = 2 * (q : ℝ) - ((a + d : ℚ) : ℝ) := by
      push_cast; ring
    rw [hcast]
    linarith
  have hchar : μ ^ 2 - ((a + d : ℚ) : ℝ) * μ + ((a * d - b * c : ℚ) : ℝ) = 0 := by
    have hsq : Real.sqrt (Δ : ℝ) ^ 2 = (Δ : ℝ) := Real.sq_sqrt hΔpos.le
    have hΔdef : (Δ : ℝ) = ((a + d : ℚ) : ℝ) ^ 2 - 4 * ((a * d - b * c : ℚ) : ℝ) := by
      simp [Δ]
    dsimp only [μ]
    nlinarith
  have hb_ne : b ≠ 0 := by
    intro hb0
    apply hnsq
    refine ⟨a - d, ?_⟩
    simp [Δ, hb0]
    ring
  refine ⟨μ, hμ_irr, (b : ℝ), μ - (a : ℝ), Or.inl (by exact_mod_cast hb_ne), ?_, ?_⟩
  · ring
  · have : (c : ℝ) * (b : ℝ) + (d : ℝ) * (μ - (a : ℝ)) - μ * (μ - (a : ℝ)) =
        -(μ ^ 2 - ((a + d : ℚ) : ℝ) * μ + ((a * d - b * c : ℚ) : ℝ)) := by
      push_cast; ring
    linarith

/-- Helper: if `z : ℤ` is not a square of an integer, then `(z : ℚ)` is not a square in `ℚ`. -/
lemma not_isSquare_rat_of_int {z : ℤ} (h : ¬ IsSquare z) : ¬ IsSquare (z : ℚ) := by
  rintro ⟨q, hq⟩
  have hden : q.den = 1 := by
    have hmul : (q.num : ℚ) ^ 2 = (z : ℚ) * (q.den : ℚ) ^ 2 := by
      have hq1 : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      have hden0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.pos.ne'
      rw [hq1] at hq
      field_simp at hq
      linarith [hq]
    have hmulZ : q.num ^ 2 = z * (q.den : ℤ) ^ 2 := by
      exact_mod_cast hmul
    have hdvdN : q.den ∣ q.num.natAbs ^ 2 := by
      have h1 : (q.den : ℤ) ∣ q.num ^ 2 := ⟨z * q.den, by linarith⟩
      rw [← Int.natCast_dvd_natCast]
      simpa [sq, Int.natAbs_mul_self'] using h1
    have hcopN : Nat.Coprime q.den (q.num.natAbs ^ 2) :=
      q.reduced.symm.pow_right 2
    exact Nat.eq_one_of_dvd_one (hcopN.dvd_of_dvd_mul_left (by simpa [sq] using hdvdN))
  apply h
  refine ⟨q.num, ?_⟩
  have hq1 : (q : ℚ) = (q.num : ℚ) := by
    rw [← Rat.num_div_den q, hden]
    simp
  rw [hq1] at hq
  exact_mod_cast hq

/-- Helper: strict integer-square bracket `s^2 < z < (s + 1)^2` implies `¬ IsSquare z`. -/
lemma not_isSquare_of_between_sq {z s : ℤ} (hs : 0 ≤ s) (h1 : s ^ 2 < z) (h2 : z < (s + 1) ^ 2) :
    ¬ IsSquare z := by
  rintro ⟨r, hr⟩
  have hr2 : r ^ 2 = z := by linarith [sq r]
  have habs : (|r| : ℤ) ^ 2 = z := by rw [sq_abs, hr2]
  have hge : 0 ≤ |r| := abs_nonneg r
  have hlt1 : s < |r| := by nlinarith
  have hlt2 : |r| < s + 1 := by nlinarith
  omega

/-- Helper: if `r : ℚ` and `¬ IsSquare (r^2 * q)`, then `¬ IsSquare q`. -/
lemma not_isSquare_of_mul_sq {r q : ℚ} (h : ¬ IsSquare (r ^ 2 * q)) : ¬ IsSquare q := by
  rintro ⟨s, hs⟩
  apply h
  refine ⟨r * s, ?_⟩
  rw [hs]
  ring

end RSWShuffling
