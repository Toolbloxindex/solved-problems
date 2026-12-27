module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

/-!
# Commutativity classification and irrational eigenvalues for families of symmetrized shuffling operators

This challenge module states the main theorems of
[the manuscript](https://doi.org/10.5281/zenodo.25021058) resolving Conjecture 1.7 of
Reiner, Saliola, and Welker (2014) (Lafreniere Conj. 140) and establishing irrational
eigenvalues across size-three and size-four mixed families:
1. Theorem 1 (`rsw_theorem_1_commutativity_classification`): complete commutativity
   classification for all distinct nontrivial partitions `lam, gam : Nat.Partition n`,
   together with noncommutativity already on the ordered-pair representation `rhoOrd n`.
2. Theorem 2 (`rsw_theorem_2_triple_irrational`): irrational eigenvalues for every
   `(3, 2^k, 1^m)` (`k ≥ 1`, `m ≥ 0`), and two distinct irrational eigenvalues on
   `Λ^3 V_0` or `Λ^2 V_0` when `k = 1`.
3. Theorem 3 (`rsw_theorem_3_four_irrational`): irrational eigenvalues for `(4, 2^k, 1^m)`
   when `m ∈ {0, 1}`, for every fixed `m ≥ 0` above `fixedMThreshold m`, and along the
   affine ray `(3t, 8t)` for all `t ≥ 1`.
4. Theorem 4 (`rsw_theorem_4_four_density_one`): symmetric-pair discriminant square criterion,
   exact divisor-pair equivalence, `O(N (1 + log N)^15)` integral-spectrum count bound, and
   asymptotic density `1` of irrational spectra in `(4, 2^k, 1^m)`.
5. Non-vacuity controls (`rsw_nonvacuity_controls`): concrete small-deck witnesses at
   `n = 5, 7, 18`.
-/

@[expose] public section

open scoped BigOperators

namespace RSWShuffling

/-! ## 1. Set Partitions, `noninv`, Shuffling Operators `nu`, and Partition Classes -/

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

/-- Left multiplication by `nu ℝ lam` has an irrational real eigenvalue on `ℝ[S_n]`. -/
def HasIrrationalEigenvalue {n : ℕ} (lam : Nat.Partition n) : Prop :=
  ∃ μ : ℝ, Irrational μ ∧
    ∃ v : MonoidAlgebra ℝ (Equiv.Perm (Fin n)), v ≠ 0 ∧ nu ℝ lam * v = μ • v

/-- Every real eigenvalue of left multiplication by `nu ℝ lam` on `ℝ[S_n]` is an integer. -/
def HasIntegralSpectrum {n : ℕ} (lam : Nat.Partition n) : Prop :=
  ∀ μ : ℝ, (∃ v : MonoidAlgebra ℝ (Equiv.Perm (Fin n)), v ≠ 0 ∧ nu ℝ lam * v = μ • v) →
    ∃ z : ℤ, μ = (z : ℝ)

/-- Evaluate a group-algebra element `x ∈ ℝ[S_n]` in a linear representation `ρ : S_n →* End(V)`. -/
noncomputable def evalRep {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℝ] V))
    (x : MonoidAlgebra ℝ (Equiv.Perm (Fin n))) : V →ₗ[ℝ] V :=
  ∑ w : Equiv.Perm (Fin n), x.coeff w • ρ w

/-! ## 2. Ordered-Pair Representation `rhoOrd` and Exterior-Power Representation `rhoAlt` -/

/-- Ordered pairs of distinct positions `(i, j)` in `Fin n`. -/
abbrev OrderedPair (n : ℕ) := { p : Fin n × Fin n // p.1 ≠ p.2 }

lemma rhoOrd_map_one (n : ℕ) :
    ({ toFun := fun (f : OrderedPair n → ℝ) p => f ⟨((1 : Equiv.Perm (Fin n))⁻¹ p.1.1, (1 : Equiv.Perm (Fin n))⁻¹ p.1.2), fun h => p.2 ((1 : Equiv.Perm (Fin n))⁻¹.injective h)⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (OrderedPair n → ℝ) →ₗ[ℝ] (OrderedPair n → ℝ)) = 1 := by
  apply LinearMap.ext; intro f; funext p; simp

lemma rhoOrd_map_mul (n : ℕ) (u v : Equiv.Perm (Fin n)) :
    ({ toFun := fun (f : OrderedPair n → ℝ) p => f ⟨((u * v)⁻¹ p.1.1, (u * v)⁻¹ p.1.2), fun h => p.2 ((u * v)⁻¹.injective h)⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (OrderedPair n → ℝ) →ₗ[ℝ] (OrderedPair n → ℝ)) =
    ({ toFun := fun (f : OrderedPair n → ℝ) p => f ⟨(u⁻¹ p.1.1, u⁻¹ p.1.2), fun h => p.2 (u⁻¹.injective h)⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (OrderedPair n → ℝ) →ₗ[ℝ] (OrderedPair n → ℝ)) *
    ({ toFun := fun (f : OrderedPair n → ℝ) p => f ⟨(v⁻¹ p.1.1, v⁻¹ p.1.2), fun h => p.2 (v⁻¹.injective h)⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (OrderedPair n → ℝ) →ₗ[ℝ] (OrderedPair n → ℝ)) := by
  apply LinearMap.ext; intro f; funext p; simp [Equiv.Perm.mul_apply, mul_inv_rev]

/-- The permutation representation of `S_n` on ordered pairs of distinct positions `OrderedPair n → ℝ`. -/
noncomputable def rhoOrd (n : ℕ) :
    Equiv.Perm (Fin n) →* ((OrderedPair n → ℝ) →ₗ[ℝ] (OrderedPair n → ℝ)) where
  toFun w :=
    { toFun := fun f p => f ⟨(w⁻¹ p.1.1, w⁻¹ p.1.2), fun h => p.2 (w⁻¹.injective h)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := rhoOrd_map_one n
  map_mul' := rhoOrd_map_mul n

/-- Basis index of `Λ^r ℝ^n`: cardinality-`r` subsets of `Fin n`. -/
abbrev AltIdx (n r : ℕ) := { S : Finset (Fin n) // S.card = r }

/-- Vector space `Λ^r ℝ^n` in the sorted-subset basis. -/
abbrev AltVec (n r : ℕ) := AltIdx n r → ℝ

/-- Inversion sign of a permutation `w` on a subset `S ⊆ Fin n`. -/
def permSetSign {n : ℕ} (w : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : ℝ :=
  ∏ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2), if w p.2 < w p.1 then (-1 : ℝ) else 1

lemma permSetSign_one {n : ℕ} (S : Finset (Fin n)) : permSetSign (1 : Equiv.Perm (Fin n)) S = 1 := by
  unfold permSetSign
  apply Finset.prod_eq_one
  intro p hp
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  simp [not_lt_of_gt hlt]

lemma permSetSign_mul {n : ℕ} (u v : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    permSetSign (u * v) S = permSetSign u (S.map v.toEmbedding) * permSetSign v S := by
  unfold permSetSign
  have hbij : (∏ p ∈ ((S.map v.toEmbedding) ×ˢ (S.map v.toEmbedding)).filter (fun p => p.1 < p.2),
        if u p.2 < u p.1 then (-1 : ℝ) else 1) =
      ∏ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2),
        if v p.1 < v p.2 then (if u (v p.2) < u (v p.1) then (-1 : ℝ) else 1)
        else (if u (v p.1) < u (v p.2) then (-1 : ℝ) else 1) := by
    symm
    refine Finset.prod_bij (fun p _ => if v p.1 < v p.2 then (v p.1, v p.2) else (v p.2, v p.1))
      ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      have hne : v p.1 ≠ v p.2 := fun h => (ne_of_lt hlt) (v.injective h)
      split_ifs with hv
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_map.mpr ⟨p.1, h1, rfl⟩, Finset.mem_map.mpr ⟨p.2, h2, rfl⟩⟩, hv⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_map.mpr ⟨p.2, h2, rfl⟩, Finset.mem_map.mpr ⟨p.1, h1, rfl⟩⟩,
          lt_of_le_of_ne (not_lt.mp hv) hne.symm⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have hlt2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      split_ifs at heq with hv1 hv2 hv2
      · exact Prod.ext (v.injective (congrArg Prod.fst heq)) (v.injective (congrArg Prod.snd heq))
      · have h1 := v.injective (congrArg Prod.fst heq)
        have h2 := v.injective (congrArg Prod.snd heq)
        exact absurd (h1 ▸ h2 ▸ hlt1) (not_lt_of_gt hlt2)
      · have h1 := v.injective (congrArg Prod.fst heq)
        have h2 := v.injective (congrArg Prod.snd heq)
        exact absurd (h1 ▸ h2 ▸ hlt2) (not_lt_of_gt hlt1)
      · exact Prod.ext (v.injective (congrArg Prod.snd heq)) (v.injective (congrArg Prod.fst heq))
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hprod, hqlt⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      rcases Finset.mem_map.mp h1 with ⟨a, ha, haq⟩
      rcases Finset.mem_map.mp h2 with ⟨b, hb, hbq⟩
      simp only [Equiv.toEmbedding_apply] at haq hbq
      have hq_eq : q = (v a, v b) := Prod.ext haq.symm hbq.symm
      rw [← haq, ← hbq] at hqlt
      have hne : a ≠ b := fun h => (ne_of_lt hqlt) (congrArg v h)
      rcases lt_or_gt_of_ne hne with hab | hba
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, by rw [hq_eq]; simp [hqlt]⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hba⟩, by rw [hq_eq]; simp [not_lt_of_gt hqlt]⟩
    · intro p _; split_ifs <;> rfl
  rw [hbij, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hnev : v p.1 ≠ v p.2 := fun h => (ne_of_lt hlt) (v.injective h)
  have hneuv : u (v p.1) ≠ u (v p.2) := fun h => hnev (u.injective h)
  simp only [Equiv.Perm.mul_apply]
  rcases lt_or_gt_of_ne hnev with hv | hv <;> rcases lt_or_gt_of_ne hneuv with huv | huv <;>
    simp [hv, not_lt_of_gt hv, huv, not_lt_of_gt huv]

/-- Map an `AltIdx n r` by a permutation `w`. -/
def mapAltIdx {n r : ℕ} (w : Equiv.Perm (Fin n)) (S : AltIdx n r) : AltIdx n r :=
  ⟨S.1.map w.toEmbedding, (Finset.card_map w.toEmbedding).trans S.2⟩

@[simp] lemma mapAltIdx_one {n r : ℕ} (S : AltIdx n r) : mapAltIdx (1 : Equiv.Perm (Fin n)) S = S :=
  Subtype.ext <| Finset.ext fun x =>
    ⟨fun hx => (Finset.mem_map.mp hx).elim fun _y h => h.2 ▸ h.1,
     fun hx => Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩

lemma mapAltIdx_mul {n r : ℕ} (u v : Equiv.Perm (Fin n)) (S : AltIdx n r) :
    mapAltIdx (u * v) S = mapAltIdx u (mapAltIdx v S) :=
  Subtype.ext <| Finset.ext fun _x =>
    ⟨fun hx => (Finset.mem_map.mp hx).elim fun y h =>
      Finset.mem_map.mpr ⟨v y, Finset.mem_map.mpr ⟨y, h.1, rfl⟩, h.2⟩,
     fun hx => (Finset.mem_map.mp hx).elim fun _w hz =>
      (Finset.mem_map.mp hz.1).elim fun y hy =>
        Finset.mem_map.mpr ⟨y, hy.1, (congrArg u hy.2).trans hz.2⟩⟩

lemma rhoAlt_map_add {n r : ℕ} (w : Equiv.Perm (Fin n)) (f g : AltVec n r) :
    (fun S : AltIdx n r => permSetSign w⁻¹ S.1 * (f + g) (mapAltIdx w⁻¹ S)) =
    (fun S : AltIdx n r => permSetSign w⁻¹ S.1 * f (mapAltIdx w⁻¹ S)) +
    (fun S : AltIdx n r => permSetSign w⁻¹ S.1 * g (mapAltIdx w⁻¹ S)) := by
  funext S; simp [mul_add]

lemma rhoAlt_map_smul {n r : ℕ} (w : Equiv.Perm (Fin n)) (c : ℝ) (f : AltVec n r) :
    (fun S : AltIdx n r => permSetSign w⁻¹ S.1 * (c • f) (mapAltIdx w⁻¹ S)) =
    c • (fun S : AltIdx n r => permSetSign w⁻¹ S.1 * f (mapAltIdx w⁻¹ S)) := by
  funext S; simp [mul_left_comm]

lemma rhoAlt_map_one (n r : ℕ) :
    ({ toFun := fun (f : AltVec n r) S => permSetSign (1 : Equiv.Perm (Fin n))⁻¹ S.1 * f (mapAltIdx (1 : Equiv.Perm (Fin n))⁻¹ S)
       map_add' := rhoAlt_map_add (1 : Equiv.Perm (Fin n))
       map_smul' := rhoAlt_map_smul (1 : Equiv.Perm (Fin n)) } : AltVec n r →ₗ[ℝ] AltVec n r) = 1 := by
  apply LinearMap.ext; intro f; funext S
  simp [permSetSign_one]

lemma rhoAlt_map_mul (n r : ℕ) (u v : Equiv.Perm (Fin n)) :
    ({ toFun := fun (f : AltVec n r) S => permSetSign (u * v)⁻¹ S.1 * f (mapAltIdx (u * v)⁻¹ S)
       map_add' := rhoAlt_map_add (u * v)
       map_smul' := rhoAlt_map_smul (u * v) } : AltVec n r →ₗ[ℝ] AltVec n r) =
    ({ toFun := fun (f : AltVec n r) S => permSetSign u⁻¹ S.1 * f (mapAltIdx u⁻¹ S)
       map_add' := rhoAlt_map_add u
       map_smul' := rhoAlt_map_smul u } : AltVec n r →ₗ[ℝ] AltVec n r) *
    ({ toFun := fun (f : AltVec n r) S => permSetSign v⁻¹ S.1 * f (mapAltIdx v⁻¹ S)
       map_add' := rhoAlt_map_add v
       map_smul' := rhoAlt_map_smul v } : AltVec n r →ₗ[ℝ] AltVec n r) := by
  apply LinearMap.ext; intro f; funext S
  change permSetSign (u * v)⁻¹ S.1 * f (mapAltIdx (u * v)⁻¹ S) =
    permSetSign u⁻¹ S.1 * (permSetSign v⁻¹ (mapAltIdx u⁻¹ S).1 * f (mapAltIdx v⁻¹ (mapAltIdx u⁻¹ S)))
  rw [mul_inv_rev, permSetSign_mul v⁻¹ u⁻¹ S.1, mapAltIdx_mul v⁻¹ u⁻¹ S]
  change (permSetSign v⁻¹ (mapAltIdx u⁻¹ S).1 * permSetSign u⁻¹ S.1) *
      f (mapAltIdx v⁻¹ (mapAltIdx u⁻¹ S)) = _
  ring

/-- Orthogonal exterior-power representation `rhoAlt n r` of `S_n` on `Λ^r ℝ^n`. -/
noncomputable def rhoAlt (n r : ℕ) :
    Equiv.Perm (Fin n) →* (AltVec n r →ₗ[ℝ] AltVec n r) where
  toFun w :=
    { toFun := fun f S => permSetSign w⁻¹ S.1 * f (mapAltIdx w⁻¹ S)
      map_add' := rhoAlt_map_add w
      map_smul' := rhoAlt_map_smul w }
  map_one' := rhoAlt_map_one n r
  map_mul' := rhoAlt_map_mul n r

/-- Sign factor `(-1) ^ #{t ∈ T | t < i}` for inserting `i` into a sorted subset `T`. -/
def insertSign {n : ℕ} (T : Finset (Fin n)) (i : Fin n) : ℝ :=
  (-1 : ℝ) ^ (T.filter (· < i)).card

lemma iotaU_map_add (n r : ℕ) (f g : AltVec n (r + 1)) :
    (fun T : AltIdx n r => ∑ i : Fin n,
      if hi : i ∉ T.1 then
        insertSign T.1 i * (f + g) ⟨insert i T.1, (Finset.card_insert_of_notMem hi).trans (congrArg Nat.succ T.2)⟩
      else 0) =
    (fun T : AltIdx n r => ∑ i : Fin n,
      if hi : i ∉ T.1 then
        insertSign T.1 i * f ⟨insert i T.1, (Finset.card_insert_of_notMem hi).trans (congrArg Nat.succ T.2)⟩
      else 0) +
    (fun T : AltIdx n r => ∑ i : Fin n,
      if hi : i ∉ T.1 then
        insertSign T.1 i * g ⟨insert i T.1, (Finset.card_insert_of_notMem hi).trans (congrArg Nat.succ T.2)⟩
      else 0) :=
  funext fun T =>
    (Finset.sum_congr rfl fun i _ =>
      if hi : i ∉ T.1 then
        Eq.trans (dite_eq_left hi)
          (Eq.trans (mul_add (insertSign T.1 i) _ _)
            (Eq.symm (congrArg₂ (· + ·) (dite_eq_left hi) (dite_eq_left hi))))
      else
        Eq.trans (dite_eq_right hi)
          (Eq.trans (add_zero (0 : ℝ)).symm
            (Eq.symm (congrArg₂ (· + ·) (dite_eq_right hi) (dite_eq_right hi))))).trans
      Finset.sum_add_distrib

lemma iotaU_map_smul (n r : ℕ) (c : ℝ) (f : AltVec n (r + 1)) :
    (fun T : AltIdx n r => ∑ i : Fin n,
      if hi : i ∉ T.1 then
        insertSign T.1 i * (c • f) ⟨insert i T.1, (Finset.card_insert_of_notMem hi).trans (congrArg Nat.succ T.2)⟩
      else 0) =
    c • (fun T : AltIdx n r => ∑ i : Fin n,
      if hi : i ∉ T.1 then
        insertSign T.1 i * f ⟨insert i T.1, (Finset.card_insert_of_notMem hi).trans (congrArg Nat.succ T.2)⟩
      else 0) := by
  funext T
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

/-- Contraction operator `ι_u : Λ^{r+1} ℝ^n → Λ^r ℝ^n` by `u = ∑ e_i`. -/
def iotaU (n r : ℕ) : AltVec n (r + 1) →ₗ[ℝ] AltVec n r where
  toFun f T := ∑ i : Fin n,
    if hi : i ∉ T.1 then
      insertSign T.1 i * f ⟨insert i T.1, (Finset.card_insert_of_notMem hi).trans (congrArg Nat.succ T.2)⟩
    else 0
  map_add' := iotaU_map_add n r
  map_smul' := iotaU_map_smul n r

lemma wedgeU_card_erase {n r : ℕ} (S : AltIdx n (r + 1)) {i : Fin n} (hi : i ∈ S.1) :
    (S.1.erase i).card = r :=
  (Finset.card_erase_of_mem hi).trans ((congrArg (· - 1) S.2).trans (Nat.add_sub_cancel r 1))

lemma wedgeU_map_add (n r : ℕ) (f g : AltVec n r) :
    (fun S : AltIdx n (r + 1) => ∑ i : Fin n,
      if hi : i ∈ S.1 then
        insertSign (S.1.erase i) i * (f + g) ⟨S.1.erase i, wedgeU_card_erase S hi⟩
      else 0) =
    (fun S : AltIdx n (r + 1) => ∑ i : Fin n,
      if hi : i ∈ S.1 then
        insertSign (S.1.erase i) i * f ⟨S.1.erase i, wedgeU_card_erase S hi⟩
      else 0) +
    (fun S : AltIdx n (r + 1) => ∑ i : Fin n,
      if hi : i ∈ S.1 then
        insertSign (S.1.erase i) i * g ⟨S.1.erase i, wedgeU_card_erase S hi⟩
      else 0) :=
  funext fun S =>
    (Finset.sum_congr rfl fun i _ =>
      if hi : i ∈ S.1 then
        Eq.trans (dite_eq_left hi)
          (Eq.trans (mul_add (insertSign (S.1.erase i) i) _ _)
            (Eq.symm (congrArg₂ (· + ·) (dite_eq_left hi) (dite_eq_left hi))))
      else
        Eq.trans (dite_eq_right hi)
          (Eq.trans (add_zero (0 : ℝ)).symm
            (Eq.symm (congrArg₂ (· + ·) (dite_eq_right hi) (dite_eq_right hi))))).trans
      Finset.sum_add_distrib

lemma wedgeU_map_smul (n r : ℕ) (c : ℝ) (f : AltVec n r) :
    (fun S : AltIdx n (r + 1) => ∑ i : Fin n,
      if hi : i ∈ S.1 then
        insertSign (S.1.erase i) i * (c • f) ⟨S.1.erase i, wedgeU_card_erase S hi⟩
      else 0) =
    c • (fun S : AltIdx n (r + 1) => ∑ i : Fin n,
      if hi : i ∈ S.1 then
        insertSign (S.1.erase i) i * f ⟨S.1.erase i, wedgeU_card_erase S hi⟩
      else 0) := by
  funext S
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

/-- Exterior multiplication `u ∧ (·) : Λ^r ℝ^n → Λ^{r+1} ℝ^n` by `u = ∑ e_i`. -/
def wedgeU (n r : ℕ) : AltVec n r →ₗ[ℝ] AltVec n (r + 1) where
  toFun g S := ∑ i : Fin n,
    if hi : i ∈ S.1 then
      insertSign (S.1.erase i) i * g ⟨S.1.erase i, wedgeU_card_erase S hi⟩
    else 0
  map_add' := wedgeU_map_add n r
  map_smul' := wedgeU_map_smul n r

/-- Orthogonal projector `projAlt n r : Λ^{r+1} ℝ^n → Λ^{r+1} V_0` (`I - (1/n) u ∧ ι_u`). -/
noncomputable def projAlt (n r : ℕ) : AltVec n (r + 1) →ₗ[ℝ] AltVec n (r + 1) :=
  LinearMap.id - ((n : ℝ)⁻¹) • ((wedgeU n r).comp (iotaU n r))

/-! ## 3. Size-Four Family Threshold, Symmetric Discriminant, and Density Sets -/

/-- Explicit effective `n`-threshold for fixed `m ≥ 0` in the `(4, 2^k, 1^m)` family. -/
def fixedMThreshold (m : ℕ) : ℕ :=
  let mz : ℤ := (m : ℤ)
  let c3 : ℤ := 102876480 * mz ^ 3 + 4511324160 * mz ^ 2 - 185582502000 * mz - 1866548509280
  let c2 : ℤ := -274337280 * mz ^ 3 - 279380450160 * mz ^ 2 - 4007495920960 * mz + 108403816323880
  let c1 : ℤ := -187732429920 * mz ^ 3 - 4352839767360 * mz ^ 2 + 107908008126520 * mz + 149933830382560
  let c0 : ℤ := -93746192400 * mz ^ 4 - 4098701839680 * mz ^ 3 + 68403719863080 * mz ^ 2 +
    2474709202736400 * mz - 34174810632296425
  let Sm : ℕ := (|c3| + |c2| + |c1| + |c0|).toNat
  max (1000 * (m + 1)) (Sm / 160 + 1)

/-- Symmetric-pair discriminant integer `F(n, k)` (`eq:S1`). -/
def F_fourSym (n k : ℕ) : ℕ :=
  (15 * (n - 4) + 10 * k * (n - 3)) ^ 2 + 96 * k ^ 2 * (n + 3) * (n - 2)

/-- Leading linear factor `a_0(n) = 7n - 9` (`eq:S3`). -/
def a0_four (n : ℕ) : ℕ := 7 * n - 9

/-- Linear shift `b_0(n) = 75(n - 4)(n - 3)` (`eq:S3`). -/
def b0_four (n : ℕ) : ℕ := 75 * (n - 4) * (n - 3)

/-- Constant divisor target `C(n) = 5400(n - 4)^2(n + 3)(n - 2)` (`eq:S3`). -/
def C_four (n : ℕ) : ℕ := 5400 * (n - 4) ^ 2 * (n + 3) * (n - 2)

/-- Admissible pairs `(k, m)` (`1 ≤ k`, `4 + 2k + m ≤ N`) in the `(4, 2^k, 1^m)` family. -/
def fourAdmissiblePairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
    (fun p => 1 ≤ p.1 ∧ 4 + 2 * p.1 + p.2 ≤ N)

/-- Admissible pairs `(k, m)` (`4 + 2k + m ≤ N`) with integral spectrum (`HasIntegralSpectrum`). -/
noncomputable def fourIntegralPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  letI := Classical.decPred (fun p : ℕ × ℕ => HasIntegralSpectrum (fourFamilyPartition p.1 p.2))
  (fourAdmissiblePairs N).filter (fun p => HasIntegralSpectrum (fourFamilyPartition p.1 p.2))

/-- Admissible pairs `(k, m)` (`4 + 2k + m ≤ N`) with an irrational eigenvalue (`HasIrrationalEigenvalue`). -/
noncomputable def fourIrrationalPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  letI := Classical.decPred (fun p : ℕ × ℕ => HasIrrationalEigenvalue (fourFamilyPartition p.1 p.2))
  (fourAdmissiblePairs N).filter (fun p => HasIrrationalEigenvalue (fourFamilyPartition p.1 p.2))

end RSWShuffling

open RSWShuffling

set_option warn.sorry false

/-- Theorem 1 (Reiner-Saliola-Welker Conjecture 1.7 / Lafreniere Conjecture 140):
for every `n ≥ 1` and every pair of distinct nontrivial partitions `lam, gam : Nat.Partition n`,
`nu ℂ lam` and `nu ℂ gam` commute iff both are hooks or both have all parts at most `2`;
moreover, whenever commutativity fails, `nu ℝ lam` and `nu ℝ gam` already fail to commute
on the ordered-pair representation `rhoOrd n`. -/
theorem rsw_theorem_1_commutativity_classification {n : ℕ} (hn : 1 ≤ n)
    (lam gam : Nat.Partition n)
    (hne : lam ≠ gam) (hlam : IsNontrivial lam) (hgam : IsNontrivial gam) :
    (nu ℂ lam * nu ℂ gam = nu ℂ gam * nu ℂ lam ↔
      (IsHook lam ∧ IsHook gam) ∨ (HasPartsLeTwo lam ∧ HasPartsLeTwo gam)) ∧
    (¬ ((IsHook lam ∧ IsHook gam) ∨ (HasPartsLeTwo lam ∧ HasPartsLeTwo gam)) →
      evalRep (rhoOrd n) (nu ℝ lam) * evalRep (rhoOrd n) (nu ℝ gam) ≠
        evalRep (rhoOrd n) (nu ℝ gam) * evalRep (rhoOrd n) (nu ℝ lam)) := by
  sorry

/-- Theorem 2 (Irrationality of all size-three mixed shuffles):
1. For every `k ≥ 1` and `m ≥ 0`, `nu_{(3, 2^k, 1^m)}` has an irrational eigenvalue.
2. For `k = 1`, `m ≥ 1`, `5 + m ∉ {6, 13}`, two distinct irrational eigenvalues occur on `Λ³ V₀`.
3. For `k = 1`, `5 + m ∈ {5, 6, 13}`, two distinct irrational eigenvalues occur on `Λ² V₀`. -/
theorem rsw_theorem_2_triple_irrational :
    (∀ k m : ℕ, 1 ≤ k → HasIrrationalEigenvalue (tripleFamilyPartition k m)) ∧
    (∀ m : ℕ, 1 ≤ m → 5 + m ≠ 6 → 5 + m ≠ 13 →
      ∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧ Irrational μ₁ ∧ Irrational μ₂ ∧
        (∃ w₁ : AltVec (5 + m) 3, w₁ ≠ 0 ∧ projAlt (5 + m) 2 w₁ = w₁ ∧
          evalRep (rhoAlt (5 + m) 3) (nu ℝ (tripleFamilyPartition 1 m)) w₁ = μ₁ • w₁) ∧
        (∃ w₂ : AltVec (5 + m) 3, w₂ ≠ 0 ∧ projAlt (5 + m) 2 w₂ = w₂ ∧
          evalRep (rhoAlt (5 + m) 3) (nu ℝ (tripleFamilyPartition 1 m)) w₂ = μ₂ • w₂)) ∧
    (∀ m : ℕ, (5 + m = 5 ∨ 5 + m = 6 ∨ 5 + m = 13) →
      ∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧ Irrational μ₁ ∧ Irrational μ₂ ∧
        (∃ w₁ : AltVec (3 + 2 * 1 + m) 2, w₁ ≠ 0 ∧ projAlt (3 + 2 * 1 + m) 1 w₁ = w₁ ∧
          evalRep (rhoAlt (3 + 2 * 1 + m) 2) (nu ℝ (tripleFamilyPartition 1 m)) w₁ = μ₁ • w₁) ∧
        (∃ w₂ : AltVec (3 + 2 * 1 + m) 2, w₂ ≠ 0 ∧ projAlt (3 + 2 * 1 + m) 1 w₂ = w₂ ∧
          evalRep (rhoAlt (3 + 2 * 1 + m) 2) (nu ℝ (tripleFamilyPartition 1 m)) w₂ = μ₂ • w₂)) := by
  sorry

/-- Theorem 3 (Irrationality in the size-four family `(4, 2^k, 1^m)`):
(a) for every `k ≥ 1`, both `(4, 2^k)` and `(4, 2^k, 1)` have an irrational eigenvalue;
(b) for every fixed `m ≥ 0` and `k ≥ 1` with `fixedMThreshold m ≤ 4 + 2k + m`, `(4, 2^k, 1^m)`
    has an irrational eigenvalue;
(c) along the affine ray `(k, m) = (3t, 8t)` for every `t ≥ 1`, `(4, 2^{3t}, 1^{8t})` has an
    irrational eigenvalue. -/
theorem rsw_theorem_3_four_irrational :
    (∀ k : ℕ, 1 ≤ k → HasIrrationalEigenvalue (fourFamilyPartition k 0) ∧
      HasIrrationalEigenvalue (fourFamilyPartition k 1)) ∧
    (∀ m : ℕ, ∀ k : ℕ, 1 ≤ k → fixedMThreshold m ≤ 4 + 2 * k + m →
      HasIrrationalEigenvalue (fourFamilyPartition k m)) ∧
    (∀ t : ℕ, 1 ≤ t → HasIrrationalEigenvalue (fourFamilyPartition (3 * t) (8 * t))) := by
  sorry

/-- Theorem 4 (Symmetric discriminant, divisor criterion, and asymptotic density one):
in the family `(4, 2^k, 1^m)`:
1. Integral spectrum forces `F_fourSym (4 + 2k + m) k` to be a perfect square.
2. For `n ≥ 6` and `k ≥ 1`, `IsSquare (F_fourSym n k)` holds iff the exact divisor criterion
   with target `C_four n = 5400 (n - 4)^2 (n + 3) (n - 2)` has a solution.
3. For every `N`, at most `48 (N + 3) (1 + log (N + 3))^15` pairs up to `N` have integral spectrum.
4. Irrational-spectrum types have asymptotic density `1`. -/
theorem rsw_theorem_4_four_density_one :
    (∀ k m : ℕ, 1 ≤ k → HasIntegralSpectrum (fourFamilyPartition k m) →
      IsSquare (F_fourSym (4 + 2 * k + m) k)) ∧
    (∀ n k : ℕ, 6 ≤ n → 1 ≤ k →
      (IsSquare (F_fourSym n k) ↔
        ∃ u v : ℕ, 0 < u ∧ u < v ∧ u * v = C_four n ∧
          4 * (a0_four n) ^ 2 * k + 2 * b0_four n + u = v ∧
          (2 * a0_four n) ∣ (u + v))) ∧
    (∀ N : ℕ, ((fourIntegralPairs N).card : ℝ) ≤
      48 * ((N : ℝ) + 3) * (1 + Real.log ((N : ℝ) + 3)) ^ 15) ∧
    Filter.Tendsto
      (fun N : ℕ => ((fourIrrationalPairs N).card : ℝ) / ((fourAdmissiblePairs N).card : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

/-- Concrete small-deck non-vacuity witnesses at `n = 5, 7, 18`:
noncommuting nontrivial pair on `rhoOrd 5`, irrationality of `(4, 2^3, 1^8)` despite
`F_fourSym 18 3 = 852^2`, and non-integral spectrum of `(4, 2, 1)`. -/
theorem rsw_nonvacuity_controls :
    (∃ lam gam : Nat.Partition 5,
      lam ≠ gam ∧ IsNontrivial lam ∧ IsNontrivial gam ∧
      nu ℂ lam * nu ℂ gam ≠ nu ℂ gam * nu ℂ lam ∧
      evalRep (rhoOrd 5) (nu ℝ lam) * evalRep (rhoOrd 5) (nu ℝ gam) ≠
        evalRep (rhoOrd 5) (nu ℝ gam) * evalRep (rhoOrd 5) (nu ℝ lam)) ∧
    HasIrrationalEigenvalue (fourFamilyPartition 3 8) ∧
    IsSquare (F_fourSym 18 3) ∧
    (1, 1) ∈ fourAdmissiblePairs 7 ∧
    ¬ HasIntegralSpectrum (fourFamilyPartition 1 1) := by
  sorry
