module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Cast.Field
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Generalized Cartan Matrices and Positive Integral Symmetrizers

This file defines:
- `GCM I`: generalized Cartan matrices on an index set `I`;
- `SymmGCM I`: symmetric generalized Cartan matrices;
- `GCM.transpose`: the Langlands dual generalized Cartan matrix `A^L = Aᵀ`;
- `GCM.IsSymmetrizableOver K` and `GCM.HasNatSymmetrizer`;
- `GCM.hasNatSymmetrizer_of_field`: any generalized Cartan matrix on a finite index set `I`
  that admits a positive symmetrizer over an arbitrary linearly ordered field `K` (e.g. `ℚ` or `ℝ`)
  admits a positive integer symmetrizer `d : I → ℕ` with `d i * A i j = d j * A j i`.
-/

@[expose] public section

namespace Kanakubo

open Finset

/-- A generalized Cartan matrix `A = (a_{ij})_{i,j ∈ I}`. -/
structure GCM (I : Type*) where
  entry : I → I → ℤ
  diag : ∀ i, entry i i = 2
  off_diag_nonpos : ∀ i j, i ≠ j → entry i j ≤ 0
  zero_symm : ∀ i j, entry i j = 0 ↔ entry j i = 0

/-- A symmetric generalized Cartan matrix. -/
structure SymmGCM (I : Type*) extends GCM I where
  symm : ∀ i j, entry i j = entry j i

namespace GCM

variable {I : Type*}

/-- The Langlands dual generalized Cartan matrix `A^L = Aᵀ`. -/
def transpose (A : GCM I) : GCM I where
  entry i j := A.entry j i
  diag i := A.diag i
  off_diag_nonpos i j h := A.off_diag_nonpos j i h.symm
  zero_symm i j := A.zero_symm j i

@[simp]
lemma transpose_entry (A : GCM I) (i j : I) : A.transpose.entry i j = A.entry j i := rfl

lemma ne_of_neg (A : GCM I) {i j : I} (h : A.entry i j < 0) : i ≠ j := by
  rintro rfl
  have := A.diag i
  omega

lemma neg_iff_ne_zero_of_ne (A : GCM I) {i j : I} (h : i ≠ j) :
    A.entry i j < 0 ↔ A.entry i j ≠ 0 := by
  have hle := A.off_diag_nonpos i j h
  omega

lemma neg_iff_neg (A : GCM I) (i j : I) : A.entry i j < 0 ↔ A.entry j i < 0 := by
  by_cases h : i = j
  · subst h
    simp [A.diag]
  · rw [A.neg_iff_ne_zero_of_ne h, A.neg_iff_ne_zero_of_ne (Ne.symm h),
      not_iff_not, A.zero_symm]

lemma eq_zero_of_not_neg (A : GCM I) {i j : I} (hne : i ≠ j) (h : ¬ A.entry i j < 0) :
    A.entry i j = 0 := by
  have hle := A.off_diag_nonpos i j hne
  omega

/-- Edge multiplicity `-a_{ij}` as a natural number (positive iff `a_{ij} < 0`). -/
def mult (A : GCM I) (i j : I) : ℕ := (-A.entry i j).toNat

lemma int_mult_of_neg (A : GCM I) {i j : I} (h : A.entry i j < 0) :
    (A.mult i j : ℤ) = -A.entry i j := by
  unfold mult
  omega

lemma int_mult_of_ne (A : GCM I) {i j : I} (h : i ≠ j) :
    (A.mult i j : ℤ) = -A.entry i j := by
  unfold mult
  have := A.off_diag_nonpos i j h
  omega

lemma mult_pos_iff (A : GCM I) (i j : I) : 0 < A.mult i j ↔ A.entry i j < 0 := by
  unfold mult
  omega

lemma mult_eq_zero_of_eq (A : GCM I) (i : I) : A.mult i i = 0 := by
  unfold mult
  rw [A.diag i]
  rfl

/-- Existence of a positive integral symmetrizer `(d_i)_{i ∈ I}`. -/
def HasNatSymmetrizer (A : GCM I) : Prop :=
  ∃ d : I → ℕ, (∀ i, 0 < d i) ∧ ∀ i j, (d i : ℤ) * A.entry i j = (d j : ℤ) * A.entry j i

/-- Existence of a positive symmetrizer over a linearly ordered field `K`. -/
def IsSymmetrizableOver (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : GCM I) : Prop :=
  ∃ d : I → K, (∀ i, 0 < d i) ∧ ∀ i j, d i * (A.entry i j : K) = d j * (A.entry j i : K)

/-- Standard Kac–Moody symmetrizability (existence of a positive rational symmetrizer). -/
def IsSymmetrizable (A : GCM I) : Prop :=
  A.IsSymmetrizableOver ℚ

lemma isSymmetrizableOver_of_hasNatSymmetrizer
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : GCM I) (h : A.HasNatSymmetrizer) : A.IsSymmetrizableOver K := by
  rcases h with ⟨d, hd, hsym⟩
  refine ⟨fun i => (d i : K), fun i => Nat.cast_pos.mpr (hd i), fun i j => ?_⟩
  have hcast := congrArg (Int.cast (R := K)) (hsym i j)
  simpa using hcast

/-- Adjacency reachability on the Dynkin diagram of `A`. -/
private def adjReach (A : GCM I) : I → I → Prop :=
  Relation.ReflTransGen (fun i j => A.entry i j ≠ 0)

private lemma adjReach_symm (A : GCM I) {i j : I} (h : adjReach A i j) : adjReach A j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
    have hstep' : A.entry c b ≠ 0 := by
      intro h0
      exact hstep ((A.zero_symm b c).mpr h0)
    exact Relation.ReflTransGen.head hstep' ih

private lemma adjReach_equiv (A : GCM I) : Equivalence (adjReach A) where
  refl _ := Relation.ReflTransGen.refl
  symm := adjReach_symm A
  trans h1 h2 := Relation.ReflTransGen.trans h1 h2

/-- Along any adjacency path, the symmetrizer ratio `d j / d i` is a positive rational number. -/
private lemma ratio_is_pos_rat
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : GCM I) (d : I → K) (hd : ∀ i, 0 < d i)
    (hsym : ∀ i j, d i * (A.entry i j : K) = d j * (A.entry j i : K))
    {i j : I} (h : adjReach A i j) :
    ∃ q : ℚ, 0 < q ∧ (q : K) = d j / d i := by
  induction h with
  | refl =>
    refine ⟨1, by norm_num, ?_⟩
    rw [Rat.cast_one, div_self (ne_of_gt (hd i))]
  | @tail b c _ hbc ih =>
    rcases ih with ⟨q, hqpos, hqeq⟩
    have hcb : A.entry c b ≠ 0 := fun h0 => hbc ((A.zero_symm b c).mpr h0)
    have hbcK : (A.entry b c : K) ≠ 0 := Int.cast_ne_zero.mpr hbc
    have hcbK : (A.entry c b : K) ≠ 0 := Int.cast_ne_zero.mpr hcb
    have hratio : d c / d b = (A.entry b c : K) / (A.entry c b : K) := by
      have h1 := hsym b c
      rw [div_eq_div_iff (ne_of_gt (hd b)) hcbK]
      linarith
    have hstep_pos : (0 : K) < (A.entry b c : K) / (A.entry c b : K) := by
      rw [← hratio]
      exact div_pos (hd c) (hd b)
    let r : ℚ := (A.entry b c : ℚ) / (A.entry c b : ℚ)
    have hr_cast : (r : K) = (A.entry b c : K) / (A.entry c b : K) := by
      simp [r]
    have hr_pos : 0 < r := by
      have : ((0 : ℚ) : K) < (r : K) := by simpa [hr_cast] using hstep_pos
      exact Rat.cast_lt.mp this
    refine ⟨q * r, mul_pos hqpos hr_pos, ?_⟩
    rw [Rat.cast_mul, hqeq, hr_cast, ← hratio]
    field_simp [ne_of_gt (hd i), ne_of_gt (hd b)]

/-- Clearing denominators from a positive rational symmetrizer gives a positive integer one. -/
lemma hasNatSymmetrizer_of_rat [Fintype I] (A : GCM I) (q : I → ℚ) (hq : ∀ i, 0 < q i)
    (hsym : ∀ i j, q i * (A.entry i j : ℚ) = q j * (A.entry j i : ℚ)) :
    A.HasNatSymmetrizer := by
  let D : ℕ := ∏ k : I, (q k).den
  have hDpos : 0 < D :=
    Finset.prod_induction (fun k => (q k).den) (fun n => 0 < n)
      (fun _ _ ha hb => Nat.mul_pos ha hb) Nat.zero_lt_one (fun k _ => (q k).pos)
  let d : I → ℕ := fun i => ((q i).num * ((D / (q i).den : ℕ) : ℤ)).toNat
  have hdiv : ∀ i : I, (q i).den ∣ D := fun i =>
    Finset.dvd_prod_of_mem (fun k => (q k).den) (Finset.mem_univ i)
  have hd_cast : ∀ i : I, (d i : ℚ) = (D : ℚ) * q i := by
    intro i
    have hnum_pos : 0 < (q i).num := Rat.num_pos.mpr (hq i)
    have hq_den_pos : 0 < (q i).den := (q i).pos
    have hprod_nonneg : 0 ≤ (q i).num * ((D / (q i).den : ℕ) : ℤ) := by positivity
    have hd_int : (d i : ℤ) = (q i).num * ((D / (q i).den : ℕ) : ℤ) :=
      Int.toNat_of_nonneg hprod_nonneg
    have hD_eq : (D : ℚ) = ((D / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel (hdiv i)).symm
    have hden_mul : ((q i).den : ℚ) * q i = ((q i).num : ℚ) := by
      rw [mul_comm, Rat.mul_den_eq_num]
    calc (d i : ℚ)
        = ((d i : ℤ) : ℚ) := by rw [Int.cast_natCast]
      _ = (((q i).num * ((D / (q i).den : ℕ) : ℤ) : ℤ) : ℚ) := by rw [hd_int]
      _ = ((q i).num : ℚ) * ((D / (q i).den : ℕ) : ℚ) := by rw [Int.cast_mul, Int.cast_natCast]
      _ = (((q i).den : ℚ) * q i) * ((D / (q i).den : ℕ) : ℚ) := by rw [hden_mul]
      _ = (((D / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ)) * q i := by ring
      _ = (D : ℚ) * q i := by rw [← hD_eq]
  refine ⟨d, fun i => ?_, fun i j => ?_⟩
  · have hposQ : (0 : ℚ) < (d i : ℚ) := by
      rw [hd_cast i]
      exact mul_pos (Nat.cast_pos.mpr hDpos) (hq i)
    exact_mod_cast hposQ
  · have hQ : (d i : ℚ) * (A.entry i j : ℚ) = (d j : ℚ) * (A.entry j i : ℚ) := by
      rw [hd_cast i, hd_cast j, mul_assoc, hsym i j, ← mul_assoc]
    exact_mod_cast hQ

/-- Any GCM on a finite index set admitting a positive symmetrizer over an arbitrary linearly
ordered field `K` (e.g. `ℚ` or `ℝ`) admits a positive integral symmetrizer. -/
theorem hasNatSymmetrizer_of_field [Fintype I]
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : GCM I) (h : A.IsSymmetrizableOver K) : A.HasNatSymmetrizer := by
  rcases h with ⟨d, hd, hsym⟩
  let S : Setoid I := ⟨adjReach A, adjReach_equiv A⟩
  let rep : I → I := fun i => Quotient.out (Quotient.mk S i)
  have hrep_rel : ∀ i, adjReach A (rep i) i := fun i =>
    Quotient.exact (Quotient.out_eq (Quotient.mk S i))
  have hrep_eq : ∀ {i j}, A.entry i j ≠ 0 → rep i = rep j := by
    intro i j hne
    have hrel : S.r i j := Relation.ReflTransGen.single hne
    have hq : Quotient.mk S i = Quotient.mk S j := Quotient.sound hrel
    simp [rep, hq]
  have hrat : ∀ i, ∃ q : ℚ, 0 < q ∧ (q : K) = d i / d (rep i) := fun i =>
    ratio_is_pos_rat A d hd hsym (hrep_rel i)
  let q : I → ℚ := fun i => Classical.choose (hrat i)
  have hq_pos : ∀ i, 0 < q i := fun i => (Classical.choose_spec (hrat i)).1
  have hq_eq : ∀ i, (q i : K) = d i / d (rep i) := fun i => (Classical.choose_spec (hrat i)).2
  apply hasNatSymmetrizer_of_rat A q hq_pos
  intro i j
  by_cases h0 : A.entry i j = 0
  · have h0' : A.entry j i = 0 := (A.zero_symm i j).mp h0
    simp [h0, h0']
  · have hre : rep i = rep j := hrep_eq h0
    have hK : ((q i * (A.entry i j : ℚ) : ℚ) : K) = ((q j * (A.entry j i : ℚ) : ℚ) : K) := by
      simp only [Rat.cast_mul, Rat.cast_intCast, hq_eq i, hq_eq j, hre]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hsym i j]
    exact Rat.cast_injective hK

theorem isSymmetrizable_iff_hasNatSymmetrizer [Fintype I] (A : GCM I) :
    A.IsSymmetrizable ↔ A.HasNatSymmetrizer :=
  ⟨hasNatSymmetrizer_of_field A, isSymmetrizableOver_of_hasNatSymmetrizer A⟩

lemma transpose_hasNatSymmetrizer [Fintype I] (A : GCM I) (h : A.HasNatSymmetrizer) :
    A.transpose.HasNatSymmetrizer := by
  rcases h with ⟨d, hd, hsym⟩
  apply hasNatSymmetrizer_of_rat A.transpose (fun i => (d i : ℚ)⁻¹)
    (fun i => inv_pos.mpr (Nat.cast_pos.mpr (hd i)))
  intro i j
  have hdi : (d i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hd i))
  have hdj : (d j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hd j))
  have hsymQ : (d i : ℚ) * (A.entry i j : ℚ) = (d j : ℚ) * (A.entry j i : ℚ) := by
    exact_mod_cast hsym i j
  simp only [transpose_entry]
  field_simp [hdi, hdj]
  linarith

end GCM

namespace SymmGCM

variable {I : Type*}

lemma hasNatSymmetrizer (A : SymmGCM I) : A.toGCM.HasNatSymmetrizer :=
  ⟨fun _ => 1, fun _ => Nat.zero_lt_one, fun i j => by simp [A.symm i j]⟩

lemma mult_symm (A : SymmGCM I) (i j : I) : A.toGCM.mult i j = A.toGCM.mult j i := by
  simp [GCM.mult, A.symm i j]

end SymmGCM

end Kanakubo
